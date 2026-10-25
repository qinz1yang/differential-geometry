import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.Tactic.Cases
import DifferentialGeometry.Analysis.Calculus.AnalyticTransfer
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.PartitionOfUnity
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.CoefficientPullback
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.Divergence.Global
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.Divergence.IntegrationByParts
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.Divergence.InteriorCompactSupport
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.Divergence.POUReduction
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.Divergence.PartialDerivWithin
import DifferentialGeometry.Analysis.Integration.L2.Basic
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lp.Basic
import DifferentialGeometry.Geometry.Connection.Realization.Basic
import DifferentialGeometry.Geometry.Metric.Comparison.BallMonotonicity
import DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData
import DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.Riemannian
import DifferentialGeometry.Geometry.Operator.DirectionalDerivative
import DifferentialGeometry.Geometry.Operator.Laplacian.Basic
import DifferentialGeometry.Geometry.Operator.WithBoundary.Gradient
import DifferentialGeometry.Analysis.Multilinear.Curry.Basic
import DifferentialGeometry.Analysis.Multilinear.Smoothness.LinearIsometry
import DifferentialGeometry.Geometry.TensorField.Product.Basis
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import DifferentialGeometry.Topology.LoopSpace.Loops

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold Topology ContDiff ENNReal NNReal Matrix

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace WithBoundary
namespace IntrinsicLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open DifferentialGeometry.Geometry.Operator.WithBoundary

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private lemma exists_bound_continuous_compactSpace
    [CompactSpace M] {f : M → ℝ} (hf : Continuous f) :
    ∃ C : ℝ, ∀ x : M, |f x| ≤ C := by
  by_cases hM : Nonempty M
  · have hrange : IsCompact (Set.range f) := isCompact_range hf
    obtain ⟨C₁, hC₁⟩ := hrange.bddAbove
    have hrange_neg : IsCompact (Set.range (-f)) := isCompact_range hf.neg
    obtain ⟨C₂, hC₂⟩ := hrange_neg.bddAbove
    refine ⟨max C₁ C₂, ?_⟩
    intro x
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have : -f x ≤ C₂ := hC₂ ⟨x, rfl⟩
      linarith [le_max_right C₁ C₂]
    · have : f x ≤ C₁ := hC₁ ⟨x, rfl⟩
      linarith [le_max_left C₁ C₂]
  · refine ⟨0, ?_⟩
    intro x
    exact (hM ⟨x⟩).elim

private lemma continuous_memLp_of_compactSpace
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M)
    (p : ℝ≥0∞)
    {f : M → ℝ} (hf : Continuous f) :
    MemLp f p (riemannianVolumeMeasure I M g) := by
  have : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) g
  have hmeas : AEStronglyMeasurable f (riemannianVolumeMeasure I M g) :=
    hf.aestronglyMeasurable
  obtain ⟨C, hC⟩ := exists_bound_continuous_compactSpace hf
  exact MemLp.of_bound hmeas C (Filter.Eventually.of_forall (fun x => hC x))

def HasWeakRiemannianGradLpWithBoundary
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (u : M → ℝ) (G : M → E) : Prop :=
  (∀ Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
    AEStronglyMeasurable (fun x : M => g.inner x (G x) (Y x))
      (riemannianVolumeMeasure I M g)) ∧
  ∀ X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
    HasCompactSupport (fun x : M => (X x : E)) →
    tsupport (fun x : M => (X x : E)) ⊆ I.interior M →
      ∫ x, g.inner x (G x) (X x) ∂(riemannianVolumeMeasure I M g) =
        -∫ x, u x * divergenceGWithBoundary (I := I) g X x
          ∂(riemannianVolumeMeasure I M g)

namespace HasWeakRiemannianGradLpWithBoundary

variable {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : M → E}

lemma pairing_eq
    [T2Space M] [SigmaCompactSpace M]
    (h : HasWeakRiemannianGradLpWithBoundary (I := I) (M := M) g u G)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : HasCompactSupport (fun x : M => (X x : E)))
    (hX_int : tsupport (fun x : M => (X x : E)) ⊆ I.interior M) :
    ∫ x, g.inner x (G x) (X x) ∂(riemannianVolumeMeasure I M g) =
      -∫ x, u x * divergenceGWithBoundary (I := I) g X x
        ∂(riemannianVolumeMeasure I M g) := h.2 X hX hX_int

lemma pairing_aestronglyMeasurable
    [T2Space M] [SigmaCompactSpace M]
    (h : HasWeakRiemannianGradLpWithBoundary (I := I) (M := M) g u G)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    AEStronglyMeasurable (fun x : M => g.inner x (G x) (Y x))
      (riemannianVolumeMeasure I M g) := h.1 Y

end HasWeakRiemannianGradLpWithBoundary

def MemW1pIntrinsicLpWithBoundary
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (p : ℝ≥0∞) (u : M → ℝ) : Prop :=
  MemLp u p (riemannianVolumeMeasure I M g) ∧
  ∃ G : M → E,
    HasWeakRiemannianGradLpWithBoundary (I := I) (M := M) g u G ∧
      MemLp (fun x : M => Real.sqrt (g.inner x (G x) (G x))) p
        (riemannianVolumeMeasure I M g)

lemma MemW1pIntrinsicLpWithBoundary.memLp_self
    [T2Space M] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric I M} {p : ℝ≥0∞} {u : M → ℝ}
    (h : MemW1pIntrinsicLpWithBoundary (I := I) (M := M) g p u) :
    MemLp u p (riemannianVolumeMeasure I M g) := h.1

theorem HasWeakRiemannianGradLpWithBoundary.zero
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) :
    HasWeakRiemannianGradLpWithBoundary (I := I) (M := M) g
      (fun _ : M => (0 : ℝ)) (fun _ : M => (0 : E)) := by
  refine ⟨?_, ?_⟩
  · intro Y
    have hcongr : (fun x : M =>
        g.inner x ((fun _ : M => (0 : E)) x) (Y x)) =
        (fun _ : M => (0 : ℝ)) := by
      funext x
      change g.inner x (0 : TangentSpace I x) (Y x) = 0
      exact IntrinsicLp.g_inner_zero_left g x (Y x)
    rw [hcongr]
    exact aestronglyMeasurable_const
  · intro X _ _
    have h_LHS : (fun x : M =>
        g.inner x ((fun _ : M => (0 : E)) x) (X x)) =
        (fun _ : M => (0 : ℝ)) := by
      funext x
      change g.inner x (0 : TangentSpace I x) (X x) = 0
      exact IntrinsicLp.g_inner_zero_left g x (X x)
    rw [h_LHS]
    rw [show (fun x : M => (0 : ℝ) * divergenceGWithBoundary (I := I) g X x) =
        (fun _ : M => (0 : ℝ)) from by funext x; simp]
    simp [integral_zero]

theorem MemW1pIntrinsicLpWithBoundary.zero
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (p : ℝ≥0∞) :
    MemW1pIntrinsicLpWithBoundary (I := I) (M := M) g p
      (fun _ : M => (0 : ℝ)) := by
  refine ⟨MemLp.zero, (fun _ : M => (0 : E)),
    HasWeakRiemannianGradLpWithBoundary.zero (I := I) (M := M) g, ?_⟩
  have hcongr : (fun x : M => Real.sqrt
      (g.inner x ((fun _ : M => (0 : E)) x) ((fun _ : M => (0 : E)) x))) =
      (fun _ : M => (0 : ℝ)) := by
    funext x
    change Real.sqrt (g.inner x (0 : TangentSpace I x) (0 : TangentSpace I x)) = 0
    rw [IntrinsicLp.g_inner_zero_left g x (0 : TangentSpace I x)]
    exact Real.sqrt_zero
  rw [hcongr]
  exact MemLp.zero

theorem HasWeakRiemannianGradLpWithBoundary.const
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (c : ℝ) :
    HasWeakRiemannianGradLpWithBoundary (I := I) (M := M) g
      (fun _ : M => c) (fun _ : M => (0 : E)) := by
  refine ⟨?_, ?_⟩
  · intro Y
    have hcongr : (fun x : M =>
        g.inner x ((fun _ : M => (0 : E)) x) (Y x)) =
        (fun _ : M => (0 : ℝ)) := by
      funext x
      change g.inner x (0 : TangentSpace I x) (Y x) = 0
      exact IntrinsicLp.g_inner_zero_left g x (Y x)
    rw [hcongr]
    exact aestronglyMeasurable_const
  · intro X hX hX_int
    have h_LHS : (fun x : M =>
        g.inner x ((fun _ : M => (0 : E)) x) (X x)) =
        (fun _ : M => (0 : ℝ)) := by
      funext x
      change g.inner x (0 : TangentSpace I x) (X x) = 0
      exact IntrinsicLp.g_inner_zero_left g x (X x)
    rw [h_LHS]
    rw [integral_zero]
    have hX' : HasCompactSupport (X : ∀ x, TangentSpace I x) := hX
    have hdiv_zero :
        ∫ x, divergenceGWithBoundary (I := I) g X x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) = 0 :=
      integral_divergence_with_boundary_eq_zero_of_hasCompactSupport_of_interior_support
        (I := I) g X hX' hX_int
    have : (fun x : M => c * divergenceGWithBoundary (I := I) g X x) =
        (fun x : M => c * divergenceGWithBoundary (I := I) g X x) := rfl
    rw [show (fun x : M => c * divergenceGWithBoundary (I := I) g X x) =
        (fun x : M => c * divergenceGWithBoundary (I := I) g X x) from rfl]
    rw [integral_const_mul]
    rw [hdiv_zero]
    ring

theorem MemW1pIntrinsicLp_withBoundary_const
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (p : ℝ≥0∞) (c : ℝ) :
    MemW1pIntrinsicLpWithBoundary (I := I) (M := M) g p
      (fun _ : M => c) := by
  have : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) g
  refine ⟨?_, (fun _ : M => (0 : E)),
    HasWeakRiemannianGradLpWithBoundary.const (I := I) (M := M) g c, ?_⟩
  · exact continuous_memLp_of_compactSpace g p continuous_const
  · have hcongr : (fun x : M => Real.sqrt
        (g.inner x ((fun _ : M => (0 : E)) x) ((fun _ : M => (0 : E)) x))) =
        (fun _ : M => (0 : ℝ)) := by
      funext x
      change Real.sqrt (g.inner x (0 : TangentSpace I x) (0 : TangentSpace I x)) = 0
      rw [IntrinsicLp.g_inner_zero_left g x (0 : TangentSpace I x)]
      exact Real.sqrt_zero
    rw [hcongr]
    exact MemLp.zero

theorem HasWeakRiemannianGradLpWithBoundary.add
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric I M} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u v : M → ℝ} {G G' : M → E}
    (h₁ : HasWeakRiemannianGradLpWithBoundary (I := I) (M := M) g u G)
    (h₂ : HasWeakRiemannianGradLpWithBoundary (I := I) (M := M) g v G')
    (hu : MemLp u p (riemannianVolumeMeasure I M g))
    (hv : MemLp v p (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x : M => Real.sqrt (g.inner x (G x) (G x))) p
      (riemannianVolumeMeasure I M g))
    (hG'n : MemLp (fun x : M => Real.sqrt (g.inner x (G' x) (G' x))) p
      (riemannianVolumeMeasure I M g)) :
    HasWeakRiemannianGradLpWithBoundary (I := I) (M := M) g
      (fun x => u x + v x) (fun x : M => G x + G' x) := by
  have : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) g
  refine ⟨?_, ?_⟩
  · intro Y
    have hcongr : (fun x : M =>
        g.inner x ((fun y : M => G y + G' y) x) (Y x)) =
        (fun x : M => g.inner x (G x) (Y x) +
          g.inner x (G' x) (Y x)) := by
      funext x
      exact IntrinsicLp.g_inner_add_left g x (G x) (G' x) (Y x)
    rw [hcongr]
    exact (h₁.1 Y).add (h₂.1 Y)
  · intro X hX hX_int
    have hpt : ∀ x : M,
        g.inner x ((fun y : M => G y + G' y) x) (X x) =
          g.inner x (G x) (X x) + g.inner x (G' x) (X x) := by
      intro x
      exact IntrinsicLp.g_inner_add_left g x (G x) (G' x) (X x)
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
    have hX_norm_cont : Continuous (fun x : M =>
        Real.sqrt (g.inner x (X x) (X x))) :=
      Intrinsic.continuous_g_norm_smooth_section g X
    obtain ⟨C_X, hC_X⟩ := exists_bound_continuous_compactSpace hX_norm_cont
    have h_bound_aux : ∀ (W : M → E), ∀ x : M,
        |g.inner x (W x) (X x)| ≤
          C_X * Real.sqrt (g.inner x (W x) (W x)) := by
      intro W x
      have hCS := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic g x (W x) (X x)
      have hX_bd : Real.sqrt (g.inner x (X x) (X x)) ≤ C_X := by
        have h := hC_X x
        have hnn : 0 ≤ Real.sqrt (g.inner x (X x) (X x)) := Real.sqrt_nonneg _
        rw [abs_of_nonneg hnn] at h; exact h
      calc |g.inner x (W x) (X x)|
          ≤ Real.sqrt (g.inner x (W x) (W x)) * Real.sqrt (g.inner x (X x) (X x)) := hCS
        _ ≤ Real.sqrt (g.inner x (W x) (W x)) * C_X :=
              mul_le_mul_of_nonneg_left hX_bd (Real.sqrt_nonneg _)
        _ = C_X * Real.sqrt (g.inner x (W x) (W x)) := by ring
    have h_int_G : Integrable (fun x : M => g.inner x (G x) (X x))
        (riemannianVolumeMeasure I M g) := by
      have hG_one : MemLp (fun x : M =>
          Real.sqrt (g.inner x (G x) (G x))) 1
          (riemannianVolumeMeasure I M g) :=
        hGn.mono_exponent hp
      have hG_int : Integrable (fun x : M =>
          Real.sqrt (g.inner x (G x) (G x)))
          (riemannianVolumeMeasure I M g) :=
        memLp_one_iff_integrable.mp hG_one
      refine Integrable.mono' (g := fun x : M =>
          C_X * Real.sqrt (g.inner x (G x) (G x))) ?_ (h₁.1 X) ?_
      · exact hG_int.const_mul C_X
      · refine Filter.Eventually.of_forall (fun x => ?_)
        rw [Real.norm_eq_abs]
        exact h_bound_aux G x
    have h_int_G' : Integrable (fun x : M => g.inner x (G' x) (X x))
        (riemannianVolumeMeasure I M g) := by
      have hG'_one : MemLp (fun x : M =>
          Real.sqrt (g.inner x (G' x) (G' x))) 1
          (riemannianVolumeMeasure I M g) :=
        hG'n.mono_exponent hp
      have hG'_int : Integrable (fun x : M =>
          Real.sqrt (g.inner x (G' x) (G' x)))
          (riemannianVolumeMeasure I M g) :=
        memLp_one_iff_integrable.mp hG'_one
      refine Integrable.mono' (g := fun x : M =>
          C_X * Real.sqrt (g.inner x (G' x) (G' x))) ?_ (h₂.1 X) ?_
      · exact hG'_int.const_mul C_X
      · refine Filter.Eventually.of_forall (fun x => ?_)
        rw [Real.norm_eq_abs]
        exact h_bound_aux G' x
    rw [integral_add h_int_G h_int_G']
    rw [h₁.pairing_eq X hX hX_int, h₂.pairing_eq X hX hX_int]
    have hX' : HasCompactSupport (X : ∀ x, TangentSpace I x) := hX
    have h_div_support : tsupport (divergenceGWithBoundary (I := I) g X) ⊆
        tsupport (X : ∀ x, TangentSpace I x) :=
      tsupport_divergence_g_with_boundary_subset
        (I := I) g X
    have h_div_support_int :
        tsupport (divergenceGWithBoundary (I := I) g X) ⊆ I.interior M :=
      h_div_support.trans hX_int
    have h_div_cont : Continuous (divergenceGWithBoundary (I := I) g X) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx_support : x ∈ tsupport (divergenceGWithBoundary (I := I) g X)
      · have hopen_int : IsOpen (I.interior M) :=
          I.isOpen_interior (M := M) (n := ∞)
            (by exact (by decide : (∞ : WithTop ℕ∞) ≠ 0))
        have hx_int : x ∈ I.interior M := h_div_support_int hx_support
        have hcont_int :
            ContinuousOn (divergenceGWithBoundary (I := I) g X) (I.interior M) :=
          divergence_g_with_boundary_continuousOn_interior (I := I) g X
        exact (hcont_int x hx_int).continuousAt (hopen_int.mem_nhds hx_int)
      · have h_open : IsOpen (tsupport (divergenceGWithBoundary (I := I) g X))ᶜ :=
          (isClosed_tsupport _).isOpen_compl
        have hev_zero : (divergenceGWithBoundary (I := I) g X) =ᶠ[𝓝 x]
            (fun _ => (0 : ℝ)) := by
          filter_upwards [h_open.mem_nhds hx_support] with y hy
          by_contra hne
          exact hy (subset_tsupport _ hne)
        exact (continuous_const.continuousAt.congr hev_zero.symm)
    have h_int_uX : Integrable (fun x : M => u x * divergenceGWithBoundary (I := I) g X x)
        (riemannianVolumeMeasure I M g) := by
      have hu_one : MemLp u 1 (riemannianVolumeMeasure I M g) :=
        hu.mono_exponent hp
      have hu_int : Integrable u (riemannianVolumeMeasure I M g) :=
        memLp_one_iff_integrable.mp hu_one
      obtain ⟨C, hC⟩ := exists_bound_continuous_compactSpace h_div_cont
      refine hu_int.mul_bdd (c := C) ?_ ?_
      · exact h_div_cont.aestronglyMeasurable
      · filter_upwards with x
        rw [Real.norm_eq_abs]
        exact hC x
    have h_int_vX : Integrable (fun x : M => v x * divergenceGWithBoundary (I := I) g X x)
        (riemannianVolumeMeasure I M g) := by
      have hv_one : MemLp v 1 (riemannianVolumeMeasure I M g) :=
        hv.mono_exponent hp
      have hv_int : Integrable v (riemannianVolumeMeasure I M g) :=
        memLp_one_iff_integrable.mp hv_one
      obtain ⟨C, hC⟩ := exists_bound_continuous_compactSpace h_div_cont
      refine hv_int.mul_bdd (c := C) ?_ ?_
      · exact h_div_cont.aestronglyMeasurable
      · filter_upwards with x
        rw [Real.norm_eq_abs]
        exact hC x
    rw [show (-∫ x, u x * divergenceGWithBoundary (I := I) g X x
              ∂(riemannianVolumeMeasure I M g)) +
          (-∫ x, v x * divergenceGWithBoundary (I := I) g X x
              ∂(riemannianVolumeMeasure I M g)) =
        -((∫ x, u x * divergenceGWithBoundary (I := I) g X x
              ∂(riemannianVolumeMeasure I M g)) +
          (∫ x, v x * divergenceGWithBoundary (I := I) g X x
              ∂(riemannianVolumeMeasure I M g))) from by ring]
    rw [← integral_add h_int_uX h_int_vX]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro x
    ring

theorem HasWeakRiemannianGradLpWithBoundary.const_smul
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric I M} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (c : ℝ) {u : M → ℝ} {G : M → E}
    (h : HasWeakRiemannianGradLpWithBoundary (I := I) (M := M) g u G)
    (hu : MemLp u p (riemannianVolumeMeasure I M g)) :
    HasWeakRiemannianGradLpWithBoundary (I := I) (M := M) g
      (fun x => c * u x) (fun x : M => c • G x) := by
  have : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) g
  refine ⟨?_, ?_⟩
  · intro Y
    have hcongr : (fun x : M =>
        g.inner x ((fun y : M => c • G y) x) (Y x)) =
        (fun x : M => c * g.inner x (G x) (Y x)) := by
      funext x
      exact IntrinsicLp.g_inner_smul_left g x c (G x) (Y x)
    rw [hcongr]
    exact (h.1 Y).const_mul c
  · intro X hX hX_int
    have hpt : ∀ x : M,
        g.inner x ((fun y : M => c • G y) x) (X x) =
          c * g.inner x (G x) (X x) := by
      intro x
      exact IntrinsicLp.g_inner_smul_left g x c (G x) (X x)
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
    rw [integral_const_mul c]
    rw [h.pairing_eq X hX hX_int]
    have h_div_support : tsupport (divergenceGWithBoundary (I := I) g X) ⊆
        tsupport (X : ∀ x, TangentSpace I x) :=
      tsupport_divergence_g_with_boundary_subset
        (I := I) g X
    have h_div_support_int :
        tsupport (divergenceGWithBoundary (I := I) g X) ⊆ I.interior M :=
      h_div_support.trans hX_int
    have h_div_cont : Continuous (divergenceGWithBoundary (I := I) g X) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx_support : x ∈ tsupport (divergenceGWithBoundary (I := I) g X)
      · have hopen_int : IsOpen (I.interior M) :=
          I.isOpen_interior (M := M) (n := ∞)
            (by exact (by decide : (∞ : WithTop ℕ∞) ≠ 0))
        have hx_int : x ∈ I.interior M := h_div_support_int hx_support
        have hcont_int :
            ContinuousOn (divergenceGWithBoundary (I := I) g X) (I.interior M) :=
          divergence_g_with_boundary_continuousOn_interior (I := I) g X
        exact (hcont_int x hx_int).continuousAt (hopen_int.mem_nhds hx_int)
      · have h_open : IsOpen (tsupport (divergenceGWithBoundary (I := I) g X))ᶜ :=
          (isClosed_tsupport _).isOpen_compl
        have hev_zero : (divergenceGWithBoundary (I := I) g X) =ᶠ[𝓝 x]
            (fun _ => (0 : ℝ)) := by
          filter_upwards [h_open.mem_nhds hx_support] with y hy
          by_contra hne
          exact hy (subset_tsupport _ hne)
        exact (continuous_const.continuousAt.congr hev_zero.symm)
    have h_int_uX : Integrable (fun x : M => u x * divergenceGWithBoundary (I := I) g X x)
        (riemannianVolumeMeasure I M g) := by
      have hu_one : MemLp u 1 (riemannianVolumeMeasure I M g) :=
        hu.mono_exponent hp
      have hu_int : Integrable u (riemannianVolumeMeasure I M g) :=
        memLp_one_iff_integrable.mp hu_one
      obtain ⟨C, hC⟩ := exists_bound_continuous_compactSpace h_div_cont
      refine hu_int.mul_bdd (c := C) ?_ ?_
      · exact h_div_cont.aestronglyMeasurable
      · filter_upwards with x
        rw [Real.norm_eq_abs]
        exact hC x
    have hcong : (fun x : M => (c * u x) * divergenceGWithBoundary (I := I) g X x) =
        (fun x : M => c * (u x * divergenceGWithBoundary (I := I) g X x)) := by
      funext x; ring
    rw [hcong, integral_const_mul]
    ring

theorem MemW1pIntrinsicLpWithBoundary.const_smul
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric I M} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (c : ℝ) {u : M → ℝ}
    (hu : MemW1pIntrinsicLpWithBoundary (I := I) (M := M) g p u) :
    MemW1pIntrinsicLpWithBoundary (I := I) (M := M) g p
      (fun x => c * u x) := by
  obtain ⟨hu_p, G, hG_weak, hG_p⟩ := hu
  refine ⟨hu_p.const_mul c, (fun x : M => c • G x), ?_, ?_⟩
  · exact HasWeakRiemannianGradLpWithBoundary.const_smul
      (I := I) (M := M) hp c hG_weak hu_p
  · have hcongr : (fun x : M => Real.sqrt
        (g.inner x ((fun y : M => c • G y) x)
          ((fun y : M => c • G y) x))) =
        (fun x : M => |c| * Real.sqrt (g.inner x (G x) (G x))) := by
      funext x
      exact RicciFlow.Extinction.Width.sqrt_metric_smul_tangent g x c (G x)
    rw [hcongr]
    exact hG_p.const_mul (|c|)

theorem HasWeakRiemannianGradLpWithBoundary.neg
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric I M} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : M → ℝ} {G : M → E}
    (h : HasWeakRiemannianGradLpWithBoundary (I := I) (M := M) g u G)
    (hu : MemLp u p (riemannianVolumeMeasure I M g)) :
    HasWeakRiemannianGradLpWithBoundary (I := I) (M := M) g
      (fun x => -u x) (fun x : M => -G x) := by
  have h1 : HasWeakRiemannianGradLpWithBoundary (I := I) (M := M) g
      (fun x => (-1 : ℝ) * u x) (fun x : M => (-1 : ℝ) • G x) :=
    HasWeakRiemannianGradLpWithBoundary.const_smul (I := I) (M := M) hp (-1) h hu
  have h_u : (fun x : M => (-1 : ℝ) * u x) = (fun x => -u x) := by
    funext x; ring
  have h_G : (fun x : M => (-1 : ℝ) • G x) = (fun x : M => -G x) := by
    funext x; rw [neg_one_smul]
  rw [h_u] at h1
  rw [h_G] at h1
  exact h1

theorem MemW1pIntrinsicLpWithBoundary.neg
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric I M} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : M → ℝ}
    (hu : MemW1pIntrinsicLpWithBoundary (I := I) (M := M) g p u) :
    MemW1pIntrinsicLpWithBoundary (I := I) (M := M) g p
      (fun x => -u x) := by
  have h := MemW1pIntrinsicLpWithBoundary.const_smul (I := I) (M := M) hp (-1) hu
  have h_eq : (fun x : M => (-1 : ℝ) * u x) = (fun x => -u x) := by
    funext x; ring
  rw [h_eq] at h
  exact h

def w1pNormIntrinsicLpWithBoundary
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (p : ℝ≥0∞) (u : M → ℝ) : ℝ≥0∞ :=
  eLpNorm u p (riemannianVolumeMeasure I M g) +
    ⨅ (G : M → E)
      (_ : HasWeakRiemannianGradLpWithBoundary (I := I) (M := M) g u G),
      eLpNorm (fun x : M => Real.sqrt (g.inner x (G x) (G x))) p
        (riemannianVolumeMeasure I M g)

private def gradInfimumLp_withBoundary
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (p : ℝ≥0∞) (u : M → ℝ) : ℝ≥0∞ :=
  ⨅ (G : M → E)
    (_ : HasWeakRiemannianGradLpWithBoundary (I := I) (M := M) g u G),
    eLpNorm (fun x : M => Real.sqrt (g.inner x (G x) (G x))) p
      (riemannianVolumeMeasure I M g)

private lemma w1pNormIntrinsicLp_withBoundary_def
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (p : ℝ≥0∞) (u : M → ℝ) :
    w1pNormIntrinsicLpWithBoundary (I := I) (M := M) g p u =
      eLpNorm u p (riemannianVolumeMeasure I M g) +
        gradInfimumLp_withBoundary (I := I) (M := M) g p u := rfl

theorem w1pNormIntrinsicLp_withBoundary_zero
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (p : ℝ≥0∞) :
    w1pNormIntrinsicLpWithBoundary (I := I) (M := M) g p
      (fun _ : M => (0 : ℝ)) = 0 := by
  rw [w1pNormIntrinsicLp_withBoundary_def]
  rw [show eLpNorm (fun _ : M => (0 : ℝ)) p
        (riemannianVolumeMeasure I M g) = 0 from
      eLpNorm_zero]
  rw [zero_add]
  apply le_antisymm
  · have hzero_grad : HasWeakRiemannianGradLpWithBoundary (I := I) (M := M) g
        (fun _ : M => (0 : ℝ)) (fun _ : M => (0 : E)) :=
      HasWeakRiemannianGradLpWithBoundary.zero (I := I) (M := M) g
    have h_zero_norm :
        eLpNorm (fun x : M => Real.sqrt
          (g.inner x ((fun _ : M => (0 : E)) x)
            ((fun _ : M => (0 : E)) x))) p
          (riemannianVolumeMeasure I M g) = 0 := by
      have hcongr : (fun x : M => Real.sqrt
          (g.inner x ((fun _ : M => (0 : E)) x)
            ((fun _ : M => (0 : E)) x))) =
          (fun _ : M => (0 : ℝ)) := by
        funext x
        change Real.sqrt (g.inner x (0 : TangentSpace I x) (0 : TangentSpace I x)) = 0
        rw [IntrinsicLp.g_inner_zero_left g x (0 : TangentSpace I x)]
        exact Real.sqrt_zero
      rw [hcongr]
      exact eLpNorm_zero
    refine le_trans ?_ (le_of_eq h_zero_norm)
    unfold gradInfimumLp_withBoundary
    exact iInf_le_of_le (fun _ : M => (0 : E)) (iInf_le _ hzero_grad)
  · exact zero_le

end IntrinsicLp
end WithBoundary
end Sobolev
end Analysis
end DifferentialGeometry

end
