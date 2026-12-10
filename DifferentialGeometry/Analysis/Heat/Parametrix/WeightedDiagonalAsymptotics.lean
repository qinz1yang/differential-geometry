module

public import DifferentialGeometry.Analysis.Heat.Parametrix.BranchKernelComparison
public import DifferentialGeometry.Topology.Compactness.UniformBound
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Topology.Compactness.Compact
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.NhdsWithin
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

section

noncomputable section

open Set

namespace DifferentialGeometry.Analysis.Heat.Parametrix

theorem exists_uniform_linear_time_bound_of_compact_cover
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {U : X → Set X} (hU : ∀ x ∈ K, IsOpen (U x))
    (hcover : K ⊆ ⋃ x ∈ K, U x) {F : ℝ → X → ℝ} {T : ℝ}
    (hlocal : ∀ x ∈ K, ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Ioc 0 T, ∀ y ∈ U x, abs (F t y) ≤ t * C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc 0 T, ∀ y ∈ K, abs (F t y) ≤ t * C := by
  simpa only [Real.norm_eq_abs] using
    DifferentialGeometry.Topology.exists_uniform_linear_bound_of_compact_cover
      (Y := ℝ) hK hU hcover hlocal

end DifferentialGeometry.Analysis.Heat.Parametrix
end
end

noncomputable section

open MeasureTheory Set Filter
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.Heat.Parametrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem integrable_mul_continuous
    {g : SmoothRiemannianMetric I M} {w f : M → ℝ}
    (hw : Integrable w (riemannianVolumeMeasure (I := I) (M := M) g)) (hf : Continuous f) :
    Integrable (fun x => w x * f x) (riemannianVolumeMeasure (I := I) (M := M) g) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact hw.mul_bdd hf.aestronglyMeasurable
    (Eventually.of_forall fun x => hC x (mem_univ x))

private theorem integral_mul_heatKernel_diagonal_sub_leading_eq
    {g : SmoothRiemannianMetric I M} {w : M → ℝ}
    (hw : Integrable w (riemannianVolumeMeasure (I := I) (M := M) g)) {t : ℝ} (ht : 0 < t) :
    (∫ x, w x * (Heat.Kernel.heatKernel g t x x - 1 / (4 * Real.pi * t))
      ∂riemannianVolumeMeasure (I := I) (M := M) g) -
        (∫ x, w x * Geometry.Curvature.metricScalarAt g x
          ∂riemannianVolumeMeasure (I := I) (M := M) g) / (24 * Real.pi) =
      ∫ x, w x * (Heat.Kernel.heatKernel g t x x - 1 / (4 * Real.pi * t) -
        Geometry.Curvature.metricScalarAt g x / (24 * Real.pi))
          ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  have hkernel : Continuous (fun x => Heat.Kernel.heatKernel g t x x) :=
    (Heat.Kernel.continuousOn_heatKernel g).comp_continuous
      (continuous_const.prodMk (continuous_id.prodMk continuous_id))
      (fun _ => ⟨ht, mem_univ _⟩)
  have hcurv : Continuous (fun x => Geometry.Curvature.metricScalarAt g x) :=
    (Geometry.Curvature.metricScalar_smooth g).continuous
  have hmain : Integrable (fun x => w x *
      (Heat.Kernel.heatKernel g t x x - 1 / (4 * Real.pi * t)))
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    integrable_mul_continuous hw
      (hkernel.sub (continuous_const (y := 1 / (4 * Real.pi * t))))
  have hR : Integrable (fun x => w x * Geometry.Curvature.metricScalarAt g x /
      (24 * Real.pi)) (riemannianVolumeMeasure (I := I) (M := M) g) :=
    (integrable_mul_continuous hw hcurv).div_const _
  rw [← integral_div, ← integral_sub hmain hR]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by ring

theorem exists_integral_mul_heatKernel_diagonal_sub_leading_bound_of_local_bound
    (g : SmoothRiemannianMetric I M) {T : ℝ}
    (hlocal : ∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc 0 T, ∀ x ∈ U,
        |Heat.Kernel.heatKernel g t x x - 1 / (4 * Real.pi * t) -
          Geometry.Curvature.metricScalarAt g x / (24 * Real.pi)| ≤ t * C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : M → ℝ, Integrable w (riemannianVolumeMeasure (I := I) (M := M) g) →
      ∀ t ∈ Ioc 0 T,
        |(∫ x, w x * (Heat.Kernel.heatKernel g t x x - 1 / (4 * Real.pi * t))
          ∂riemannianVolumeMeasure (I := I) (M := M) g) -
            (∫ x, w x * Geometry.Curvature.metricScalarAt g x
              ∂riemannianVolumeMeasure (I := I) (M := M) g) / (24 * Real.pi)| ≤
          t * C * ∫ x, |w x| ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  classical
  choose U hU hp C hC hbound using hlocal
  have hcover : (univ : Set M) ⊆ ⋃ p ∈ (univ : Set M), U p := by
    intro p _
    exact mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨mem_univ p, hp p⟩⟩
  obtain ⟨C₀, hC₀, hbound₀⟩ := exists_uniform_linear_time_bound_of_compact_cover
    isCompact_univ (fun p _ => hU p) hcover
    (fun p _ => ⟨C p, hC p, hbound p⟩)
  refine ⟨C₀, hC₀, ?_⟩
  intro w hw t ht
  rw [integral_mul_heatKernel_diagonal_sub_leading_eq hw ht.1]
  have hb := norm_integral_le_of_norm_le (hw.norm.const_mul (t * C₀))
    (show ∀ᵐ x ∂riemannianVolumeMeasure (I := I) (M := M) g,
      ‖w x * (Heat.Kernel.heatKernel g t x x - 1 / (4 * Real.pi * t) -
        Geometry.Curvature.metricScalarAt g x / (24 * Real.pi))‖ ≤
          t * C₀ * ‖w x‖ from by
      apply Eventually.of_forall
      intro x
      simp only [norm_mul, Real.norm_eq_abs]
      simpa only [mul_comm (t * C₀)] using
        mul_le_mul_of_nonneg_left (hbound₀ t ht x (mem_univ x)) (abs_nonneg (w x)))
  simpa only [Real.norm_eq_abs, integral_const_mul] using hb

theorem tendsto_integral_mul_heatKernel_diagonal_sub_leading_of_local_bound
    (g : SmoothRiemannianMetric I M) {T : ℝ} (hT : 0 < T)
    (hlocal : ∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc 0 T, ∀ x ∈ U,
        |Heat.Kernel.heatKernel g t x x - 1 / (4 * Real.pi * t) -
          Geometry.Curvature.metricScalarAt g x / (24 * Real.pi)| ≤ t * C)
    {w : M → ℝ} (hw : Integrable w (riemannianVolumeMeasure (I := I) (M := M) g)) :
    Tendsto (fun t => ∫ x, w x * (Heat.Kernel.heatKernel g t x x - 1 / (4 * Real.pi * t))
      ∂riemannianVolumeMeasure (I := I) (M := M) g) (𝓝[>] 0)
        (𝓝 ((∫ x, w x * Geometry.Curvature.metricScalarAt g x
          ∂riemannianVolumeMeasure (I := I) (M := M) g) / (24 * Real.pi))) := by
  obtain ⟨C, _, hbound⟩ :=
    exists_integral_mul_heatKernel_diagonal_sub_leading_bound_of_local_bound g hlocal
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hmajor := (hid.mul_const C).mul_const (∫ x, |w x| ∂riemannianVolumeMeasure (I := I) (M := M) g)
  simp only [zero_mul] at hmajor
  have herr := squeeze_zero_norm' (f := fun t =>
      (∫ x, w x * (Heat.Kernel.heatKernel g t x x - 1 / (4 * Real.pi * t))
        ∂riemannianVolumeMeasure (I := I) (M := M) g) -
          (∫ x, w x * Geometry.Curvature.metricScalarAt g x
            ∂riemannianVolumeMeasure (I := I) (M := M) g) / (24 * Real.pi))
    (by
      filter_upwards [Ioo_mem_nhdsGT hT] with t ht
      simpa only [Real.norm_eq_abs] using hbound w hw t ⟨ht.1, ht.2.le⟩) hmajor
  simpa only [sub_add_cancel, zero_add] using
    herr.add (tendsto_const_nhds (x := (∫ x, w x * Geometry.Curvature.metricScalarAt g x
      ∂riemannianVolumeMeasure (I := I) (M := M) g) / (24 * Real.pi)))

end DifferentialGeometry.Analysis.Heat.Parametrix

namespace DifferentialGeometry.Analysis.Heat.Parametrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem exists_integral_mul_heatKernel_diagonal_sub_leading_bound
    (g : SmoothRiemannianMetric I M) (hn : Module.finrank ℝ E = 2) (T : ℝ) :
    letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : M → ℝ,
      Integrable w (riemannianVolumeMeasure (I := I) (M := M) g) → ∀ t ∈ Ioc 0 T,
        |(∫ x, w x * (Heat.Kernel.heatKernel g t x x - 1 / (4 * Real.pi * t))
          ∂riemannianVolumeMeasure (I := I) (M := M) g) -
            (∫ x, w x * Geometry.Curvature.metricScalarAt g x
              ∂riemannianVolumeMeasure (I := I) (M := M) g) / (24 * Real.pi)| ≤
          t * C * ∫ x, |w x| ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  exact exists_integral_mul_heatKernel_diagonal_sub_leading_bound_of_local_bound g
    (exists_heatKernel_diagonal_sub_leading_local_bound g hn T)

theorem tendsto_integral_mul_heatKernel_diagonal_sub_leading
    (g : SmoothRiemannianMetric I M) (hn : Module.finrank ℝ E = 2) {w : M → ℝ}
    (hw : Integrable w (riemannianVolumeMeasure (I := I) (M := M) g)) :
    letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
    Tendsto (fun t => ∫ x, w x * (Heat.Kernel.heatKernel g t x x - 1 / (4 * Real.pi * t))
      ∂riemannianVolumeMeasure (I := I) (M := M) g) (𝓝[>] 0)
        (𝓝 ((∫ x, w x * Geometry.Curvature.metricScalarAt g x
          ∂riemannianVolumeMeasure (I := I) (M := M) g) / (24 * Real.pi))) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  exact tendsto_integral_mul_heatKernel_diagonal_sub_leading_of_local_bound g
    (T := 1) (by norm_num) (exists_heatKernel_diagonal_sub_leading_local_bound g hn 1) hw

end DifferentialGeometry.Analysis.Heat.Parametrix
