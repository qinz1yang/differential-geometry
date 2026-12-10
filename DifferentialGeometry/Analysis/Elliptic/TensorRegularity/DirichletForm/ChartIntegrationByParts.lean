module

public import DifferentialGeometry.Geometry.Coordinates.TensorRegularity
public import DifferentialGeometry.Analysis.Integration.Integral.LocalIntegrationByParts
public import Mathlib.Topology.UniformSpace.Uniformizable
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Separation.CompletelyRegular
import all Mathlib.Topology.Separation.Regular
import all Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Elliptic.TensorRegularity.DirichletForm




open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Analysis.Sobolev.Chart

variable {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless]

local instance instMeasurableSpaceChartIntegrationByParts : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma contDiff_of_contDiffOn_of_eq_zero_off_closed
    {P : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    {U K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (hP : ContDiffOn ℝ ∞ P U)
    (hzero : ∀ y, y ∉ K → P y = 0) :
    ContDiff ℝ ∞ P := by
  refine ContDiffOn.contDiff_of_tsupport_subset hP hU ?_
  refine (closure_minimal ?_ hK).trans hKU
  intro y hy
  rw [Function.mem_support] at hy
  by_contra hyK
  exact hy (hzero y hyK)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma euclidPartial_eq_zero_of_notMem_tsupport
    {g : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    (l : Fin (Module.finrank ℝ E))
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∉ tsupport g) :
    DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l g y = 0 := by
  classical
  have hKc_open : IsOpen ((tsupport g)ᶜ) := (isClosed_tsupport g).isOpen_compl
  have hy_nhds : (tsupport g)ᶜ ∈ 𝓝 y := hKc_open.mem_nhds hy
  have hg_zero_evt : g =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) :=
    Filter.eventually_of_mem hy_nhds
      (fun y' hy' => image_eq_zero_of_notMem_tsupport hy')
  rw [DifferentialGeometry.Geometry.Coordinates.euclidPartial_def, Filter.EventuallyEq.fderiv_eq hg_zero_evt,
    fderiv_const_apply, zero_apply]

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
lemma contDiff_of_contDiffOn_chartTarget_of_tsupport_subset
    (α : M)
    {g : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    (hg : ContDiffOn ℝ ∞ g (chartTargetEuclid (I := I) (M := M) α))
    (hg_tsub : tsupport g ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ContDiff ℝ ∞ g :=
  ContDiffOn.contDiff_of_tsupport_subset hg
    (chartTargetEuclid_isOpen (I := I) (M := M) α) hg_tsub

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
private lemma euclidPartial_contDiffOn_chartTarget
    (α : M)
    {f : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    (hf : ContDiffOn ℝ ∞ f (chartTargetEuclid (I := I) (M := M) α))
    (l : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l f)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have hU : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have hcomp : DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l f =
      (fun L : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] ℝ =>
        L (EuclideanSpace.single l 1)) ∘ (fun y => fderiv ℝ f y) := by
    funext y; rfl
  rw [hcomp]
  intro x hx
  have hf_at : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hU.mem_nhds hx)
  have hfd : ContDiffAt ℝ ∞ (fun y => fderiv ℝ f y) x :=
    hf_at.fderiv_right (m := ∞)
      (by rw [show (∞ : WithTop ℕ∞) + 1 = ∞ from rfl])
  have hat : ContDiffAt ℝ ∞
      ((fun L : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] ℝ =>
        L (EuclideanSpace.single l 1)) ∘ (fun y => fderiv ℝ f y)) x :=
    (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single l 1)).contDiff.contDiffAt.comp x hfd
  exact hat.contDiffWithinAt

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
private lemma contDiff_coeff_mul_test
    (α : M)
    {f g : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    (hf : ContDiffOn ℝ ∞ f (chartTargetEuclid (I := I) (M := M) α))
    (hg : ContDiffOn ℝ ∞ g (chartTargetEuclid (I := I) (M := M) α))
    (hg_tsub : tsupport g ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ContDiff ℝ ∞ (fun y => f y * g y) := by
  refine contDiff_of_contDiffOn_of_eq_zero_off_closed (E := E)
    (chartTargetEuclid_isOpen (I := I) (M := M) α)
    (isClosed_tsupport g) hg_tsub (hf.mul hg) ?_
  intro y hy
  rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
private lemma contDiff_coeff_mul_partial_test
    (α : M) (l : Fin (Module.finrank ℝ E))
    {f g : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    (hf : ContDiffOn ℝ ∞ f (chartTargetEuclid (I := I) (M := M) α))
    (hg : ContDiffOn ℝ ∞ g (chartTargetEuclid (I := I) (M := M) α))
    (hg_tsub : tsupport g ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ContDiff ℝ ∞ (fun y => f y * DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l g y) := by
  refine contDiff_of_contDiffOn_of_eq_zero_off_closed (E := E)
    (chartTargetEuclid_isOpen (I := I) (M := M) α)
    (isClosed_tsupport g) hg_tsub
    (hf.mul (euclidPartial_contDiffOn_chartTarget (I := I) (M := M) α hg l)) ?_
  intro y hy
  rw [euclidPartial_eq_zero_of_notMem_tsupport (E := E) l hy, mul_zero]

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
lemma contDiff_partial_coeff_mul_test
    (α : M) (l : Fin (Module.finrank ℝ E))
    {f g : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    (hf : ContDiffOn ℝ ∞ f (chartTargetEuclid (I := I) (M := M) α))
    (hg : ContDiffOn ℝ ∞ g (chartTargetEuclid (I := I) (M := M) α))
    (hg_tsub : tsupport g ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ContDiff ℝ ∞ (fun y => DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l f y * g y) := by
  refine contDiff_of_contDiffOn_of_eq_zero_off_closed (E := E)
    (chartTargetEuclid_isOpen (I := I) (M := M) α)
    (isClosed_tsupport g) hg_tsub
    ((euclidPartial_contDiffOn_chartTarget (I := I) (M := M) α hf l).mul hg) ?_
  intro y hy
  rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma hasCompactSupport_mul_of_hasCompactSupport
    {f g : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    (hg_support : HasCompactSupport g) :
    HasCompactSupport (fun y => f y * g y) :=
  hg_support.mul_left

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma hasCompactSupport_coeff_mul_partial_test
    (l : Fin (Module.finrank ℝ E))
    {f g : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    (hg_support : HasCompactSupport g) :
    HasCompactSupport (fun y => f y * DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l g y) := by
  classical
  have hpartial_support : HasCompactSupport (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l g) := by
    refine HasCompactSupport.of_support_subset_isCompact hg_support ?_
    intro y hy
    rw [Function.mem_support] at hy
    by_contra hy'
    exact hy (euclidPartial_eq_zero_of_notMem_tsupport (E := E) l hy')
  exact hpartial_support.mul_left

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
theorem chartTarget_integral_byParts
    (α : M) (l : Fin (Module.finrank ℝ E))
    {f g : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    (hf : ContDiffOn ℝ ∞ f (chartTargetEuclid (I := I) (M := M) α))
    (hg : ContDiffOn ℝ ∞ g (chartTargetEuclid (I := I) (M := M) α))
    (hg_support : HasCompactSupport g)
    (hg_tsub : tsupport g ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∫ y in chartTargetEuclid (I := I) (M := M) α,
        f y * DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l g y
        ∂(MeasureTheory.Measure.map
            (toEuclidean : E → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
            (modelHaar (E := E))) =
      -∫ y in chartTargetEuclid (I := I) (M := M) α,
          DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l f y * g y
          ∂(MeasureTheory.Measure.map
              (toEuclidean : E → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
              (modelHaar (E := E))) := by
  rw [DifferentialGeometry.Analysis.Integration.Measure.Chart.map_toEuclidean_modelHaar_eq_volume (E := E)]
  have hg_global : ContDiff ℝ ∞ g :=
    contDiff_of_contDiffOn_chartTarget_of_tsupport_subset (I := I) (M := M) α hg hg_tsub
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_contDiffOn
    (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    (𝕜 := ℝ) (μ := volume)
    (Ω := chartTargetEuclid (I := I) (M := M) α)
    (chartTargetEuclid_isOpen (I := I) (M := M) α)
    (f := f) (φ := g) (hf.of_le (by exact_mod_cast le_top))
    (hg_global.of_le (by exact_mod_cast le_top)) hg_support hg_tsub
    (EuclideanSpace.single l 1)
  simpa only [DifferentialGeometry.Geometry.Coordinates.euclidPartial_def] using h





end DifferentialGeometry.Analysis.Elliptic.TensorRegularity.DirichletForm
