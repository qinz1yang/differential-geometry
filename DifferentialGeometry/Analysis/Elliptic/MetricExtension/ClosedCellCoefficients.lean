module

public import DifferentialGeometry.Analysis.Elliptic.MetricExtension.PullbackGram
public import DifferentialGeometry.Geometry.Metric.Family.ClosedCellPullback
public import DifferentialGeometry.Topology.Handle.ClosedCell.InteriorCoordinates
public import Mathlib.Tactic.Abel
import all Mathlib.Tactic.Abel
public import DifferentialGeometry.Analysis.Elliptic.MetricExtension.GramDensity
public import DifferentialGeometry.Analysis.Matrix.SqrtDeterminantScaling
public import DifferentialGeometry.Geometry.Metric.Pullback.AffineCoefficients
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Action.Pi
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Analysis.Normed.MulAction

@[expose] public section

noncomputable section

open Filter Manifold Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Analysis.Elliptic.MetricExtension

open DifferentialGeometry.Geometry
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Manifold

local instance ClosedCellCoefficients.instChartedSpaceEuclideanHalfSpaceHAddNatOfNatClosedCell (m : ℕ) :
    ChartedSpace (EuclideanHalfSpace (m + 1)) (ClosedCell (m + 1)) :=
  closedCellChartedSpaceSucc m

local instance instIsManifoldClosedCellCoefficients (m : ℕ) :
    IsManifold (𝓡∂ (m + 1)) ∞ (ClosedCell (m + 1)) :=
  closedCellIsManifold m

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "V" => EuclideanSpace ℝ (Fin (m + 1))
local notation "W" => EuclideanSpace ℝ (Fin (Module.finrank ℝ V))

local instance ClosedCellCoefficients.instT2SpaceEuclideanSpaceRealFinHAddNatOfNat_differentialGeometry : T2Space V := inferInstance

theorem gramOnEuclid_closedCellPullbackMetricFamily
    (D : TimeInterval.RealTimeInterval) (g : ℝ → SmoothRiemannianMetric I M)
    (Φ : PartialDiffeomorph (𝓡 (m + 1)) I V M ∞)
    (c : V) {r : ℝ} (hr : 0 < r)
    (hsource : Metric.closedBall c r ⊆ Φ.source)
    (t : ℝ) (α : ClosedCell (m + 1)) (hα : ‖α.val‖ < 1) {y : W}
    (hy : y ∈ toEuclidean (E := V) '' interior (extChartAt (𝓡∂ (m + 1)) α).target)
    (i j : Fin (Module.finrank ℝ V)) :
    gramOnEuclid
        ((DifferentialGeometry.Geometry.Metric.Family.closedCellPullbackMetricFamily D g Φ c hr hsource).metric t) α i j y =
      pullbackMetricCoefficients (g t)
        (fun z => Φ (c + r • closedCellShiftSucc m (-1) ((toEuclidean (E := V)).symm z))) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  let A : W → M := fun z => closedCellChartMap Φ c r
    ((extChartAt (𝓡∂ (m + 1)) α).symm ((toEuclidean (E := V)).symm z))
  let B : W → M := fun z =>
    Φ (c + r • closedCellShiftSucc m (-1) ((toEuclidean (E := V)).symm z))
  have heq : A =ᶠ[𝓝 y] B := by
    have hO : IsOpen (toEuclidean (E := V) ''
        interior (extChartAt (𝓡∂ (m + 1)) α).target) :=
      (toEuclidean (E := V)).toHomeomorph.isOpenMap _ isOpen_interior
    filter_upwards [hO.mem_nhds hy] with z hz
    have htarget : (toEuclidean (E := V)).symm z ∈
        (extChartAt (𝓡∂ (m + 1)) α).target :=
      toEuclidean_symm_mem_target ((image_mono interior_subset) hz)
    dsimp only [A, B, closedCellChartMap]
    rw [closedCell_extChartAt_symm_val_of_norm_lt_one α hα _ htarget]
  have hvalue := heq.eq_of_nhds
  have hderiv := heq.mfderiv_eq (I := 𝓘(ℝ, W)) (I' := I)
  have hgram := gramOnEuclid_pullback (g t) (closedCellChartMap Φ c r)
    (contMDiff_closedCellChartMap Φ c hr.le hsource)
    (injective_mfderiv_closedCellChartMap Φ c hr hsource) α hy i j
  change gramOnEuclid ((g t).pullback (closedCellChartMap Φ c r)
    (contMDiff_closedCellChartMap Φ c hr.le hsource)
    (injective_mfderiv_closedCellChartMap Φ c hr hsource)) α i j y = _
  rw [hgram]
  change pullbackMetricCoefficients (g t) A y _ _ = pullbackMetricCoefficients (g t) B y _ _
  simp only [pullbackMetricCoefficients_apply]
  rw [hderiv, hvalue]
  rfl

end DifferentialGeometry.Analysis.Elliptic.MetricExtension

section ClosedCellAffineDensitySource

noncomputable section

open Manifold Set
open scoped ContDiff Manifold Matrix Topology

namespace DifferentialGeometry.Analysis.Elliptic.MetricExtension

open DifferentialGeometry.Geometry
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Handle

local instance ClosedCellCoefficients.ClosedCellAffineDensity.instChartedSpaceEuclideanHalfSpaceHAddNatOfNatClosedCell (m : ℕ) :
    ChartedSpace (EuclideanHalfSpace (m + 1)) (ClosedCell (m + 1)) :=
  closedCellChartedSpaceSucc m

local instance instIsManifoldClosedCellAffineDensity (m : ℕ) :
    IsManifold (𝓡∂ (m + 1)) ∞ (ClosedCell (m + 1)) :=
  closedCellIsManifold m

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "V" => EuclideanSpace ℝ (Fin (m + 1))
local notation "W" => EuclideanSpace ℝ (Fin (Module.finrank ℝ V))

private theorem closedCell_affine_argument_eq (c : V) (r : ℝ) (y : W) :
    (toEuclidean (E := V)).symm
        ((toEuclidean (E := V)) c -
          r • (toEuclidean (E := V)) (EuclideanSpace.basisFun (Fin (m + 1)) ℝ 0) +
          r • y) =
      c + r • closedCellShiftSucc m (-1) ((toEuclidean (E := V)).symm y) := by
  simp only [map_add, map_sub, map_smul, (toEuclidean (E := V)).symm_apply_apply,
    closedCellShiftSucc_eq_add, neg_one_smul, smul_add, smul_neg]
  abel

theorem gramOnEuclid_closedCellPullbackMetricFamily_affine
    (D : TimeInterval.RealTimeInterval) (g : ℝ → SmoothRiemannianMetric I M)
    (Φ : PartialDiffeomorph (𝓡 (m + 1)) I V M ∞)
    (c : V) {r : ℝ} (hr : 0 < r)
    (hsource : Metric.closedBall c r ⊆ Φ.source)
    (t : ℝ) (α : ClosedCell (m + 1)) (hα : ‖α.val‖ < 1) {y : W}
    (hy : y ∈ toEuclidean (E := V) '' interior (extChartAt (𝓡∂ (m + 1)) α).target) :
    let b : W := (toEuclidean (E := V)) c -
      r • (toEuclidean (E := V)) (EuclideanSpace.basisFun (Fin (m + 1)) ℝ 0)
    let Ψ : W → M := fun z => Φ ((toEuclidean (E := V)).symm z)
    Matrix.of (fun i j => gramOnEuclid
        ((DifferentialGeometry.Geometry.Metric.Family.closedCellPullbackMetricFamily D g Φ c hr hsource).metric t) α i j y) =
      r ^ 2 • Matrix.of (fun i j => pullbackMetricCoefficients (g t) Ψ (b + r • y)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
  intro b Ψ
  have htarget : (toEuclidean (E := V)).symm y ∈
      (extChartAt (𝓡∂ (m + 1)) α).target :=
    toEuclidean_symm_mem_target ((image_mono interior_subset) hy)
  have hnorm : ‖closedCellShiftSucc m (-1) ((toEuclidean (E := V)).symm y)‖ ≤ 1 :=
    ((mem_closedCell_extChartAt_target_iff_of_norm_lt_one α hα
      ((toEuclidean (E := V)).symm y)).mp htarget).le
  have hmem : (toEuclidean (E := V)).symm (b + r • y) ∈ Φ.source := by
    change (toEuclidean (E := V)).symm
      ((toEuclidean (E := V)) c -
        r • (toEuclidean (E := V)) (EuclideanSpace.basisFun (Fin (m + 1)) ℝ 0) +
        r • y) ∈ Φ.source
    rw [closedCell_affine_argument_eq]
    apply hsource
    change dist (c + r • closedCellShiftSucc m (-1)
      ((toEuclidean (E := V)).symm y)) c ≤ r
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left hnorm hr.le).trans_eq (mul_one r)
  have hΦ : MDifferentiableAt (𝓡 (m + 1)) I Φ
      ((toEuclidean (E := V)).symm (b + r • y)) :=
    (Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hmem)).mdifferentiableAt
      (by simp)
  have hP : MDifferentiableAt 𝓘(ℝ, W) (𝓡 (m + 1))
      (toEuclidean (E := V)).symm (b + r • y) :=
    mdifferentiableAt_iff_differentiableAt.mpr (toEuclidean (E := V)).symm.differentiableAt
  have hΨ : MDifferentiableAt 𝓘(ℝ, W) I Ψ (b + r • y) :=
    hΦ.comp (b + r • y) hP
  have hfun :
      (fun z : W => Φ (c + r • closedCellShiftSucc m (-1)
        ((toEuclidean (E := V)).symm z))) = (fun z => Ψ (b + r • z)) := by
    funext z
    exact congrArg Φ (closedCell_affine_argument_eq c r z).symm
  funext i j
  change gramOnEuclid
      ((DifferentialGeometry.Geometry.Metric.Family.closedCellPullbackMetricFamily D g Φ c hr hsource).metric t) α i j y =
    r ^ 2 * pullbackMetricCoefficients (g t) Ψ (b + r • y)
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  rw [gramOnEuclid_closedCellPullbackMetricFamily D g Φ c hr hsource t α hα hy i j,
    hfun]
  exact pullbackMetricCoefficients_comp_add_smul (g t) b r hΨ
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

theorem densityOnEuclid_closedCellPullbackMetricFamily_affine
    (D : TimeInterval.RealTimeInterval) (g : ℝ → SmoothRiemannianMetric I M)
    (Φ : PartialDiffeomorph (𝓡 (m + 1)) I V M ∞)
    (c : V) {r : ℝ} (hr : 0 < r)
    (hsource : Metric.closedBall c r ⊆ Φ.source)
    (t : ℝ) (α : ClosedCell (m + 1)) (hα : ‖α.val‖ < 1) {y : W}
    (hy : y ∈ toEuclidean (E := V) '' interior (extChartAt (𝓡∂ (m + 1)) α).target) :
    let b : W := (toEuclidean (E := V)) c -
      r • (toEuclidean (E := V)) (EuclideanSpace.basisFun (Fin (m + 1)) ℝ 0)
    let Ψ : W → M := fun z => Φ ((toEuclidean (E := V)).symm z)
    let G : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
      Matrix.of (fun i j => pullbackMetricCoefficients (g t) Ψ (b + r • y)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    densityOnEuclid
        ((DifferentialGeometry.Geometry.Metric.Family.closedCellPullbackMetricFamily D g Φ c hr hsource).metric t) α y =
      r ^ Module.finrank ℝ V * Real.sqrt G.det := by
  intro b Ψ G
  have hgram := gramOnEuclid_closedCellPullbackMetricFamily_affine
    D g Φ c hr hsource t α hα hy
  change Matrix.of (fun i j => gramOnEuclid
    ((DifferentialGeometry.Geometry.Metric.Family.closedCellPullbackMetricFamily D g Φ c hr hsource).metric t) α i j y) = r ^ 2 • G
    at hgram
  rw [densityOnEuclid_eq_sqrt_det, hgram]
  simpa only [Fintype.card_fin] using Matrix.sqrt_det_sq_smul_of_nonneg G hr.le

theorem weightedInvGramOnEuclid_closedCellPullbackMetricFamily_affine
    (D : TimeInterval.RealTimeInterval) (g : ℝ → SmoothRiemannianMetric I M)
    (Φ : PartialDiffeomorph (𝓡 (m + 1)) I V M ∞)
    (c : V) {r : ℝ} (hr : 0 < r)
    (hsource : Metric.closedBall c r ⊆ Φ.source)
    (t : ℝ) (α : ClosedCell (m + 1)) (hα : ‖α.val‖ < 1) {y : W}
    (hy : y ∈ toEuclidean (E := V) '' interior (extChartAt (𝓡∂ (m + 1)) α).target)
    (i j : Fin (Module.finrank ℝ V)) :
    let b : W := (toEuclidean (E := V)) c -
      r • (toEuclidean (E := V)) (EuclideanSpace.basisFun (Fin (m + 1)) ℝ 0)
    let Ψ : W → M := fun z => Φ ((toEuclidean (E := V)).symm z)
    let G : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
      Matrix.of (fun k l => pullbackMetricCoefficients (g t) Ψ (b + r • y)
        (EuclideanSpace.single k 1) (EuclideanSpace.single l 1))
    weightedInvGramOnEuclid
        ((DifferentialGeometry.Geometry.Metric.Family.closedCellPullbackMetricFamily D g Φ c hr hsource).metric t) α i j y =
      (r ^ Module.finrank ℝ V / r ^ 2) * (Real.sqrt G.det * G⁻¹ i j) := by
  intro b Ψ G
  have hgram := gramOnEuclid_closedCellPullbackMetricFamily_affine
    D g Φ c hr hsource t α hα hy
  change Matrix.of (fun k l => gramOnEuclid
    ((DifferentialGeometry.Geometry.Metric.Family.closedCellPullbackMetricFamily D g Φ c hr hsource).metric t) α k l y) = r ^ 2 • G
    at hgram
  rw [weightedInvGramOnEuclid_eq_sqrt_det_mul_inv, hgram]
  simpa only [Fintype.card_fin] using
    Matrix.sqrt_det_mul_inv_sq_smul_of_nonneg G hr.le i j

end DifferentialGeometry.Analysis.Elliptic.MetricExtension
end
end ClosedCellAffineDensitySource
