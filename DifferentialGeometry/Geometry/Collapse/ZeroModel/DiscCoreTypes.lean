module

public import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.DiscCoreSurfaceTypes
public import DifferentialGeometry.Geometry.Collapse.ZeroModel.ZeroModelRow
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Function Module
open scoped ContDiff Topology Manifold
open DifferentialGeometry.Topology.Morse

namespace DifferentialGeometry.Geometry.Collapse.ZeroModel

open DifferentialGeometry.Topology DifferentialGeometry.Topology.VectorBundle
open DifferentialGeometry.Topology.VectorBundle.RankOneQuotient
open DifferentialGeometry.Topology.Manifold

universe u uEB uHB uB uF uV uEN uHN uN

local notation "E1" => EuclideanSpace ℝ (Fin 1)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "T2" => AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

local instance ballChartsDisc : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 2

local instance ballSmoothDisc : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 2

section Scale

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V IB]
  [IsContMDiffRiemannianBundle IB ∞ F V]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

theorem norm_discCore_eq_mul_unitDiscCore_symm {m : ℕ}
    (e : Diffeomorph (IB.prod 𝓘(ℝ, F)) IN (TotalSpace F V) N ∞)
    (hd : finrank ℝ (EB × F) = m + 1) {T : ℝ} (hT : 0 < T) (x : {x : N // ‖(e.symm x).2‖ ≤ T}) :
    letI := normClosedDiscBundleChartedSpace (IB := IB) (V := V) hd 1 one_pos
    letI := discCoreChartedSpace e hd T hT
    ‖(e.symm x.val).2‖ = T * ‖((unitDiscCoreDiffeomorph e hd T hT).symm x).val.2‖ := by
  let csNorm_LFR54ROW := normClosedDiscBundleChartedSpace (IB := IB) (V := V) hd 1 one_pos
  let csCore_LFR54ROW := discCoreChartedSpace e hd T hT
  have h := unitDiscCoreDiffeomorph_apply e hd T hT ((unitDiscCoreDiffeomorph e hd T hT).symm x)
  rw [Diffeomorph.apply_symm_apply] at h
  rw [h, e.symm_apply_apply]
  change ‖T • _‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hT]

end Scale

end DifferentialGeometry.Geometry.Collapse.ZeroModel
