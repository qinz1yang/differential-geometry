module

public import DifferentialGeometry.Geometry.Collapse.ZeroModel.SolidTorusZeroModel
public import DifferentialGeometry.Geometry.Collapse.ZeroModel.ZeroModelRowPoint
public import DifferentialGeometry.Topology.VectorBundle.CircleBase.OrthonormalFrameApplications
public import DifferentialGeometry.Geometry.Collapse.ZeroModel.ZeroModelRowSurface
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

universe u uEB uHB uB uF uV

local notation "E1" => EuclideanSpace ℝ (Fin 1)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "T2" => AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

local instance ballCharts : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 2

local instance ballSmooth : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 2

section Point

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V IB]
  [IsContMDiffRiemannianBundle IB ∞ F V]

theorem exists_point_soul_bundle_type [Subsingleton B] [Nonempty B]
    (hd : finrank ℝ (EB × F) = 2 + 1) (h0 : finrank ℝ EB = 0) :
    (∃ Φ : Diffeomorph (IB.prod 𝓘(ℝ, F)) (𝓡 3) (TotalSpace F V) E3 ∞,
      ∀ z, ‖Φ z‖ = ‖z.2‖) ∧
    letI := normClosedDiscBundleChartedSpace (IB := IB) (V := V) hd 1 one_pos
    ∃ Ψ : Diffeomorph (morseModelWithCornersHalfSpace 2) (𝓡∂ 3)
        {z : TotalSpace F V // ‖z.2‖ ≤ 1} (ClosedCell 3) ∞,
      (∀ z, ‖(Ψ z).val‖ = ‖z.val.2‖) ∧ ∀ z, ‖z.val.2‖ = 1 ↔ ‖(Ψ z).val‖ = 1 := by
  have hk : finrank ℝ F = 3 := by
    rw [finrank_prod, h0, zero_add] at hd
    exact hd
  refine ⟨exists_euclidean_diffeomorph_totalSpace_of_subsingleton (IB := IB) (V := V) hk, ?_⟩
  obtain ⟨Ψ, hΨ, hbd⟩ :=
    exists_closedCell_diffeomorph_normClosedDisc_of_subsingleton (IB := IB) (V := V) hd h0 1 one_pos
  exact ⟨Ψ, fun z => by simpa only [one_mul] using hΨ z, hbd⟩

end Point

section Circle

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : AddCircle (1 : ℝ) → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℝ)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ) ∞ F V]

theorem exists_circle_soul_bundle_type (hF : finrank ℝ F = 2)
    (oV : SmoothOrientation (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) (TotalSpace F V)) :
    (∃ Φ : Diffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F))
        (AddCircle (1 : ℝ) × E2) (TotalSpace F V) ∞,
      (∀ p, (Φ p).proj = p.1) ∧ ∀ p, ‖(Φ p).2‖ = ‖p.2‖) ∧
    letI := normClosedDiscBundleChartedSpace (IB := 𝓘(ℝ, ℝ)) (V := V)
      (finrank_real_prod_eq_three hF) 1 one_pos
    ∃ Ψ : Diffeomorph DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorusCarrier.{u}.model
        (morseModelWithCornersHalfSpace 2) DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorusCarrier.{u}.Carrier
        {z : TotalSpace F V // ‖z.2‖ ≤ 1} ∞,
      ∀ x : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorusCarrier.{u}.Carrier,
        DifferentialGeometry.Topology.ThreeManifold.GraphManifold.cliffordHeight (x : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorusSet.{u}).val = 0 ↔
          ‖(Ψ x).val.2‖ = 1 := by
  obtain ⟨Φ₀, hproj, hnorm⟩ := exists_normPreserving_trivialization_of_orientable_totalSpace_circle hF oV
  refine ⟨⟨(trivialProdDiffeomorph 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)) E2).trans Φ₀,
    fun p => hproj _, fun p => hnorm _⟩, ?_⟩
  have hd := finrank_real_prod_eq_three hF
  let csNorm_LFR54ROW := normClosedDiscBundleChartedSpace (IB := 𝓘(ℝ, ℝ)) (V := V) hd 1 one_pos
  obtain ⟨Ψ⟩ := nonempty_solidTorusCarrier_diffeomorph_closedDisc_of_orientable.{u} hF oV
  refine ⟨Ψ, fun x => ?_⟩
  have h1 := DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorus_isBoundaryPoint_iff.{u} x
  have h2 : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorusCarrier.{u}.model.IsBoundaryPoint x ↔
      (morseModelWithCornersHalfSpace 2).IsBoundaryPoint (Ψ x) :=
    (Ψ.isLocalDiffeomorph x).isBoundaryPoint_iff (by simp)
  have h3 := normClosedDiscBundle_boundary_iff (IB := 𝓘(ℝ, ℝ)) (V := V) hd 1 one_pos (Ψ x)
  exact h1.symm.trans (h2.trans h3)

end Circle

end DifferentialGeometry.Geometry.Collapse.ZeroModel
