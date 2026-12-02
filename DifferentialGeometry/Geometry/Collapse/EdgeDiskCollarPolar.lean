module

public import DifferentialGeometry.Analysis.LinearAlgebra.Rank
public import DifferentialGeometry.Geometry.Collapse.EdgeDiskCollar
public import DifferentialGeometry.Topology.Manifold.DiskPolarRemodel
public import DifferentialGeometry.Topology.Manifold.RegularLevel.RegularSublevelBoundaryRegular
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false
noncomputable section
open Bundle Set Function Filter Metric Manifold WithLp
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Analysis DifferentialGeometry.Topology
open DifferentialGeometry.Manifold DifferentialGeometry.Manifold.RegularLevel
open DifferentialGeometry.Geometry.MetricSmoothing
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.MetricGeometry

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)

attribute [local instance] Handle.closedCellChartedSpaceSucc Handle.closedCellIsManifold

section Packet

variable {M : Type*} [mM : MetricSpace M] [ChartedSpace E3 M] [IsManifold 𝓘(ℝ, E3) ∞ M]
  [SigmaCompactSpace M] [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]
  [IsRiemannianManifold 𝓘(ℝ, E3) M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E3 (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E3) M} {hEnorm : IsMetricNorm g}
  {Δ σ μ b γ β : ℝ} {A : Set M} {ρ F : M → ℝ}

theorem EdgeDiskCollarModel.exists_polar (P : EdgeDiskCollarModel g hEnorm Δ σ μ b γ β A ρ F)
    {κ η : ℝ} (hκ : 0 < κ) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ P' : EdgeDiskCollarModel g hEnorm Δ σ μ b γ β A ρ F,
      P'.toEdgeChart = P.toEdgeChart ∧ P'.slabOpen = P.slabOpen ∧
      ∃ δ : ℝ, 0 < δ ∧ δ < η ∧
        (∀ z : ClosedCell 2, 1 - δ < ‖(z : E2)‖ →
          edgeRowHeight Δ F ρ ((P'.diskModel z).1 : M) = 4 * Δ + κ * (‖(z : E2)‖ - 1)) ∧
        (∀ z : ClosedCell 2, ‖(z : E2)‖ = 1 →
          ((P'.diskModel z).1 : M) = ((P.diskModel z).1 : M)) ∧
        (∀ z : ClosedCell 2, ‖(z : E2)‖ ≤ 1 - η →
          ((P'.diskModel z).1 : M) = ((P.diskModel z).1 : M)) := by
  let _ := chartedSpaceTransHomeomorph (M := P.slabOpen) Manifold.euclideanThreeProdHomeomorph
  have _ : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ P.slabOpen := Manifold.edgeSource_isManifold
  let hCoord := P.contMDiff_coord_slab
  let hHeight := P.contMDiff_height_slab
  let hFibre := P.regular_fibre
  let hBoundary := P.regular_boundary
  let _ := regularSublevelChartedSpace finrank_real_prod_euclideanTwo hCoord hHeight hFibre hBoundary
  let S := {y : P.slabOpen // P.coord y = 0 ∧ 0 ≤ 4 * Δ - edgeRowHeight Δ F ρ y}
  have hbd : ∀ y : S, (𝓡∂ (1 + 1)).IsBoundaryPoint y → 4 * Δ - edgeRowHeight Δ F ρ y = 0 :=
    fun y hy => by rw [P.boundary_level.1 y hy, sub_self]
  have hT : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ, ℝ) ∞ (fun y : S => -(4 * Δ - edgeRowHeight Δ F ρ y)) :=
    (hHeight.comp (regularSublevel_contMDiff_val finrank_real_prod_euclideanTwo hCoord hHeight hFibre
      hBoundary)).neg
  have hreg : ∀ y : S, (𝓡∂ (1 + 1)).IsBoundaryPoint y →
      mfderiv (𝓡∂ (1 + 1)) 𝓘(ℝ, ℝ) (fun y : S => -(4 * Δ - edgeRowHeight Δ F ρ y)) y ≠ 0 := by
    intro y hy h0
    have hne := regularSublevel_mfderiv_ne_zero finrank_real_prod_euclideanTwo hCoord hHeight hFibre
      hBoundary y (hbd y hy)
    apply hne
    have h1 := mfderiv_neg (I := 𝓡∂ (1 + 1)) (x := y) (f := fun y : S => 4 * Δ - edgeRowHeight Δ F ρ y)
    have h2 : -mfderiv (𝓡∂ (1 + 1)) 𝓘(ℝ, ℝ) (fun y : S => 4 * Δ - edgeRowHeight Δ F ρ y) y = 0 := by
      rw [← h1]
      change (mfderiv (𝓡∂ (1 + 1)) 𝓘(ℝ, ℝ) (fun y : S => -(4 * Δ - edgeRowHeight Δ F ρ y)) y) = 0
      exact h0
    change (mfderiv (𝓡∂ (1 + 1)) 𝓘(ℝ, ℝ) (fun y : S => 4 * Δ - edgeRowHeight Δ F ρ y) y) = 0
    exact neg_eq_zero.mp h2
  obtain ⟨δ, hδ0, hδη, D, hD, hDS, hDη⟩ := Topology.Manifold.exists_diskDiffeomorph_polar_of_boundaryDefining
    (m := 1) P.diskModel isOpen_univ (fun _ _ => mem_univ _) hT.contMDiffOn (c := 0)
    (fun y hy => by rw [hbd y hy, neg_zero]) (fun y _ => by linarith [y.2.2]) hreg hκ hη0 hη1
  refine ⟨{ P with diskModel := D }, rfl, rfl, δ, hδ0, hδη, ?_, ?_, ?_⟩
  · intro z hz
    have h := (hD z hz).2
    change -(4 * Δ - edgeRowHeight Δ F ρ ((D z).1 : M)) = 0 + κ * (‖(z : E2)‖ - 1) at h
    change edgeRowHeight Δ F ρ ((D z).1 : M) = 4 * Δ + κ * (‖(z : E2)‖ - 1)
    linarith
  · intro z hz
    exact congrArg (fun w : S => ((w.1 : P.slabOpen) : M)) (hDS z hz)
  · intro z hz
    exact congrArg (fun w : S => ((w.1 : P.slabOpen) : M)) (hDη z hz)

theorem EdgeDiskCollarModel.height_polar_of_trivial (P : EdgeDiskCollarModel g hEnorm Δ σ μ b γ β A ρ F)
    {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (hpol : ∀ z : ClosedCell 2, 1 - δ < ‖(z : E2)‖ →
      edgeRowHeight Δ F ρ ((P.diskModel z).1 : M) = 4 * Δ + κ * (‖(z : E2)‖ - 1))
    {Q : Type*}
    (Θ' : {y : P.slabOpen // P.coord y = 0 ∧ 0 ≤ 4 * Δ - edgeRowHeight Δ F ρ y} × Q → P.slabOpen)
    {r' : ℝ} (hr' : 0 < r')
    (hpres : ∀ p : {y : P.slabOpen // P.coord y = 0 ∧ 0 ≤ 4 * Δ - edgeRowHeight Δ F ρ y} × Q,
      4 * Δ - edgeRowHeight Δ F ρ p.1 < r' →
        edgeRowHeight Δ F ρ (Θ' p) = edgeRowHeight Δ F ρ p.1) :
    ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ ∧ ∀ (z : ClosedCell 2) (q : Q), 1 - δ' < ‖(z : E2)‖ →
      edgeRowHeight Δ F ρ ((Θ' (P.diskModel z, q) : P.slabOpen) : M) =
        4 * Δ + κ * (‖(z : E2)‖ - 1) := by
  refine ⟨min δ (r' / (2 * κ)), lt_min hδ (by positivity), min_le_left _ _, ?_⟩
  intro z q hz
  have hzδ : 1 - δ < ‖(z : E2)‖ := lt_of_le_of_lt (by linarith [min_le_left δ (r' / (2 * κ))]) hz
  have hzr : 1 - r' / (2 * κ) < ‖(z : E2)‖ :=
    lt_of_le_of_lt (by linarith [min_le_right δ (r' / (2 * κ))]) hz
  have hH := hpol z hzδ
  have hκr : κ * (1 - ‖(z : E2)‖) < r' := by
    have h1 : 1 - ‖(z : E2)‖ < r' / (2 * κ) := by linarith
    have h2 : κ * (1 - ‖(z : E2)‖) < r' / 2 := by
      calc κ * (1 - ‖(z : E2)‖) < κ * (r' / (2 * κ)) := mul_lt_mul_of_pos_left h1 hκ
        _ = r' / 2 := by field_simp
    linarith
  rw [hpres (P.diskModel z, q) (by
    change 4 * Δ - edgeRowHeight Δ F ρ ((P.diskModel z).1 : M) < r'
    rw [hH]
    linarith)]
  exact hH

theorem exists_edgeDiskCollar_polar_of_exists {c : EdgeChart g hEnorm Δ σ μ b γ β A ρ F}
    (h : ∃ P : EdgeDiskCollarModel g hEnorm Δ σ μ b γ β A ρ F, P.toEdgeChart = c)
    {κ η : ℝ} (hκ : 0 < κ) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ P : EdgeDiskCollarModel g hEnorm Δ σ μ b γ β A ρ F, P.toEdgeChart = c ∧
      ∃ δ : ℝ, 0 < δ ∧ δ < η ∧ ∀ z : ClosedCell 2, 1 - δ < ‖(z : E2)‖ →
        edgeRowHeight Δ F ρ ((P.diskModel z).1 : M) = 4 * Δ + κ * (‖(z : E2)‖ - 1) := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨P', hP', -, δ, hδ0, hδη, hpol, -, -⟩ := P.exists_polar hκ hη0 hη1
  exact ⟨P', hP'.trans hP, δ, hδ0, hδη, hpol⟩

end Packet

end DifferentialGeometry.Geometry.Collapse
