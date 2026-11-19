module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCircleChart
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereEdge
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.CycleRimCharts
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem cycleRimChart_false_false_apply (p : Circle × (ℝ × ℝ)) :
    cycleRimChart false false p = cycleBallAmbient false ((1 + (1 / 16 : ℝ) * p.2.2) •
      ((Handle.stereoChart northPole).symm ((1 + (1 / 16 : ℝ) * p.2.1) • planeOfCircle p.1) :
        E3)) := by
  rfl

private theorem cycleRimChart_false_false_eq_handle (θ : Circle) (x : ℝ) :
    cycleRimChart false false (θ, (x, 0)) =
      cycleHandleChart false ((1 + (1 / 16 : ℝ) * x) • planeOfCircle θ, 0) := by
  rw [cycleRimChart_false_false_apply, cycleHandleChart_eq]
  simp only [mul_zero, add_zero, one_smul, Bool.false_eq_true, ↓reduceIte]
  rw [cycleHandleRadius_inner (by norm_num), add_zero, one_smul]

private theorem edgeHeightR_cycleRimChart (θ : Circle) {x : ℝ} (hx : |x| < 2) :
    edgeHeightR (cycleRimChart false false (θ, (x, 0))) = (1 + (1 / 16 : ℝ) * x) ^ 2 := by
  have hpos : 0 < 1 + (1 / 16 : ℝ) * x := by
    have hx' := (abs_lt.1 hx).1
    linarith only [hx']
  have hbox : ((1 + (1 / 16 : ℝ) * x) • planeOfCircle θ, (0 : ℝ)) ∈ edgeBox := by
    refine ⟨?_, by norm_num, by norm_num⟩
    rw [Metric.mem_ball, dist_zero_right, norm_smul_planeOfCircle hpos]
    have hx' := (abs_lt.1 hx).2
    linarith only [hx']
  rw [cycleRimChart_false_false_eq_handle, edgeHeightR_chart hbox,
    norm_smul_planeOfCircle hpos]

private theorem not_linear_height_cycleRimChart (lam : ℝ) :
    ¬ ∀ p ∈ (cycleRimChart false false).source,
      ∃ hx : cycleRimChart false false p ∈ sphereEdgeBundle.source,
        sphereEdgeBundle.height ⟨cycleRimChart false false p, hx⟩ - sphereEdgeBundle.level =
          lam * p.2.1 := by
  intro h
  have hmem : ∀ x : ℝ, |x| < 2 →
      ((1 : Circle), (x, (0 : ℝ))) ∈ (cycleRimChart false false).source := fun x hx => by
      rw [cycleRimChart_source]
      exact ⟨mem_univ _, hx, by norm_num⟩
  have hval : ∀ x : ℝ, |x| < 2 → (1 + (1 / 16 : ℝ) * x) ^ 2 - 1 = lam * x := by
    intro x hx
    obtain ⟨hx', heq⟩ := h _ (hmem x hx)
    change edgeHeightR (cycleRimChart false false ((1 : Circle), (x, (0 : ℝ)))) - 1 = lam * x at heq
    rw [edgeHeightR_cycleRimChart 1 hx] at heq
    exact heq
  have h1 := hval 1 (by norm_num)
  have h2 := hval (-1) (by norm_num)
  have hsum := congrArg₂ (fun a b : ℝ => a + b) h1 h2
  norm_num at hsum

def sphereSouthHandle : Fin sphereEdgeLayer.handleCount :=
  (0 : Fin 2)

theorem isEmpty_labelled_cycleRimChart {n : ℕ} {E : BoundaryTori sphereW n}
    (Pr : Prepared sphereW E) (hP : Pr.rows.edge = sphereEdgeBundle)
    {circ : CircleRegion sphereW} (K : RimChartLayer sphereW sphereEdgeLayer circ)
    (hK : K.rimChart sphereSouthHandle false = cycleRimChart false false) :
    IsEmpty (LabelledCornerCompatibility Pr sphereEdgeLayer circ K) := by
  refine ⟨fun L => ?_⟩
  have key := L.height_eq sphereSouthHandle false
  rw [hK, hP] at key
  exact not_linear_height_cycleRimChart _ key

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
