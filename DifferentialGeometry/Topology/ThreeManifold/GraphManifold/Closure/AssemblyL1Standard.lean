import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.AssemblyBallHandleCycle
import DifferentialGeometry.Topology.Handle.SphereCapComplementIsotopy
import DifferentialGeometry.Topology.Manifold.SphereDirection

set_option autoImplicit false

noncomputable section

open Set Function Metric
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold Manifold
open scoped Manifold ContDiff Topology InnerProductSpace

universe u v

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

local instance ballCharts_ASML1Std : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 2

local instance ballSmooth_ASML1Std : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 2

local instance diskCharts_ASML1Std : ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1

local instance fact_finrank_three_ASML1Std :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

def planeOfCircle (θ : Circle) : EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr (θ : ℂ)

def neckDomain (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {q | ‖q.1‖ < 1 + 2 * ε ∧ |q.2| < 2 * ε}

def neckRim (ε : ℝ) (p : Circle × (ℝ × ℝ)) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  ((1 + ε * p.2.1) • planeOfCircle p.1, ε * p.2.2)

def neckRounding (ε : ℝ) (q : EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  standardRimRounding ((‖q.1‖ - 1) / ε, q.2 / ε)

def endCoord (b : Bool) (t : ℝ) : ℝ := if b then 1 - t else t

def handleEnd (b : Bool) (q : ClosedCell 2 × Icc (0 : ℝ) 1) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  ((q.1 : EuclideanSpace ℝ (Fin 2)), endCoord b q.2)

def southPole : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨-EuclideanSpace.single 2 1, by simp⟩

def northPole : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨EuclideanSpace.single 2 1, by simp⟩

def reflectThree : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (ℝ ∙ (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)))ᗮ.reflection

def southCapMap (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  (DifferentialGeometry.Topology.Handle.stereoChart northPole
    (DifferentialGeometry.Topology.Manifold.sphereDirection southPole x), ‖x‖ - 1)

def capMap (b : Bool) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  if b then southCapMap (reflectThree x) else southCapMap x

def capPole (b : Bool) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  if b then northPole else southPole

def neckCapRegion (ε : ℝ) (b : Bool) : Set (ClosedCell 3) :=
  {x | 1 - 2 * ε < ‖(x : EuclideanSpace ℝ (Fin 3))‖ ∧
    0 < ⟪(x : EuclideanSpace ℝ (Fin 3)), ((capPole b : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      EuclideanSpace ℝ (Fin 3))⟫_ℝ ∧
    ‖(capMap b (x : EuclideanSpace ℝ (Fin 3))).1‖ < 1 + 2 * ε}

structure CycleNormalForm {H : Type u} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H)
    (X : Type v) [TopologicalSpace X] [ChartedSpace H X] (len : ℕ) (ε : ℝ) (U : Set X) where
  ε_pos : 0 < ε
  ε_le : ε ≤ 1 / 8
  neck : Fin len → Bool →
    PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) I (EuclideanSpace ℝ (Fin 2) × ℝ) X ∞
  neck_source : ∀ k b, (neck k b).source = neckDomain ε
  neck_disjoint : ∀ k b k' b', (k, b) ≠ (k', b') → Disjoint (neck k b).target (neck k' b').target
  ball : Fin len → ClosedCell 3 → X
  ball_smooth : ∀ k, ContMDiff (𝓡∂ 3) I ∞ (ball k)
  ball_mfderiv : ∀ k x, Bijective (mfderiv (𝓡∂ 3) I (ball k) x)
  ball_injective : ∀ k, Injective (ball k)
  handle : Fin len → ClosedCell 2 × Icc (0 : ℝ) 1 → X
  handle_smooth : ∀ k, ContMDiff ((𝓡∂ 2).prod (𝓡∂ 1)) I ∞ (handle k)
  handle_mfderiv : ∀ k q, Bijective (mfderiv ((𝓡∂ 2).prod (𝓡∂ 1)) I (handle k) q)
  handle_injective : ∀ k, Injective (handle k)
  ball_cap : ∀ k b x, x ∈ neckCapRegion ε b →
    ball (rimBall len k b) x = neck k b (capMap b (x : EuclideanSpace ℝ (Fin 3)))
  handle_end : ∀ k b (q : ClosedCell 2 × Icc (0 : ℝ) 1), |(q.2 : ℝ) - (iccEnd b : ℝ)| < 2 * ε →
    handle k q = neck k b (handleEnd b q)
  neck_ball : ∀ k b {q}, q ∈ neckDomain ε →
    (neck k b q ∈ range (ball (rimBall len k b)) ↔ q.2 ≤ 0)
  neck_handle : ∀ k b {q}, q ∈ neckDomain ε →
    (neck k b q ∈ range (handle k) ↔ (0 ≤ q.2 ∧ ‖q.1‖ ≤ 1))
  neck_union : ∀ k b {q}, q ∈ neckDomain ε → (neck k b q ∈ U ↔ neckRounding ε q ≤ 0)
  neck_pieces : ∀ k b, (neck k b).target ∩ ((⋃ j, range (ball j)) ∪ ⋃ j, range (handle j)) ⊆
    range (ball (rimBall len k b)) ∪ range (handle k)
  ball_disjoint : Pairwise fun k k' => Disjoint (range (ball k)) (range (ball k'))
  handle_disjoint : Pairwise fun k k' => Disjoint (range (handle k)) (range (handle k'))
  handle_ball_inter : ∀ k j, range (handle k) ∩ range (ball j) =
    (if j = k then handle k '' {q | q.2 = iccEnd false} else ∅) ∪
      (if j = finRotate len k then handle k '' {q | q.2 = iccEnd true} else ∅)
  union_eq : U = ((⋃ k, range (ball k)) ∪ ⋃ k, range (handle k)) ∪
    ⋃ k, ⋃ b, neck k b '' {q | q ∈ neckDomain ε ∧ neckRounding ε q ≤ 0}

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
