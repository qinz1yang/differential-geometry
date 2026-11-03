module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimCutoffOn

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E1" => EuclideanSpace ℝ (Fin 1)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ} {U₁ U₂ : Set X}

def splitMap {β₁ : ℝ} {j : X} (c : SlimCentreOn X g hmetric ρ hρ β₁ Δ σs K j) :
    X → WithLp 2 (ℝ × c.Z) :=
  letI := c.instZ
  @KleinerLottApprox.toFun X (WithLp 2 (ℝ × c.Z)) (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))) _ j
    (WithLp.toLp 2 ((0 : ℝ), c.z)) β₁ c.split

open Classical in
def slimRaw (S : SlimFamilyOn X g hmetric ρ hρ β Δ σs K U₁ U₂) (j : X) (x : X) : ℝ :=
  if hj : j ∈ S.centres then (splitMap (S.centre j hj) x).fst else 0

def slimList (S : SlimFamilyOn X g hmetric ρ hρ β Δ σs K U₁ U₂) (i : X) : Set X :=
  {j | j ∈ S.centres ∧ (tsupport (S.cutoff j) ∩ ball i (95 / 100 * (1000000 * Δ) * ρ i)).Nonempty}

theorem split_map_center {β₁ : ℝ} {j : X} (c : SlimCentreOn X g hmetric ρ hρ β₁ Δ σs K j) :
    splitMap c j = (letI := c.instZ; WithLp.toLp 2 ((0 : ℝ), c.z)) := by
  let _ := c.instZ
  exact @KleinerLottApprox.basepoint X (WithLp 2 (ℝ × c.Z))
    (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))) _ j _ β₁ c.split

theorem slim_raw_of_mem (S : SlimFamilyOn X g hmetric ρ hρ β Δ σs K U₁ U₂) {j : X} (hj : j ∈ S.centres)
    (x : X) : slimRaw S j x = (splitMap (S.centre j hj) x).fst := by
  unfold slimRaw
  rw [dite_eq_left hj]

theorem slim_raw_center (S : SlimFamilyOn X g hmetric ρ hρ β Δ σs K U₁ U₂) (j : X) : slimRaw S j j = 0 := by
  by_cases hj : j ∈ S.centres
  · rw [slim_raw_of_mem S hj, split_map_center]
    rfl
  · unfold slimRaw
    rw [dite_eq_right hj]

theorem slim_raw_self (S : SlimFamilyOn X g hmetric ρ hρ β Δ σs K U₁ U₂) (i x : X) :
    ρ i / ρ i * slimRaw S i x - 1 * slimRaw S i x - ρ i / ρ i * slimRaw S i i = 0 := by
  rw [div_self (hρ i).ne', slim_raw_center]
  simp only [one_mul, mul_zero, sub_self, sub_zero]

end DifferentialGeometry.Geometry.Collapse
