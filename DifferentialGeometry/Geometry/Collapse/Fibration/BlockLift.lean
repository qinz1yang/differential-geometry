module

public import DifferentialGeometry.Geometry.Collapse.Fibration.GlobalBlockMap

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

section Lift

def blockLift : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ² × ℝ) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ² ℝ).symm : (ℝ² × ℝ) →L[ℝ] WithLp 2 (ℝ² × ℝ)).comp
    ((planeAxis.prodMap (ContinuousLinearMap.id ℝ ℝ)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ × ℝ))

theorem blockLift_apply (m : WithLp 2 (ℝ × ℝ)) :
    blockLift m = WithLp.toLp 2 (planeAxis m.fst, m.snd) :=
  rfl

theorem norm_blockLift_apply (m : WithLp 2 (ℝ × ℝ)) : ‖blockLift m‖ = ‖m‖ := by
  rw [blockLift_apply, WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
  change Real.sqrt (‖planeAxis m.fst‖ ^ 2 + ‖m.snd‖ ^ 2) = _
  rw [norm_planeAxis]
  simp only [Real.norm_eq_abs]

theorem norm_blockLift_le : ‖blockLift‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun m => by
    rw [norm_blockLift_apply, one_mul]

end Lift

end DifferentialGeometry.Geometry.Collapse
