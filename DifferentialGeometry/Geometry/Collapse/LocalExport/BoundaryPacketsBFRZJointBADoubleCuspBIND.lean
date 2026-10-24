import DifferentialGeometry.Geometry.Collapse.Inhabitants.DoubleCuspStandingSequenceInst
import DifferentialGeometry.Geometry.Collapse.StaticCounterexamples
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPacketsBFRZJointBABIND
import DifferentialGeometry.Geometry.Collapse.Inhabitants.DoubleCuspStandingSequenceInstApplications

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian.Geodesic

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

private theorem exists_pos_two_imp_lc88
    {P Q : ℝ → ℝ → Prop}
    (h : ∃ a : ℝ, 0 < a ∧ ∃ b : ℝ, 0 < b ∧ P a b)
    (f : ∀ a b, P a b → Q a b) :
    ∃ a : ℝ, 0 < a ∧ ∃ b : ℝ, 0 < b ∧ Q a b := by
  rcases h with ⟨a, ha, b, hb, hP⟩
  exact ⟨a, ha, b, hb, f a b hP⟩

private theorem exists_pos_four_imp_lc88
    {P Q : ℝ → ℝ → ℝ → ℝ → Prop}
    (h : ∃ a : ℝ, 0 < a ∧ ∃ b : ℝ, 0 < b ∧
      ∃ c : ℝ, 0 < c ∧ ∃ d : ℝ, 0 < d ∧ P a b c d)
    (f : ∀ a b c d, P a b c d → Q a b c d) :
    ∃ a : ℝ, 0 < a ∧ ∃ b : ℝ, 0 < b ∧
      ∃ c : ℝ, 0 < c ∧ ∃ d : ℝ, 0 < d ∧ Q a b c d := by
  rcases h with ⟨a, ha, b, hb, c, hc, d, hd, hP⟩
  exact ⟨a, ha, b, hb, c, hc, d, hd, f a b c d hP⟩

private theorem exists_pos_six_imp_lc88
    {P Q : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop}
    (h : ∃ a : ℝ, 0 < a ∧ ∃ b : ℝ, 0 < b ∧ ∃ c : ℝ, 0 < c ∧
      ∃ d : ℝ, 0 < d ∧ ∃ e : ℝ, 0 < e ∧ ∃ f : ℝ, 0 < f ∧ P a b c d e f)
    (g : ∀ a b c d e f, P a b c d e f → Q a b c d e f) :
    ∃ a : ℝ, 0 < a ∧ ∃ b : ℝ, 0 < b ∧ ∃ c : ℝ, 0 < c ∧
      ∃ d : ℝ, 0 < d ∧ ∃ e : ℝ, 0 < e ∧ ∃ f : ℝ, 0 < f ∧ Q a b c d e f := by
  rcases h with ⟨a, ha, b, hb, c, hc, d, hd, e, he, f, hf, hP⟩
  exact ⟨a, ha, b, hb, c, hc, d, hd, e, he, f, hf, g a b c d e f hP⟩

private theorem exists_three_imp_lc88
    {P Q : ℝ → ℝ → ℝ → Prop}
    (h : ∃ a b c : ℝ, P a b c) (f : ∀ a b c, P a b c → Q a b c) :
    ∃ a b c : ℝ, Q a b c := by
  rcases h with ⟨a, b, c, hP⟩
  exact ⟨a, b, c, f a b c hP⟩

end DifferentialGeometry.Geometry.Collapse
