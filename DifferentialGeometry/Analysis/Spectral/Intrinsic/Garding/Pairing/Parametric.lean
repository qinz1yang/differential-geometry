module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.Parametric.ScalarSmulJet
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Pairing.Balanced
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

public section

open DifferentialGeometry.Analysis.Sobolev

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]


theorem iterL_pair_uniform (g : SmoothRiemannianMetric I M) (s n : ℕ)
    (Φ : ℝ → SmoothCcTensor g (s + 1) s) {S K : Set ℝ}
    (hK : IsCompact K) (hKS : K ⊆ S)
    (hjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel (s + 1) s ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel (s + 1) s ℝ E)
        (E := fun z : M => TensorRSSpace (s + 1) s I z) p.1
        ((Φ p.2).toSection p.1))
      ((Set.univ : Set M) ×ˢ S)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ∈ K → ∀ U : SmoothCcTensor g 0 s,
      |Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 s
          (oneMinusConnLapSmoothIter (I := I) g 0 s n U).toFun
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g (s + 1) s (Φ t)
            (DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g 0 s U)).toFun| ≤
        C * ((∑ j ∈ Finset.range (n + 1),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 s j U‖) *
          (∑ j ∈ Finset.range (n + 2),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 s j U‖)) := by
  obtain ⟨CG, hCG_nn, hCG⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_forall_iteratedCovGrad_operatorFieldApply_le (I := I) (M := M) g (s + 1) s Φ hK hKS hjoint
  exact iterL_pair_jet_of (I := I) (M := M) g s n Φ K CG hCG_nn hCG

theorem iterL_smul_uniform (g : SmoothRiemannianMetric I M) (n : ℕ)
    (zeta : ℝ → C^∞⟮I, M; ℝ⟯) {S K : Set ℝ}
    (hK : IsCompact K) (hKS : K ⊆ S)
    (hzeta : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : M × ℝ => (zeta p.2 : M → ℝ) p.1)
      ((Set.univ : Set M) ×ˢ S)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ∈ K → ∀ U : SmoothCcTensor g 0 0,
      |Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 0
          (oneMinusConnLapSmoothIter (I := I) g 0 0 n U).toFun
          (scalarSmul (I := I) (M := M) g 0 0 (zeta t) U).toFun| ≤
        C * ((∑ j ∈ Finset.range (n + 2),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 0 j U‖) *
          (∑ j ∈ Finset.range (n + 1),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 0 j U‖)) := by
  classical
  obtain ⟨cY, hcY_nn, hcY⟩ :=
    smul_jet_uniform (I := I) (M := M) g zeta hK hKS hzeta
  obtain ⟨C, hC_nn, hC⟩ :=
    iterL_window_pair (I := I) (M := M) g 0 0 n (n / 2) 0 0
      (n + 1) n (by omega) (by omega) (by omega)
      (fun _ => 1) cY (fun _ => zero_le_one) hcY_nn
  refine ⟨C, hC_nn, fun t ht U => ?_⟩
  refine hC U U
    (scalarSmul (I := I) (M := M) g 0 0 (zeta t) U) ?_ (hcY t ht U)
  intro p
  rw [one_mul]
  refine Finset.single_le_sum
    (f := fun j : ℕ => ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 0 j U‖)
    (fun j _ => norm_nonneg _) ?_
  rw [Finset.mem_range]
  omega

end Spectral
end Analysis
end DifferentialGeometry

end
