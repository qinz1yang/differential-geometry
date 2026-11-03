module

public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Metric.LoweringJetTower
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Uniform.JetComparison.ReverseSecondDerivative
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq)

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators

namespace DifferentialGeometry
namespace RicciFlow

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Tensor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

local instance Morrey.instCompleteSpace_differentialGeometry : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def morreySobolevConstant (gBase : SmoothRiemannianMetric I M) (Λ : ℝ) (r s : ℕ) : ℝ :=
  let L₁ := max (revJetOneC (E := E) Λ) Λ
  let L₂ := revJetTwoC (E := E) Λ
  morreyUniformConst Λ
    (baseMorreyConst (I := I) (M := M) gBase 0 (r + s))
    (kjetConst (Module.finrank ℝ E) Λ L₁ L₂ (r + s))
    (Module.finrank ℝ E) (r + s)

omit [BoundarylessManifold I M] in
lemma morreySobolevConstant_nonneg (gBase : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hΛ : 1 ≤ Λ) (r s : ℕ) :
    0 ≤ morreySobolevConstant (I := I) (M := M) gBase Λ r s := by
  have hΛ0 : (0 : ℝ) ≤ Λ := le_trans zero_le_one hΛ
  have hL₁ : 0 ≤ max (revJetOneC (E := E) Λ) Λ :=
    hΛ0.trans (le_max_right _ _)
  have hL₂ : 0 ≤ revJetTwoC (E := E) Λ := by
    dsimp [revJetTwoC]
    exact le_max_left _ _
  unfold morreySobolevConstant
  exact morreyUniformConst_nonneg hΛ0
    (baseMorreyConst_nonneg (I := I) (M := M) gBase 0 (r + s))
    (kjetConst_nonneg hΛ0 hL₁ hL₂ (Module.finrank ℝ E) (r + s))
    (Module.finrank ℝ E) (r + s)

theorem morreyRS_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (r s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g gBase Λ →
        ∀ (S : SmoothCcTensor g r s) (x : M),
          riemannianFiberNormSq (I := I) (M := M) g r s x
              (S.toSection x) ≤
            C ^ 2 * ∑ j ∈ Finset.range 3,
              ‖iteratedCovGrad (I := I) g r s j S‖ ^ 2 := by
  refine ⟨morreySobolevConstant (I := I) (M := M) gBase Λ r s,
    morreySobolevConstant_nonneg (I := I) (M := M) gBase hΛ r s, ?_⟩
  intro g hEq hjet1 hjet2 S x
  let L₁ := max (revJetOneC (E := E) Λ) Λ
  let L₂ := revJetTwoC (E := E) Λ
  obtain ⟨hL₁, hL₂, hfwd1, hrev1, hrev2⟩ :=
    reverseJetPack (I := I) gBase g hEq hjet1 hjet2
  have hwin : Module.finrank ℝ E / 2 + 2 = 3 := by omega
  have hcov := fibreMorrey_uniform_class (I := I) gBase g
    (Λ' := L₁) (Λ'' := L₂) hEq hfwd1 hrev1 hrev2 hL₁ hL₂ hwin
    (r + s) (lowerCc (I := I) (M := M) g r s S) x
  have hcov3 :
      riemannianFiberNormSq (I := I) (M := M) g 0 (r + s) x
          ((lowerCc (I := I) (M := M) g r s S).toSection x) ≤
        morreySobolevConstant (I := I) (M := M) gBase Λ r s ^ 2 *
          ∑ j ∈ Finset.range 3,
            ‖iteratedCovGrad (I := I) g 0 (r + s) j
              (lowerCc (I := I) (M := M) g r s S)‖ ^ 2 := by
    simpa only [morreySobolevConstant, L₁, L₂, hwin] using hcov
  calc
    riemannianFiberNormSq (I := I) (M := M) g r s x (S.toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g 0 (r + s) x
          ((lowerCc (I := I) (M := M) g r s S).toSection x) :=
      (lowerCc_riemannianFiberNormSq (I := I) (M := M) g r s S x).symm
    _ ≤ morreySobolevConstant (I := I) (M := M) gBase Λ r s ^ 2 *
        ∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 0 (r + s) j
            (lowerCc (I := I) (M := M) g r s S)‖ ^ 2 := hcov3
    _ = morreySobolevConstant (I := I) (M := M) gBase Λ r s ^ 2 *
        ∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g r s j S‖ ^ 2 := by
      apply congrArg (fun z : ℝ => morreySobolevConstant (I := I) (M := M) gBase Λ r s ^ 2 * z)
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj2 : j ≤ 2 := by
        have hj3 := Finset.mem_range.mp hj
        omega
      rw [lowerCc_jet_norm (I := I) (M := M) g r s j S hj2]

end RicciFlow
end DifferentialGeometry

end
