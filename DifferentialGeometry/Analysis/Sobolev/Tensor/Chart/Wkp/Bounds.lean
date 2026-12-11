module

public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.Defs
public import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.UniformBound
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Data.Set.Image
import all Mathlib.Order.Notation
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section


noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Tensor

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.ChartTransition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

def transCoeffE
    (r s : ℕ) (β α : M)
    (P Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : EuclN → ℝ :=
  Tools.chartCutoffEuclidean (I := I) (M := M) β
    (transportCoeffManifold (I := I) (M := M) r s β α P Q)

omit [NeZero (Module.finrank ℝ E)] in
theorem transCoeffE_smooth
    (r s : ℕ) (β α : M)
    (P Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    ContDiff ℝ (⊤ : ℕ∞) (transCoeffE (I := I) (M := M) r s β α P Q) := by
  exact Tools.contDiff_etaEuclid (I := I) (M := M) β
    (transportCoeffManifold (I := I) (M := M) r s β α P Q)
    (contMDiff_transportCoeffManifold (I := I) (M := M) r s β α P Q)
    (HasCompactSupport.of_compactSpace
      (transportCoeffManifold (I := I) (M := M) r s β α P Q))
    (tsupport_transportCoeffManifold_subset_sourceβ
      (I := I) (M := M) r s β α P Q)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem transCoeffE_compact
    (r s : ℕ) (β α : M)
    (P Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    HasCompactSupport (transCoeffE (I := I) (M := M) r s β α P Q) := by
  exact Tools.hasCompactSupport_etaEuclid (I := I) (M := M) β
    (transportCoeffManifold (I := I) (M := M) r s β α P Q)
    (HasCompactSupport.of_compactSpace
      (transportCoeffManifold (I := I) (M := M) r s β α P Q))
    (tsupport_transportCoeffManifold_subset_sourceβ
      (I := I) (M := M) r s β α P Q)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem transCoeffE_apply
    (r s : ℕ) (β α : M)
    (P Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) {x : M}
    (hx : x ∈ (chartAt H β).source) :
    transCoeffE (I := I) (M := M) r s β α P Q
        (toEuclidean (E := E) (extChartAt I β x)) =
      transportCoeffManifold (I := I) (M := M) r s β α P Q x := by
  rw [transCoeffE, Tools.etaEuclid_apply_of_mem (I := I) (M := M) β _
    (Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.toEuclidean_extChartAt_mem_chartTargetEuclid
      (I := I) (M := M) β hx)]
  rw [Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.symm_toEuclidean_symm_toEuclidean_extChartAt
    (I := I) (M := M) β hx]

theorem coeffMulJoint
    (r s : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (β α : M) (P Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    ∃ K : ℝ, 0 < K ∧ ∀ {v : EuclN → ℝ},
      MemWkp (d := Module.finrank ℝ E) 2 p v
          (chartTargetEuclid (I := I) (M := M) β) →
      MemWkp (d := Module.finrank ℝ E) 2 p
          (fun y => transCoeffE (I := I) (M := M) r s β α P Q y * v y)
          (chartTargetEuclid (I := I) (M := M) β) ∧
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) 2 p
            (fun y => transCoeffE (I := I) (M := M) r s β α P Q y * v y)
            (chartTargetEuclid (I := I) (M := M) β) ≤
          ENNReal.ofReal K *
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) 2 p v
              (chartTargetEuclid (I := I) (M := M) β) := by
  classical
  have h_smooth := transCoeffE_smooth (I := I) (M := M) r s β α P Q
  have h_compact := transCoeffE_compact (I := I) (M := M) r s β α P Q
  obtain ⟨C, hC_nonneg, hC_bound⟩ :=
    DifferentialGeometry.Analysis.Calculus.exists_uniform_iteratedFDeriv_bound_of_hasCompactSupport
      h_smooth h_compact 2
  obtain ⟨K, hK_pos, hK_bound⟩ :=
    wkpNorm_smul_smooth_bounded_le (d := Module.finrank ℝ E) 2 hp
      (chartTargetEuclid_isOpen (I := I) (M := M) β)
      h_smooth hC_nonneg (fun j hj y _ => hC_bound y j hj)
  refine ⟨K, hK_pos, fun {v} hv => ⟨?_, hK_bound hv⟩⟩
  exact MemWkp.smul_smooth_bounded (d := Module.finrank ℝ E) 2 hp
    (chartTargetEuclid_isOpen (I := I) (M := M) β)
    h_smooth (fun j hj y _ => hC_bound y j hj) hv

def secTransTerm
    (r s : ℕ) (β α : M)
    (P Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (v : EuclN → ℝ) : EuclN → ℝ :=
  chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
    (chartPullback I β
      (fun y => transCoeffE (I := I) (M := M) r s β α P Q y * v y))

theorem secTermJoint
    (r s : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (β α : M) (P Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    ∃ K : ℝ, 0 < K ∧ ∀ {v : EuclN → ℝ},
      MemWkp (d := Module.finrank ℝ E) 2 p v
          (chartTargetEuclid (I := I) (M := M) β) →
      tsupport v ⊆ Approximation.Density.chartImagePOUTsupport (I := I) (M := M) β →
      MemWkp (d := Module.finrank ℝ E) 2 p
          (secTransTerm (I := I) (M := M) r s β α P Q v)
          (chartTargetEuclid (I := I) (M := M) α) ∧
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) 2 p
            (secTransTerm (I := I) (M := M) r s β α P Q v)
            (chartTargetEuclid (I := I) (M := M) α) ≤
          ENNReal.ofReal K *
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) 2 p v
              (chartTargetEuclid (I := I) (M := M) β) := by
  classical
  obtain ⟨K_mul, hK_mul_pos, hK_mul⟩ :=
    coeffMulJoint (I := I) (M := M) r s hp β α P Q
  obtain ⟨K_cross, hK_cross_pos, hK_cross⟩ :=
    crossChartJointK (I := I) (M := M) 2 hp hp_top α β
      (K_α := tsupport
        (((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ)))
      (isClosed_tsupport _).isCompact
      (chartAtlasPOU_isSubordinate I M β)
  refine ⟨K_cross * K_mul, mul_pos hK_cross_pos hK_mul_pos, ?_⟩
  intro v hv hv_support
  have hmul := hK_mul hv
  have hprod_support :
      tsupport
          (fun y => transCoeffE (I := I) (M := M) r s β α P Q y * v y) ⊆
        (fun x : M => toEuclidean (E := E) (extChartAt I β x)) ''
          tsupport (((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ)) := by
    have hs := (tsupport_mul_subset_right
      (f := transCoeffE (I := I) (M := M) r s β α P Q)
      (g := v)).trans hv_support
    simpa only [Approximation.Density.chartImagePOUTsupport, Set.image_image, Function.comp_apply] using hs
  have hcross := hK_cross hmul.1 hprod_support
  refine ⟨hcross.1, ?_⟩
  calc
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) 2 p
        (secTransTerm (I := I) (M := M) r s β α P Q v)
        (chartTargetEuclid (I := I) (M := M) α) ≤
      ENNReal.ofReal K_cross *
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) 2 p
          (fun y => transCoeffE (I := I) (M := M) r s β α P Q y * v y)
          (chartTargetEuclid (I := I) (M := M) β) := hcross.2
    _ ≤ ENNReal.ofReal K_cross *
        (ENNReal.ofReal K_mul *
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) 2 p v
            (chartTargetEuclid (I := I) (M := M) β)) :=
      mul_le_mul_right hmul.2 _
    _ = ENNReal.ofReal (K_cross * K_mul) *
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) 2 p v
          (chartTargetEuclid (I := I) (M := M) β) := by
      rw [ENNReal.ofReal_mul hK_cross_pos.le]
      simp only [mul_assoc]

end Tensor
end Sobolev
end Analysis
end DifferentialGeometry
