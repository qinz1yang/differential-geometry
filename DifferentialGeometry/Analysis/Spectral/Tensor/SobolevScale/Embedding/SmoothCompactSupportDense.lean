module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Equivalence
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.Hilbert.SmoothCcTensorHs

noncomputable section

open Bundle MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

noncomputable def ccToHsLin
    (g : SmoothRiemannianMetric I M) (s : ℕ) (σ : ℝ) :
    SmoothCcTensor g 0 s →ₗ[ℝ] Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 s σ where
  toFun := Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s σ
  map_add' := Sobolev.TensorHilbert.CovariantJet.ccTensorToHs_add (I := I) (M := M) g s σ
  map_smul' := Sobolev.TensorHilbert.CovariantJet.ccTensorToHs_smul (I := I) (M := M) g s σ

omit [BoundarylessManifold I M] in
@[simp] theorem ccToHsLin_apply
    (g : SmoothRiemannianMetric I M) (s : ℕ) (σ : ℝ)
    (S : SmoothCcTensor g 0 s) :
    ccToHsLin (I := I) (M := M) g s σ S =
      Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s σ S :=
  rfl

omit [BoundarylessManifold I M] in
theorem ccToHsLin_repr
    (g : SmoothRiemannianMetric I M) (s : ℕ) {σ : ℝ} (hσ : 0 ≤ σ)
    (v : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 s σ)
    (hv : (Function.support v.coeff).Finite) :
    ccToHsLin (I := I) (M := M) g s σ
        (tensorHsSmoothRepr (I := I) (M := M) v hv) = v := by
  apply Tensor.SobolevScale.TensorHs.ext
  funext i
  simp only [ccToHsLin_apply, Sobolev.TensorHilbert.CovariantJet.ccTensorToHs_coeff]
  rw [SmoothCcTensor.toL2_apply,
    tensorHsSmoothRepr_toL2 (I := I) (M := M) hσ v hv,
    Tensor.SobolevScale.tensorHsToL2_tensorL2Coeff (I := I) (M := M) hσ]

omit [BoundarylessManifold I M] in
theorem ccToHs_eigen
    (g : SmoothRiemannianMetric I M) (s : ℕ) {σ : ℝ} (hσ : 0 ≤ σ)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
      (I := I) (M := M) g 0 s) :
    Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s σ
        (Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.eigenvectorSmooth (I := I) (M := M) g 0 s i) =
      Tensor.SobolevScale.tensorHsBasisVec (I := I) (M := M)
        (g := g) (r := 0) (s := s) σ i := by
  classical
  let v := Tensor.SobolevScale.tensorHsBasisVec (I := I) (M := M)
    (g := g) (r := 0) (s := s) σ i
  have hv : (Function.support v.coeff).Finite := by
    refine Set.finite_singleton i |>.subset ?_
    intro j hj
    by_cases hji : j = i
    · simp [hji]
    · exact False.elim ((Function.mem_support.mp hj) (by simp [v, hji]))
  have hfin : hv.toFinset = {i} := by
    ext j
    simp only [Set.Finite.mem_toFinset,
      Function.mem_support, v, Tensor.SobolevScale.tensorHsBasisVec_coeff, ne_eq]
    by_cases hji : j = i <;> simp [hji]
  have hre : tensorHsSmoothRepr (I := I) (M := M) v hv =
      Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.eigenvectorSmooth (I := I) (M := M) g 0 s i := by
    rw [tensorHsSmoothRepr_eq (I := I) (M := M) v hv, hfin]
    simp [v]
  rw [← hre, ← ccToHsLin_apply]
  exact ccToHsLin_repr (I := I) (M := M) g s hσ v hv

omit [BoundarylessManifold I M] in
theorem ccToHsLin_dense
    (g : SmoothRiemannianMetric I M) (s : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) :
    DenseRange (ccToHsLin (I := I) (M := M) g s σ) := by
  classical
  refine (Tensor.SobolevScale.Embedding.tensorHsFiniteSupportSubmodule_dense
    (I := I) (M := M) (g := g) (r := 0) (s := s) (σ := σ)).mono ?_
  intro v hv
  have hvfs : (Function.support v.coeff).Finite :=
    (Tensor.SobolevScale.TensorHs.mem_finiteSupportSubmodule (I := I) (M := M) v).mp hv
  exact ⟨tensorHsSmoothRepr (I := I) (M := M) v hvfs,
    ccToHsLin_repr (I := I) (M := M) g s hσ v hvfs⟩

end DifferentialGeometry.Analysis.Spectral

end
