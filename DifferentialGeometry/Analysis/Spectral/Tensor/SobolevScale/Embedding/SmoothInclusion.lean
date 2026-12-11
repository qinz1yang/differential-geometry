module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Equivalence
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import DifferentialGeometry.Analysis.FunctionalAnalysis.PiLpMap
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.InnerProductSpace.Completion
import all Mathlib.Analysis.Normed.Group.Completion
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation

public section

noncomputable section

open scoped Manifold ENNReal ContDiff Topology

section

namespace DifferentialGeometry.Analysis.Spectral

open MeasureTheory Filter
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M]

theorem tensorHsInclusion_ccTensorToHs (g : SmoothRiemannianMetric I M)
    (s : ℕ) {τ σ : ℝ} (h : τ ≤ σ) (S : SmoothCcTensor g 0 s) :
    Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion h (Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s σ S) =
      Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s τ S := by
  ext i
  rw [Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply, Sobolev.TensorHilbert.CovariantJet.ccTensorToHs_coeff, Sobolev.TensorHilbert.CovariantJet.ccTensorToHs_coeff]

theorem tensorHsToL2_ccTensorToHs (g : SmoothRiemannianMetric I M)
    (s : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) (S : SmoothCcTensor g 0 s) :
    Tensor.SobolevScale.tensorHsToL2 (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 s) hσ
      (Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s σ S) = SmoothCcTensor.toL2 S := by
  apply (tensorResolventHilbertEigenbasisSigma (I := I) (M := M)
    (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 s)).repr.injective
  ext i
  change Tensor.SobolevScale.tensorL2Coeff _ (Tensor.SobolevScale.tensorHsToL2 _ hσ (Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g s σ S)) i = _
  rw [Tensor.SobolevScale.tensorHsToL2_tensorL2Coeff, Sobolev.TensorHilbert.CovariantJet.ccTensorToHs_coeff]
  rfl

end DifferentialGeometry.Analysis.Spectral

end

section

open MeasureTheory Filter
open scoped Manifold ENNReal ContDiff
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

namespace DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

theorem tensorHsPi_ae_eq_of_inclusion
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (g : SmoothRiemannianMetric I M) (r s : ℕ) {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hca : c ≤ a) (hdb : d ≤ b)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure Ω}
    (Z : Lp (PiLp 2 (fun _ : ι => TensorHs g r s b)) p μ)
    (W : Ω → PiLp 2 (fun _ : ι => TensorHs g r s a)) :
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := r) (s := s) hab)
    let Q := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := r) (s := s) hcd)
    let L := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := r) (s := s) hca)
    let U := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := r) (s := s) hdb)
    (fun t => P (Z t)) =ᵐ[μ] W →
    (fun t => Q ((U.compLpL p μ Z) t)) =ᵐ[μ] (fun t => L (W t)) := by
  intro P Q L U hZW
  filter_upwards [U.coeFn_compLpL Z, hZW] with t ht hpt
  rw [ht, ← hpt]
  apply PiLp.ext
  intro i
  apply TensorHs.ext
  rfl

end DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding

end

end

end
