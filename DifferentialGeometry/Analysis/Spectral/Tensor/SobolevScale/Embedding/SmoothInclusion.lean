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
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Order.Notation

@[expose] public section

noncomputable section

open scoped Manifold ENNReal ContDiff Topology

section

namespace DifferentialGeometry.Analysis.Spectral

open MeasureTheory Filter
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M]

theorem tensorHsInclusion_ccTensorToHs (g : SmoothRiemannianMetric I M)
    (s : ℕ) {τ σ : ℝ} (h : τ ≤ σ) (S : SmoothCcTensor g 0 s) :
    tensorHsInclusion h (ccTensorToHs (I := I) (M := M) g s σ S) =
      ccTensorToHs (I := I) (M := M) g s τ S := by
  ext i
  rw [tensorHsInclusion_coeff_apply, ccTensorToHs_coeff, ccTensorToHs_coeff]

theorem tensorHsToL2_ccTensorToHs (g : SmoothRiemannianMetric I M)
    (s : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) (S : SmoothCcTensor g 0 s) :
    tensorHsToL2 (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 s) hσ
      (ccTensorToHs (I := I) (M := M) g s σ S) = SmoothCcTensor.toL2 S := by
  apply (tensorResolventHilbertEigenbasisSigma (I := I) (M := M)
    (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 s)).repr.injective
  ext i
  change tensorL2Coeff _ (tensorHsToL2 _ hσ (ccTensorToHs g s σ S)) i = _
  rw [tensorHsToL2_tensorL2Coeff, ccTensorToHs_coeff]
  rfl

end DifferentialGeometry.Analysis.Spectral

end

section

open MeasureTheory Filter
open scoped Manifold ENNReal ContDiff
open DifferentialGeometry.Integral.L2

namespace DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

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
      tensorHsInclusion (g := g) (r := r) (s := s) hab)
    let Q := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorHsInclusion (g := g) (r := r) (s := s) hcd)
    let L := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorHsInclusion (g := g) (r := r) (s := s) hca)
    let U := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorHsInclusion (g := g) (r := r) (s := s) hdb)
    (fun t => P (Z t)) =ᵐ[μ] W →
    (fun t => Q ((U.compLpL p μ Z) t)) =ᵐ[μ] (fun t => L (W t)) := by
  intro P Q L U hZW
  filter_upwards [U.coeFn_compLpL Z, hZW] with t ht hpt
  rw [ht, ← hpt]
  apply PiLp.ext
  intro i
  apply TensorHs.ext
  rfl

end DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

end

end

end
