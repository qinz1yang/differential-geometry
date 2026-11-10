module

public import DifferentialGeometry.Geometry.Connection.CovariantGradient.Iterated

@[expose] public section

noncomputable section

open Bundle Manifold Filter
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Connection

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.TensorRSNabla

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
local instance leviCivitaConnection_isContMDiff_locality (g : SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivative (leviCivitaConnection (I := I) g) ∞ :=
  LeviCivita_isContMDiff (I := I) g

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
theorem covGrad_toSection_apply_congr_of_eventuallyEq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {W₁ W₂ : SmoothCcTensor g r s} {x : M}
    (hagree : ∀ᶠ y in 𝓝 x, W₁.toSection y = W₂.toSection y) :
    (covGrad (I := I) (M := M) g r s W₁).toSection x =
      (covGrad (I := I) (M := M) g r s W₂).toSection x := by
  rw [covGrad_toSection_apply, covGrad_toSection_apply]
  refine congrArg (covGradBundleEquiv (I := I) (M := M) r s x) ?_
  exact (tensorRSCovariantDerivative I M r s (leviCivitaConnection (I := I) g)).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (σ := fun y : M => W₁.toSection y) (σ' := fun y : M => W₂.toSection y) (x := x)
    (W₁.toSection.contMDiff.mdifferentiableAt (by simp))
    (W₂.toSection.contMDiff.mdifferentiableAt (by simp)) Filter.univ_mem
    hagree

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
theorem covGrad_toSection_eventuallyEq_of_eventuallyEq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {W₁ W₂ : SmoothCcTensor g r s} {x : M}
    (hagree : ∀ᶠ y in 𝓝 x, W₁.toSection y = W₂.toSection y) :
    ∀ᶠ y in 𝓝 x,
      (covGrad (I := I) (M := M) g r s W₁).toSection y =
        (covGrad (I := I) (M := M) g r s W₂).toSection y := by
  filter_upwards [hagree.eventually_nhds] with y hy
  exact covGrad_toSection_apply_congr_of_eventuallyEq (I := I) g r s
    (W₁ := W₁) (W₂ := W₂) (x := y) hy

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
theorem iteratedCovGrad_congr_of_eventuallyEq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {W₁ W₂ : SmoothCcTensor g r s} {x : M}
    (hagree : ∀ᶠ y in 𝓝 x, W₁.toSection y = W₂.toSection y) :
    ∀ k : ℕ,
      (iteratedCovGrad (E := E) (H := H) (I := I) (M := M) g r s k W₁).toSection x =
        (iteratedCovGrad (E := E) (H := H) (I := I) (M := M) g r s k W₂).toSection x := by
  have hev : ∀ k : ℕ,
      ∀ᶠ y in 𝓝 x,
        (iteratedCovGrad (E := E) (H := H) (I := I) (M := M) g r s k W₁).toSection y =
          (iteratedCovGrad (E := E) (H := H) (I := I) (M := M) g r s k W₂).toSection y := by
    intro k
    induction k with
    | zero =>
        change ∀ᶠ y in 𝓝 x, W₁.toSection y = W₂.toSection y
        exact hagree
    | succ k ih =>
        simp only [iteratedCovGrad_succ]
        exact covGrad_toSection_eventuallyEq_of_eventuallyEq (I := I) g r (s + k)
          (W₁ := iteratedCovGrad (E := E) (H := H) (I := I) (M := M) g r s k W₁)
          (W₂ := iteratedCovGrad (E := E) (H := H) (I := I) (M := M) g r s k W₂) ih
  intro k
  exact (hev k).self_of_nhds

end Connection
end Geometry
end DifferentialGeometry

end
