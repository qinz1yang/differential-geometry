module

public import DifferentialGeometry.Geometry.Curvature.Bochner.WeitzenbockIdentity

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Filter
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

theorem bochner_identity
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    (1 / 2 : ℝ) * ΔG g ⟨normGradSqFun g f, normGradSqFun_contMDiff g hf⟩ x =
      frobeniusSqGradVector g (fun y => gradFun g f y) x +
        ricciTensor g x (gradFun g f x) (gradFun g f x) +
        g.inner x (gradFun g f x) (gradFun g (ΔG g ⟨f, hf⟩) x) := by
  have h := bochner_pointwise_abstract (I := I) g hf x
    (leibnizTraceIdentity_holds (I := I) g hf x)
    (heartOfBochnerInner_holds (I := I) g hf x)
  change (1 / 2 : ℝ) * ΔG g
      ⟨fun b => g.inner b (gradFun g f b) (gradFun g f b), _⟩ x =
    frobeniusSqGradVector g (fun y => gradFun g f y) x +
      ricciTensor g x (gradFun g f x) (gradFun g f x) +
      g.inner x (gradFun g f x) (gradFun g (ΔG g ⟨f, hf⟩) x)
  rw [h]
  rw [g.symm x (gradFun g (ΔG g ⟨f, hf⟩) x) (gradFun g f x)]
  ring


end DifferentialGeometry.Geometry.Curvature
