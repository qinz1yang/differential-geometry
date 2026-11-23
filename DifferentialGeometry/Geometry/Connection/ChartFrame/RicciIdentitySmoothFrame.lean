module

public import DifferentialGeometry.Geometry.Connection.ChartFrame.RicciIdentitySmoothFrame.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Geometry.Manifold.BumpFunction
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.Ricci

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold Set FiberBundle NormedSpace Filter
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor0SBundle

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem bochner_identity_smoothOrthoFrame_of_inner_form [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (x : M)
    (hInner : ∀ w : TangentSpace I x,
      g.inner x (localConnLapVector (leviCivitaConnection (I := I) g)
                  (smoothOrthoFrame (I := I) g x)
                  (fun b => gradFun (I := I) g f b) x) w =
        g.inner x (gradFun (I := I) g (ΔG (I := I) g ⟨_, hf⟩) x) w +
          g.inner x (ricciSharp (I := I) g x (gradFun (I := I) g f x)) w) :
    localConnLapVector (leviCivitaConnection (I := I) g) (smoothOrthoFrame (I := I) g x)
        (fun b => gradFun (I := I) g f b) x =
      gradFun (I := I) g (ΔG (I := I) g ⟨_, hf⟩) x +
        ricciSharp (I := I) g x (gradFun (I := I) g f x) :=
  localConnLap_vector_eq_bochnerFormula_of_inner_form (I := I) g hf
    (smoothOrthoFrame (I := I) g x) x hInner

end Connection
end Geometry
end DifferentialGeometry
