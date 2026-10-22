import DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.RHS.Defs
import DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.PrincipalSymbol
import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.Symbol.SecondOrderPart
import DifferentialGeometry.Analysis.Parabolic.DeTurckLinearization.PrincipalSymbol.Basic
import DifferentialGeometry.Analysis.Parabolic.PrincipalSymbol.DeTurck
import DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.RHS.StrictParabolicity

namespace DifferentialGeometry.Analysis.Spectral

open Bundle
open scoped Manifold ContDiff
open DifferentialGeometry
open DifferentialGeometry.RicciFlow.DeTurck

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deturck_ricci_rhs_linearization_at_g0 [I.Boundaryless]
    (g_bg g₀ : SmoothRiemannianMetric I M) :
    ∃ σ : DifferentialGeometry.RicciFlow.DeTurck.TensorSymbol (E := E) I M,
      σ = DifferentialGeometry.RicciFlow.DeTurck.isotropicSymbol
            (E := E)
            (fun x : M => TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
            (DifferentialGeometry.RicciFlow.DeTurck.deTurckSymbolCoeff (I := I) g₀) ∧
      DifferentialGeometry.RicciFlow.HasPrincipalSymbol (I := I)
        (DifferentialGeometry.RicciFlow.deTurckRicciRHS (I := I) g_bg)
        g₀ σ :=
  ⟨DifferentialGeometry.RicciFlow.DeTurck.isotropicSymbol
      (E := E)
      (fun x : M => TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
      (DifferentialGeometry.RicciFlow.DeTurck.deTurckSymbolCoeff (I := I) g₀),
    rfl,
    DifferentialGeometry.Analysis.Parabolic.deTurckRicciRHS_hasPrincipalSymbol_at_self g₀ g_bg⟩

end DifferentialGeometry.Analysis.Spectral
