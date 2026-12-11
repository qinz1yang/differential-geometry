module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Noncollapsing.Defs

public section

open DifferentialGeometry.RicciFlow

set_option autoImplicit false

namespace DifferentialGeometry.RicciFlow.Perelman

noncomputable section

open scoped _root_.Manifold ContDiff ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M]
  [T2Space M] [SigmaCompactSpace M]
variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}

theorem kappa_noncollapsed_below_scale_mono
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    {kappa rho rho' : Real}
    (hS : Noncollapsing.KappaNoncollapsedBelowScale S D kappa rho)
    (hrho' : 0 < rho') (hscale : rho' ≤ rho) :
    Noncollapsing.KappaNoncollapsedBelowScale S D kappa rho' :=
  ⟨hrho', fun t B hBrho' hB => hS.2 t B (hBrho'.trans hscale) hB⟩

theorem kappa_noncollapsed_below_scale_of_kappa_le
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    {kappa kappa' rho : Real}
    (hS : Noncollapsing.KappaNoncollapsedBelowScale S D kappa' rho)
    (hkappa : 0 < kappa) (hkappa_le : kappa ≤ kappa') :
    Noncollapsing.KappaNoncollapsedBelowScale S D kappa rho :=
  ⟨hS.1, fun t B hBrho hB =>
    ⟨hkappa, (mul_le_mul' (ENNReal.ofReal_le_ofReal hkappa_le) le_rfl).trans
      (hS.2 t B hBrho hB).2⟩⟩

theorem no_local_collapsing_mono
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    {rho rho' : Real}
    (hS : Noncollapsing.NoLocalCollapsing S D rho)
    (hrho' : 0 < rho') (hscale : rho' ≤ rho) :
    Noncollapsing.NoLocalCollapsing S D rho' :=
  let ⟨kappa, hkappa, hbelow⟩ := hS
  ⟨kappa, hkappa, kappa_noncollapsed_below_scale_mono hbelow hrho' hscale⟩

end

end DifferentialGeometry.RicciFlow.Perelman
