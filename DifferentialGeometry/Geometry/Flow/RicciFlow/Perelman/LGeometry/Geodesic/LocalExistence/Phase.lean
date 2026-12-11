module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Geodesic.Basic
public import DifferentialGeometry.Analysis.ODE.Flow.Nonautonomous
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.TotallySplit

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Filter Set
open scoped ContDiff _root_.Manifold _root_.Topology


universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

theorem exists_lPhaseSolution_at
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (T : Real) (x0 : M) (s0 : Real) (z0 : E × E)
    (hT : T - s0 ^ 2 ∈ D.regular)
    (hz : z0.1 ∈ interior (extChartAt I x0).target) :
    ∃ (epsilon : Real) (_ : 0 < epsilon) (z : Real → E × E),
      z s0 = z0 ∧
        ∀ s ∈ Ioo (s0 - epsilon) (s0 + epsilon),
          HasDerivAt z (lPhaseField S T x0 s (z s)) s := by
  let Ω : Set (ℝ × (E × E)) :=
    {p | T - p.1 ^ 2 ∈ D.regular ∧
      p.2.1 ∈ interior (extChartAt I x0).target}
  have hΩ : IsOpen Ω :=
    (D.regular_isOpen.preimage
      (continuous_const.sub (continuous_fst.pow 2))).inter
        (isOpen_interior.preimage continuous_snd.fst)
  have hv : ContDiffOn ℝ ∞ (Function.uncurry (lPhaseField S T x0)) Ω := by
    intro p hp
    exact (lPhaseField_smoothAt S hS T x0 hp.1 hp.2).contDiffWithinAt
  have hKΩ : ∀ z ∈ ({z0} : Set (E × E)), (s0, z) ∈ Ω := by
    rintro z rfl
    exact ⟨hT, hz⟩
  obtain ⟨ε, hε, hlocal⟩ :=
    DifferentialGeometry.Analysis.ODE.exists_timeDependentFlow_on hΩ hv
      isCompact_singleton hKΩ
  obtain ⟨U, hU, hzU, Φ, hΦ0, hΦsm, hΦd, hΦmem⟩ := hlocal z0 rfl
  exact ⟨ε, hε, fun s => Φ (z0, s), hΦ0 z0 hzU, fun s hs => hΦd z0 hzU s hs⟩

end DifferentialGeometry.RicciFlow.Perelman

end
