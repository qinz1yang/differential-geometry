module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Geodesic.Basic
public import DifferentialGeometry.Analysis.ODE.Flow.Nonautonomous
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.TotallySplit

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Filter Set
open scoped ContDiff _root_.Manifold _root_.Topology

open DifferentialGeometry.Geometry.Curvature

universe u uE uH

private theorem clock_eq_at
    (phi : Real → Real) {a b s0 : Real}
    (hs0 : s0 ∈ Ioo a b)
    (hphi : ∀ s ∈ Ioo a b, HasDerivAt phi 1 s)
    (hval : phi s0 = s0) :
    ∀ s ∈ Ioo a b, phi s = s := by
  let psi : Real → Real := phi - id
  have hconst (s : Real) (hs : s ∈ Ioo a b) :
      HasDerivAt psi 0 s := by
    simpa only [psi, sub_self] using (hphi s hs).sub (hasDerivAt_id s)
  intro s hs
  have hkey : psi s = psi s0 := by
    apply Convex.is_const_of_fderivWithin_eq_zero (𝕜 := Real)
      (convex_Ioo a b) (f := psi) (s := Ioo a b)
    · intro q hq
      exact (hconst q hq).differentiableAt.differentiableWithinAt
    · intro q hq
      have huniq : UniqueDiffWithinAt Real (Ioo a b) q :=
        isOpen_Ioo.uniqueDiffWithinAt hq
      have hfd : HasFDerivWithinAt psi
          (ContinuousLinearMap.smulRight (1 : Real →L[Real] Real) (0 : Real))
          (Ioo a b) q :=
        ((hconst q hq).hasDerivWithinAt).hasFDerivWithinAt
      rw [hfd.fderivWithin huniq]
      ext
      simp
    · exact hs
    · exact hs0
  simp only [psi, Pi.sub_apply, id_eq] at hkey
  rw [hval] at hkey
  linarith

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {D : RealTimeInterval}

theorem exists_lPhaseSolution_at
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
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
