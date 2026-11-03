module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import DifferentialGeometry.Topology.Manifold.OpenPartialHomeomorph.InverseRegularity

@[expose] public section

open Set Manifold
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.Manifold.PartialDiffeomorph

theorem contDiffOn_symm_of_partialDiffeomorph
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) E F 1) {k : ℕ∞ω}
    (he : ContDiffOn ℝ k e e.source) : ContDiffOn ℝ k e.symm e.target := by
  have hzero : ContDiffOn ℝ (0 : ℕ∞ω) e.symm e.target :=
    contDiffOn_zero.mpr e.toOpenPartialHomeomorph.continuousOn_symm
  have hstep : ∀ (r : ℕ), 1 ≤ r → ContDiffOn ℝ (r : ℕ∞ω) e e.source →
      ContDiffOn ℝ (r : ℕ∞ω) e.symm e.target := by
    intro r hr her
    have hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) r e.toOpenPartialHomeomorph e.source := by
      simpa using her.contMDiffOn
    have hinv : ∀ p ∈ e.source, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) e p).IsInvertible := by
      intro p hp
      exact (e.isLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) 1 hp).isInvertible_mfderiv (by norm_num)
    have hres :=
      DifferentialGeometry.Topology.OpenPartialHomeomorph.contMDiffOn_symm_of_isInvertible_mfderiv
        (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, F)) r hr e.toOpenPartialHomeomorph hf hinv
    change ContDiffOn ℝ (r : ℕ∞ω) e.toOpenPartialHomeomorph.symm e.target
    exact hres.contDiffOn
  by_cases htop : k = ⊤
  · subst k
    change ContDiffOn ℝ ω e.symm e.target
    rw [contDiffOn_omega_iff_analyticOn e.open_target.uniqueDiffOn]
    intro y hy
    have hx : e.symm y ∈ e.source := e.toPartialEquiv.map_target hy
    let A : E ≃L[ℝ] F :=
      (e.isLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) 1 hx).mfderivToContinuousLinearEquiv (by norm_num)
    have hA : A.toContinuousLinearMap = fderiv ℝ e (e.symm y) := by
      change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) e (e.symm y) = fderiv ℝ e (e.symm y)
      exact mfderiv_eq_fderiv
    have hea : AnalyticAt ℝ e (e.symm y) :=
      (he.contDiffAt (e.open_source.mem_nhds hx)).analyticAt
    exact (e.toOpenPartialHomeomorph.analyticAt_symm hy hea hA.symm).analyticWithinAt
  · obtain ⟨k', hk'⟩ := WithTop.ne_top_iff_exists.mp htop
    subst k
    by_cases htop' : k' = ⊤
    · subst k'
      change ContDiffOn ℝ ∞ e.symm e.target
      rw [contDiffOn_infty]
      intro r
      rcases r with _ | r
      · exact hzero
      · exact hstep (r + 1) (Nat.succ_le_succ (Nat.zero_le r)) (he.of_le (by simp))
    · obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp htop'
      subst k'
      rcases r with _ | r
      · exact hzero
      · exact hstep (r + 1) (Nat.succ_le_succ (Nat.zero_le r)) he

end DifferentialGeometry.Manifold.PartialDiffeomorph
