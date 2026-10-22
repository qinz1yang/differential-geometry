import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.A12OfNarrowTupleC11A
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6SeedGuardRegimeCXSP
import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.Nonnegative
import DifferentialGeometry.Geometry.Neck.FiniteEnd

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

section Antitone

variable {pBase : CutoffParameters} {C : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants}
  {P : OrientedThreeStage.{u}} {g : P.Metric}

theorem exists_antitone_eq_chainDiagonal_neckRadius_C11SP
    (S : DifferentialGeometry.RicciFlow.Surgery.PreparedSpatialChain pBase C P g) :
    ∃ q₀ : CutoffParameters, AntitoneOn q₀.neckRadius (Ici 0) ∧
      ∀ t : ℝ, 0 ≤ t → (chainDiagonal_C11A S).neckRadius t = q₀.neckRadius t := by
  have hctl := S.exists_surgery_with_spatial_control
  obtain ⟨_F, q₀, _κ, _records, -, -, -, -, -, hρanti, hpref, -⟩ := hctl
  refine ⟨q₀, hρanti, fun t ht => ?_⟩
  have h := (hpref (Nat.ceil t) t ⟨ht, Nat.le_ceil t⟩).2.1
  exact h.symm

theorem chainDiagonal_neckRadius_antitone_C11SP
    (S : DifferentialGeometry.RicciFlow.Surgery.PreparedSpatialChain pBase C P g) :
    AntitoneOn (chainDiagonal_C11A S).neckRadius (Ici 0) := by
  obtain ⟨q₀, hanti, heq⟩ := exists_antitone_eq_chainDiagonal_neckRadius_C11SP S
  intro s hs t ht hst
  rw [heq s (mem_Ici.mp hs), heq t (mem_Ici.mp ht)]
  exact hanti hs ht hst

theorem neckRadius_antitone_of_chainDiagonal_C11SP
    (S : DifferentialGeometry.RicciFlow.Surgery.PreparedSpatialChain pBase C P g) (q : CutoffParameters)
    (hdiag : ∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal_C11A S).delta t ∧
      q.neckRadius t = (chainDiagonal_C11A S).neckRadius t) :
    AntitoneOn q.neckRadius (Ici 0) := by
  intro s hs t ht hst
  rw [(hdiag s (mem_Ici.mp hs)).2, (hdiag t (mem_Ici.mp ht)).2]
  exact chainDiagonal_neckRadius_antitone_C11SP S hs ht hst

theorem seed_guard_late_or_native_of_chainDiagonal_C11SP
    (S : DifferentialGeometry.RicciFlow.Surgery.PreparedSpatialChain pBase C P g) (q : CutoffParameters)
    (hdiag : ∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal_C11A S).delta t ∧
      q.neckRadius t = (chainDiagonal_C11A S).neckRadius t)
    {t r : ℕ → ℝ} (ht : ∀ n, 0 ≤ t n)
    (hsmall : ∀ n, r n ≤ Real.sqrt (t n) / ((n : ℝ) + 1)) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ n, q.neckRadius (t (φ n)) ≤ r (φ n)) ∧
      Tendsto (fun n => t (φ n)) atTop atTop) ∨
      ∀ᶠ n in atTop, r n < q.neckRadius (t n) :=
  seed_guard_late_subsequence_or_native_CXSP (fun s hs => q.neckRadius_pos s hs)
    (neckRadius_antitone_of_chainDiagonal_C11SP S q hdiag) ht hsmall

end Antitone

theorem guard_or_native_of_tendsto_C11SP {nr : ℝ → ℝ} {t r : ℕ → ℝ}
    (htop : Tendsto t atTop atTop) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ n, nr (t (φ n)) ≤ r (φ n)) ∧
      Tendsto (fun n => t (φ n)) atTop atTop) ∨
      ∀ᶠ n in atTop, r n < nr (t n) := by
  by_cases hfreq : ∃ᶠ n in atTop, nr (t n) ≤ r n
  · obtain ⟨φ, hφ, hguard⟩ := extraction_of_frequently_atTop hfreq
    exact Or.inl ⟨φ, hφ, hguard, htop.comp hφ.tendsto_atTop⟩
  · exact Or.inr (by simpa only [not_frequently, not_le] using hfreq)

section Hsec

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end Hsec

end DifferentialGeometry.RicciFlow.LongTime
