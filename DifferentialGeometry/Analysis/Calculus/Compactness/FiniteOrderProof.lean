import DifferentialGeometry.Analysis.Calculus.Compactness.SmoothMap
import DifferentialGeometry.Analysis.Calculus.Compactness.FiniteJet

set_option autoImplicit false

noncomputable section
open Filter Topology

namespace DifferentialGeometry.CheegerGromovCompactness

section FiniteOrderMap

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_cP_subseq_on_of_le
    (K : ℕ) (hK : 1 ≤ K) {U : Set E} (hU : IsOpen U) (Φ : ℕ → E → F)
    (hΦ : ∀ k, ContDiffOn ℝ (K : WithTop ℕ∞) (Φ k) U)
    (hbdd : ∀ r : ℕ, r ≤ K → ∀ S : Set E, IsCompact S → S ⊆ U →
        ∃ M : ℝ, ∀ k : ℕ, ∀ x ∈ S, ‖iteratedFDeriv ℝ r (Φ k) x‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (Φinf : E → F),
      StrictMono φ ∧ ContDiffOn ℝ ((K - 1 : ℕ) : WithTop ℕ∞) Φinf U ∧
        ∀ S : Set E, IsCompact S → S ⊆ U →
          MapCPConvergenceOn S (K - 1) (fun k => Φ (φ k)) Φinf := by
  have hK' : K - 1 + 1 = K := Nat.sub_add_cancel hK
  exact exists_finite_order_subseq_on hU (K - 1) Φ
    (by simpa only [hK'] using hΦ)
    (by
      intro r hr
      exact hbdd r (by simpa only [hK'] using hr))

end FiniteOrderMap

section BilinearForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_bilinear_form_limit_subsequence_of_bounded_derivatives_of_le
    (K : ℕ) (hK : 1 ≤ K) {U : Set E} (hU : IsOpen U)
    (g : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ)
    (hg : ∀ i, ContDiffOn ℝ (K : WithTop ℕ∞) (g i) U)
    (hjets : ∀ q : ℕ, q ≤ K → ∀ S : Set E, IsCompact S → S ⊆ U →
      ∃ C : ℝ, ∀ᶠ i in atTop, ∀ x ∈ S, ‖iteratedFDeriv ℝ q (g i) x‖ ≤ C)
    (lower upper : ℝ)
    (hsymm : ∀ i x, x ∈ U → ∀ v w, g i x v w = g i x w v)
    (helliptic : ∀ i x, x ∈ U → ∀ v,
      lower * ‖v‖ ^ 2 ≤ g i x v v ∧ g i x v v ≤ upper * ‖v‖ ^ 2) :
    ∃ (φ : ℕ → ℕ) (gLimit : E → E →L[ℝ] E →L[ℝ] ℝ),
      StrictMono φ ∧ ContDiffOn ℝ ((K - 1 : ℕ) : WithTop ℕ∞) gLimit U ∧
      (∀ S : Set E, IsCompact S → S ⊆ U →
        MapCPConvergenceOn S (K - 1) (fun i => g (φ i)) gLimit) ∧
      (∀ x ∈ U, ∀ v w, gLimit x v w = gLimit x w v) ∧
      (∀ x ∈ U, ∀ v,
        lower * ‖v‖ ^ 2 ≤ gLimit x v v ∧ gLimit x v v ≤ upper * ‖v‖ ^ 2) := by
  have hK' : K - 1 + 1 = K := Nat.sub_add_cancel hK
  exact exists_finite_order_bilinear_form_limit_subsequence hU (K - 1) g
    (by simpa only [hK'] using hg)
    (by
      intro q hq S hS hSU
      exact hjets q (by simpa only [hK'] using hq) S hS hSU)
    lower upper hsymm helliptic

end BilinearForm

end DifferentialGeometry.CheegerGromovCompactness
