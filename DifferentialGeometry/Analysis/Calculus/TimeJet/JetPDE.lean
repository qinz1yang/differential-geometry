import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.SpaceJets
import DifferentialGeometry.Analysis.Calculus.TimeJet.SliceBootstrap
import DifferentialGeometry.Analysis.Calculus.TimeJet.ClosedJetEvolution

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff

namespace DifferentialGeometry.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem contDiffOn_of_closed_jet_pde
    {G : ℝ → E → F} {a b : ℝ} {V : Set E}
    {Ω : Set (F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F))}
    {Φ : (F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F)) → F}
    (hab : a < b) (hV : IsOpen V) (hΩ : IsOpen Ω)
    (hGs : ∀ t ∈ Icc a b, ContDiffOn ℝ ∞ (G t) V)
    (hΦ : ContDiffOn ℝ ∞ Φ Ω)
    (hmap : MapsTo (fun p : ℝ × E => jet2 (G p.1) p.2) (Icc a b ×ˢ V) Ω)
    (hjets : ∀ r : ℕ, ContinuousOn
      (fun p : ℝ × E => iteratedFDeriv ℝ r (G p.1) p.2) (Icc a b ×ˢ V))
    (hpde : ∀ t ∈ Ioo a b, ∀ x ∈ V,
      HasDerivAt (fun s => G s x) (Φ (jet2 (G t) x)) t) :
    ContDiffOn ℝ ∞ (Function.uncurry G) (Icc a b ×ˢ V) := by
  exact (contDiffOn_and_equation_Icc_of_spatial_jets G a b hab V hV Φ Ω hΩ hΦ
    hmap hGs hjets hpde).1

end DifferentialGeometry.Analysis
