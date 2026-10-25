import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.TimeWeakDerivativeProduct
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivativeProduct

noncomputable section

open MeasureTheory Set

open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped ContDiff ENNReal Topology

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {a b : ℝ}

theorem exists_timeH1_of_weak_spatial_deriv
    (hab : a < b) (hΩ : IsOpen Ω)
    (U R V DR : Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (i : Fin d)
    (hspace : ∀ᵐ t ∂volume.restrict (Icc a b),
      DeGiorgi.HasWeakPartialDeriv i (fun x => V (t, x)) (fun x => U (t, x)) Ω)
    (hRspace : ∀ᵐ t ∂volume.restrict (Icc a b),
      DeGiorgi.HasWeakPartialDeriv i (fun x => DR (t, x)) (fun x => R (t, x)) Ω)
    (htime : ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ p, U p * fderiv ℝ φ p (1, 0)
        ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) =
        -∫ p, R p * φ p ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) :
    ∃ w : timeH1 (Lp ℝ 2 (volume.restrict Ω)) (b - a),
      ∀ᵐ t ∂timeMeasure (b - a),
        ((w.toFun t : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω]
          fun x => V (a + t, x)) ∧
        ((w.deriv t : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω]
          fun x => DR (a + t, x)) := by
  apply exists_timeH1_of_spacetime_weak_deriv hab hΩ V DR
  intro φ hφ hφc hφs
  exact integral_fderiv_prod_left_eq_neg_of_weak_partials (W := Ioo a b) (1 : ℝ) i
    ((Lp.memLp U).locallyIntegrable (by norm_num))
    ((Lp.memLp V).locallyIntegrable (by norm_num))
    ((Lp.memLp R).locallyIntegrable (by norm_num))
    ((Lp.memLp DR).locallyIntegrable (by norm_num))
    hspace hRspace htime hφ hφc hφs

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev
