import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.CampanatoGradient
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Classical

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ContDiff

namespace DifferentialGeometry.Analysis

local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem exists_contDiffOn_one_representative_of_linear_energy_cubic_excess
    {u : V → ℝ} {a : V} {R E K : ℝ} (hR : 0 < R)
    (hu : DeGiorgi.MemW1pWitness 2 u (ball a R)) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (henergy : ∀ b : DeGiorgi.CampanatoBall a R,
      (∫ x in ball b.center b.radius, ‖hu.weakGrad x‖ ^ 2) ≤ E * b.radius)
    (hexcess : ∀ b : DeGiorgi.CampanatoBall a R,
      (∫ x in ball b.center b.radius,
        ‖hu.weakGrad x - ⨍ y in ball b.center b.radius, hu.weakGrad y‖ ^ 2) ≤
          K * b.radius ^ 3) :
    ∃ (v : V → ℝ) (G : V → V) (C : ℝ)
      (hv : DeGiorgi.MemW1pWitness 2 v (ball a R)),
      0 ≤ C ∧ v =ᵐ[volume.restrict (ball a R)] u ∧
      hv.weakGrad = hu.weakGrad ∧
      G =ᵐ[volume.restrict (ball a R)] hu.weakGrad ∧
      ContDiffOn ℝ 1 v (ball a (R / 2)) ∧ ContinuousOn G (ball a (R / 2)) ∧
      (∀ x ∈ ball a (R / 2), HasFDerivAt v (innerSL ℝ (G x)) x) ∧
      ∀ x ∈ ball a (R / 2), ∀ y ∈ ball a (R / 2),
        ‖G x - G y‖ ≤ C * ‖x - y‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨v, G, C, hC, hvae, hGae, hdiff, hGc, hderiv, hholder⟩ :=
    Sobolev.Euclidean.exists_contDiffOn_one_representative_of_campanato_gradient
      (d := 2) hR hu hE hK
      (by
        intro b
        have h := henergy b
        simpa only [show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using h)
      (by
        intro b
        have h := hexcess b
        simpa only [show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num, Real.rpow_ofNat] using h)
  let hv : DeGiorgi.MemW1pWitness 2 v (ball a R) :=
    { memLp := hu.memLp.ae_eq (Filter.EventuallyEq.symm hvae)
      weakGrad := hu.weakGrad
      weakGrad_component_memLp := hu.weakGrad_component_memLp
      isWeakGrad := fun i =>
        (hu.isWeakGrad i).congr_ae (Filter.EventuallyEq.symm hvae) EventuallyEq.rfl }
  exact ⟨v, G, C, hv, hC, hvae, rfl, hGae, hdiff, hGc, hderiv, hholder⟩

end DifferentialGeometry.Analysis

end
