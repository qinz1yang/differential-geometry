module

public import DifferentialGeometry.Analysis.Integration.Lp.Product
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Basic

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis.Sobolev

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem ae_eq_of_hasWeakPartialDeriv_of_ae_eq
    {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    {U V : Set E} (hU : IsOpen U) (hUV : U ⊆ V) (hνμ : ν ≤ μ) (i : Fin d)
    {F : Lp ℝ 2 (μ.prod (volume.restrict V))}
    {G : Lp ℝ 2 (ν.prod (volume.restrict U))}
    {f g : ℝ → E → ℝ}
    (hF : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
      (fun z => F (t, z)) (f t) V)
    (hG : ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv i
      (fun z => G (t, z)) (g t) U)
    (hfg : ∀ᵐ t ∂ν, f t =ᵐ[volume.restrict U] g t) :
    ∀ᵐ t ∂ν, (fun z => F (t, z)) =ᵐ[volume.restrict U] fun z => G (t, z) := by
  filter_upwards [hF.filter_mono (ae_mono hνμ), hG, hfg,
    ((Lp.memLp F).prodMk_left (by norm_num)).filter_mono (ae_mono hνμ),
    (Lp.memLp G).prodMk_left (by norm_num)] with t ht ht₀ he hm hm₀
  exact DeGiorgi.HasWeakPartialDeriv.ae_eq hU
    (DeGiorgi.HasWeakPartialDeriv.congr_ae
      (DeGiorgi.HasWeakPartialDeriv.restrict hU hUV ht) he Filter.EventuallyEq.rfl) ht₀
    ((hm.mono_measure (Measure.restrict_mono hUV le_rfl)).locallyIntegrable (by norm_num))
    (hm₀.locallyIntegrable (by norm_num))

end DifferentialGeometry.Analysis.Sobolev
