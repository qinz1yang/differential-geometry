import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import DifferentialGeometry.Analysis.Integration.Lp.ContinuousOn
import DifferentialGeometry.Analysis.Sobolev.Euclidean.LipschitzW1
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Basic
import DifferentialGeometry.Analysis.Sobolev.Euclidean.LocallyLipschitz.WeakDerivative

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem memLp_fderiv_of_locallyLipschitzOn
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    {f : E → ℝ} (hf : LocallyLipschitzOn (closure Ω) f)
    (p : ℝ≥0∞) (i : Fin d) :
    MemLp (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) p
      (volume.restrict Ω) := by
  simpa only [memW1pWitness_of_locallyLipschitzOn] using
    (memW1pWitness_of_locallyLipschitzOn hΩ hΩc hf p).weakGrad_component_memLp i

private theorem locallyLipschitzOn_exp_neg
    {s : Set E} {f : E → ℝ} (hf : LocallyLipschitzOn s f) :
    LocallyLipschitzOn s (fun x => Real.exp (-f x)) := by
  have hcont : ContDiff ℝ 1 (fun t : ℝ => Real.exp (-t)) := contDiff_id.neg.exp
  have he : LocallyLipschitz (fun t : ℝ => Real.exp (-t)) := hcont.locallyLipschitz
  apply locallyLipschitzOn_iff_restrict.mpr
  exact he.comp hf.restrict

private theorem fderiv_exp_neg_ae
    {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ} {C : ℝ≥0}
    (hf : LipschitzOnWith C f Ω) (i : Fin d) :
    (fun x => fderiv ℝ (fun y => Real.exp (-f y)) x (EuclideanSpace.single i 1))
      =ᵐ[volume.restrict Ω]
        (fun x => -Real.exp (-f x) * fderiv ℝ f x (EuclideanSpace.single i 1)) := by
  filter_upwards [ae_restrict_mem hΩ.measurableSet,
    hf.ae_differentiableWithinAt (μ := volume) hΩ.measurableSet] with x hx hdx
  have hd : DifferentiableAt ℝ f x := hdx.differentiableAt (hΩ.mem_nhds hx)
  simpa only [Pi.neg_apply, smul_apply,
    neg_apply, smul_eq_mul, mul_neg, neg_mul] using
      congrArg (fun L : E →L[ℝ] ℝ => L (EuclideanSpace.single i 1))
        hd.hasFDerivAt.neg.exp.fderiv

theorem hasWeakPartialDeriv_exp_neg_of_locallyLipschitzOn
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    {f : E → ℝ} (hf : LocallyLipschitzOn (closure Ω) f) (i : Fin d) :
    DeGiorgi.HasWeakPartialDeriv i
      (fun x => -Real.exp (-f x) * fderiv ℝ f x (EuclideanSpace.single i 1))
      (fun x => Real.exp (-f x)) Ω := by
  obtain ⟨C, hC⟩ := hf.exists_lipschitzOnWith_of_compact hΩc
  have hweak : DeGiorgi.HasWeakPartialDeriv i
      (fun x => fderiv ℝ (fun y => Real.exp (-f y)) x
        (EuclideanSpace.single i 1))
      (fun x => Real.exp (-f x)) Ω := by
    simpa only [memW1pWitness_of_locallyLipschitzOn] using
      (memW1pWitness_of_locallyLipschitzOn hΩ hΩc
        (locallyLipschitzOn_exp_neg hf) 2).isWeakGrad i
  exact hweak.congr_ae (Filter.EventuallyEq.rfl)
    (fderiv_exp_neg_ae hΩ (hC.mono subset_closure) i)

theorem memLp_exp_neg_mul_fderiv_of_locallyLipschitzOn
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    {f : E → ℝ} (hf : LocallyLipschitzOn (closure Ω) f)
    (p : ℝ≥0∞) (i : Fin d) :
    MemLp
      (fun x => -Real.exp (-f x) * fderiv ℝ f x (EuclideanSpace.single i 1))
      p (volume.restrict Ω) := by
  obtain ⟨C, hC⟩ := hf.exists_lipschitzOnWith_of_compact hΩc
  exact (memLp_congr_ae (fderiv_exp_neg_ae hΩ (hC.mono subset_closure) i)).mp
    (memLp_fderiv_of_locallyLipschitzOn hΩ hΩc (locallyLipschitzOn_exp_neg hf) p i)

theorem memW1p_exp_neg_of_locallyLipschitzOn
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    {f : E → ℝ} (hf : LocallyLipschitzOn (closure Ω) f) (p : ℝ≥0∞) :
    DeGiorgi.MemW1p p (fun x => Real.exp (-f x)) Ω :=
  memW1p_of_locallyLipschitzOn hΩ hΩc (locallyLipschitzOn_exp_neg hf) p

end DifferentialGeometry.Analysis.Sobolev.Euclidean
