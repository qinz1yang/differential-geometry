module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import DifferentialGeometry.Analysis.Integration.Lp.ContinuousOn
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.LipschitzW1
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Basic

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem lineDeriv_extension_ae_fderiv
    {Ω : Set E} (hΩ : IsOpen Ω) {f g : E → ℝ} {C : ℝ≥0}
    (hg : LipschitzWith C g) (hfg : EqOn f g Ω) (i : Fin d) :
    (fun x => lineDeriv ℝ g x (EuclideanSpace.single i 1))
      =ᵐ[volume.restrict Ω]
        (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) := by
  filter_upwards [ae_restrict_mem hΩ.measurableSet,
    ae_mono Measure.restrict_le_self hg.ae_differentiableAt] with x hx hdx
  have hloc : f =ᶠ[𝓝 x] g := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact hfg hy
  rw [hdx.lineDeriv_eq_fderiv, hloc.fderiv_eq]

theorem hasWeakPartialDeriv_fderiv_of_lipschitzOnWith
    {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ} {C : ℝ≥0}
    (hf : LipschitzOnWith C f Ω) (i : Fin d) :
    DeGiorgi.HasWeakPartialDeriv i
      (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) f Ω := by
  obtain ⟨g, hg, hfg⟩ := hf.extend_real
  refine (hasWeakPart_of_lip (Omega := Ω) hg i).congr_ae ?_
    (lineDeriv_extension_ae_fderiv hΩ hg hfg i)
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
  exact (hfg hx).symm

theorem memLp_top_fderiv_of_lipschitzOnWith
    {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ} {C : ℝ≥0}
    (hf : LipschitzOnWith C f Ω) (i : Fin d) :
    MemLp (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) ∞
      (volume.restrict Ω) := by
  obtain ⟨g, hg, hfg⟩ := hf.extend_real
  exact (memLp_congr_ae (lineDeriv_extension_ae_fderiv hΩ hg hfg i)).mp
    (hg.memLp_lineDeriv (μ := volume.restrict Ω) (EuclideanSpace.single i 1))

noncomputable def memW1pWitness_of_locallyLipschitzOn
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    {f : E → ℝ} (hf : LocallyLipschitzOn (closure Ω) f) (p : ℝ≥0∞) :
    DeGiorgi.MemW1pWitness p f Ω := by
  let : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by
      simpa only [Measure.restrict_apply_univ] using
        (measure_mono (μ := (volume : Measure E))
          (subset_closure : Ω ⊆ closure Ω)).trans_lt hΩc.measure_lt_top⟩
  let C : ℝ≥0 := Classical.choose (hf.exists_lipschitzOnWith_of_compact hΩc)
  have hC : LipschitzOnWith C f (closure Ω) :=
    Classical.choose_spec (hf.exists_lipschitzOnWith_of_compact hΩc)
  refine
    { memLp := (hf.continuousOn.memLp_top_of_subset_isCompact hΩc hΩ.measurableSet
        subset_closure).mono_exponent le_top
      weakGrad := fun x => WithLp.toLp 2 (fun i =>
        fderiv ℝ f x (EuclideanSpace.single i 1))
      weakGrad_component_memLp := ?_
      isWeakGrad := ?_ }
  · intro i
    have h : (fun x => (WithLp.toLp 2 (fun j =>
        fderiv ℝ f x (EuclideanSpace.single j 1))) i) =
        (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) := by
      funext x
      rfl
    rw [h]
    exact (memLp_top_fderiv_of_lipschitzOnWith hΩ
      (hC.mono subset_closure) i).mono_exponent le_top
  · intro i
    have h : (fun x => (WithLp.toLp 2 (fun j =>
        fderiv ℝ f x (EuclideanSpace.single j 1))) i) =
        (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) := by
      funext x
      rfl
    rw [h]
    exact hasWeakPartialDeriv_fderiv_of_lipschitzOnWith hΩ
      (hC.mono subset_closure) i

theorem memW1p_of_locallyLipschitzOn
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    {f : E → ℝ} (hf : LocallyLipschitzOn (closure Ω) f) (p : ℝ≥0∞) :
    DeGiorgi.MemW1p p f Ω :=
  (memW1pWitness_of_locallyLipschitzOn hΩ hΩc hf p).memW1p

end DifferentialGeometry.Analysis.Sobolev.Euclidean
