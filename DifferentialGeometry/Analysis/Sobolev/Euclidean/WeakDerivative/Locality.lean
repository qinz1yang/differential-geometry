module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import DifferentialGeometry.External.DeGiorgi.PositivePart

@[expose] public section

section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DeGiorgi.MemW1pWitness

variable {d : ℕ} {Ω U : Set (EuclideanSpace ℝ (Fin d))}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem weakGrad_ae_eq_of_ae_eq
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hU : IsOpen U) (hsub : U ⊆ Ω)
    {f g : E → ℝ} (hf : MemW1pWitness p f Ω) (hg : MemW1pWitness p g Ω)
    (hfg : f =ᵐ[volume.restrict U] g) :
    hf.weakGrad =ᵐ[volume.restrict U] hg.weakGrad := by
  have hcoord (i : Fin d) : (fun x => hf.weakGrad x i) =ᵐ[volume.restrict U]
      (fun x => hg.weakGrad x i) := by
    have hwf : HasWeakPartialDeriv i (fun x => hf.weakGrad x i) f U :=
      HasWeakPartialDeriv.restrict hU hsub (hf.isWeakGrad i)
    have hwg : HasWeakPartialDeriv i (fun x => hg.weakGrad x i) f U := by
      intro φ hφ hφc hφs
      have hleft : (∫ x in U, f x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
          ∫ x in U, g x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
        apply integral_congr_ae
        filter_upwards [hfg] with x hx
        rw [hx]
      rw [hleft]
      exact HasWeakPartialDeriv.restrict hU hsub (hg.isWeakGrad i) φ hφ hφc hφs
    exact HasWeakPartialDeriv.ae_eq hU hwf hwg
      (((hf.weakGrad_component_memLp i).mono_measure
        (Measure.restrict_mono_set volume hsub)).locallyIntegrable hp)
      (((hg.weakGrad_component_memLp i).mono_measure
        (Measure.restrict_mono_set volume hsub)).locallyIntegrable hp)
  filter_upwards [ae_all_iff.mpr hcoord] with x hx
  exact PiLp.ext hx

end DeGiorgi.MemW1pWitness

end

end

section

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set

namespace DeGiorgi

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem MemW1pWitness.weakGrad_ae_eq_on_eqSet
    {Ω : Set E} (hΩ : IsOpen Ω) {u v : E → ℝ}
    (hu : MemW1pWitness 2 u Ω) (hv : MemW1pWitness 2 v Ω) :
    ∀ᵐ x ∂volume.restrict Ω, u x = v x → hu.weakGrad x = hv.weakGrad x := by
  have hcoord (i : Fin d) : ∀ᵐ x ∂volume.restrict Ω,
      u x = v x → hu.weakGrad x i = hv.weakGrad x i := by
    let : NeZero d := ⟨fun hd => by simpa [hd] using i.isLt⟩
    let hw := hu.add (hv.smul (-1))
    filter_upwards [hw.weakGrad_ae_eq_zero_on_zeroSet hΩ i] with x hx hux
    have hz : u x + -1 * v x = 0 := by rw [hux]; ring
    have hgrad := hx hz
    change hu.weakGrad x i + -1 * hv.weakGrad x i = 0 at hgrad
    linarith
  filter_upwards [ae_all_iff.mpr hcoord] with x hx heq
  exact PiLp.ext fun i => hx i heq

theorem MemW1pWitness.weakGrad_ae_eq_restrict_of_eqOn
    {Ω s : Set E} (hΩ : IsOpen Ω) {u v : E → ℝ}
    (hu : MemW1pWitness 2 u Ω) (hv : MemW1pWitness 2 v Ω) (heq : EqOn u v s) :
    hu.weakGrad =ᵐ[(volume.restrict Ω).restrict s] hv.weakGrad := by
  apply (ae_restrict_iff₀ (nullMeasurableSet_eq_fun
    hu.weakGrad_memLp.aemeasurable.restrict hv.weakGrad_memLp.aemeasurable.restrict)).mpr
  filter_upwards [hu.weakGrad_ae_eq_on_eqSet hΩ hv] with x hx hxs
  exact hx (heq hxs)

theorem MemW1pWitness.weakGrad_ae_eq_restrict_preimage_of_eqOn
    {X : Type*} {Ω : Set E} (hΩ : IsOpen Ω)
    {f g : X → ℝ} {v : E → X} {s : Set X}
    (hf : MemW1pWitness 2 (f ∘ v) Ω) (hg : MemW1pWitness 2 (g ∘ v) Ω)
    (heq : EqOn f g s) :
    hf.weakGrad =ᵐ[(volume.restrict Ω).restrict (v ⁻¹' s)] hg.weakGrad := by
  apply hf.weakGrad_ae_eq_restrict_of_eqOn hΩ hg
  intro x hx
  exact heq hx

theorem MemW1pWitness.weakGrad_ae_eq_restrict_preimage_of_cutoffs
    {X : Type*} {Ω : Set E} (hΩ : IsOpen Ω)
    {χ χ' ψ : X → ℝ} {v : E → X} {s : Set X}
    (hχ : ∀ p ∈ s, χ p = 1) (hχ' : ∀ p ∈ s, χ' p = 1)
    (hf : MemW1pWitness 2 (fun x => χ (v x) * ψ (v x)) Ω)
    (hg : MemW1pWitness 2 (fun x => χ' (v x) * ψ (v x)) Ω) :
    hf.weakGrad =ᵐ[(volume.restrict Ω).restrict (v ⁻¹' s)] hg.weakGrad := by
  apply MemW1pWitness.weakGrad_ae_eq_restrict_preimage_of_eqOn
    (f := fun p => χ p * ψ p) (g := fun p => χ' p * ψ p) hΩ hf hg
  intro p hp
  change χ p * ψ p = χ' p * ψ p
  rw [hχ p hp, hχ' p hp]

end DeGiorgi

end

end

namespace DeGiorgi
namespace HasWeakPartialDeriv

open Filter MeasureTheory Set

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem ae_eq_zero_on_open
    {Ω V : Set E} (hΩ : IsOpen Ω) (hV : IsOpen V) (hVΩ : V ⊆ Ω)
    {f w : E → ℝ} {i : Fin d}
    (hw : HasWeakPartialDeriv i w f Ω)
    (hw_li : LocallyIntegrableOn w V volume)
    (hf : f =ᵐ[volume.restrict V] 0) :
    w =ᵐ[volume.restrict V] 0 := by
  classical
  have hV_meas : MeasurableSet V := hV.measurableSet
  have hf_ae_zero_vol : ∀ᵐ y ∂(volume : Measure E), y ∈ V → f y = 0 := by
    rw [← ae_restrict_iff' hV_meas]
    exact hf
  have h_target : ∀ᵐ y ∂(volume : Measure E), y ∈ V → w y = 0 := by
    apply hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero hw_li
    intro ψ hψ_smooth hψ_cs hψ_support
    have hψ_support_Ω : tsupport ψ ⊆ Ω := hψ_support.trans hVΩ
    have hΩ_meas : MeasurableSet Ω := hΩ.measurableSet
    have h_weak := hw ψ hψ_smooth hψ_cs hψ_support_Ω
    have h_f_support_ae : ∀ᵐ y ∂(volume.restrict Ω),
        f y * (fderiv ℝ ψ y) (EuclideanSpace.single i 1) = 0 := by
      refine (ae_restrict_iff' hΩ_meas).mpr ?_
      filter_upwards [hf_ae_zero_vol] with y hy _hyΩ
      by_cases hy_V : y ∈ V
      · rw [hy hy_V]; ring
      · have h_compl_open : IsOpen ((tsupport ψ)ᶜ) :=
          (isClosed_tsupport _).isOpen_compl
        have h_y_not_support : y ∉ tsupport ψ := fun h => hy_V (hψ_support h)
        have h_zero_neighborhood : ∀ᶠ z in nhds y, ψ z = 0 := by
          filter_upwards [h_compl_open.mem_nhds h_y_not_support] with z hz
          exact image_eq_zero_of_notMem_tsupport hz
        have h_fderiv_zero : fderiv ℝ ψ y = 0 := by
          have h_ev_const : ψ =ᶠ[nhds y] (fun _ : E => (0 : ℝ)) := h_zero_neighborhood
          rw [Filter.EventuallyEq.fderiv_eq h_ev_const]
          simp
        rw [h_fderiv_zero]
        simp
    have h_zero_lhs :
        ∫ y in Ω, f y * (fderiv ℝ ψ y) (EuclideanSpace.single i 1)
          ∂(volume : Measure E) = 0 := by
      rw [MeasureTheory.integral_congr_ae h_f_support_ae]
      simp
    rw [h_zero_lhs] at h_weak
    have h_rhs_zero :
        ∫ y in Ω, w y * ψ y ∂(volume : Measure E) = 0 := by linarith
    have h_vanish_off_Ω : ∀ x ∉ Ω, ψ x • w x = 0 := fun x hx => by
      have hx_support : x ∉ tsupport ψ := fun h => hx (hψ_support_Ω h)
      have hψ_x : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx_support
      rw [hψ_x]
      simp
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero h_vanish_off_Ω]
    refine (MeasureTheory.setIntegral_congr_fun hΩ_meas ?_).trans h_rhs_zero
    intro x _hxΩ
    simp [smul_eq_mul, mul_comm]
  refine (ae_restrict_iff' hV_meas).mpr ?_
  filter_upwards [h_target] with y hy hy_V
  exact hy hy_V

theorem ae_eq_zero_on_open_of_ae_eq_zero
    {Ω U : Set E} (hΩ : IsOpen Ω) (hU : IsOpen U) (hUΩ : U ⊆ Ω)
    {f w : E → ℝ} (i : Fin d)
    (hw : HasWeakPartialDeriv i w f Ω)
    (hw_loc : LocallyIntegrableOn w U volume)
    (hf : f =ᵐ[volume.restrict U] 0) :
    w =ᵐ[volume.restrict U] 0 :=
  ae_eq_zero_on_open (d := d) hΩ hU hUΩ (i := i) hw hw_loc hf

end HasWeakPartialDeriv
end DeGiorgi
