module

public import DifferentialGeometry.Analysis.Calculus.ContDiff.Support
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Density

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace DeGiorgi

open Metric

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem HasWeakPartialDeriv.mul_contDiffOn {Ω : Set E} (hΩ : IsOpen Ω)
    {i : Fin d} {g f η : E → ℝ}
    (hf : HasWeakPartialDeriv i g f Ω)
    (hη : ContDiffOn ℝ (⊤ : ℕ∞) η Ω)
    (hf_int : LocallyIntegrable f (volume.restrict Ω))
    (hg_int : LocallyIntegrable g (volume.restrict Ω)) :
    HasWeakPartialDeriv i
      (fun x => η x * g x + fderiv ℝ η x (EuclideanSpace.single i 1) * f x)
      (fun x => η x * f x) Ω := by
  intro φ hφ hφc hφs
  obtain ⟨δ, χ, hδ, _, hχ, hχc, _, hχone, hχs⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.exists_smooth_cutoff_with_neighborhood
      hφc hΩ hφs
  let η' := fun x => χ x * η x
  have hη's : tsupport η' ⊆ Ω := (tsupport_mul_subset_left (f := χ) (g := η)).trans hχs
  have hη' : ContDiff ℝ (⊤ : ℕ∞) η' :=
    (hχ.contDiffOn.mul hη).contDiff_of_tsupport_subset hΩ hη's
  have hlocal : ∀ x ∈ tsupport φ, η' =ᶠ[𝓝 x] η := by
    intro x hx
    have hχloc : χ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [ball_mem_nhds x hδ] with y hy
      apply hχone
      exact closedBall_subset_cthickening hx δ (mem_closedBall.mpr (le_of_lt hy))
    filter_upwards [hχloc] with y hy
    change χ y * η y = η y
    rw [hy, one_mul]
  have htest := (hf.mul_smooth hΩ hη' hf_int hg_int) φ hφ hφc hφs
  have hl : (∫ x in Ω, η' x * f x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
      ∫ x in Ω, η x * f x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ tsupport φ
    · rw [(hlocal x hx).eq_of_nhds]
    · have hz : fderiv ℝ φ x (EuclideanSpace.single i 1) = 0 :=
        image_eq_zero_of_notMem_tsupport
          (f := fun y => fderiv ℝ φ y (EuclideanSpace.single i 1))
          (fun hs => hx ((tsupport_fderiv_apply_subset (f := φ) ℝ (EuclideanSpace.single i 1)) hs))
      simp only [hz, mul_zero]
  have hr : (∫ x in Ω,
        (η' x * g x + fderiv ℝ η' x (EuclideanSpace.single i 1) * f x) * φ x) =
      ∫ x in Ω, (η x * g x + fderiv ℝ η x (EuclideanSpace.single i 1) * f x) * φ x := by
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ tsupport φ
    · rw [(hlocal x hx).eq_of_nhds, (hlocal x hx).fderiv_eq]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]
  exact hl.symm.trans (htest.trans (congrArg Neg.neg hr))

end DeGiorgi

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Euclidean

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
theorem integral_smul_weak_partial_eq
    {Ω : Set E} (hΩ_open : IsOpen Ω)
    {φ : E → ℝ}
    (hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ)
    {v : E → ℝ}
    {w : Fin d → E → ℝ}
    (hv_localMemLp : ∀ K : Set E, IsCompact K → K ⊆ Ω →
      MeasureTheory.MemLp v 2
        ((MeasureTheory.volume : MeasureTheory.Measure E).restrict K))
    (hw_localMemLp : ∀ (j : Fin d) (K : Set E), IsCompact K → K ⊆ Ω →
      MeasureTheory.MemLp (w j) 2
        ((MeasureTheory.volume : MeasureTheory.Measure E).restrict K))
    (hw_isWeakPartial : ∀ j : Fin d,
      DeGiorgi.HasWeakPartialDeriv (d := d) j (w j) v Ω)
    (j : Fin d)
    {ψ : E → ℝ}
    (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ Ω) :
    (∫ y in Ω, φ y * v y *
      (fderiv ℝ ψ y) (EuclideanSpace.single j 1)
      ∂(MeasureTheory.volume : MeasureTheory.Measure E))
    = -((∫ y in Ω, (fderiv ℝ φ y) (EuclideanSpace.single j 1) * v y * ψ y
        ∂(MeasureTheory.volume : MeasureTheory.Measure E))
      + (∫ y in Ω, φ y * w j y * ψ y
        ∂(MeasureTheory.volume : MeasureTheory.Measure E))) := by
  classical
  set K : Set E := tsupport ψ with hK_def
  have hK_compact : IsCompact K := hψ_cs
  have hKΩ : K ⊆ Ω := hψ_support
  obtain ⟨δ, hδ_pos, hδ_subset⟩ :=
    hK_compact.exists_cthickening_subset_open hΩ_open hKΩ
  set V : Set E := Metric.thickening δ K with hV_def
  have hV_open : IsOpen V := Metric.isOpen_thickening
  have hKV : K ⊆ V := Metric.self_subset_thickening hδ_pos K
  have hVΩ : V ⊆ Ω := (Metric.thickening_subset_cthickening δ K).trans hδ_subset
  have hclVΩ : closure V ⊆ Ω :=
    (Metric.closure_thickening_subset_cthickening δ K).trans hδ_subset
  have hclV_compact : IsCompact (closure V) :=
    (hK_compact.cthickening).of_isClosed_subset isClosed_closure
      (Metric.closure_thickening_subset_cthickening δ K)
  have hV_closure : V ⊆ closure V := subset_closure
  have hV_finite : IsFiniteMeasure (volume.restrict V) := by
    constructor
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact lt_of_le_of_lt (measure_mono hV_closure) hclV_compact.measure_lt_top
  have hv_loc : LocallyIntegrable v (volume.restrict V) :=
    letI : IsFiniteMeasure (volume.restrict V) := hV_finite
    fun _ => ⟨univ, univ_mem, by
      have hmem : MemLp v 2 ((volume : Measure E).restrict V) :=
        (hv_localMemLp (closure V) hclV_compact hclVΩ).mono_measure
          (Measure.restrict_mono hV_closure le_rfl)
      simpa [IntegrableOn] using hmem.integrable (by norm_num)⟩
  have hw_loc : LocallyIntegrable (w j) (volume.restrict V) :=
    letI : IsFiniteMeasure (volume.restrict V) := hV_finite
    fun _ => ⟨univ, univ_mem, by
      have hmem : MemLp (w j) 2 ((volume : Measure E).restrict V) :=
        (hw_localMemLp j (closure V) hclV_compact hclVΩ).mono_measure
          (Measure.restrict_mono hV_closure le_rfl)
      simpa [IntegrableOn] using hmem.integrable (by norm_num)⟩
  have hfV : DeGiorgi.HasWeakPartialDeriv j (w j) v V :=
    (hw_isWeakPartial j).restrict hV_open hVΩ
  have hmul := (hfV.mul_contDiffOn hV_open hφ_smooth.contDiffOn hv_loc hw_loc)
  have htestV := hmul ψ hψ_smooth hψ_cs hKV
  let ej : E := EuclideanSpace.single j 1
  have hψ_zero : ∀ x, x ∉ K → ψ x = 0 :=
    fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hψ_deriv_zero : ∀ x, x ∉ K → (fderiv ℝ ψ x) ej = 0 := by
    intro x hx
    have hcompl : IsOpen (Kᶜ) := (isClosed_tsupport _).isOpen_compl
    have hzero : ∀ᶠ y in 𝓝 x, ψ y = 0 := by
      filter_upwards [hcompl.mem_nhds hx] with y hy
      exact hψ_zero y hy
    have hfd : fderiv ℝ ψ x = fderiv ℝ (fun _ : E => (0 : ℝ)) x :=
      Filter.EventuallyEq.fderiv_eq hzero
    rw [hfd]
    simp
  have hφ_deriv_cont : Continuous (fun y : E => (fderiv ℝ φ y) ej) :=
    (hφ_smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφψ_cs : HasCompactSupport (fun y : E => (fderiv ℝ φ y) ej * ψ y) :=
    hψ_cs.mul_left
  have hw_mul : Integrable (fun y : E => φ y * w j y * ψ y)
      (volume.restrict V) := by
    convert hw_loc.integrable_smul_right_of_hasCompactSupport
      (hφ_smooth.continuous.mul hψ_smooth.continuous) hψ_cs.mul_left using 1
    funext y
    simp only [Pi.mul_apply]
    ring
  have hv_mul : Integrable (fun y : E => (fderiv ℝ φ y) ej * v y * ψ y)
      (volume.restrict V) := by
    convert hv_loc.integrable_smul_right_of_hasCompactSupport
      (hφ_deriv_cont.mul hψ_smooth.continuous) hφψ_cs using 1
    funext y
    simp only [Pi.mul_apply]
    ring
  have htestV' :
      (∫ y in V, φ y * v y * (fderiv ℝ ψ y) ej ∂(volume : Measure E))
        = -((∫ y in V, (fderiv ℝ φ y) ej * v y * ψ y
              ∂(volume : Measure E))
            + (∫ y in V, φ y * w j y * ψ y ∂(volume : Measure E))) := by
    calc
      (∫ y in V, φ y * v y * (fderiv ℝ ψ y) ej ∂(volume : Measure E))
          = -∫ y in V,
              (φ y * w j y + (fderiv ℝ φ y) ej * v y) * ψ y
                ∂(volume : Measure E) := htestV
      _ = -((∫ y in V, (fderiv ℝ φ y) ej * v y * ψ y
              ∂(volume : Measure E))
            + (∫ y in V, φ y * w j y * ψ y ∂(volume : Measure E))) := by
          congr 1
          rw [show (fun y : E => (φ y * w j y + (fderiv ℝ φ y) ej * v y) * ψ y)
              = (fun y : E => (fderiv ℝ φ y) ej * v y * ψ y)
                + (fun y : E => φ y * w j y * ψ y) by
            funext y
            simp only [Pi.add_apply]
            ring]
          exact integral_add hv_mul hw_mul
  have integral_eq : ∀ F : E → ℝ, (∀ x, x ∉ K → F x = 0) →
      ∫ y in Ω, F y ∂(volume : Measure E) = ∫ y in V, F y ∂(volume : Measure E) := by
    intro F hF
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy => hF y (fun hyK => hy (hKΩ hyK))),
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy => hF y (fun hyK => hy (hKV hyK)))]
  have hL := integral_eq (fun y => φ y * v y * (fderiv ℝ ψ y) ej) (fun x hx => by
    rw [hψ_deriv_zero x hx]
    ring)
  have h1 := integral_eq (fun y => (fderiv ℝ φ y) ej * v y * ψ y) (fun x hx => by
    rw [hψ_zero x hx]
    ring)
  have h2 := integral_eq (fun y => φ y * w j y * ψ y) (fun x hx => by
    rw [hψ_zero x hx]
    ring)
  rw [hL, h1, h2]
  exact htestV'

omit [NeZero d] in
private lemma exists_smooth_global_extension_on_open
    {Ω : Set E} (hΩ : IsOpen Ω) {φ : E → ℝ}
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ Ω)
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ δ φExt, 0 < δ ∧ Metric.cthickening δ K ⊆ Ω ∧
      ContDiff ℝ (⊤ : ℕ∞) φExt ∧
      ∀ y ∈ Metric.cthickening δ K, φExt y = φ y := by
  classical
  obtain ⟨δ, η, hδ_pos, hδ_subset, hη_smooth, _hη_cs, _hη_range, hη_one,
      hη_tsupp⟩ :=
    exists_smooth_cutoff_with_neighborhood (d := d) hK hΩ hKΩ
  refine ⟨δ, fun y => η y * φ y, hδ_pos, hδ_subset, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport η
    · have hyΩ : y ∈ Ω := hη_tsupp hy
      exact hη_smooth.contDiffAt.mul
        ((hφ y hyΩ).contDiffAt (hΩ.mem_nhds hyΩ))
    · have hcomp : IsOpen ((tsupport η)ᶜ) := (isClosed_tsupport _).isOpen_compl
      have heq : (fun z => η z * φ z) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [hcomp.mem_nhds hy] with z hz
        rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq heq
  · intro y hy
    change η y * φ y = φ y
    rw [hη_one y hy, one_mul]

omit [NeZero d] in
theorem integral_mul_fderiv_eq_neg_add_weakPartial_of_contDiffOn
    {Ω : Set E} (hΩ : IsOpen Ω)
    {φ : E → ℝ} (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ Ω)
    {v : E → ℝ} (hv : DeGiorgi.MemW1p (d := d) 2 v Ω)
    (l : Fin d) {ψ : E → ℝ}
    (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ Ω) :
    (∫ y in Ω, φ y * v y * (fderiv ℝ ψ y) (EuclideanSpace.single l 1)
      ∂(MeasureTheory.volume : MeasureTheory.Measure E))
    = -((∫ y in Ω, (fderiv ℝ φ y) (EuclideanSpace.single l 1) * v y * ψ y
        ∂(MeasureTheory.volume : MeasureTheory.Measure E))
      + (∫ y in Ω, φ y * chosenWeakPartialOrZero (d := d) 2 l v Ω y * ψ y
        ∂(MeasureTheory.volume : MeasureTheory.Measure E))) := by
  classical
  set w : Fin d → E → ℝ := fun j => chosenWeakPartialOrZero (d := d) 2 j v Ω with hw_def
  have hv_mem : MemLp v 2 ((volume : Measure E).restrict Ω) := hv.1
  have hw_mem (j : Fin d) : MemLp (w j) 2 ((volume : Measure E).restrict Ω) :=
    chosenWeakPartialOrZero_memLp_of_mem hv j
  have hv_local : ∀ K : Set E, IsCompact K → K ⊆ Ω →
      MemLp v 2 ((volume : Measure E).restrict K) := by
    intro K hK hKΩ
    have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
    have h_eq : ((volume : Measure E).restrict Ω).restrict K = volume.restrict K := by
      rw [Measure.restrict_restrict hK_meas]
      congr 1
      exact Set.inter_eq_self_of_subset_left hKΩ
    rw [← h_eq]
    exact hv_mem.restrict K
  have hw_local (j : Fin d) : ∀ K : Set E, IsCompact K → K ⊆ Ω →
      MemLp (w j) 2 ((volume : Measure E).restrict K) := by
    intro K hK hKΩ
    have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
    have h_eq : ((volume : Measure E).restrict Ω).restrict K = volume.restrict K := by
      rw [Measure.restrict_restrict hK_meas]
      congr 1
      exact Set.inter_eq_self_of_subset_left hKΩ
    rw [← h_eq]
    exact (hw_mem j).restrict K
  have hw_isWeak (j : Fin d) : DeGiorgi.HasWeakPartialDeriv j (w j) v Ω :=
    chosenWeakPartialOrZero_isWeakPartial_of_mem hv j
  set K : Set E := tsupport ψ with hK_def
  have hK_compact : IsCompact K := hψ_cs
  have hK_in : K ⊆ Ω := hψ_support
  obtain ⟨δ, φExt, hδ_pos, hδ_subset, hφExt_smooth, hφExt_eq⟩ :=
    exists_smooth_global_extension_on_open hΩ hφ hK_compact hK_in
  have h_ibp_ext :=
    integral_smul_weak_partial_eq (d := d) (Ω := Ω) hΩ
      (φ := φExt) hφExt_smooth (v := v) (w := w)
      (hv_localMemLp := hv_local) (hw_localMemLp := hw_local)
      (hw_isWeakPartial := hw_isWeak) l
      (ψ := ψ) hψ_smooth hψ_cs hψ_support
  have hK_in_thick : K ⊆ Metric.cthickening δ K :=
    Metric.self_subset_cthickening _
  have h_fderiv_zero : ∀ x ∉ K, fderiv ℝ ψ x = 0 := by
    intro x hx
    have h_compl_open : IsOpen (Kᶜ) := (isClosed_tsupport _).isOpen_compl
    have hψ_zero_neighborhood : ∀ᶠ y in 𝓝 x, ψ y = 0 := by
      filter_upwards [h_compl_open.mem_nhds hx] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hψ_const_zero : fderiv ℝ ψ x = fderiv ℝ (fun _ : E => (0 : ℝ)) x := by
      apply Filter.EventuallyEq.fderiv_eq
      filter_upwards [hψ_zero_neighborhood] with y hy
      rw [hy]
    rw [hψ_const_zero]
    simp
  have h_ψ_zero : ∀ x ∉ K, ψ x = 0 :=
    fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hLHS_eq :
      ∫ y in Ω, φExt y * v y *
          (fderiv ℝ ψ y) (EuclideanSpace.single l 1) ∂(volume : Measure E) =
      ∫ y in Ω, φ y * v y *
          (fderiv ℝ ψ y) (EuclideanSpace.single l 1) ∂(volume : Measure E) := by
    refine setIntegral_congr_fun hΩ.measurableSet (fun y _ => ?_)
    by_cases hy_K : y ∈ K
    · rw [hφExt_eq y (hK_in_thick hy_K)]
    · rw [h_fderiv_zero y hy_K]
      simp
  have h_fderiv_φExt_eq_φ : ∀ y ∈ K,
      (fderiv ℝ φExt y) (EuclideanSpace.single l 1) =
      (fderiv ℝ φ y) (EuclideanSpace.single l 1) := by
    intro y hy_K
    have hy_thick_open : y ∈ Metric.thickening δ K := by
      rw [Metric.mem_thickening_iff]
      exact ⟨y, hy_K, by simp [hδ_pos]⟩
    have h_neighborhood : Metric.thickening δ K ∈ 𝓝 y :=
      Metric.isOpen_thickening.mem_nhds hy_thick_open
    have h_thick_sub : Metric.thickening δ K ⊆ Metric.cthickening δ K :=
      Metric.thickening_subset_cthickening _ _
    have h_eq_neighborhood : φExt =ᶠ[𝓝 y] φ := by
      filter_upwards [h_neighborhood] with z hz
      exact hφExt_eq z (h_thick_sub hz)
    rw [Filter.EventuallyEq.fderiv_eq h_eq_neighborhood]
  have hLeib1_eq :
      ∫ y in Ω, (fderiv ℝ φExt y) (EuclideanSpace.single l 1) * v y * ψ y
        ∂(volume : Measure E) =
      ∫ y in Ω, (fderiv ℝ φ y) (EuclideanSpace.single l 1) * v y * ψ y
        ∂(volume : Measure E) := by
    refine setIntegral_congr_fun hΩ.measurableSet (fun y _ => ?_)
    by_cases hy_K : y ∈ K
    · rw [h_fderiv_φExt_eq_φ y hy_K]
    · rw [h_ψ_zero y hy_K]
      ring
  have hLeib2_eq :
      ∫ y in Ω, φExt y * w l y * ψ y ∂(volume : Measure E) =
      ∫ y in Ω, φ y * w l y * ψ y ∂(volume : Measure E) := by
    refine setIntegral_congr_fun hΩ.measurableSet (fun y _ => ?_)
    by_cases hy_K : y ∈ K
    · rw [hφExt_eq y (hK_in_thick hy_K)]
    · rw [h_ψ_zero y hy_K]
      ring
  rw [← hLHS_eq, ← hLeib1_eq, ← hLeib2_eq]
  exact h_ibp_ext


end Euclidean
end Sobolev
end Analysis
end DifferentialGeometry

