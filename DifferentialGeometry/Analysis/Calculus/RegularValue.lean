module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Metric Filter Function MeasureTheory MeasureTheory.Measure
open scoped Topology ContDiff
namespace DifferentialGeometry.Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_near_regular_value {f : E → E} {s : Set E}
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x) (y : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : E, dist v y < ε ∧ ∀ x ∈ s, f x = v → (fderiv ℝ f x).det ≠ 0 := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := addHaar
  let C : Set E := {x | x ∈ s ∧ (fderiv ℝ f x).det = 0}
  have hnull : μ (f '' C) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (μ := μ)
      (fun x hx => (hf x hx.1).hasFDerivAt.hasFDerivWithinAt) (fun _ hx => hx.2)
  have hae : ∀ᵐ v ∂μ, ∀ x ∈ s, f x = v → (fderiv ℝ f x).det ≠ 0 := by
    filter_upwards [(measure_eq_zero_iff_ae_notMem).mp hnull] with v hv x hx hfx hdet
    exact hv ⟨x, ⟨hx,hdet⟩, hfx⟩
  obtain ⟨v,hv,hreg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (measure_ball_pos μ y hε).ne' (ae_restrict_of_ae hae)
  exact ⟨v,hv,hreg⟩

theorem exists_open_isolated_fiber {f : E → E} {x : E}
    (hf : ContDiffAt ℝ 1 f x) (hdet : (fderiv ℝ f x).det ≠ 0) :
    ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, f y = f x → y = x := by
  let A := (fderiv ℝ f x).toContinuousLinearEquivOfDetNeZero hdet
  have hd : HasStrictFDerivAt f (A : E →L[ℝ] E) x := hf.hasStrictFDerivAt one_ne_zero
  let c := hd.toOpenPartialHomeomorph f
  exact ⟨c.source,c.open_source,hd.mem_toOpenPartialHomeomorph_source,
    fun y hy heq => c.injOn hy hd.mem_toOpenPartialHomeomorph_source heq⟩

theorem finite_regular_fiber {f : E → E} {K : Set E} (hK : IsCompact K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x) (v : E)
    (hreg : ∀ x ∈ K, f x = v → (fderiv ℝ f x).det ≠ 0) :
    {x | x ∈ K ∧ f x = v}.Finite := by
  have hc : ContinuousOn f K := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hZ : IsCompact (K ∩ f ⁻¹' {v}) :=
    hK.of_isClosed_subset (hc.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton)
      inter_subset_left
  apply hZ.finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro x hx
  obtain ⟨V,hV,hxV,hfiber⟩ := exists_open_isolated_fiber (hf x hx.1) (hreg x hx.1 hx.2)
  refine ⟨V,hV,?_⟩
  ext y
  constructor
  · intro hy
    exact Set.mem_singleton_iff.mpr (hfiber y hy.1 (hy.2.2.trans hx.2.symm))
  · intro hy
    have hyx : y = x := hy
    subst y
    exact ⟨hxV,hx⟩

theorem finite_zeros_of_rayInvariant {k l : ℕ} (hkl : k = l + 1)
    {S : (Fin k → ℝ) → EuclideanSpace ℝ (Fin l)} {U : Set (Fin k → ℝ)} (hU : IsOpen U)
    (hray : (∀ w ∈ U, w ≠ 0) ∧ ∀ w ∈ U, ∀ t : ℝ, 0 < t → t • w ∈ U ∧ S (t • w) = S w)
    (hdiff : DifferentiableOn ℝ S U)
    (htr : ∀ w ∈ U, S w = 0 → Function.Surjective (fderiv ℝ S w))
    (hcl : IsClosed {w | w ∈ U ∧ ‖w‖ = 1 ∧ S w = 0}) :
    {w | w ∈ U ∧ ‖w‖ = 1 ∧ S w = 0}.Finite := by
  classical
  set Z : Set (Fin k → ℝ) := {w | w ∈ U ∧ ‖w‖ = 1 ∧ S w = 0} with hZdef
  have hiso : ∀ w ∈ Z, ∀ᶠ v in 𝓝 w, v ∈ Z → v = w := by
    intro w hw
    obtain ⟨hwU, hw1, hw0⟩ := hw
    have hwne : w ≠ 0 := hray.1 w hwU
    set L := fderiv ℝ S w with hLdef
    have hL : HasFDerivAt S L w :=
      ((hdiff w hwU).differentiableAt (hU.mem_nhds hwU)).hasFDerivAt
    have hsurj : Function.Surjective L := htr w hwU hw0
    have hLw : L w = 0 := by
      have hg : HasDerivAt (fun t : ℝ => t • w) ((1 : ℝ) • w) 1 :=
        (hasDerivAt_id (1 : ℝ)).smul_const w
      have hL1 : HasFDerivAt S L ((fun t : ℝ => t • w) 1) := by simpa using hL
      have h1 := hL1.comp_hasDerivAt (1 : ℝ) hg
      have h2 : HasDerivAt (S ∘ fun t : ℝ => t • w) 0 1 := by
        refine (hasDerivAt_const (1 : ℝ) (S w)).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
        exact (hray.2 w hwU t ht).2
      simpa using h1.unique h2
    have hfin : Module.finrank ℝ (LinearMap.ker (L : (Fin k → ℝ) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin l))) = 1 := by
      have h := LinearMap.finrank_range_add_finrank_ker (L : (Fin k → ℝ) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin l))
      rw [LinearMap.range_eq_top.2 hsurj, finrank_top, finrank_euclideanSpace_fin,
        Module.finrank_fin_fun] at h
      omega
    have hker : ∀ h, L h = 0 → ∃ c : ℝ, c • w = h := by
      intro h hh
      have hw' : (⟨w, LinearMap.mem_ker.2 hLw⟩ : LinearMap.ker (L : (Fin k → ℝ) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin l))) ≠ 0 := by
        intro h0
        apply hwne
        simpa using congrArg Subtype.val h0
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hw').1 hfin ⟨h, LinearMap.mem_ker.2 hh⟩
      exact ⟨c, by simpa using congrArg Subtype.val hc⟩
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra h
      push Not at h
      exact hwne (funext h)
    set φ : (Fin k → ℝ) →L[ℝ] ℝ := (w i)⁻¹ • ContinuousLinearMap.proj i with hφ
    have hφapp : ∀ v, φ v = (w i)⁻¹ * v i := fun v => rfl
    have hφw : φ w = 1 := by rw [hφapp]; exact inv_mul_cancel₀ hi
    set T := L.prod φ with hT
    have hTinj : LinearMap.ker (T : (Fin k → ℝ) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin l) × ℝ) = ⊥ := by
      refine LinearMap.ker_eq_bot'.2 fun h hh => ?_
      have hh' : L h = 0 ∧ φ h = 0 := by
        have := Prod.ext_iff.1 hh
        exact ⟨this.1, this.2⟩
      obtain ⟨c, rfl⟩ := hker h hh'.1
      have := hh'.2
      rw [map_smul, hφw, smul_eq_mul, mul_one] at this
      rw [this, zero_smul]
    obtain ⟨K, hK0, hK⟩ := LinearMap.exists_antilipschitzWith _ hTinj
    have hKpos : (0 : ℝ) < K := NNReal.coe_pos.2 hK0
    have hKle : ∀ h, ‖h‖ ≤ K * ‖T h‖ := fun h => by simpa using hK.le_mul_dist h 0
    have hLo : ∀ᶠ x' in 𝓝 w, ‖S x' - S w - L (x' - w)‖ ≤ 1 / (2 * K) * ‖x' - w‖ :=
      hL.isLittleO.def (c := 1 / (2 * K)) (by positivity)
    have hrc : ContinuousAt (fun v => (φ v)⁻¹ • v) w :=
      ((φ.continuous.continuousAt).inv₀ (by rw [hφw]; exact one_ne_zero)).smul continuousAt_id
    have hrt : Tendsto (fun v => (φ v)⁻¹ • v) (𝓝 w) (𝓝 w) := by
      simpa [hφw] using hrc.tendsto
    filter_upwards [hrt.eventually hLo, (φ.continuous.tendsto w).eventually
      (lt_mem_nhds (by rw [hφw]; exact zero_lt_one : (0 : ℝ) < φ w))] with v hv1 hv2 hvZ
    obtain ⟨hvU, hv1n, hv0⟩ := hvZ
    have hvne : v ≠ 0 := hray.1 v hvU
    have hSr : S ((φ v)⁻¹ • v) = 0 := by
      rw [(hray.2 v hvU _ (inv_pos.2 hv2)).2]
      exact hv0
    set x := (φ v)⁻¹ • v - w with hx
    have hφx : φ x = 0 := by
      rw [hx, map_sub, map_smul, smul_eq_mul, inv_mul_cancel₀ hv2.ne', hφw, sub_self]
    have hLx : ‖L x‖ ≤ 1 / (2 * K) * ‖x‖ := by
      rw [hSr, hw0] at hv1
      simpa using hv1
    have hTx : ‖T x‖ = ‖L x‖ := by
      rw [hT, ContinuousLinearMap.prod_apply, Prod.norm_def, hφx, norm_zero]
      exact max_eq_left (norm_nonneg _)
    have hx0 : x = 0 := by
      have h1 := hKle x
      rw [hTx] at h1
      have h2 : (K : ℝ) * ‖L x‖ ≤ K * (1 / (2 * K) * ‖x‖) :=
        mul_le_mul_of_nonneg_left hLx hKpos.le
      have h3 : (K : ℝ) * (1 / (2 * K) * ‖x‖) = ‖x‖ / 2 := by field_simp
      have h4 : ‖x‖ ≤ 0 := by linarith [norm_nonneg x]
      exact norm_le_zero_iff.1 h4
    have hvw : v = φ v • w := by
      rw [hx, sub_eq_zero] at hx0
      rw [← hx0, smul_smul, mul_inv_cancel₀ hv2.ne', one_smul]
    have hφv : φ v = 1 := by
      have h := congrArg norm hvw
      rw [norm_smul, hv1n, hw1, mul_one, Real.norm_eq_abs, abs_of_pos hv2] at h
      exact h.symm
    rw [hvw, hφv, one_smul]
  have hcomp : IsCompact Z :=
    (isCompact_sphere (0 : Fin k → ℝ) 1).of_isClosed_subset hcl
      (fun z hz => by simpa using hz.2.1)
  obtain ⟨t, -, ht⟩ := hcomp.elim_nhds_subcover (fun w => {v | v ∈ Z → v = w}) hiso
  refine t.finite_toSet.subset fun z hz => ?_
  obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (ht hz)
  rw [hzx hz]
  exact hx

end DifferentialGeometry.Calculus
