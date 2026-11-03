module

public import DifferentialGeometry.Topology.MetricSpace.CompactCover
public import DifferentialGeometry.Topology.GroupAction.PeriodicOpen
public import DifferentialGeometry.Topology.Morse.Handle.Partners.PartnerDefs
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

set_option autoImplicit false

open Set Filter Function

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Morse

open DifferentialGeometry.Topology.Morse.CellAttachment (morseNorm morseNormalForm negPart posPart)
open DifferentialGeometry.Topology.IndexOnePartner (isEmbeddedOn isEmbeddedSlice)

variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  {f : M → ℝ} {a b : ℝ} {crit : Finset M}

private theorem dimH_affine_zeros_lt {E P F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {S : Submodule ℝ F}
    (hdim : Module.finrank ℝ E < Module.finrank ℝ S)
    (hSP : Module.finrank ℝ S ≤ Module.finrank ℝ P) {Z : Set E} (hZ : IsOpen Z)
    {Φ₀ : E → F} (hΦ₀ : ContDiffOn ℝ 1 Φ₀ Z) {L : E → P →L[ℝ] F} (hL : ContDiffOn ℝ 1 L Z)
    (hrange : ∀ z ∈ Z, LinearMap.range (L z : P →ₗ[ℝ] F) = S) :
    dimH {w : P | ∃ z ∈ Z, Φ₀ z + L z w = 0} < Module.finrank ℝ P := by
  classical
  set T : Set (E × P) := {x | x.1 ∈ Z ∧ Φ₀ x.1 + L x.1 x.2 = 0} with hT
  have hW : {w : P | ∃ z ∈ Z, Φ₀ z + L z w = 0} = Prod.snd '' T := by
    ext w
    constructor
    · rintro ⟨z, hz, h⟩
      exact ⟨(z, w), ⟨hz, h⟩, rfl⟩
    · rintro ⟨x, ⟨hz, h⟩, rfl⟩
      exact ⟨x.1, hz, h⟩
  set m : ℕ := Module.finrank ℝ E + (Module.finrank ℝ P - Module.finrank ℝ S) with hm
  have hmp : m < Module.finrank ℝ P := by omega
  have hTm : dimH T ≤ (m : ENNReal) := by
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨x, hxT, hx⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH hcon
    obtain ⟨z₀, w₀⟩ := x
    obtain ⟨hz₀, -⟩ := hxT
    simp only at hz₀
    set K : Submodule ℝ P := LinearMap.ker (L z₀ : P →ₗ[ℝ] F) with hK
    have hrk : Module.finrank ℝ S + Module.finrank ℝ K = Module.finrank ℝ P := by
      have := LinearMap.finrank_range_add_finrank_ker (L z₀ : P →ₗ[ℝ] F)
      rw [hrange z₀ hz₀] at this
      exact this
    obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective K.subtype K.ker_subtype
    set Λ : P →ₗ[ℝ] K × F := π.prod (L z₀ : P →ₗ[ℝ] F) with hΛ
    have hΛker : LinearMap.ker Λ = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro v hv
      have h1 : π v = 0 := congrArg Prod.fst hv
      have h2 : (L z₀) v = 0 := congrArg Prod.snd hv
      have hvK : v ∈ K := h2
      have h3 : π (K.subtype ⟨v, hvK⟩) = ⟨v, hvK⟩ := LinearMap.congr_fun hπ ⟨v, hvK⟩
      simp only [Submodule.subtype_apply] at h3
      rw [h1] at h3
      exact (congrArg Subtype.val h3).symm
    obtain ⟨A, hA0, hA⟩ := Λ.exists_antilipschitzWith hΛker
    have hAv : ∀ v : P, ‖v‖ ≤ (A : ℝ) * (‖π v‖ + ‖L z₀ v‖) := by
      intro v
      have h := hA.le_mul_dist v 0
      rw [dist_zero_right, map_zero, dist_zero_right] at h
      refine h.trans (mul_le_mul_of_nonneg_left ?_ A.2)
      refine norm_prod_le_iff.mpr ⟨?_, ?_⟩
      · have := norm_nonneg (L z₀ v)
        change ‖π v‖ ≤ _
        linarith only [this]
      · have := norm_nonneg (π v)
        change ‖L z₀ v‖ ≤ _
        linarith only [this]
    obtain ⟨CΦ, UΦ, hUΦ, hΦlip⟩ := (hΦ₀.contDiffAt (hZ.mem_nhds hz₀)).exists_lipschitzOnWith
    obtain ⟨CL, UL, hUL, hLlip⟩ := (hL.contDiffAt (hZ.mem_nhds hz₀)).exists_lipschitzOnWith
    set ε : ℝ := 1 / (2 * ((A : ℝ) + 1)) with hε
    have hA0' : (0 : ℝ) ≤ A := A.2
    have hεpos : 0 < ε := by positivity
    have hAε : (A : ℝ) * ε ≤ 1 / 2 := by
      rw [hε, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hA0']
    have hLcont : ∀ᶠ z in 𝓝 z₀, L z ∈ Metric.ball (L z₀) ε :=
      (hL.continuousOn.continuousAt (hZ.mem_nhds hz₀)).eventually (Metric.ball_mem_nhds _ hεpos)
    have hev : ∀ᶠ z in 𝓝 z₀, z ∈ Z ∧ z ∈ UΦ ∧ z ∈ UL ∧ L z ∈ Metric.ball (L z₀) ε :=
      Filter.Eventually.and (hZ.eventually_mem hz₀)
        (Filter.Eventually.and hUΦ (Filter.Eventually.and hUL hLcont))
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hev
    set r : ℝ := min δ 1 with hr
    have hr0 : 0 < r := lt_min hδ one_pos
    set t : Set (E × P) := T ∩ Metric.ball (z₀, w₀) r with ht
    have htn : t ∈ 𝓝[T] (z₀, w₀) := inter_mem_nhdsWithin T (Metric.ball_mem_nhds _ hr0)
    have hlt := hx t htn
    have hpt : ∀ x ∈ t, Φ₀ x.1 + L x.1 x.2 = 0 ∧ x.1 ∈ UΦ ∧ x.1 ∈ UL ∧
        ‖L x.1 - L z₀‖ < ε ∧ ‖x.2‖ ≤ ‖w₀‖ + 1 := by
      intro x hxt
      obtain ⟨⟨-, hx0⟩, hxb⟩ := hxt
      rw [Metric.mem_ball, Prod.dist_eq] at hxb
      have hd1 : dist x.1 z₀ < δ := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hxb (min_le_left _ _))
      have hd2 : dist x.2 w₀ < 1 := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hxb (min_le_right _ _))
      obtain ⟨-, h1, h2, h3⟩ := hδ' hd1
      refine ⟨hx0, h1, h2, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm] at h3
        exact h3
      · rw [dist_eq_norm] at hd2
        have := norm_le_insert' x.2 w₀
        linarith only [this, norm_sub_norm_le x.2 w₀, hd2.le]
    set B : ℝ := (CL : ℝ) * (‖w₀‖ + 1) + CΦ with hB
    have hB0 : 0 ≤ B := by positivity
    have hkey : ∀ x ∈ t, ∀ y ∈ t,
        ‖x.2 - y.2‖ ≤ 2 * A * ‖π (x.2 - y.2)‖ + 2 * A * B * ‖x.1 - y.1‖ := by
      intro x hxt y hyt
      obtain ⟨hx0, hxΦ, hxL, hxε, hxw⟩ := hpt x hxt
      obtain ⟨hy0, hyΦ, hyL, hyε, hyw⟩ := hpt y hyt
      have e1 : L x.1 x.2 = -Φ₀ x.1 := eq_neg_of_add_eq_zero_right hx0
      have e2 : L y.1 y.2 = -Φ₀ y.1 := eq_neg_of_add_eq_zero_right hy0
      have hid : L z₀ (x.2 - y.2) = (L z₀ - L x.1) (x.2 - y.2) + (L y.1 - L x.1) y.2 +
          (Φ₀ y.1 - Φ₀ x.1) := by
        simp only [sub_apply, map_sub, e1, e2]
        abel
      have hn1 : ‖(L z₀ - L x.1) (x.2 - y.2)‖ ≤ ε * ‖x.2 - y.2‖ := by
        refine ((L z₀ - L x.1).le_opNorm _).trans ?_
        rw [norm_sub_rev]
        exact mul_le_mul_of_nonneg_right hxε.le (norm_nonneg _)
      have hn2 : ‖(L y.1 - L x.1) y.2‖ ≤ (CL : ℝ) * ‖x.1 - y.1‖ * (‖w₀‖ + 1) := by
        refine ((L y.1 - L x.1).le_opNorm _).trans ?_
        have hl := hLlip.norm_sub_le hyL hxL
        rw [norm_sub_rev y.1 x.1] at hl
        exact mul_le_mul hl hyw (norm_nonneg _) (by positivity)
      have hn3 : ‖Φ₀ y.1 - Φ₀ x.1‖ ≤ (CΦ : ℝ) * ‖x.1 - y.1‖ := by
        have hl := hΦlip.norm_sub_le hyΦ hxΦ
        rwa [norm_sub_rev y.1 x.1] at hl
      have hLn : ‖L z₀ (x.2 - y.2)‖ ≤ ε * ‖x.2 - y.2‖ + B * ‖x.1 - y.1‖ := by
        rw [hid]
        refine (norm_add₃_le).trans ?_
        rw [hB]
        nlinarith only [hn1, hn2, hn3]
      have hv := hAv (x.2 - y.2)
      have h4 : (A : ℝ) * ‖L z₀ (x.2 - y.2)‖ ≤ (A : ℝ) * (ε * ‖x.2 - y.2‖ + B * ‖x.1 - y.1‖) :=
        mul_le_mul_of_nonneg_left hLn hA0'
      have h5 : (A : ℝ) * ε * ‖x.2 - y.2‖ ≤ 1 / 2 * ‖x.2 - y.2‖ :=
        mul_le_mul_of_nonneg_right hAε (norm_nonneg _)
      nlinarith only [hv, h4, h5]
    have hdt : dimH t ≤ (m : ENNReal) := by
      set C : ℝ := 2 * A * (1 + B) + 1 with hC
      have hC0 : 0 ≤ C := by positivity
      let g : t → E × K := fun x => (x.1.1, π x.1.2)
      have hg : AntilipschitzWith C.toNNReal g := by
        refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
        rw [Real.coe_toNNReal _ hC0, Subtype.dist_eq, Prod.dist_eq, Prod.dist_eq]
        simp only [g, dist_eq_norm]
        have hk := hkey x.1 x.2 y.1 y.2
        rw [map_sub] at hk
        have ha : ‖x.1.1 - y.1.1‖ ≤ max ‖x.1.1 - y.1.1‖ ‖π x.1.2 - π y.1.2‖ := le_max_left _ _
        have hb : ‖π x.1.2 - π y.1.2‖ ≤ max ‖x.1.1 - y.1.1‖ ‖π x.1.2 - π y.1.2‖ :=
          le_max_right _ _
        have hm0 : 0 ≤ max ‖x.1.1 - y.1.1‖ ‖π x.1.2 - π y.1.2‖ :=
          le_trans (norm_nonneg _) ha
        have h2A : (0 : ℝ) ≤ 2 * A := by positivity
        have h2AB : (0 : ℝ) ≤ 2 * A * B := by positivity
        have hb' := mul_le_mul_of_nonneg_left hb h2A
        have ha' := mul_le_mul_of_nonneg_left ha h2AB
        have h2A1B : (0 : ℝ) ≤ 2 * A * (1 + B) := by
          have h2A' : (0 : ℝ) ≤ 2 * A := by positivity
          have h1B : (0 : ℝ) ≤ 1 + B := by linarith only [hB0]
          exact mul_nonneg h2A' h1B
        have hC1 : 1 ≤ C := by
          rw [hC]
          linarith only [h2A1B]
        have hC2 : 2 * A + 2 * A * B ≤ C := by
          rw [hC]
          have h2A1B' : 2 * A * (1 + B) = 2 * A + 2 * A * B := by ring
          rw [h2A1B']
          linarith only []
        refine max_le ?_ ?_
        · calc ‖x.1.1 - y.1.1‖ ≤ max ‖x.1.1 - y.1.1‖ ‖π x.1.2 - π y.1.2‖ := ha
            _ = 1 * max ‖x.1.1 - y.1.1‖ ‖π x.1.2 - π y.1.2‖ := by ring
            _ ≤ C * max ‖x.1.1 - y.1.1‖ ‖π x.1.2 - π y.1.2‖ :=
                mul_le_mul_of_nonneg_right hC1 hm0
        · calc ‖x.1.2 - y.1.2‖ ≤ 2 * A * ‖π x.1.2 - π y.1.2‖ +
              2 * A * B * ‖x.1.1 - y.1.1‖ := hk
            _ ≤ 2 * A * max ‖x.1.1 - y.1.1‖ ‖π x.1.2 - π y.1.2‖ +
                2 * A * B * max ‖x.1.1 - y.1.1‖ ‖π x.1.2 - π y.1.2‖ :=
                add_le_add hb' ha'
            _ = (2 * A + 2 * A * B) * max ‖x.1.1 - y.1.1‖ ‖π x.1.2 - π y.1.2‖ := by ring
            _ ≤ C * max ‖x.1.1 - y.1.1‖ ‖π x.1.2 - π y.1.2‖ :=
                mul_le_mul_of_nonneg_right hC2 hm0
      have h1 : dimH t = dimH (univ : Set t) := by
        have hi := (isometry_subtype_coe (s := t)).dimH_image univ
        rw [Subtype.coe_image_univ] at hi
        exact hi
      rw [h1]
      refine (hg.le_dimH_image univ).trans ((dimH_mono (subset_univ _)).trans ?_)
      rw [Real.dimH_univ_eq_finrank, Module.finrank_prod]
      have hKr : Module.finrank ℝ K = Module.finrank ℝ P - Module.finrank ℝ S := by omega
      rw [hKr]
    exact absurd hlt (not_lt.mpr hdt)
  rw [hW]
  calc dimH (Prod.snd '' T) ≤ dimH T := LipschitzWith.prod_snd.dimH_image_le T
    _ ≤ (m : ENNReal) := hTm
    _ < (Module.finrank ℝ P : ENNReal) := by exact_mod_cast hmp

theorem exists_openPartialHomeomorph_of_inverse {Ψ : (Fin n → ℝ) → M} {Φ : M → (Fin n → ℝ)}
    {S : Set (Fin n → ℝ)} {T : Set M} (hS : IsOpen S) (hT : IsOpen T) (hΨS : MapsTo Ψ S T)
    (hΦT : MapsTo Φ T S) (hΦΨ : ∀ y ∈ S, Φ (Ψ y) = y) (hΨΦ : ∀ x ∈ T, Ψ (Φ x) = x)
    (hΨ : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I ∞ Ψ S) (hΦ : ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ Φ T) :
    ∃ e : OpenPartialHomeomorph (Fin n → ℝ) M, e.source = S ∧ e.target = T ∧
      (∀ y ∈ S, e y = Ψ y) ∧ (∀ x ∈ T, e.symm x = Φ x) ∧
      ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I ∞ e e.source ∧
      ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ e.symm e.target := by
  let e : OpenPartialHomeomorph (Fin n → ℝ) M :=
    { toFun := Ψ
      invFun := Φ
      source := S
      target := T
      map_source' := hΨS
      map_target' := hΦT
      left_inv' := hΦΨ
      right_inv' := hΨΦ
      open_source := hS
      open_target := hT
      continuousOn_toFun := hΨ.continuousOn
      continuousOn_invFun := hΦ.continuousOn }
  have _hman : IsManifold I ∞ M := inferInstance
  have _hT2 : T2Space M := inferInstance
  have _hbd : I.Boundaryless := inferInstance
  exact ⟨e, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, hΨ, hΦ⟩

theorem exists_levelChart (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {x₀ : M}
    (hx₀ : ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x₀) :
    ∃ (ψ : OpenPartialHomeomorph (Fin n → ℝ) M) (i₀ : Fin n) (r : ℝ), 0 < r ∧
      Metric.ball 0 r ⊆ ψ.source ∧ ψ 0 = x₀ ∧
      ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I ∞ ψ ψ.source ∧
      ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ ψ.symm ψ.target ∧
      ∀ y ∈ ψ.source, f (ψ y) = f x₀ + y i₀ := by
  classical
  set φ := extChartAt I x₀ with hφ
  set g : (Fin n → ℝ) → ℝ := f ∘ φ.symm with hg
  set z₀ := φ x₀ with hz₀
  have hφt : IsOpen φ.target := isOpen_extChartAt_target x₀
  have hz₀t : z₀ ∈ φ.target := mem_extChartAt_target x₀
  have hφz₀ : φ.symm z₀ = x₀ := extChartAt_to_inv x₀
  have hgs : ContDiffOn ℝ ∞ g φ.target :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))
  have hL : fderiv ℝ g z₀ ≠ 0 := by
    intro h0
    apply hx₀
    have hmd : MDifferentiableAt I 𝓘(ℝ, ℝ) f x₀ :=
      (hf x₀).mdifferentiableAt (by simp)
    unfold DifferentialGeometry.Topology.Morse.IsCriticalPointAt mfderiv
    simp only [hmd, ↓reduceIte, writtenInExtChartAt, extChartAt_model_space_eq_id,
      ModelWithCorners.range_eq_univ, fderivWithin_univ]
    exact h0
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, fderiv ℝ g z₀ (Pi.single i₀ 1) ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    apply hL
    have hlin : (fderiv ℝ g z₀ : (Fin n → ℝ) →ₗ[ℝ] ℝ) = 0 := by
      refine LinearMap.pi_ext fun i x => ?_
      have hx : (Pi.single i x : Fin n → ℝ) = x • Pi.single i 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [hx]
      simp [hall i]
    ext v
    exact congrArg (fun T : (Fin n → ℝ) →ₗ[ℝ] ℝ => T v) hlin
  set e₀ : Fin n → ℝ := Pi.single i₀ 1 with he₀
  set F : (Fin n → ℝ) → (Fin n → ℝ) :=
    fun z => (z - z₀) + (g z - g z₀ - (z i₀ - z₀ i₀)) • e₀ with hF
  have hFs : ContDiffOn ℝ ∞ F φ.target := by
    refine (contDiffOn_id.sub contDiffOn_const).add ?_
    exact ((hgs.sub contDiffOn_const).sub
      (((contDiff_apply ℝ ℝ i₀).contDiffOn).sub contDiffOn_const)).smul contDiffOn_const
  have hFi₀ : ∀ z, F z i₀ = g z - g z₀ := by
    intro z
    simp [hF, he₀]
  have hFz₀ : F z₀ = 0 := by simp [hF]
  set D : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.id ℝ _ +
      (fderiv ℝ g z₀ - ContinuousLinearMap.proj i₀).smulRight e₀ with hD
  have hFD : HasFDerivAt F D z₀ := by
    have hgd : HasFDerivAt g (fderiv ℝ g z₀) z₀ :=
      ((hgs.contDiffAt (hφt.mem_nhds hz₀t)).differentiableAt (by simp)).hasFDerivAt
    exact ((hasFDerivAt_id (𝕜 := ℝ) z₀).sub_const z₀).add
      (((hgd.sub_const (g z₀)).sub ((hasFDerivAt_apply i₀ z₀).sub_const (z₀ i₀))).smul_const e₀)
  have hDinj : Function.Injective D := by
    refine (injective_iff_map_eq_zero D).mpr ?_
    intro v hv
    have hv' : v + (fderiv ℝ g z₀ v - v i₀) • e₀ = 0 := by simpa [hD] using hv
    have hoff : ∀ j, j ≠ i₀ → v j = 0 := by
      intro j hj
      have := congrFun hv' j
      simpa [he₀, hj] using this
    have hvi : fderiv ℝ g z₀ v = 0 := by
      have := congrFun hv' i₀
      simpa [he₀] using this
    have hveq : v = v i₀ • e₀ := by
      funext j
      by_cases hj : j = i₀
      · subst hj; simp [he₀]
      · simp [he₀, hj, hoff j hj]
    have : v i₀ * fderiv ℝ g z₀ e₀ = 0 := by
      rw [← smul_eq_mul, ← map_smul, ← hveq, hvi]
    have hvi0 : v i₀ = 0 := (mul_eq_zero.mp this).resolve_right hi₀
    rw [hveq, hvi0, zero_smul]
  have hDsurj : Function.Surjective D :=
    (LinearMap.injective_iff_surjective (f := (D : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))).mp hDinj
  set E₀ : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
    (LinearEquiv.ofBijective (D : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
      ⟨hDinj, hDsurj⟩).toContinuousLinearEquiv with hE₀
  have hE₀D : (E₀ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) = D := by
    ext v; rfl
  have hstrict : HasStrictFDerivAt F (E₀ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) z₀ := by
    have h1 := (hFs.contDiffAt (hφt.mem_nhds hz₀t)).hasStrictFDerivAt (by simp)
    rwa [hFD.fderiv, ← hE₀D] at h1
  set U : Set (Fin n → ℝ) := φ.target ∩ (fderiv ℝ F) ⁻¹'
    Set.range (ContinuousLinearEquiv.toContinuousLinearMap :
      ((Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) with hU
  have hUo : IsOpen U :=
    (hFs.continuousOn_fderiv_of_isOpen hφt (by simp)).isOpen_inter_preimage hφt
      ContinuousLinearEquiv.isOpen
  have hz₀U : z₀ ∈ U := ⟨hz₀t, E₀, by rw [hFD.fderiv, ← hE₀D]⟩
  set F₀ := hstrict.toOpenPartialHomeomorph F with hF₀
  set F' := F₀.restrOpen U hUo with hF'
  have hF'coe : (F' : (Fin n → ℝ) → (Fin n → ℝ)) = F := by
    rw [hF', OpenPartialHomeomorph.coe_restrOpen, hF₀,
      HasStrictFDerivAt.toOpenPartialHomeomorph_coe]
  have hF'src : F'.source = F₀.source ∩ U := OpenPartialHomeomorph.restrOpen_source _ _ _
  have hF'U : F'.source ⊆ U := by rw [hF'src]; exact inter_subset_right
  have hz₀F' : z₀ ∈ F'.source := by
    rw [hF'src]; exact ⟨hstrict.mem_toOpenPartialHomeomorph_source, hz₀U⟩
  have hF'z : ∀ z, F' z = F z := fun z => by rw [hF'coe]
  have h0T : (0 : Fin n → ℝ) ∈ F'.target := by
    rw [← hFz₀, ← hF'z]; exact F'.map_source hz₀F'
  have hF'symm0 : F'.symm 0 = z₀ := by
    rw [← hFz₀, ← hF'z]; exact F'.left_inv hz₀F'
  have hF'symm : ContDiffOn ℝ ∞ F'.symm F'.target := by
    intro y hy
    have hzs : F'.symm y ∈ F'.source := F'.map_target hy
    obtain ⟨Ez, hEz⟩ := (hF'U hzs).2
    have hzt : F'.symm y ∈ φ.target := (hF'U hzs).1
    have hcd : ContDiffAt ℝ ∞ F (F'.symm y) := hFs.contDiffAt (hφt.mem_nhds hzt)
    have hder : HasFDerivAt F (Ez : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (F'.symm y) := by
      rw [hEz]; exact (hcd.differentiableAt (by simp)).hasFDerivAt
    rw [← hF'coe] at hder hcd
    exact (F'.contDiffAt_symm hy hder hcd).contDiffWithinAt
  set Ψ : (Fin n → ℝ) → M := φ.symm ∘ F'.symm with hΨ
  set Φ : M → (Fin n → ℝ) := F ∘ φ with hΦ
  set T : Set M := φ.source ∩ φ ⁻¹' F'.source with hT
  have hTo : IsOpen T := isOpen_extChartAt_preimage' x₀ F'.open_source
  have hΨS : MapsTo Ψ F'.target T := by
    intro y hy
    have hzs : F'.symm y ∈ F'.source := F'.map_target hy
    have hzt : F'.symm y ∈ φ.target := (hF'U hzs).1
    refine ⟨φ.map_target hzt, ?_⟩
    change φ (φ.symm (F'.symm y)) ∈ F'.source
    rw [φ.right_inv hzt]; exact hzs
  have hΦT : MapsTo Φ T F'.target := by
    intro x hx
    change F (φ x) ∈ F'.target
    rw [← hF'z]; exact F'.map_source hx.2
  have hΦΨ : ∀ y ∈ F'.target, Φ (Ψ y) = y := by
    intro y hy
    have hzs : F'.symm y ∈ F'.source := F'.map_target hy
    have hzt : F'.symm y ∈ φ.target := (hF'U hzs).1
    change F (φ (φ.symm (F'.symm y))) = y
    rw [φ.right_inv hzt, ← hF'z]; exact F'.right_inv hy
  have hΨΦ : ∀ x ∈ T, Ψ (Φ x) = x := by
    intro x hx
    change φ.symm (F'.symm (F (φ x))) = x
    rw [← hF'z, F'.left_inv hx.2]; exact φ.left_inv hx.1
  have hΨs : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I ∞ Ψ F'.target := by
    refine (contMDiffOn_extChartAt_symm x₀).comp
      (contMDiffOn_iff_contDiffOn.mpr hF'symm) ?_
    intro y hy
    exact (hF'U (F'.map_target hy)).1
  have hΦs : ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ Φ T := by
    refine (contMDiffOn_iff_contDiffOn.mpr hFs).comp
      (contMDiffOn_extChartAt.mono ?_) ?_
    · intro x hx; rw [← extChartAt_source I]; exact hx.1
    · intro x hx; exact (hF'U hx.2).1
  obtain ⟨ψ, hψS, hψT, hψ, hψsymm, hψs, hψss⟩ :=
    exists_openPartialHomeomorph_of_inverse F'.open_target hTo hΨS hΦT hΦΨ hΨΦ hΨs hΦs
  obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.mp F'.open_target 0 h0T
  refine ⟨ψ, i₀, r, hr, hψS ▸ hrb, ?_, hψs, hψss, ?_⟩
  · rw [hψ 0 h0T]
    change φ.symm (F'.symm 0) = x₀
    rw [hF'symm0, hφz₀]
  · intro y hy
    rw [hψS] at hy
    rw [hψ y hy]
    have hzs : F'.symm y ∈ F'.source := F'.map_target hy
    have hy' : F (F'.symm y) = y := by rw [← hF'z]; exact F'.right_inv hy
    have h1 := hFi₀ (F'.symm y)
    rw [hy'] at h1
    change f (φ.symm (F'.symm y)) = f x₀ + y i₀
    have h2 : g (F'.symm y) = f (φ.symm (F'.symm y)) := rfl
    have h3 : g z₀ = f x₀ := by
      change f (φ.symm z₀) = f x₀
      rw [hφz₀]
    linarith

private theorem exists_periodic_closed_nhds {P U : Set (ℝ × ℝ)} (hP : IsClosed P) (hU : IsOpen U)
    (hPU : P ⊆ U) (hPper : ∀ θ s, (θ, s) ∈ P ↔ (θ + 1, s) ∈ P)
    (hUper : ∀ θ s, (θ, s) ∈ U ↔ (θ + 1, s) ∈ U) :
    ∃ Q : Set (ℝ × ℝ), IsClosed Q ∧ (∀ θ s, (θ, s) ∈ Q ↔ (θ + 1, s) ∈ Q) ∧ Q ⊆ U ∧
      Q ⊆ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 2 ∧
      P ∩ (univ : Set ℝ) ×ˢ Icc (-(1 / 2) : ℝ) (3 / 2) ⊆ interior Q ∧
      IsCompact (Q ∩ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
  have hint : ∀ A : Set (ℝ × ℝ), (∀ θ s, (θ, s) ∈ A ↔ (θ + 1, s) ∈ A) →
      ∀ k : ℤ, ∀ θ s, (θ, s) ∈ A ↔ (θ + (k : ℝ), s) ∈ A := by
    intro A hA k
    induction k using Int.induction_on with
    | zero => intro θ s; simp
    | succ i ih =>
      intro θ s
      have he : θ + ((i : ℤ) : ℝ) + 1 = θ + (((i : ℤ) + 1 : ℤ) : ℝ) := by push_cast; ring
      rw [ih θ s, hA (θ + ((i : ℤ) : ℝ)) s, he]
    | pred i ih =>
      intro θ s
      have he : θ + ((-(i : ℤ) - 1 : ℤ) : ℝ) + 1 = θ + ((-(i : ℤ) : ℤ) : ℝ) := by push_cast; ring
      rw [ih θ s, ← he, ← hA (θ + ((-(i : ℤ) - 1 : ℤ) : ℝ)) s]
  set P₀ : Set (ℝ × ℝ) := P ∩ (univ : Set ℝ) ×ˢ Icc (-(1 / 2) : ℝ) (3 / 2) with hP₀
  set K : Set (ℝ × ℝ) := P ∩ Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (3 / 2) with hK
  have hKc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_left hP
  have hKU : K ⊆ U := fun z hz => hPU hz.1
  obtain ⟨δ, hδ, hδU⟩ := hKc.exists_cthickening_subset_open hU hKU
  have hP₀per : ∀ θ s, (θ, s) ∈ P₀ ↔ (θ + 1, s) ∈ P₀ := by
    intro θ s
    simp only [hP₀, mem_inter_iff, mem_prod, mem_univ, true_and]
    rw [hPper θ s]
  have himg : (fun x : ℝ × ℝ => x + ((1 : ℝ), (0 : ℝ))) '' P₀ = P₀ := by
    ext ⟨a, b⟩
    constructor
    · rintro ⟨⟨c, d⟩, h, hcd⟩
      simp only [Prod.mk_add_mk, add_zero, Prod.mk.injEq] at hcd
      obtain ⟨rfl, rfl⟩ := hcd
      exact (hP₀per c d).1 h
    · intro h
      refine ⟨(a - 1, b), ?_, ?_⟩
      · rw [hP₀per (a - 1) b, sub_add_cancel]; exact h
      · simp
  have hcper : ∀ θ s, (θ, s) ∈ Metric.cthickening (δ / 2) P₀ ↔
      (θ + 1, s) ∈ Metric.cthickening (δ / 2) P₀ := by
    intro θ s
    have hiso : Isometry (fun x : ℝ × ℝ => x + ((1 : ℝ), (0 : ℝ))) :=
      isometry_add_right _
    have h1 := Metric.infEDist_image (x := (θ, s)) (t := P₀) hiso
    rw [himg] at h1
    simp only [Prod.mk_add_mk, add_zero] at h1
    rw [Metric.mem_cthickening_iff, Metric.mem_cthickening_iff, h1]
  refine ⟨Metric.cthickening (δ / 2) P₀ ∩ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 2,
    Metric.isClosed_cthickening.inter (isClosed_univ.prod isClosed_Icc), ?_, ?_, ?_, ?_, ?_⟩
  · intro θ s
    simp only [mem_inter_iff, mem_prod, mem_univ, true_and]
    rw [hcper θ s]
  · rintro ⟨z1, z2⟩ ⟨hz, -⟩
    have hz' := Metric.cthickening_subset_thickening' hδ (half_lt_self hδ) P₀ hz
    obtain ⟨⟨θ, s⟩, hp, hd⟩ := Metric.mem_thickening_iff.1 hz'
    have hpP : (θ - (⌊θ⌋ : ℝ), s) ∈ P := by
      rw [hint P hPper ⌊θ⌋ (θ - (⌊θ⌋ : ℝ)) s, sub_add_cancel]; exact hp.1
    have hpK : (θ - (⌊θ⌋ : ℝ), s) ∈ K := by
      refine ⟨hpP, ⟨?_, ?_⟩, hp.2.2⟩
      · linarith [Int.floor_le θ]
      · linarith [Int.lt_floor_add_one θ]
    have hdist : dist (z1 - (⌊θ⌋ : ℝ), z2) (θ - (⌊θ⌋ : ℝ), s) ≤ δ := by
      rw [Prod.dist_eq, dist_sub_right]
      rw [Prod.dist_eq] at hd
      exact hd.le
    have hzU : (z1 - (⌊θ⌋ : ℝ), z2) ∈ U :=
      hδU (Metric.mem_cthickening_of_dist_le _ _ _ _ hpK hdist)
    rw [hint U hUper ⌊θ⌋ (z1 - (⌊θ⌋ : ℝ)) z2, sub_add_cancel] at hzU
    exact hzU
  · exact inter_subset_right
  · intro p hp
    rw [mem_interior]
    refine ⟨Metric.ball p (δ / 2) ∩ (univ : Set ℝ) ×ˢ Ioo (-1 : ℝ) 2, ?_,
      Metric.isOpen_ball.inter (isOpen_univ.prod isOpen_Ioo), ?_⟩
    · rintro x ⟨hx1, hx2⟩
      refine ⟨Metric.mem_cthickening_of_dist_le x p _ _ hp (Metric.mem_ball.1 hx1).le, ?_⟩
      exact ⟨mem_univ _, Ioo_subset_Icc_self hx2.2⟩
    · refine ⟨Metric.mem_ball_self (half_pos hδ), mem_univ _, ?_, ?_⟩
      · linarith [hp.2.2.1]
      · linarith [hp.2.2.2]
  · refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := (-1 : ℝ)) (b := 2))).of_isClosed_subset
      ((Metric.isClosed_cthickening.inter (isClosed_univ.prod isClosed_Icc)).inter
        (isClosed_Icc.prod isClosed_univ)) ?_
    rintro ⟨a, b⟩ ⟨⟨-, -, hb⟩, ha, -⟩
    exact ⟨ha, hb⟩

private theorem eventually_locallyInjective {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {Hf : ℝ × ℝ → P → M}
    (hH : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × P) I ∞ (fun q : (ℝ × ℝ) × P => Hf q.1 q.2))
    (hper : ∀ θ s w, Hf (θ + 1, s) w = Hf (θ, s) w) {Q : Set (ℝ × ℝ)}
    (hQper : ∀ θ s, (θ, s) ∈ Q ↔ (θ + 1, s) ∈ Q)
    (hQb : IsCompact (Q ∩ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
    (himm : ∀ z ∈ Q, mfderiv 𝓘(ℝ, ℝ) I (fun θ => Hf (θ, z.2) 0) z.1 (1 : ℝ) ≠ 0) :
    ∃ r > 0, ∃ δ > 0, ∀ w : P, ‖w‖ < r → ∀ z ∈ Q,
      mfderiv 𝓘(ℝ, ℝ) I (fun θ => Hf (θ, z.2) w) z.1 (1 : ℝ) ≠ 0 ∧
      ∀ θ', |θ' - z.1| < δ → Hf (θ', z.2) w = Hf z w → θ' = z.1 := by
  classical
  have _hB : I.Boundaryless := inferInstance
  have _hT : T2Space M := inferInstance
  have hgd : ∀ (s : ℝ) (w : P) (θ : ℝ),
      MDifferentiableAt 𝓘(ℝ, ℝ) I (fun θ => Hf (θ, s) w) θ := by
    intro s w θ
    have h1 : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × P) I (fun q : (ℝ × ℝ) × P => Hf q.1 q.2)
        ((θ, s), w) := (hH.mdifferentiable (by simp)) _
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, (ℝ × ℝ) × P)
        (fun θ : ℝ => (((θ, s), w) : (ℝ × ℝ) × P)) θ :=
      mdifferentiableAt_iff_differentiableAt.2 (by fun_prop)
    exact h1.comp θ h2
  have hper' : ∀ (θ s : ℝ) (w : P) (m : ℤ), Hf (θ - m, s) w = Hf (θ, s) w := by
    intro θ s w m
    have hp : Function.Periodic (fun θ : ℝ => Hf (θ, s) w) 1 := fun θ => hper θ s w
    simpa using hp.sub_int_mul_eq (x := θ) m
  have hQper' : ∀ (θ s : ℝ) (m : ℤ), (θ - m, s) ∈ Q ↔ (θ, s) ∈ Q := by
    intro θ s m
    have hp : Function.Periodic (fun θ : ℝ => (θ, s) ∈ Q) 1 :=
      fun θ => propext (hQper θ s).symm
    exact Iff.of_eq (by simpa using hp.sub_int_mul_eq (x := θ) m)
  let Good : (P × ℝ) → (ℝ × ℝ) → Prop := fun y z =>
    0 < y.2 → (mfderiv 𝓘(ℝ, ℝ) I (fun θ => Hf (θ, z.2) y.1) z.1 (1 : ℝ) ≠ 0 ∧
      ∀ θ', |θ' - z.1| < y.2 → Hf (θ', z.2) y.1 = Hf z y.1 → θ' = z.1)
  have hloc : ∀ z₀ ∈ Q ∩ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ∀ᶠ p : (P × ℝ) × (ℝ × ℝ) in 𝓝 ((0, 0), z₀), Good p.1 p.2 := by
    intro z₀ hz₀
    have hz₀Q : z₀ ∈ Q := hz₀.1
    set F : (ℝ × ℝ) × P → M := fun q => Hf q.1 q.2 with hFdef
    set q₀ : (ℝ × ℝ) × P := (z₀, 0) with hq₀
    set x₀ : M := F q₀ with hx₀
    have hFc : Continuous F := hH.continuous
    set V : Set ((ℝ × ℝ) × P) := F ⁻¹' (chartAt H x₀).source with hV
    have hVo : IsOpen V := (chartAt H x₀).open_source.preimage hFc
    have hq₀V : q₀ ∈ V := mem_chart_source H x₀
    set G : (ℝ × ℝ) × P → (Fin n → ℝ) := fun q => extChartAt I x₀ (F q) with hGdef
    have hG : ContDiffOn ℝ ∞ G V := by
      have := (contMDiffOn_extChartAt (I := I) (n := ∞) (x := x₀)).comp hH.contMDiffOn
        (fun q hq => hq)
      exact this.contDiffOn
    set D := fderiv ℝ G with hD
    have hDc : ContinuousOn D V := hG.continuousOn_fderiv_of_isOpen hVo (by simp)
    have hGd : ∀ q ∈ V, HasFDerivAt G (D q) q := fun q hq =>
      ((hG.differentiableOn (by simp)).differentiableAt (hVo.mem_nhds hq)).hasFDerivAt
    set e : (ℝ × ℝ) × P := ((1, 0), 0) with he
    have hθ : ∀ q ∈ V, HasDerivAt (fun θ : ℝ => G ((θ, q.1.2), q.2)) (D q e) q.1.1 := by
      intro q hq
      have hl : HasDerivAt (fun θ : ℝ => (((θ, q.1.2), q.2) : (ℝ × ℝ) × P)) e q.1.1 :=
        ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _)).prodMk (hasDerivAt_const _ _)
      exact (hGd q hq).comp_hasDerivAt q.1.1 hl
    have hu₀ : D q₀ e ≠ 0 := by
      intro h0
      apply himm z₀ hz₀Q
      have h1 := (hgd z₀.2 0 z₀.1).hasMFDerivAt
      have h2 := h1.2
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
        PartialEquiv.refl_coe, CompTriple.comp_eq, modelWithCornersSelf_coe, range_id,
        hasFDerivWithinAt_univ, id] at h2
      have h4 := (hθ q₀ hq₀V).hasFDerivAt
      have h5 := h2.unique h4
      have h6 : (ContinuousLinearMap.toSpanSingleton ℝ (D q₀ e)) (1 : ℝ) = D q₀ e := by
        simp
      rw [← h5] at h6
      exact h6.trans h0
    obtain ⟨i, hi⟩ : ∃ i, D q₀ e i ≠ 0 := Function.ne_iff.1 hu₀
    have hkc : ContinuousAt (fun q => D q e i * D q₀ e i) q₀ := by
      have hDq : ContinuousAt D q₀ := hDc.continuousAt (hVo.mem_nhds hq₀V)
      have hDe : ContinuousAt (fun q => D q e) q₀ := hDq.clm_apply continuousAt_const
      exact ((continuous_apply i).continuousAt.comp hDe).mul continuousAt_const
    have hkpos : ∀ᶠ q in 𝓝 q₀, 0 < D q e i * D q₀ e i :=
      hkc.eventually (lt_mem_nhds (mul_self_pos.2 hi))
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 (hkpos.and (hVo.mem_nhds hq₀V))
    have hballmem : ∀ (t s : ℝ) (w : P), |t - z₀.1| < ε → |s - z₀.2| < ε → ‖w‖ < ε →
        (((t, s), w) : (ℝ × ℝ) × P) ∈ Metric.ball q₀ ε := by
      intro t s w h1 h2 h3
      rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
      simp only [hq₀, Real.dist_eq, dist_zero_right]
      exact max_lt (max_lt h1 h2) h3
    rw [Metric.eventually_nhds_iff]
    refine ⟨ε / 2, by positivity, ?_⟩
    rintro ⟨⟨w, δ⟩, ⟨t, s⟩⟩ hp hδ
    have hp' : max (max ‖w‖ |δ|) (max |t - z₀.1| |s - z₀.2|) < ε / 2 := by
      simpa [Prod.dist_eq, Real.dist_eq] using hp
    simp only [max_lt_iff] at hp'
    obtain ⟨⟨hw, hδ'⟩, ht, hs⟩ := hp'
    simp only at hδ ⊢
    have hmono : StrictMonoOn (fun θ => G ((θ, s), w) i * D q₀ e i) (Metric.ball z₀.1 ε) := by
      have hmem : ∀ θ ∈ Metric.ball z₀.1 ε, (((θ, s), w) : (ℝ × ℝ) × P) ∈
          {x | 0 < D x e i * D q₀ e i} ∩ V := by
        intro θ hθb
        rw [Metric.mem_ball, Real.dist_eq] at hθb
        exact hεs (hballmem θ s w hθb (by linarith) (by linarith))
      apply strictMonoOn_of_deriv_pos (convex_ball _ _)
      · intro θ hθb
        exact ((hasDerivAt_pi.1 (hθ _ (hmem θ hθb).2) i).mul_const _).continuousAt.continuousWithinAt
      · intro θ hθb
        rw [Metric.isOpen_ball.interior_eq] at hθb
        rw [((hasDerivAt_pi.1 (hθ _ (hmem θ hθb).2) i).mul_const _).deriv]
        exact (hmem θ hθb).1
    refine ⟨?_, ?_⟩
    · have hq : (((t, s), w) : (ℝ × ℝ) × P) ∈ Metric.ball q₀ ε :=
        hballmem t s w (by linarith) (by linarith) (by linarith)
      obtain ⟨hk, hqV⟩ := hεs hq
      intro h0
      have hφ : MDifferentiableAt I 𝓘(ℝ, Fin n → ℝ) (extChartAt I x₀) (Hf (t, s) w) :=
        mdifferentiableAt_extChartAt hqV
      have hc := mfderiv_comp t hφ (hgd s w t)
      have hcf : fderiv ℝ (⇑(extChartAt I x₀) ∘ fun θ => Hf (θ, s) w) t =
          (mfderiv I 𝓘(ℝ, Fin n → ℝ) (extChartAt I x₀) (Hf (t, s) w)).comp
            (mfderiv 𝓘(ℝ, ℝ) I (fun θ => Hf (θ, s) w) t) := by
        rw [mfderiv_eq_fderiv] at hc
        apply ContinuousLinearMap.ext
        intro v
        exact DFunLike.congr_fun hc v
      have h4 := (hθ ((t, s), w) hqV).hasFDerivAt
      have h5 : fderiv ℝ (⇑(extChartAt I x₀) ∘ fun θ => Hf (θ, s) w) t =
          ContinuousLinearMap.toSpanSingleton ℝ (D ((t, s), w) e) := h4.fderiv
      have h7 : (ContinuousLinearMap.toSpanSingleton ℝ (D ((t, s), w) e)) (1 : ℝ) =
          D ((t, s), w) e := by simp
      rw [← h5, hcf] at h7
      have h8 : D ((t, s), w) e = 0 := by
        rw [← h7]
        change (mfderiv I 𝓘(ℝ, Fin n → ℝ) (extChartAt I x₀) (Hf (t, s) w))
          ((mfderiv 𝓘(ℝ, ℝ) I (fun θ => Hf (θ, s) w) t) (1 : ℝ)) = 0
        rw [h0, map_zero]
      simp only [h8] at hk
      simp at hk
    · intro θ' hθ'lt heq
      have hθ'b : θ' ∈ Metric.ball z₀.1 ε := by
        rw [Metric.mem_ball, Real.dist_eq]
        rw [abs_lt] at hθ'lt ht hδ' ⊢
        constructor <;> linarith
      have htb : t ∈ Metric.ball z₀.1 ε := by
        rw [Metric.mem_ball, Real.dist_eq]
        linarith
      apply hmono.injOn hθ'b htb
      change extChartAt I x₀ (Hf (θ', s) w) i * D q₀ e i =
        extChartAt I x₀ (Hf (t, s) w) i * D q₀ e i
      rw [heq]
  have hunif := hQb.eventually_forall_of_forall_eventually hloc
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hunif
  refine ⟨ε / 2, by positivity, ε / 2, by positivity, ?_⟩
  intro w hw z hz
  have hy : dist ((w, ε / 2) : P × ℝ) 0 < ε := by
    rw [Prod.dist_eq]
    simp only [Prod.fst_zero, Prod.snd_zero, dist_zero_right]
    rw [Real.norm_of_nonneg (by positivity)]
    exact max_lt (by linarith) (by linarith)
  set k : ℤ := ⌊z.1⌋ with hk
  have hz' : ((z.1 - k, z.2) : ℝ × ℝ) ∈ Q ∩ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
    refine ⟨(hQper' z.1 z.2 k).2 hz, ?_, trivial⟩
    rw [hk, Int.self_sub_floor]
    exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  obtain ⟨ha, hb⟩ := hball hy _ hz' (by positivity)
  simp only at ha hb
  refine ⟨?_, ?_⟩
  · have hfun : (fun θ => Hf (θ, z.2) w) = (fun θ => Hf (θ, z.2) w) ∘ (fun θ : ℝ => θ - k) := by
      funext θ
      simp only [Function.comp_apply]
      exact (hper' θ z.2 w k).symm
    have h1 := (hgd z.2 w (z.1 - k)).hasMFDerivAt
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun θ : ℝ => θ - k) z.1
        (ContinuousLinearMap.id ℝ ℝ) :=
      hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id _).sub_const _)
    have h3 := h1.comp z.1 h2
    rw [← hfun] at h3
    rw [h3.mfderiv]
    exact ha
  · intro θ' hθ' heq
    have := hb (θ' - k) (by rw [show θ' - k - (z.1 - k) = θ' - z.1 by ring]; exact hθ') (by
      rw [hper', hper']
      exact heq)
    linarith

private theorem eventually_isEmbeddedOn {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {Hf : ℝ × ℝ → P → M}
    (hH : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × P) I ∞ (fun q : (ℝ × ℝ) × P => Hf q.1 q.2))
    (hper : ∀ θ s w, Hf (θ + 1, s) w = Hf (θ, s) w) {Q : Set (ℝ × ℝ)} (hQ : IsClosed Q)
    (hQper : ∀ θ s, (θ, s) ∈ Q ↔ (θ + 1, s) ∈ Q)
    (hQb : IsCompact (Q ∩ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
    (hemb : isEmbeddedOn I (fun θ s => Hf (θ, s) 0) Q) :
    ∀ᶠ w in 𝓝 (0 : P), isEmbeddedOn I (fun θ s => Hf (θ, s) w) Q := by
  obtain ⟨r, hr, δ, hδ, hloc⟩ := eventually_locallyInjective hH hper hQper hQb hemb.1
  have hcont : Continuous (fun q : (ℝ × ℝ) × P => Hf q.1 q.2) := hH.continuous
  have hQk : ∀ (k : ℤ) (θ s : ℝ), ((θ + k, s) ∈ Q ↔ (θ, s) ∈ Q) := by
    intro k
    induction k using Int.induction_on with
    | zero => intro θ s; simp
    | succ i ih =>
      intro θ s
      rw [show θ + (((i : ℤ) + 1 : ℤ) : ℝ) = (θ + ((i : ℤ) : ℝ)) + 1 by push_cast; ring,
        ← hQper, ih]
    | pred i ih =>
      intro θ s
      rw [hQper, show θ + ((-(i : ℤ) - 1 : ℤ) : ℝ) + 1 = θ + ((-(i : ℤ) : ℤ) : ℝ) by
        push_cast; ring, ih]
  have hHk : ∀ (k : ℤ) (θ s : ℝ) (w : P), Hf (θ + k, s) w = Hf (θ, s) w := by
    intro k
    induction k using Int.induction_on with
    | zero => intro θ s w; simp
    | succ i ih =>
      intro θ s w
      rw [show θ + (((i : ℤ) + 1 : ℤ) : ℝ) = (θ + ((i : ℤ) : ℝ)) + 1 by push_cast; ring,
        hper, ih]
    | pred i ih =>
      intro θ s w
      rw [← hper, show θ + ((-(i : ℤ) - 1 : ℤ) : ℝ) + 1 = θ + ((-(i : ℤ) : ℤ) : ℝ) by
        push_cast; ring, ih]
  set K : Set ((ℝ × ℝ) × ℝ) :=
    ((Q ∩ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ Icc δ (1 - δ)) ∩
      {y | (y.1.1 + y.2, y.1.2) ∈ Q} with hKdef
  have hKc : IsCompact K := by
    refine (hQb.prod isCompact_Icc).inter_right ?_
    exact hQ.preimage (by fun_prop)
  have hev : ∀ᶠ w in 𝓝 (0 : P), ∀ y ∈ K, Hf y.1 w ≠ Hf (y.1.1 + y.2, y.1.2) w := by
    apply hKc.eventually_forall_of_forall_eventually
    intro y hy
    have hopen : IsOpen {z : P × ((ℝ × ℝ) × ℝ) |
        Hf z.2.1 z.1 ≠ Hf (z.2.1.1 + z.2.2, z.2.1.2) z.1} :=
      isOpen_ne_fun
        (hcont.comp (f := fun z : P × ((ℝ × ℝ) × ℝ) => (z.2.1, z.1)) (by fun_prop))
        (hcont.comp (f := fun z : P × ((ℝ × ℝ) × ℝ) => ((z.2.1.1 + z.2.2, z.2.1.2), z.1))
          (by fun_prop))
    apply hopen.mem_nhds
    intro heq
    obtain ⟨k, hk⟩ := hemb.2 y.1.1 (y.1.1 + y.2) y.1.2 hy.1.1.1 hy.2 heq
    have hy2 := hy.1.2
    have h1 : (0 : ℝ) < k := by rw [mem_Icc] at hy2; linarith
    have h2 : (k : ℝ) < 1 := by rw [mem_Icc] at hy2; linarith
    have h1' : (0 : ℤ) < k := by exact_mod_cast h1
    have h2' : k < 1 := by exact_mod_cast h2
    omega
  filter_upwards [hev, Metric.ball_mem_nhds (0 : P) hr] with w hw hwr
  have hwr' : ‖w‖ < r := by simpa using hwr
  refine ⟨fun z hz => (hloc w hwr' z hz).1, ?_⟩
  intro θ θ' s hθ hθ' heq
  by_contra hne
  push Not at hne
  set d := Int.fract (θ' - θ) with hd
  set θ₀ := Int.fract θ with hθ₀def
  have hθeq : θ = θ₀ + ((⌊θ⌋ : ℤ) : ℝ) := by rw [hθ₀def, Int.fract]; ring
  have hθ'eq : θ' = (θ₀ + d) + ((⌊θ⌋ + ⌊θ' - θ⌋ : ℤ) : ℝ) := by
    rw [hθ₀def, hd, Int.fract, Int.fract]; push_cast; ring
  have hQ₀ : (θ₀, s) ∈ Q := by rw [← hQk ⌊θ⌋, ← hθeq]; exact hθ
  have hQ₀' : (θ₀ + d, s) ∈ Q := by rw [← hQk (⌊θ⌋ + ⌊θ' - θ⌋), ← hθ'eq]; exact hθ'
  have heq₀ : Hf (θ₀, s) w = Hf (θ₀ + d, s) w := by
    have e1 := hHk ⌊θ⌋ θ₀ s w
    have e2 := hHk (⌊θ⌋ + ⌊θ' - θ⌋) (θ₀ + d) s w
    rw [← hθeq] at e1
    rw [← hθ'eq] at e2
    rw [← e1, ← e2]; exact heq
  have hd0 : 0 ≤ d := Int.fract_nonneg _
  have hd1 : d < 1 := Int.fract_lt_one _
  have hθ₀0 : 0 ≤ θ₀ := Int.fract_nonneg _
  have hθ₀1 : θ₀ < 1 := Int.fract_lt_one _
  have hdne : d ≠ 0 := by
    intro hd0'
    apply hne ⌊θ' - θ⌋
    have : θ' - θ - ⌊θ' - θ⌋ = 0 := by rw [← Int.fract]; exact hd0'
    linarith
  by_cases hsmall : d < δ
  · have := (hloc w hwr' (θ₀, s) hQ₀).2 (θ₀ + d)
      (by simp only; rw [add_sub_cancel_left, abs_of_nonneg hd0]; exact hsmall) heq₀.symm
    exact hdne (by simpa using this)
  by_cases hbig : 1 - δ < d
  · have e1 : Hf (θ₀ + 1, s) w = Hf (θ₀ + d, s) w := by rw [hper]; exact heq₀
    have := (hloc w hwr' (θ₀ + d, s) hQ₀').2 (θ₀ + 1)
      (by simp only; rw [abs_lt]; constructor <;> linarith) e1
    have : d = 1 := by linarith
    linarith
  push Not at hsmall hbig
  apply hw ((θ₀, s), d) ⟨⟨⟨hQ₀, ⟨hθ₀0, hθ₀1.le⟩, mem_univ _⟩, ⟨hsmall, hbig⟩⟩, hQ₀'⟩
  exact heq₀

private theorem exists_level_perturbation_family (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {c : ℝ}
    {h : ℝ → ℝ → M} (hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (uncurry h))
    (hper : ∀ θ s, h (θ + 1) s = h θ s) (hlev : ∀ θ s, f (h θ s) = c)
    (ψ : OpenPartialHomeomorph (Fin n → ℝ) M) (i₀ : Fin n)
    (hψ : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I ∞ ψ ψ.source)
    (hψs : ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ ψ.symm ψ.target)
    (hψf : ∀ y ∈ ψ.source, f (ψ y) = c + y i₀)
    {C N : Set (ℝ × ℝ)} (hC : IsCompact C) (hN : IsOpen N) (hCN : C ⊆ N)
    (hNc : IsCompact (closure N))
    (hNθ : ∀ z ∈ closure N, ∀ z' ∈ closure N, |z.1 - z'.1| < 1 / 2)
    (hNψ : ∀ z ∈ closure N, h z.1 z.2 ∈ ψ.target)
    {𝒪 : Set ((ℝ × ℝ) × M)} (h𝒪 : IsOpen 𝒪)
    (h𝒪per : ∀ z y, (z, y) ∈ 𝒪 ↔ (z + ((1 : ℝ), (0 : ℝ)), y) ∈ 𝒪)
    (hgraph : ∀ z : ℝ × ℝ, (z, h z.1 z.2) ∈ 𝒪) :
    ∃ (Hf : ℝ × ℝ → (Fin n → ℝ) × (Fin n → ℝ) → M) (β τ : ℝ × ℝ → ℝ) (A : Set (ℝ × ℝ))
      (r : ℝ), 0 < r ∧
      ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ))) I ∞
        (fun q : (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) => Hf q.1 q.2) ∧
      (∀ θ s w, Hf (θ + 1, s) w = Hf (θ, s) w) ∧ (∀ z, Hf z 0 = h z.1 z.2) ∧
      (∀ z w, f (Hf z w) = c) ∧
      (∀ z w, (∀ k : ℤ, z + ((k : ℝ), (0 : ℝ)) ∉ N) → Hf z w = h z.1 z.2) ∧
      (∀ w : (Fin n → ℝ) × (Fin n → ℝ), ‖w‖ < r → ∀ z, (z, Hf z w) ∈ 𝒪) ∧
      (∀ w : (Fin n → ℝ) × (Fin n → ℝ), ‖w‖ < r → ∀ z, h z.1 z.2 ∈ ψ.target →
        Hf z w ∈ ψ.target ∧
        ψ.symm (Hf z w) = ψ.symm (h z.1 z.2) +
          β z • ((w.1 - w.1 i₀ • Pi.single i₀ (1 : ℝ)) +
            τ z • (w.2 - w.2 i₀ • Pi.single i₀ (1 : ℝ)))) ∧
      ContDiff ℝ ∞ β ∧ ContDiff ℝ ∞ τ ∧
      IsOpen A ∧ C ⊆ A ∧ A ⊆ N ∧ EqOn β 1 A ∧
      (∀ z ∈ A, deriv (fun θ => τ (θ, z.2)) z.1 ≠ 0) ∧
      (∀ z ∈ A, ∀ z' : ℝ × ℝ, β z' = 1 → τ z' = τ z → ∃ k : ℤ, z'.1 = z.1 + k) := by
  classical
  have _hf := hf
  have _i₁ : IsManifold I ∞ M := inferInstance
  have _i₂ : T2Space M := inferInstance
  have _i₃ : I.Boundaryless := inferInstance
  have hshift : ∀ P : ℝ × ℝ → Prop, (∀ z, P z ↔ P (z + ((1 : ℝ), (0 : ℝ)))) →
      ∀ (k : ℤ) (z : ℝ × ℝ), P z ↔ P (z + ((k : ℝ), (0 : ℝ))) := by
    intro P hP k
    induction k using Int.induction_on with
    | zero => intro z; rw [Int.cast_zero, Prod.mk_zero_zero, add_zero]
    | succ i ih =>
      intro z
      rw [ih z, hP]
      have e : z + (((i : ℤ) : ℝ), (0 : ℝ)) + ((1 : ℝ), (0 : ℝ)) =
          z + ((((i : ℤ) + 1 : ℤ) : ℝ), (0 : ℝ)) := by
        ext <;> simp [add_assoc]
      rw [e]
    | pred i ih =>
      intro z
      rw [ih z, hP (z + (((-(i : ℤ) - 1 : ℤ) : ℝ), (0 : ℝ)))]
      have e : z + (((-(i : ℤ) - 1 : ℤ) : ℝ), (0 : ℝ)) + ((1 : ℝ), (0 : ℝ)) =
          z + (((-(i : ℤ) : ℤ) : ℝ), (0 : ℝ)) := by
        ext <;> simp
        ring
      rw [e]
  have hh_int : ∀ (k : ℤ) (z : ℝ × ℝ),
      h (z + ((k : ℝ), (0 : ℝ))).1 (z + ((k : ℝ), (0 : ℝ))).2 = h z.1 z.2 := by
    intro k z
    exact ((hshift (fun x => h x.1 x.2 = h z.1 z.2) (fun x => by simp [hper]) k z).mp rfl)
  obtain ⟨θC, hθC⟩ : ∃ θC : ℝ, ∀ z ∈ closure N, |z.1 - θC| < 1 / 4 := by
    rcases (closure N).eq_empty_or_nonempty with he | hne
    · exact ⟨0, by simp [he]⟩
    · obtain ⟨z₁, hz₁, hmin⟩ := hNc.exists_isMinOn hne continuous_fst.continuousOn
      obtain ⟨z₂, hz₂, hmax⟩ := hNc.exists_isMaxOn hne continuous_fst.continuousOn
      refine ⟨(z₁.1 + z₂.1) / 2, fun z hz => ?_⟩
      have h1 : z₁.1 ≤ z.1 := hmin hz
      have h2 : z.1 ≤ z₂.1 := hmax hz
      have h3 := hNθ z₂ hz₂ z₁ hz₁
      rw [abs_lt] at h3 ⊢
      constructor <;> linarith only [h1, h2, h3.1, h3.2]
  have huniq : ∀ (z : ℝ × ℝ) (k k' : ℤ), z + ((k : ℝ), (0 : ℝ)) ∈ closure N →
      z + ((k' : ℝ), (0 : ℝ)) ∈ closure N → k = k' := by
    intro z k k' hk hk'
    have h3 := hNθ _ hk _ hk'
    simp only [Prod.fst_add] at h3
    have h4 : |((k - k' : ℤ) : ℝ)| < 1 := by
      push_cast
      have : z.1 + (k : ℝ) - (z.1 + (k' : ℝ)) = (k : ℝ) - k' := by ring
      rw [this] at h3
      linarith only [h3]
    have h5 : |k - k'| < 1 := by
      rw [← Int.cast_abs] at h4
      exact_mod_cast h4
    have := Int.abs_lt_one_iff.mp h5
    omega
  have hlf : LocallyFinite
      (fun k : ℤ => (fun z : ℝ × ℝ => z + ((k : ℝ), (0 : ℝ))) ⁻¹' closure N) := by
    intro z₀
    obtain ⟨R, hR⟩ := hNc.isBounded.subset_closedBall 0
    refine ⟨Metric.ball z₀ 1, Metric.ball_mem_nhds _ one_pos, ?_⟩
    apply (Set.finite_Icc (⌊-R - z₀.1 - 1⌋) (⌈R - z₀.1 + 1⌉)).subset
    rintro k ⟨z, hz1, hz2⟩
    have a1 : ‖(z + ((k : ℝ), (0 : ℝ))).1‖ ≤ R :=
      (norm_fst_le _).trans (mem_closedBall_zero_iff.mp (hR hz1))
    have a2 : ‖(z - z₀).1‖ < 1 :=
      (norm_fst_le _).trans_lt (by rw [← dist_eq_norm]; exact hz2)
    simp only [Prod.fst_add, Prod.fst_sub, Real.norm_eq_abs] at a1 a2
    rw [abs_le] at a1
    rw [abs_lt] at a2
    constructor
    · exact Int.floor_le_iff.mpr (by linarith only [a1.1, a2.2])
    · exact Int.le_ceil_iff.mpr (by linarith only [a1.2, a2.1])
  obtain ⟨f₀, hf₀s, hf₀t, hf₀I⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) 𝓘(ℝ, ℝ × ℝ)
      hN.isClosed_compl hC.isClosed (disjoint_compl_left_iff_subset.mpr hCN)
  obtain ⟨V₀, hV₀o, hV₀s, hV₀⟩ := eventually_nhdsSet_iff_exists.mp hf₀s
  obtain ⟨A₀, hA₀o, hA₀s, hA₀⟩ := eventually_nhdsSet_iff_exists.mp hf₀t
  obtain ⟨β₀, hβ₀def⟩ : ∃ β₀ : ℝ × ℝ → ℝ, β₀ = fun z => f₀ z := ⟨_, rfl⟩
  have hβ₀sm : ContDiff ℝ ∞ β₀ := by
    rw [hβ₀def]; exact contMDiff_iff_contDiff.mp f₀.contMDiff
  have hβ₀T : ∀ x, β₀ x ≠ 0 → x ∈ V₀ᶜ := by
    intro x hx hxV
    exact hx (by rw [hβ₀def]; exact hV₀ x hxV)
  have hV₀N : V₀ᶜ ⊆ N := by
    intro x hx
    by_contra hxN
    exact hx (hV₀s hxN)
  have hβ₀I : ∀ x, β₀ x ∈ Icc (0 : ℝ) 1 := by intro x; rw [hβ₀def]; exact hf₀I x
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ × ℝ → ℝ,
      β = fun z => ∑ᶠ k : ℤ, β₀ (z + ((k : ℝ), (0 : ℝ))) := ⟨_, rfl⟩
  have hβ_eq : ∀ (z : ℝ × ℝ) (k : ℤ), z + ((k : ℝ), (0 : ℝ)) ∈ N →
      β z = β₀ (z + ((k : ℝ), (0 : ℝ))) := by
    intro z k hk
    rw [hβdef]
    refine finsum_eq_single _ k fun k' hk' => ?_
    by_contra hne
    exact hk' (huniq z k' k (subset_closure (hV₀N (hβ₀T _ hne))) (subset_closure hk))
  have hβ_zero : ∀ z : ℝ × ℝ, (∀ k : ℤ, z + ((k : ℝ), (0 : ℝ)) ∉ N) → β z = 0 := by
    intro z hz
    rw [hβdef]
    refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
    by_contra hne
    exact hz k (hV₀N (hβ₀T _ hne))
  have hβI : ∀ z, β z ∈ Icc (0 : ℝ) 1 := by
    intro z
    by_cases hz : ∃ k : ℤ, z + ((k : ℝ), (0 : ℝ)) ∈ N
    · obtain ⟨k, hk⟩ := hz
      rw [hβ_eq z k hk]; exact hβ₀I _
    · simp only [not_exists] at hz
      rw [hβ_zero z hz]; exact ⟨le_rfl, zero_le_one⟩
  have hβ_ne : ∀ z, β z ≠ 0 → ∃ k : ℤ, z + ((k : ℝ), (0 : ℝ)) ∈ V₀ᶜ := by
    intro z hz
    by_contra hcon
    simp only [not_exists] at hcon
    apply hz
    rw [hβdef]
    refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
    by_contra hne
    exact hcon k (hβ₀T _ hne)
  have hβsm : ContDiff ℝ ∞ β := by
    rw [hβdef, ← contMDiff_iff_contDiff]
    refine contMDiff_finsum (fun k => ?_) (hlf.subset fun k => ?_)
    · rw [contMDiff_iff_contDiff]
      exact hβ₀sm.comp (contDiff_id.add contDiff_const)
    · intro x hx
      exact subset_closure (hV₀N (hβ₀T _ hx))
  have hβper : ∀ z : ℝ × ℝ, β (z + ((1 : ℝ), (0 : ℝ))) = β z := by
    intro z
    rw [hβdef]
    simp only
    conv_rhs => rw [← finsum_comp_equiv (Equiv.addRight (1 : ℤ))]
    refine finsum_congr fun k => ?_
    congr 1
    ext <;> simp
    ring
  have hβA : ∀ z ∈ A₀ ∩ N, β z = 1 := by
    intro z hz
    have := hβ_eq z 0 (by rw [Int.cast_zero, Prod.mk_zero_zero, add_zero]; exact hz.2)
    rw [this]
    simp only [Int.cast_zero, Prod.mk_zero_zero, add_zero]
    rw [hβ₀def]; exact hA₀ z hz.1
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ × ℝ → ℝ,
      τ = fun z => Real.sin (2 * Real.pi * (z.1 - θC)) := ⟨_, rfl⟩
  have hτsm : ContDiff ℝ ∞ τ := by
    rw [hτdef]; fun_prop
  have hτper : ∀ z : ℝ × ℝ, τ (z + ((1 : ℝ), (0 : ℝ))) = τ z := by
    intro z
    rw [hτdef]
    simp only [Prod.fst_add]
    have := Real.sin_add_int_mul_two_pi (2 * Real.pi * (z.1 - θC)) 1
    rw [← this]; congr 1; push_cast; ring
  have hτI : ∀ z, |τ z| ≤ 1 := by intro z; rw [hτdef]; exact Real.abs_sin_le_one _
  have hτderiv : ∀ z ∈ A₀ ∩ N, deriv (fun θ => τ (θ, z.2)) z.1 ≠ 0 := by
    intro z hz
    have hd : HasDerivAt (fun θ => τ (θ, z.2))
        (Real.cos (2 * Real.pi * (z.1 - θC)) * (2 * Real.pi * 1)) z.1 := by
      rw [hτdef]
      exact (((hasDerivAt_id z.1).sub_const θC).const_mul (2 * Real.pi)).sin
    rw [hd.deriv]
    have hb := hθC z (subset_closure hz.2)
    rw [abs_lt] at hb
    have hcos : 0 < Real.cos (2 * Real.pi * (z.1 - θC)) := by
      apply Real.cos_pos_of_mem_Ioo
      constructor
      · nlinarith only [hb.1, Real.pi_pos]
      · nlinarith only [hb.2, Real.pi_pos]
    have := Real.pi_pos
    positivity
  have hτinj : ∀ z ∈ A₀ ∩ N, ∀ z' : ℝ × ℝ, β z' = 1 → τ z' = τ z →
      ∃ k : ℤ, z'.1 = z.1 + k := by
    intro z hz z' hβ1 hτe
    obtain ⟨k, hk⟩ := hβ_ne z' (by rw [hβ1]; exact one_ne_zero)
    have hb := hθC z (subset_closure hz.2)
    have hb' := hθC _ (subset_closure (hV₀N hk))
    simp only [Prod.fst_add] at hb'
    rw [abs_lt] at hb hb'
    have e1 : τ z' = Real.sin (2 * Real.pi * (z'.1 + k - θC)) := by
      rw [hτdef]
      dsimp only
      have := Real.sin_add_int_mul_two_pi (2 * Real.pi * (z'.1 - θC)) k
      rw [← this]; congr 1; ring
    rw [e1, hτdef] at hτe
    have := Real.injOn_sin
      ⟨by nlinarith only [hb'.1, Real.pi_pos], by nlinarith only [hb'.2, Real.pi_pos]⟩
      ⟨by nlinarith only [hb.1, Real.pi_pos], by nlinarith only [hb.2, Real.pi_pos]⟩ hτe
    refine ⟨-k, ?_⟩
    have hpi := Real.pi_pos
    have : z'.1 + k - θC = z.1 - θC := by
      have h2 : (2 * Real.pi) * (z'.1 + k - θC) = (2 * Real.pi) * (z.1 - θC) := by
        simpa [mul_assoc] using this
      exact mul_left_cancel₀ (by positivity) h2
    push_cast; linarith only [this]
  have hhc : Continuous (fun z : ℝ × ℝ => h z.1 z.2) := hsm.continuous
  have hK : IsCompact (ψ.symm '' ((fun z : ℝ × ℝ => h z.1 z.2) '' closure N)) := by
    refine (hNc.image hhc).image_of_continuousOn (hψs.continuousOn.mono ?_)
    rintro _ ⟨z, hz, rfl⟩; exact hNψ z hz
  have hKs : ψ.symm '' ((fun z : ℝ × ℝ => h z.1 z.2) '' closure N) ⊆ ψ.source := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ψ.map_target (hNψ z hz)
  obtain ⟨δ, hδ, hδs⟩ := hK.exists_thickening_subset_open ψ.open_source hKs
  set r₀ : ℝ := δ / 8 with hr₀
  have hr₀pos : 0 < r₀ := by positivity
  let lam : ContDiffBump (0 : (Fin n → ℝ) × (Fin n → ℝ)) :=
    ⟨r₀, 2 * r₀, hr₀pos, by linarith only [hr₀pos]⟩
  have hlamsm : ContDiff ℝ ∞ (fun w => lam w) := lam.contDiff
  have hlamI : ∀ w, lam w ∈ Icc (0 : ℝ) 1 := fun w => ⟨lam.nonneg, lam.le_one⟩
  have hlam0 : ∀ w, lam w ≠ 0 → ‖w‖ < 2 * r₀ := by
    intro w hw
    have : w ∈ Function.support (fun w => lam w) := hw
    rw [lam.support_eq] at this
    simpa using this
  have hlam1 : ∀ w : (Fin n → ℝ) × (Fin n → ℝ), ‖w‖ ≤ r₀ → lam w = 1 := by
    intro w hw
    exact lam.one_of_mem_closedBall (by simpa using hw)
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ × ℝ → (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ),
      V = fun z w => (w.1 - w.1 i₀ • Pi.single i₀ (1 : ℝ)) +
        τ z • (w.2 - w.2 i₀ • Pi.single i₀ (1 : ℝ)) := ⟨_, rfl⟩
  have hVi₀ : ∀ z w, V z w i₀ = 0 := by
    intro z w; rw [hVdef]; simp
  have hVper : ∀ z w, V (z + ((1 : ℝ), (0 : ℝ))) w = V z w := by
    intro z w; rw [hVdef]; simp only [hτper]
  have hpr : ∀ y : Fin n → ℝ, ‖y - y i₀ • Pi.single i₀ (1 : ℝ)‖ ≤ 2 * ‖y‖ := by
    intro y
    calc ‖y - y i₀ • Pi.single i₀ (1 : ℝ)‖ ≤ ‖y‖ + ‖y i₀ • Pi.single i₀ (1 : ℝ)‖ :=
          norm_sub_le _ _
      _ = ‖y‖ + ‖y i₀‖ := by rw [norm_smul, Pi.norm_single, norm_one, mul_one]
      _ ≤ ‖y‖ + ‖y‖ := by gcongr; exact norm_le_pi_norm y i₀
      _ = 2 * ‖y‖ := by ring
  have hVb : ∀ z w, ‖V z w‖ ≤ 4 * ‖w‖ := by
    intro z w
    rw [hVdef]
    calc ‖(w.1 - w.1 i₀ • Pi.single i₀ (1 : ℝ)) + τ z • (w.2 - w.2 i₀ • Pi.single i₀ (1 : ℝ))‖
        ≤ ‖w.1 - w.1 i₀ • Pi.single i₀ (1 : ℝ)‖ +
          ‖τ z • (w.2 - w.2 i₀ • Pi.single i₀ (1 : ℝ))‖ := norm_add_le _ _
      _ ≤ 2 * ‖w.1‖ + 1 * (2 * ‖w.2‖) := by
          rw [norm_smul]
          gcongr
          · exact hpr _
          · rw [Real.norm_eq_abs]; exact hτI z
          · exact hpr _
      _ ≤ 4 * ‖w‖ := by
          have hfst := norm_fst_le w
          have hsnd := norm_snd_le w
          linarith only [hfst, hsnd]
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ × ℝ → (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ),
      G = fun z w => ψ.symm (h z.1 z.2) + (β z * lam w) • V z w := ⟨_, rfl⟩
  have hGper : ∀ z w, G (z + ((1 : ℝ), (0 : ℝ))) w = G z w := by
    intro z w
    rw [hGdef]
    simp only [hVper, hβper]
    have := hh_int 1 z
    simp only [Int.cast_one] at this
    rw [this]
  obtain ⟨U, hUdef⟩ : ∃ U : Set (ℝ × ℝ),
      U = {z | ∃ k : ℤ, z + ((k : ℝ), (0 : ℝ)) ∈ N} := ⟨_, rfl⟩
  have hUo : IsOpen U := by
    have : U = ⋃ k : ℤ, (fun z : ℝ × ℝ => z + ((k : ℝ), (0 : ℝ))) ⁻¹' N := by
      rw [hUdef]; ext z; simp
    rw [this]
    exact isOpen_iUnion fun k => hN.preimage (continuous_id.add continuous_const)
  have hUper : ∀ z, z ∈ U ↔ z + ((1 : ℝ), (0 : ℝ)) ∈ U := by
    intro z
    rw [hUdef]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k - 1, ?_⟩
      have e : z + ((1 : ℝ), (0 : ℝ)) + (((k - 1 : ℤ) : ℝ), (0 : ℝ)) =
          z + ((k : ℝ), (0 : ℝ)) := by
        ext <;> simp
      rwa [e]
    · rintro ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      have e : z + (((k + 1 : ℤ) : ℝ), (0 : ℝ)) =
          z + ((1 : ℝ), (0 : ℝ)) + ((k : ℝ), (0 : ℝ)) := by
        ext <;> simp; ring
      rwa [e]
  have hUt : ∀ z ∈ U, h z.1 z.2 ∈ ψ.target := by
    intro z hz
    rw [hUdef] at hz
    obtain ⟨k, hk⟩ := hz
    rw [← hh_int k z]
    exact hNψ _ (subset_closure hk)
  have hGs : ∀ z ∈ U, ∀ w, G z w ∈ ψ.source := by
    intro z hz w
    have hz' := hz
    rw [hUdef] at hz'
    obtain ⟨k, hk⟩ := hz'
    apply hδs
    rw [Metric.mem_thickening_iff]
    refine ⟨ψ.symm (h z.1 z.2), ⟨_, ⟨_, subset_closure hk, rfl⟩, by dsimp only; rw [hh_int k z]⟩, ?_⟩
    rw [hGdef, dist_eq_norm]
    simp only [add_sub_cancel_left]
    rw [norm_smul]
    by_cases hl : lam w = 0
    · rw [hl, mul_zero, norm_zero, zero_mul]; exact hδ
    · have h1 : ‖β z * lam w‖ ≤ 1 := by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hβI z).1,
          abs_of_nonneg (hlamI w).1]
        calc β z * lam w ≤ 1 * 1 :=
              mul_le_mul (hβI z).2 (hlamI w).2 (hlamI w).1 zero_le_one
          _ = 1 := mul_one 1
      have h2 := hlam0 w hl
      calc ‖β z * lam w‖ * ‖V z w‖ ≤ 1 * (4 * ‖w‖) :=
            mul_le_mul h1 (hVb z w) (norm_nonneg _) zero_le_one
        _ < δ := by rw [hr₀] at h2; linarith only [h2]
  have hβU : ∀ z, z ∉ U → β z = 0 := by
    intro z hz
    exact hβ_zero z (fun k hk => hz (by rw [hUdef]; exact ⟨k, hk⟩))
  obtain ⟨Hf, hHfdef⟩ : ∃ Hf : ℝ × ℝ → (Fin n → ℝ) × (Fin n → ℝ) → M,
      Hf = fun z w => if z ∈ U then ψ (G z w) else h z.1 z.2 := ⟨_, rfl⟩
  have hHfper : ∀ z w, Hf (z + ((1 : ℝ), (0 : ℝ))) w = Hf z w := by
    intro z w
    rw [hHfdef]
    have := hh_int 1 z
    simp only [Int.cast_one] at this
    dsimp only
    rw [this, hGper]
    by_cases hz : z ∈ U
    · have hz' := (hUper z).mp hz
      simp only [hz, hz', ↓reduceIte]
    · have hz' : z + ((1 : ℝ), (0 : ℝ)) ∉ U := fun h' => hz ((hUper z).mpr h')
      simp only [hz, hz', ↓reduceIte]
  have hHf0 : ∀ z, Hf z 0 = h z.1 z.2 := by
    intro z
    rw [hHfdef]
    by_cases hz : z ∈ U
    · simp only [hz, ↓reduceIte]
      rw [hGdef]
      have : V z 0 = 0 := by rw [hVdef]; simp
      simp only [this, smul_zero, add_zero]
      exact ψ.right_inv (hUt z hz)
    · simp only [hz, ↓reduceIte]
  have hHfU : ∀ z w, z ∈ U → Hf z w = ψ (G z w) := by
    intro z w hz; rw [hHfdef]; simp only [hz, ↓reduceIte]
  have hHfnU : ∀ z w, z ∉ U → Hf z w = h z.1 z.2 := by
    intro z w hz; rw [hHfdef]; simp only [hz, ↓reduceIte]
  have hlevel : ∀ z w, f (Hf z w) = c := by
    intro z w
    by_cases hz : z ∈ U
    · rw [hHfU z w hz, hψf _ (hGs z hz w)]
      have h0 : (ψ.symm (h z.1 z.2)) i₀ = 0 := by
        have := hψf _ (ψ.map_target (hUt z hz))
        rw [ψ.right_inv (hUt z hz), hlev] at this
        linarith only [this]
      rw [hGdef]
      simp only [Pi.add_apply, Pi.smul_apply, hVi₀, h0, smul_zero, add_zero]
    · rw [hHfnU z w hz, hlev]
  obtain ⟨T, hTdef⟩ : ∃ T : Set (ℝ × ℝ),
      T = ⋃ k : ℤ, (fun z : ℝ × ℝ => z + ((k : ℝ), (0 : ℝ))) ⁻¹' V₀ᶜ := ⟨_, rfl⟩
  have hTc : IsClosed T := by
    rw [hTdef]
    refine (hlf.subset fun k => ?_).isClosed_iUnion fun k =>
      hV₀o.isClosed_compl.preimage (continuous_id.add continuous_const)
    intro x hx
    exact subset_closure (hV₀N hx)
  have hTU : ∀ z, z ∉ T → β z = 0 := by
    intro z hz
    by_contra hne
    obtain ⟨k, hk⟩ := hβ_ne z hne
    exact hz (by rw [hTdef]; exact Set.mem_iUnion.mpr ⟨k, hk⟩)
  have hUT : ∀ z, z ∉ U → z ∉ T := by
    intro z hz hzT
    rw [hTdef] at hzT
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hzT
    exact hz (by rw [hUdef]; exact ⟨k, hV₀N hk⟩)
  have hsmooth : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ))) I ∞
      (fun q : (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) => Hf q.1 q.2) := by
    intro q₀
    by_cases hq : q₀.1 ∈ U
    · have hev : ∀ᶠ q in 𝓝 q₀, q.1 ∈ U :=
        continuous_fst.continuousAt.preimage_mem_nhds (hUo.mem_nhds hq)
      have hg0 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin n → ℝ) ∞
          (fun z : ℝ × ℝ => ψ.symm (h z.1 z.2)) q₀.1 :=
        (hψs.contMDiffAt (ψ.open_target.mem_nhds (hUt _ hq))).comp q₀.1 hsm.contMDiffAt
      have hg0' : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => ψ.symm (h z.1 z.2)) q₀.1 :=
        contMDiffAt_iff_contDiffAt.mp hg0
      have hGat : ContDiffAt ℝ ∞
          (fun q : (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) => G q.1 q.2) q₀ := by
        rw [hGdef, hVdef]
        have e1 : ContDiffAt ℝ ∞
            (fun q : (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) => ψ.symm (h q.1.1 q.1.2)) q₀ :=
          hg0'.comp q₀ contDiffAt_fst
        have e2 : ContDiff ℝ ∞ (fun y : Fin n → ℝ => y i₀) := contDiff_apply ℝ ℝ i₀
        have e3 : ContDiff ℝ ∞
            (fun q : (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) =>
              (β q.1 * lam q.2) •
                ((q.2.1 - q.2.1 i₀ • Pi.single i₀ (1 : ℝ)) +
                  τ q.1 • (q.2.2 - q.2.2 i₀ • Pi.single i₀ (1 : ℝ)))) := by
          have b1 : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) => β q.1) :=
            hβsm.comp contDiff_fst
          have b2 : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) => lam q.2) :=
            hlamsm.comp contDiff_snd
          have b3 : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) => τ q.1) :=
            hτsm.comp contDiff_fst
          have b4 : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) => q.2.1) :=
            contDiff_fst.comp contDiff_snd
          have b5 : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) => q.2.2) :=
            contDiff_snd.comp contDiff_snd
          exact (b1.mul b2).smul ((b4.sub ((e2.comp b4).smul contDiff_const)).add
            (b3.smul (b5.sub ((e2.comp b5).smul contDiff_const))))
        exact e1.add e3.contDiffAt
      have hψat : ContMDiffAt 𝓘(ℝ, Fin n → ℝ) I ∞ ψ (G q₀.1 q₀.2) :=
        hψ.contMDiffAt (ψ.open_source.mem_nhds (hGs _ hq _))
      have hcomp : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ))) I ∞
          (fun q : (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) => ψ (G q.1 q.2)) q₀ :=
        hψat.comp q₀ (contMDiffAt_iff_contDiffAt.mpr hGat)
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [hev] with q hq'
      exact hHfU _ _ hq'
    · have hev : ∀ᶠ q in 𝓝 q₀, q.1 ∉ T :=
        continuous_fst.continuousAt.preimage_mem_nhds (hTc.isOpen_compl.mem_nhds (hUT _ hq))
      have hcomp : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ))) I ∞
          (fun q : (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) => h q.1.1 q.1.2) q₀ :=
        (hsm.comp (contMDiff_iff_contDiff.mpr contDiff_fst)).contMDiffAt
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [hev] with q hq'
      by_cases hqU : q.1 ∈ U
      · rw [hHfU _ _ hqU, hGdef]
        simp only [hTU _ hq', zero_mul, zero_smul, add_zero]
        exact ψ.right_inv (hUt _ hqU)
      · exact hHfnU _ _ hqU
  have hFc : Continuous (fun q : (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) => (q.1, Hf q.1 q.2)) :=
    continuous_fst.prodMk hsmooth.continuous
  obtain ⟨_, v, -, hvo, hNu, h0v, huv⟩ :=
    generalized_tube_lemma (s := closure N) (t := {(0 : (Fin n → ℝ) × (Fin n → ℝ))}) hNc
      isCompact_singleton (h𝒪.preimage hFc) (by
        rintro ⟨z, w⟩ ⟨_, hw⟩
        rw [Set.mem_singleton_iff] at hw
        subst hw
        change (z, Hf z 0) ∈ 𝒪
        rw [hHf0]; exact hgraph z)
  obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.mp hvo 0 (h0v rfl)
  refine ⟨Hf, β, τ, A₀ ∩ N, min r₀ ε, lt_min hr₀pos hε, hsmooth, ?_, hHf0, hlevel, ?_, ?_, ?_,
    hβsm, hτsm, hA₀o.inter hN, subset_inter hA₀s hCN, inter_subset_right,
    fun z hz => hβA z hz, hτderiv, hτinj⟩
  · intro θ s w
    simpa only [Prod.mk_add_mk, add_zero] using hHfper (θ, s) w
  · intro z w hzN
    refine hHfnU z w fun hz => ?_
    rw [hUdef] at hz
    obtain ⟨k, hk⟩ := hz
    exact hzN k hk
  · intro w hw z
    by_cases hz : z ∈ U
    · have hz' := hz
      rw [hUdef] at hz'
      obtain ⟨k, hk⟩ := hz'
      have key : (z + ((k : ℝ), (0 : ℝ)), Hf (z + ((k : ℝ), (0 : ℝ))) w) ∈ 𝒪 := by
        have hwv : w ∈ v := hεv (mem_ball_zero_iff.mpr (hw.trans_le (min_le_right _ _)))
        exact huv (Set.mk_mem_prod (hNu (subset_closure hk)) hwv)
      exact (hshift (fun x => (x, Hf x w) ∈ 𝒪)
        (fun x => by rw [h𝒪per x (Hf x w), hHfper]) k z).mpr key
    · rw [hHfnU z w hz]; exact hgraph z
  · intro w hw z hz
    have hl1 : lam w = 1 := hlam1 w (hw.le.trans (min_le_left _ _))
    by_cases hzU : z ∈ U
    · rw [hHfU z w hzU]
      refine ⟨ψ.map_source (hGs z hzU w), ?_⟩
      rw [ψ.left_inv (hGs z hzU w), hGdef, hVdef]
      simp only [hl1, mul_one]
    · rw [hHfnU z w hzU]
      refine ⟨hz, ?_⟩
      rw [hβU z hzU]
      simp

theorem dimH_bad_params_lt (h5 : 5 ≤ n) (i₀ : Fin n) {Y A : Set (ℝ × ℝ)} (hY : IsOpen Y)
    (hA : IsOpen A) (hAY : A ⊆ Y) {G₀ : ℝ × ℝ → (Fin n → ℝ)} (hG₀ : ContDiffOn ℝ ∞ G₀ Y)
    {β τ : ℝ × ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (hτ : ContDiff ℝ ∞ τ) (hβA : EqOn β 1 A)
    (hτA : ∀ z ∈ A, deriv (fun θ => τ (θ, z.2)) z.1 ≠ 0)
    (hτinj : ∀ z ∈ A, ∀ z' ∈ Y, z'.2 = z.2 → β z' = 1 → τ z' = τ z →
      ∃ k : ℤ, z'.1 = z.1 + k) :
    dimH ({w : (Fin n → ℝ) × (Fin n → ℝ) | ∃ z ∈ A,
        deriv (fun θ => G₀ (θ, z.2) + β (θ, z.2) • ((w.1 - w.1 i₀ • Pi.single i₀ (1 : ℝ)) +
          τ (θ, z.2) • (w.2 - w.2 i₀ • Pi.single i₀ (1 : ℝ)))) z.1 = 0} ∪
      {w : (Fin n → ℝ) × (Fin n → ℝ) | ∃ z ∈ A, ∃ z' ∈ Y, z'.2 = z.2 ∧
        (∀ k : ℤ, z'.1 ≠ z.1 + k) ∧
        G₀ z + β z • ((w.1 - w.1 i₀ • Pi.single i₀ (1 : ℝ)) +
            τ z • (w.2 - w.2 i₀ • Pi.single i₀ (1 : ℝ))) =
          G₀ z' + β z' • ((w.1 - w.1 i₀ • Pi.single i₀ (1 : ℝ)) +
            τ z' • (w.2 - w.2 i₀ • Pi.single i₀ (1 : ℝ)))}) <
      Module.finrank ℝ ((Fin n → ℝ) × (Fin n → ℝ)) := by
  classical
  set e : Fin n → ℝ := Pi.single i₀ (1 : ℝ) with he
  have hei : e i₀ = 1 := by simp [he]
  let πL : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.id ℝ (Fin n → ℝ) - (ContinuousLinearMap.proj i₀).smulRight e
  have hπL : ∀ u, πL u = u - u i₀ • e := fun u => by simp [πL]
  let S : Submodule ℝ (Fin n → ℝ) :=
    LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i₀)
  have hmemS : ∀ y, y ∈ S ↔ y i₀ = 0 := fun y => by simp [S]
  have hSrank : Module.finrank ℝ S = n - 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i₀)
    have h2 : LinearMap.range (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i₀) = ⊤ :=
      LinearMap.range_eq_top.2 (fun t => ⟨fun _ => t, rfl⟩)
    rw [h2, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h1
    change Module.finrank ℝ (LinearMap.ker _) = n - 1
    omega
  have hPrank : Module.finrank ℝ ((Fin n → ℝ) × (Fin n → ℝ)) = n + n := by
    simp [Module.finrank_prod]
  have hSP : Module.finrank ℝ S ≤ Module.finrank ℝ ((Fin n → ℝ) × (Fin n → ℝ)) := by
    rw [hSrank, hPrank]; omega
  let L₀ : ℝ → ℝ → ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin n → ℝ) := fun c₁ c₂ =>
    c₁ • πL.comp (ContinuousLinearMap.fst ℝ _ _) + c₂ • πL.comp (ContinuousLinearMap.snd ℝ _ _)
  have hL₀ : ∀ c₁ c₂ w, L₀ c₁ c₂ w = c₁ • (w.1 - w.1 i₀ • e) + c₂ • (w.2 - w.2 i₀ • e) := by
    intro c₁ c₂ w; simp [L₀, hπL]
  have hrangeS : ∀ c₁ c₂ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0) →
      LinearMap.range (L₀ c₁ c₂ : ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] (Fin n → ℝ)) = S := by
    intro c₁ c₂ hc
    ext y
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, hmemS]
    constructor
    · rintro ⟨w, rfl⟩
      simp [hL₀, hei]
    · intro hy
      rcases hc with hc | hc
      · refine ⟨(c₁⁻¹ • y, 0), ?_⟩
        simp [hL₀, hy, hc]
      · refine ⟨(0, c₂⁻¹ • y), ?_⟩
        simp [hL₀, hy, hc]
  have hderivτ : ∀ z : ℝ × ℝ, HasDerivAt (fun θ => τ (θ, z.2)) (fderiv ℝ τ z (1, 0)) z.1 := by
    intro z
    have h1 : HasDerivAt (fun θ : ℝ => (θ, z.2)) ((1 : ℝ), (0 : ℝ)) z.1 :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    have h2 : HasFDerivAt τ (fderiv ℝ τ z) z :=
      ((hτ.differentiable (by simp)) z).hasFDerivAt
    exact h2.comp_hasDerivAt z.1 h1
  have hderivG : ∀ z ∈ Y, HasDerivAt (fun θ => G₀ (θ, z.2)) (fderiv ℝ G₀ z (1, 0)) z.1 := by
    intro z hz
    have h1 : HasDerivAt (fun θ : ℝ => (θ, z.2)) ((1 : ℝ), (0 : ℝ)) z.1 :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    have h2 : HasFDerivAt G₀ (fderiv ℝ G₀ z) z :=
      ((hG₀.differentiableOn (by simp)).differentiableAt (hY.mem_nhds hz)).hasFDerivAt
    exact h2.comp_hasDerivAt z.1 h1
  have hB1 : dimH {w : (Fin n → ℝ) × (Fin n → ℝ) | ∃ z ∈ A,
      fderiv ℝ G₀ z (1, 0) + L₀ 0 (fderiv ℝ τ z (1, 0)) w = 0} <
      Module.finrank ℝ ((Fin n → ℝ) × (Fin n → ℝ)) := by
    refine dimH_affine_zeros_lt (E := ℝ × ℝ) (S := S) ?_ hSP hA ?_ ?_ ?_
    · rw [hSrank]; simp [Module.finrank_prod]; omega
    · exact (((hG₀.fderiv_of_isOpen hY (m := 1) (by simp)).clm_apply contDiffOn_const)).mono hAY
    · have hτ' : ContDiff ℝ 1 (fderiv ℝ τ) := hτ.fderiv_right (by simp)
      have : ContDiff ℝ 1 (fun z : ℝ × ℝ => L₀ 0 (fderiv ℝ τ z (1, 0))) := by
        simp only [L₀, zero_smul, zero_add]
        exact (hτ'.clm_apply contDiff_const).smul contDiff_const
      exact this.contDiffOn
    · intro z hz
      refine hrangeS _ _ (Or.inr ?_)
      rw [← (hderivτ z).deriv]
      exact hτA z hz
  let Z₂ : Set ((ℝ × ℝ) × ℝ) := {p | p.1 ∈ A ∧ (p.2, p.1.2) ∈ Y ∧ ∀ k : ℤ, p.2 ≠ p.1.1 + k}
  have hZ₂ : IsOpen Z₂ := by
    have hcl : IsClosed (range ((↑) : ℤ → ℝ)) := Int.isClosedEmbedding_coe_real.isClosed_range
    have hEq : Z₂ = (Prod.fst ⁻¹' A ∩ (fun p : (ℝ × ℝ) × ℝ => (p.2, p.1.2)) ⁻¹' Y) ∩
        (fun p : (ℝ × ℝ) × ℝ => p.2 - p.1.1) ⁻¹' (range ((↑) : ℤ → ℝ))ᶜ := by
      ext p
      simp only [Z₂, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_compl_iff, mem_range,
        not_exists]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, h2⟩, fun k hk => h3 k (by linarith)⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, h2, fun k hk => h3 k (by linarith)⟩
    rw [hEq]
    exact ((hA.preimage continuous_fst).inter (hY.preimage (by fun_prop))).inter
      (hcl.isOpen_compl.preimage (by fun_prop))
  have hsw : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => (p.2, p.1.2)) := by fun_prop
  have hB2 : dimH {w : (Fin n → ℝ) × (Fin n → ℝ) | ∃ p ∈ Z₂,
      (G₀ p.1 - G₀ (p.2, p.1.2)) +
        L₀ (1 - β (p.2, p.1.2)) (τ p.1 - β (p.2, p.1.2) * τ (p.2, p.1.2)) w = 0} <
      Module.finrank ℝ ((Fin n → ℝ) × (Fin n → ℝ)) := by
    refine dimH_affine_zeros_lt (E := (ℝ × ℝ) × ℝ) (S := S) ?_ hSP hZ₂ ?_ ?_ ?_
    · rw [hSrank]; simp [Module.finrank_prod]; omega
    · have h1 : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => G₀ p.1) Z₂ :=
        hG₀.comp contDiffOn_fst (fun p hp => hAY hp.1)
      have h2 : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => G₀ (p.2, p.1.2)) Z₂ :=
        hG₀.comp hsw.contDiffOn (fun p hp => hp.2.1)
      exact (h1.sub h2).of_le (by simp)
    · have h1 : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ =>
          L₀ (1 - β (p.2, p.1.2)) (τ p.1 - β (p.2, p.1.2) * τ (p.2, p.1.2))) := by
        simp only [L₀]
        exact ((contDiff_const.sub (hβ.comp hsw)).smul contDiff_const).add
          (((hτ.comp contDiff_fst).sub ((hβ.comp hsw).mul (hτ.comp hsw))).smul contDiff_const)
      exact (h1.of_le (by simp)).contDiffOn
    · rintro ⟨z, θ'⟩ ⟨hz, hz', hk⟩
      refine hrangeS _ _ ?_
      by_contra hcon
      push Not at hcon
      obtain ⟨hc1, hc2⟩ := hcon
      have hb : β (θ', z.2) = 1 := by linarith
      rw [hb, one_mul, sub_eq_zero] at hc2
      obtain ⟨k, hk'⟩ := hτinj z hz (θ', z.2) hz' rfl hb hc2.symm
      exact hk k hk'
  refine lt_of_le_of_lt ?_ (max_lt hB1 hB2)
  rw [← dimH_union]
  refine dimH_mono (union_subset_union ?_ ?_)
  · rintro w ⟨z, hz, hw⟩
    refine ⟨z, hz, ?_⟩
    have hev : (fun θ => G₀ (θ, z.2) + β (θ, z.2) • ((w.1 - w.1 i₀ • e) +
          τ (θ, z.2) • (w.2 - w.2 i₀ • e))) =ᶠ[𝓝 z.1]
        (fun θ => G₀ (θ, z.2) + ((w.1 - w.1 i₀ • e) + τ (θ, z.2) • (w.2 - w.2 i₀ • e))) := by
      have hopen : IsOpen {θ : ℝ | (θ, z.2) ∈ A} :=
        hA.preimage (continuous_id.prodMk continuous_const)
      filter_upwards [hopen.mem_nhds (show (z.1, z.2) ∈ A from hz)] with θ hθ
      rw [hβA hθ, Pi.one_apply, one_smul]
    have hd : HasDerivAt (fun θ => G₀ (θ, z.2) + ((w.1 - w.1 i₀ • e) +
        τ (θ, z.2) • (w.2 - w.2 i₀ • e)))
        (fderiv ℝ G₀ z (1, 0) + fderiv ℝ τ z (1, 0) • (w.2 - w.2 i₀ • e)) z.1 :=
      (hderivG z (hAY hz)).add (((hderivτ z).smul_const _).const_add _)
    rw [(hd.congr_of_eventuallyEq hev).deriv] at hw
    rw [hL₀, ← hw]
    simp
  · rintro w ⟨z, hz, z', hz', hz2, hk, heq⟩
    have hz'e : (z'.1, z.2) = z' := Prod.ext rfl hz2.symm
    refine ⟨(z, z'.1), ⟨hz, by rw [hz'e]; exact hz', hk⟩, ?_⟩
    simp only [hz'e, hL₀]
    rw [hβA hz, Pi.one_apply, one_smul] at heq
    linear_combination (norm := module) heq

theorem exists_embedded_cell_step (h5 : 5 ≤ n) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {c : ℝ}
    {h : ℝ → ℝ → M} (hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (uncurry h))
    (hper : ∀ θ s, h (θ + 1) s = h θ s) (hlev : ∀ θ s, f (h θ s) = c)
    {Q : Set (ℝ × ℝ)} (hQ : IsClosed Q) (hQper : ∀ θ s, (θ, s) ∈ Q ↔ (θ + 1, s) ∈ Q)
    (hQb : IsCompact (Q ∩ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) (hemb : isEmbeddedOn I h Q)
    (ψ : OpenPartialHomeomorph (Fin n → ℝ) M) (i₀ : Fin n)
    (hψ : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I ∞ ψ ψ.source)
    (hψs : ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ ψ.symm ψ.target)
    (hψf : ∀ y ∈ ψ.source, f (ψ y) = c + y i₀)
    {C N : Set (ℝ × ℝ)} (hC : IsCompact C) (hN : IsOpen N) (hCN : C ⊆ N)
    (hNc : IsCompact (closure N))
    (hNθ : ∀ z ∈ closure N, ∀ z' ∈ closure N, |z.1 - z'.1| < 1 / 2)
    (hNψ : ∀ z ∈ closure N, h z.1 z.2 ∈ ψ.target)
    {𝒪 : Set ((ℝ × ℝ) × M)} (h𝒪 : IsOpen 𝒪)
    (h𝒪per : ∀ z y, (z, y) ∈ 𝒪 ↔ (z + ((1 : ℝ), (0 : ℝ)), y) ∈ 𝒪)
    (hgraph : ∀ z : ℝ × ℝ, (z, h z.1 z.2) ∈ 𝒪) :
    ∃ h' : ℝ → ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (uncurry h') ∧
      (∀ θ s, h' (θ + 1) s = h' θ s) ∧ (∀ θ s, f (h' θ s) = c) ∧
      (∀ z : ℝ × ℝ, (∀ k : ℤ, z + ((k : ℝ), (0 : ℝ)) ∉ N) → h' z.1 z.2 = h z.1 z.2) ∧
      (∀ z : ℝ × ℝ, (z, h' z.1 z.2) ∈ 𝒪) ∧
      isEmbeddedOn I h' (Q ∪ {z | ∃ k : ℤ, z + ((k : ℝ), (0 : ℝ)) ∈ C}) := by
  obtain ⟨Hf, β, τ, A, r, hr, hHsm, hHper, hH0, hHlev, hHoff, hH𝒪, hHch, hβ, hτ, hA, hCA, hAN,
    hβA, hτA, hτinj⟩ := exists_level_perturbation_family hf hsm hper hlev ψ i₀ hψ hψs hψf hC hN
      hCN hNc hNθ hNψ h𝒪 h𝒪per hgraph
  have hperZ : ∀ (k : ℤ) (θ s : ℝ), h (θ + k) s = h θ s := by
    intro k θ s
    have := (show Function.Periodic (fun t => h t s) 1 from fun t => hper t s).int_mul k θ
    simpa using this
  have hHperZ : ∀ (k : ℤ) (θ s : ℝ) (w : (Fin n → ℝ) × (Fin n → ℝ)),
      Hf (θ + k, s) w = Hf (θ, s) w := by
    intro k θ s w
    have := (show Function.Periodic (fun t => Hf (t, s) w) 1 from
      fun t => hHper t s w).int_mul k θ
    simpa using this
  have hemb0 : isEmbeddedOn I (fun θ s => Hf (θ, s) 0) Q := by
    have : (fun θ s => Hf (θ, s) 0) = h := by
      funext θ s
      exact hH0 (θ, s)
    rw [this]
    exact hemb
  have hev := eventually_isEmbeddedOn hHsm hHper hQ hQper hQb hemb0
  obtain ⟨ε, hε, hεemb⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set Y : Set (ℝ × ℝ) := {z | h z.1 z.2 ∈ ψ.target} with hYdef
  have hY : IsOpen Y := ψ.open_target.preimage hsm.continuous
  have hAY : A ⊆ Y := fun z hz => hNψ z (subset_closure (hAN hz))
  have hG₀ : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => ψ.symm (h z.1 z.2)) Y := by
    have := hψs.comp hsm.contMDiffOn (fun z hz => hz)
    exact contMDiffOn_iff_contDiffOn.1 this
  have hdim := DifferentialGeometry.Topology.Morse.dimH_bad_params_lt h5 i₀ hY hA hAY hG₀ hβ hτ hβA hτA
    (fun z hz z' _ _ hb ht => hτinj z hz z' hb ht)
  obtain ⟨w, hwB, hwb⟩ := (dense_compl_of_dimH_lt_finrank hdim).exists_mem_open
    Metric.isOpen_ball (Metric.nonempty_ball.2 (lt_min hr hε) :
      (Metric.ball (0 : (Fin n → ℝ) × (Fin n → ℝ)) (min r ε)).Nonempty)
  have hwn : ‖w‖ < min r ε := mem_ball_zero_iff.1 hwb
  have hwr : ‖w‖ < r := lt_of_lt_of_le hwn (min_le_left _ _)
  have hembw : isEmbeddedOn I (fun θ s => Hf (θ, s) w) Q :=
    hεemb w (mem_ball_zero_iff.2 (lt_of_lt_of_le hwn (min_le_right _ _)))
  have hw1 := fun hh => hwB (Or.inl hh)
  have hw2 := fun hh => hwB (Or.inr hh)
  have hsm' : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (uncurry fun θ s => Hf (θ, s) w) :=
    hHsm.comp ((contDiff_id.prodMk contDiff_const).contMDiff)
  refine ⟨fun θ s => Hf (θ, s) w, hsm', fun θ s => hHper θ s w, fun θ s => hHlev _ w,
    fun z hz => hHoff z w hz, fun z => hH𝒪 w hwr z, ?_⟩
  have himmC : ∀ z : ℝ × ℝ, (∃ k : ℤ, z + ((k : ℝ), (0 : ℝ)) ∈ C) →
      mfderiv 𝓘(ℝ, ℝ) I (fun θ => Hf (θ, z.2) w) z.1 (1 : ℝ) ≠ 0 := by
    rintro z ⟨k, hk⟩
    have hk' : ((z.1 + k, z.2) : ℝ × ℝ) ∈ C := by
      have e : z + ((k : ℝ), (0 : ℝ)) = (z.1 + k, z.2) := by
        rw [← Prod.mk.eta (p := z), Prod.mk_add_mk, add_zero]
      rw [← e]
      exact hk
    have hz0A : ((z.1 + k, z.2) : ℝ × ℝ) ∈ A := hCA hk'
    have hz0Y : h (z.1 + k) z.2 ∈ ψ.target := hNψ _ (subset_closure (hCN hk'))
    have hzY : h z.1 z.2 ∈ ψ.target := by
      rw [← hperZ k]
      exact hz0Y
    have hmem : Hf (z.1, z.2) w ∈ ψ.target := (hHch w hwr (z.1, z.2) hzY).1
    have hgood : deriv (fun θ => ψ.symm (h θ z.2) + β (θ, z.2) •
        ((w.1 - w.1 i₀ • Pi.single i₀ (1 : ℝ)) +
          τ (θ, z.2) • (w.2 - w.2 i₀ • Pi.single i₀ (1 : ℝ)))) (z.1 + k) ≠ 0 :=
      fun h0 => hw1 ⟨(z.1 + k, z.2), hz0A, h0⟩
    have hopen : IsOpen {θ : ℝ | h (θ + k) z.2 ∈ ψ.target} :=
      ψ.open_target.preimage (hsm.continuous.comp
        (by fun_prop : Continuous fun θ : ℝ => ((θ + (k : ℝ), z.2) : ℝ × ℝ)))
    have heq : (fun θ => ψ.symm (Hf (θ, z.2) w)) =ᶠ[𝓝 z.1]
        fun θ => (fun θ => ψ.symm (h θ z.2) + β (θ, z.2) •
          ((w.1 - w.1 i₀ • Pi.single i₀ (1 : ℝ)) +
            τ (θ, z.2) • (w.2 - w.2 i₀ • Pi.single i₀ (1 : ℝ)))) (θ + k) := by
      filter_upwards [hopen.mem_nhds (show z.1 ∈ {θ : ℝ | h (θ + k) z.2 ∈ ψ.target} from hz0Y)]
        with θ hθ
      rw [← hHperZ k θ z.2 w]
      exact (hHch w hwr (θ + k, z.2) hθ).2
    have hderiv : deriv (fun θ => ψ.symm (Hf (θ, z.2) w)) z.1 ≠ 0 := by
      rw [heq.deriv_eq]
      intro h0
      exact hgood ((deriv_comp_add_const _ _ _).symm.trans h0)
    intro h0
    have hSd : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun θ => Hf (θ, z.2) w) z.1 :=
      ((hHsm.comp (((contDiff_id.prodMk contDiff_const).prodMk contDiff_const).contMDiff :
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ))) ∞
          (fun θ : ℝ => ((θ, z.2), w)))).contMDiffAt).mdifferentiableAt (by simp)
    have hψd : MDifferentiableAt I 𝓘(ℝ, Fin n → ℝ) ψ.symm (Hf (z.1, z.2) w) :=
      ((hψs _ hmem).contMDiffAt (ψ.open_target.mem_nhds hmem)).mdifferentiableAt (by simp)
    have hc := mfderiv_comp_apply (g := ψ.symm) z.1 hψd hSd (1 : ℝ)
    rw [h0, map_zero, mfderiv_eq_fderiv] at hc
    exact hderiv hc
  have hinjC : ∀ θ θ' s : ℝ, (∃ k : ℤ, ((θ, s) : ℝ × ℝ) + ((k : ℝ), (0 : ℝ)) ∈ C) →
      Hf (θ, s) w = Hf (θ', s) w → ∃ k : ℤ, θ' = θ + k := by
    rintro θ θ' s ⟨k, hk⟩ hθθ'
    have hk' : ((θ + k, s) : ℝ × ℝ) ∈ C := by
      rw [Prod.mk_add_mk, add_zero] at hk
      exact hk
    have hz0A : ((θ + k, s) : ℝ × ℝ) ∈ A := hCA hk'
    have hz0Y : h (θ + k) s ∈ ψ.target := hNψ _ (subset_closure (hCN hk'))
    by_cases hY' : h θ' s ∈ ψ.target
    · by_contra hne
      rw [not_exists] at hne
      apply hw2
      refine ⟨(θ + k, s), hz0A, (θ', s), hY', rfl, ?_, ?_⟩
      · intro j hj
        apply hne (k + j)
        have hj' : θ' = θ + k + j := hj
        rw [hj']
        push_cast
        ring
      · have e1 := (hHch w hwr (θ + k, s) hz0Y).2
        have e2 := (hHch w hwr (θ', s) hY').2
        dsimp only at e1 e2 ⊢
        rw [← e1, ← e2, hHperZ]
        exact congrArg ψ.symm hθθ'
    · exfalso
      have hoff : Hf (θ', s) w = h θ' s := by
        apply hHoff (θ', s) w
        intro j hj
        apply hY'
        have := hNψ _ (subset_closure hj)
        rw [Prod.mk_add_mk, add_zero] at this
        rw [← hperZ j]
        exact this
      have hin : Hf (θ, s) w ∈ ψ.target := by
        rw [← hHperZ k]
        exact (hHch w hwr (θ + k, s) hz0Y).1
      rw [hθθ', hoff] at hin
      exact hY' hin
  change isEmbeddedOn I (fun θ s => Hf (θ, s) w) (Q ∪ {z | ∃ k : ℤ, z + ((k : ℝ), (0 : ℝ)) ∈ C})
  refine ⟨?_, ?_⟩
  · rintro z (hzQ | hzC)
    · exact hembw.1 z hzQ
    · exact himmC z hzC
  · intro θ θ' s h1 h2 hθθ'
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · exact hembw.2 θ θ' s h1 h2 hθθ'
      · obtain ⟨k, hk⟩ := hinjC θ' θ s h2 hθθ'.symm
        exact ⟨-k, by rw [hk]; push_cast; ring⟩
    · exact hinjC θ θ' s h1 hθθ'

theorem exists_embedded_level_slices (h5 : 5 ≤ n) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {c : ℝ}
    (hreg : ∀ x, f x = c → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x) {h : ℝ → ℝ → M}
    (hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (uncurry h)) (hper : ∀ θ s, h (θ + 1) s = h θ s)
    (hlev : ∀ θ s, f (h θ s) = c) {U P : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUper : ∀ θ s, (θ, s) ∈ U ↔ (θ + 1, s) ∈ U) (hP : IsClosed P)
    (hPper : ∀ θ s, (θ, s) ∈ P ↔ (θ + 1, s) ∈ P) (hPU : P ⊆ U)
    (himm : ∀ z ∈ U, mfderiv 𝓘(ℝ, ℝ) I (fun θ => h θ z.2) z.1 (1 : ℝ) ≠ 0)
    (hinj : ∀ θ θ' s, (θ, s) ∈ U → (θ', s) ∈ U → h θ s = h θ' s → ∃ k : ℤ, θ' = θ + k)
    {O : Set (M × M)} (hO : IsOpen O) (hdiag : ∀ x, (x, x) ∈ O) :
    ∃ h' : ℝ → ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (uncurry h') ∧
      (∀ θ s, h' (θ + 1) s = h' θ s) ∧ (∀ θ s, f (h' θ s) = c) ∧
      (∀ θ s, (θ, s) ∈ P → h' θ s = h θ s) ∧ (∀ θ s, (h θ s, h' θ s) ∈ O) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, isEmbeddedSlice I h' s := by
  have hIntPer : ∀ S : Set (ℝ × ℝ), (∀ θ s, (θ, s) ∈ S ↔ (θ + 1, s) ∈ S) →
      ∀ (k : ℤ) (θ s : ℝ), (θ, s) ∈ S ↔ (θ + (k : ℝ), s) ∈ S := by
    intro S hS k
    induction k using Int.induction_on with
    | zero => intro θ s; simp
    | succ i ih =>
      intro θ s
      rw [ih θ s, hS (θ + ((i : ℤ) : ℝ)) s]
      push_cast
      rw [add_assoc]
    | pred i ih =>
      intro θ s
      rw [ih θ s, hS (θ + ((-(i : ℤ) - 1 : ℤ) : ℝ)) s]
      push_cast
      ring_nf
  have hhInt : ∀ (k : ℤ) (θ s : ℝ), h (θ + (k : ℝ)) s = h θ s := by
    intro k θ s
    have hp : Function.Periodic (fun θ => h θ s) 1 := fun θ => hper θ s
    have := hp.int_mul k θ
    simpa using this
  have hcont : Continuous (uncurry h) := hsm.continuous
  obtain ⟨Q₀, hQ₀c, hQ₀per, hQ₀U, -, hPQ₀, hQ₀b⟩ :=
    exists_periodic_closed_nhds hP hU hPU hPper hUper
  have hembQ₀ : isEmbeddedOn I h Q₀ :=
    ⟨fun z hz => himm z (hQ₀U hz), fun θ θ' s hθ hθ' he => hinj θ θ' s (hQ₀U hθ) (hQ₀U hθ') he⟩
  have hch : ∀ x : M, ∀ _hx : f x = c, ∃ ψ : OpenPartialHomeomorph (Fin n → ℝ) M,
      ∃ i₀ : Fin n, x ∈ ψ.target ∧ ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I ∞ ψ ψ.source ∧
        ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ ψ.symm ψ.target ∧
        ∀ y ∈ ψ.source, f (ψ y) = c + y i₀ := by
    intro x hx
    obtain ⟨ψ, i₀, r, hr, hball, hψ0, hψ, hψs, hψf⟩ := exists_levelChart hf (hreg x hx)
    refine ⟨ψ, i₀, ?_, hψ, hψs, ?_⟩
    · rw [← hψ0]
      exact ψ.map_source (hball (Metric.mem_ball_self hr))
    · intro y hy
      rw [hψf y hy, hx]
  choose ψ i₀ hψx hψ hψs hψf using hch
  let G : M → Set M := fun x => if hx : f x = c then (ψ x hx).target else univ
  have hG : ∀ x, IsOpen (G x) ∧ x ∈ G x := by
    intro x
    by_cases hx : f x = c
    · simp only [G, hx, ↓reduceDIte]
      exact ⟨(ψ x hx).open_target, hψx x hx⟩
    · simp only [G, hx, ↓reduceDIte]
      exact ⟨isOpen_univ, mem_univ x⟩
  let K : Set (ℝ × ℝ) := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) \ interior Q₀
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).diff isOpen_interior
  have hKW : K ⊆ Pᶜ := by
    rintro z ⟨⟨hz1, hz2⟩, hzQ⟩ hzP
    apply hzQ
    apply hPQ₀
    refine ⟨hzP, mem_univ _, ?_, ?_⟩
    · linarith [hz2.1]
    · linarith [hz2.2]
  obtain ⟨m, C, N, x, hCc, hNo, hCN, hNc, hNW, hNG, hNdiam, hxK, hKcov⟩ :=
    IsCompact.exists_finite_cover_compact_closure_subset hK hcont G hG hP.isOpen_compl hKW
      (by norm_num : (0 : ℝ) < 1 / 2)
  have hxlev : ∀ j, f (x j) = c := by
    intro j
    obtain ⟨z, -, hz⟩ := hxK j
    rw [← hz]
    exact hlev z.1 z.2
  have hGx : ∀ j, G (x j) = (ψ (x j) (hxlev j)).target := by
    intro j
    simp only [G, hxlev j, ↓reduceDIte]
  set τ : ℝ × ℝ := ((1 : ℝ), (0 : ℝ)) with hτdef
  have hτ : τ ≠ 0 := by
    intro h0
    have := congrArg Prod.fst h0
    simp [τ] at this
  have hkτ : ∀ k : ℤ, (k : ℝ) • τ = ((k : ℝ), (0 : ℝ)) := by
    intro k
    simp [τ]
  let T : Fin m → Set (ℝ × ℝ) := fun j => {z | ∃ k : ℤ, z + ((k : ℝ), (0 : ℝ)) ∈ C j}
  have hTc : ∀ j, IsClosed (T j) := by
    intro j
    have ho := isOpen_setOf_forall_periodic_translate_mem (X := Unit) hτ (hCc j) (isOpen_empty : IsOpen (∅ : Set Unit))
    have ho' := ho.preimage (continuous_id.prodMk continuous_const : Continuous
      (fun z : ℝ × ℝ => (z, ())))
    rw [← isOpen_compl_iff]
    convert ho' using 1
    ext z
    simp [T, hkτ]
  have hTper : ∀ j, ∀ θ s, (θ, s) ∈ T j ↔ (θ + 1, s) ∈ T j := by
    intro j θ s
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k - 1, ?_⟩
      convert hk using 1
      ext <;> simp
    · rintro ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      convert hk using 1
      ext <;> simp
      ring
  have hTb : ∀ j, IsCompact (T j ∩ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
    intro j
    refine IsCompact.of_isClosed_subset ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod ((hCc j).image continuous_snd))
      ((hTc j).inter (isClosed_Icc.prod isClosed_univ)) ?_
    rintro z ⟨⟨k, hk⟩, hz1, -⟩
    refine ⟨hz1, z + ((k : ℝ), (0 : ℝ)), hk, ?_⟩
    simp
  let 𝒪₀ : Set ((ℝ × ℝ) × M) := {q | (h q.1.1 q.1.2, q.2) ∈ O} ∩
    ⋂ j : Fin m, {q | (∃ k : ℤ, q.1 + (k : ℝ) • τ ∈ closure (N j)) →
      q.2 ∈ (ψ (x j) (hxlev j)).target}
  have h𝒪₀ : IsOpen 𝒪₀ := by
    refine IsOpen.inter ?_ (isOpen_iInter_of_finite fun j => ?_)
    · exact hO.preimage ((hcont.comp continuous_fst).prodMk continuous_snd)
    · exact isOpen_setOf_forall_periodic_translate_mem hτ (hNc j) (ψ (x j) (hxlev j)).open_target
  have h𝒪₀per : ∀ z y, (z, y) ∈ 𝒪₀ ↔ (z + ((1 : ℝ), (0 : ℝ)), y) ∈ 𝒪₀ := by
    intro z y
    have hshift : ∀ K' : Set (ℝ × ℝ), (∃ k : ℤ, z + (k : ℝ) • τ ∈ K') ↔
        (∃ k : ℤ, z + ((1 : ℝ), (0 : ℝ)) + (k : ℝ) • τ ∈ K') := by
      intro K'
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨k - 1, ?_⟩
        convert hk using 1
        ext <;> simp [τ]
      · rintro ⟨k, hk⟩
        refine ⟨k + 1, ?_⟩
        convert hk using 1
        ext <;> simp [τ]
        ring
    have hh1 : h (z + ((1 : ℝ), (0 : ℝ))).1 (z + ((1 : ℝ), (0 : ℝ))).2 = h z.1 z.2 := by
      simpa using hper z.1 z.2
    simp only [𝒪₀, mem_inter_iff, mem_ofPred_eq, mem_iInter, hh1, ← hshift]
  have hgraph₀ : ∀ z : ℝ × ℝ, (z, h z.1 z.2) ∈ 𝒪₀ := by
    intro z
    refine ⟨hdiag _, mem_iInter.2 fun j => ?_⟩
    rintro ⟨k, hk⟩
    have hmem := hNG j (mem_image_of_mem (uncurry h) hk)
    rw [hGx j] at hmem
    have he : uncurry h (z + (k : ℝ) • τ) = h z.1 z.2 := by
      have hz' : z + (k : ℝ) • τ = (z.1 + (k : ℝ), z.2) := by
        rw [hkτ k]
        ext <;> simp
      rw [hz']
      exact hhInt k z.1 z.2
    rwa [he] at hmem
  have main : ∀ j : ℕ, j ≤ m → ∃ h' : ℝ → ℝ → M, ∃ Q : Set (ℝ × ℝ),
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (uncurry h') ∧ (∀ θ s, h' (θ + 1) s = h' θ s) ∧
      (∀ θ s, f (h' θ s) = c) ∧ (∀ θ s, (θ, s) ∈ P → h' θ s = h θ s) ∧
      (∀ z : ℝ × ℝ, (z, h' z.1 z.2) ∈ 𝒪₀) ∧ IsClosed Q ∧
      (∀ θ s, (θ, s) ∈ Q ↔ (θ + 1, s) ∈ Q) ∧
      IsCompact (Q ∩ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ∧ Q₀ ⊆ Q ∧
      (∀ i : Fin m, i.val < j → T i ⊆ Q) ∧ isEmbeddedOn I h' Q := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨h, Q₀, hsm, hper, hlev, fun _ _ _ => rfl, hgraph₀, hQ₀c, hQ₀per, hQ₀b,
        subset_rfl, fun i hi => absurd hi (Nat.not_lt_zero _), hembQ₀⟩
    | succ j ih =>
      intro hj
      obtain ⟨hj', Q, hsmj, hperj, hlevj, hPj, hgrj, hQc, hQper, hQb, hQ₀Q, hTQ, hembj⟩ :=
        ih (Nat.le_of_succ_le hj)
      let i : Fin m := ⟨j, hj⟩
      have hNψ : ∀ z ∈ closure (N i), hj' z.1 z.2 ∈ (ψ (x i) (hxlev i)).target := by
        intro z hz
        have hm := (hgrj z).2
        rw [mem_iInter] at hm
        exact hm i ⟨0, by simpa using hz⟩
      have hNθ : ∀ z ∈ closure (N i), ∀ z' ∈ closure (N i), |z.1 - z'.1| < 1 / 2 := by
        intro z hz z' hz'
        have h1 := hNdiam i z hz z' hz'
        have h2 := norm_fst_le (z - z')
        rw [Prod.fst_sub, Real.norm_eq_abs] at h2
        linarith
      obtain ⟨h'', hsm'', hper'', hlev'', hoff'', hgr'', hemb''⟩ :=
        exists_embedded_cell_step h5 hf hsmj hperj hlevj hQc hQper hQb hembj
          (ψ (x i) (hxlev i)) (i₀ (x i) (hxlev i)) (hψ (x i) (hxlev i)) (hψs (x i) (hxlev i))
          (hψf (x i) (hxlev i)) (hCc i) (hNo i) (hCN i) (hNc i) hNθ hNψ h𝒪₀ h𝒪₀per hgrj
      refine ⟨h'', Q ∪ T i, hsm'', hper'', hlev'', ?_, hgr'', hQc.union (hTc i), ?_, ?_,
        subset_union_of_subset_left hQ₀Q _, ?_, hemb''⟩
      · intro θ s hθs
        rw [← hPj θ s hθs]
        refine hoff'' (θ, s) fun k hk => ?_
        have hPk : (θ + (k : ℝ), s) ∈ P := (hIntPer P hPper k θ s).1 hθs
        have he : (θ, s) + ((k : ℝ), (0 : ℝ)) = (θ + (k : ℝ), s) := by
          ext <;> simp
        rw [he] at hk
        exact hNW i (subset_closure hk) hPk
      · intro θ s
        rw [mem_union, mem_union, hQper θ s, hTper i θ s]
      · rw [union_inter_distrib_right]
        exact hQb.union (hTb i)
      · intro i' hi'
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with hlt | heq
        · exact subset_union_of_subset_left (hTQ i' hlt) _
        · have : i' = i := Fin.ext heq
          rw [this]
          exact subset_union_right
  obtain ⟨h', Q, hsm', hper', hlev', hP', hgr', -, hQper, -, hQ₀Q, hTQ, hemb'⟩ := main m le_rfl
  have hcov : ∀ θ s, s ∈ Icc (0 : ℝ) 1 → (θ, s) ∈ Q := by
    intro θ s hs
    have hfr : (Int.fract θ, s) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      ⟨⟨Int.fract_nonneg θ, (Int.fract_lt_one θ).le⟩, hs⟩
    have hθ : Int.fract θ + ((⌊θ⌋ : ℤ) : ℝ) = θ := by
      rw [← Int.self_sub_floor]
      ring
    by_cases hint : (Int.fract θ, s) ∈ interior Q₀
    · apply hQ₀Q
      have := (hIntPer Q₀ hQ₀per ⌊θ⌋ (Int.fract θ) s).1 (interior_subset hint)
      rwa [hθ] at this
    · have hK' : (Int.fract θ, s) ∈ K := ⟨hfr, hint⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hKcov hK')
      apply hTQ j j.isLt
      refine ⟨-⌊θ⌋, ?_⟩
      have he : (θ, s) + (((-⌊θ⌋ : ℤ) : ℝ), (0 : ℝ)) = (Int.fract θ, s) := by
        ext
        · simp only [Prod.fst_add, Int.cast_neg]
          rw [← Int.self_sub_floor]
          ring
        · simp
      rw [he]
      exact interior_subset hj
  refine ⟨h', hsm', hper', hlev', hP', fun θ s => (hgr' (θ, s)).1, fun s hs => ⟨?_, ?_⟩⟩
  · intro θ
    exact hemb'.1 (θ, s) (hcov θ s hs)
  · intro θ θ' he
    exact hemb'.2 θ θ' s (hcov θ s hs) (hcov θ' s hs) he

end DifferentialGeometry.Topology.Morse
