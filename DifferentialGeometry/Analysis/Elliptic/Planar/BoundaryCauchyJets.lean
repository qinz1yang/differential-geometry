module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.ReImTopology
public import DifferentialGeometry.Analysis.Complex.FirstOrderSystems.ZeroExtension
public import DifferentialGeometry.Analysis.Elliptic.Planar.CoordinateChange
public import DifferentialGeometry.Analysis.Elliptic.Planar.FirstOrderReduction
public import DifferentialGeometry.Analysis.InnerProductSpace.Laplacian
public import DifferentialGeometry.Analysis.Elliptic.Regularity.CauchyJets
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

local instance : Fact (Module.finrank ℝ ℂ = 2) := Complex.finrank_real_complex_fact

set_option autoImplicit false
noncomputable section

open Set Filter InnerProductSpace
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

private theorem fderiv_fderiv_tangent_eq_zero
    {U : Set ℂ} (hU : IsOpen U) {v : ℂ → ℝ} (hv : ContDiffOn ℝ ∞ v U)
    (hzero : ∀ z ∈ U, z.im = 0 → fderiv ℝ v z = 0)
    {z : ℂ} (hz : z ∈ U) (him : z.im = 0) :
    fderiv ℝ (fderiv ℝ v) z 1 = 0 := by
  have hv2 : ContDiffAt ℝ 2 v z := (hv.contDiffAt (hU.mem_nhds hz)).of_le (by simp)
  have hd := (hv2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hbase : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) z)
      (z + Complex.ofRealCLM 0) := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_zero, add_zero] using hd.hasFDerivAt
  have hcomp := hbase.comp (0 : ℝ) (Complex.ofRealCLM.hasFDerivAt.const_add z)
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, z + (t : ℂ) ∈ U := by
    have hc : ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 :=
      (continuous_const.add Complex.continuous_ofReal).continuousAt
    have hz0 : z + ((0 : ℝ) : ℂ) ∈ U := by
      simpa only [Complex.ofReal_zero, add_zero] using hz
    exact hc.preimage_mem_nhds (hU.mem_nhds hz0)
  have heq : (fun t : ℝ => fderiv ℝ v (z + (t : ℂ))) =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [hnear] with t ht
    exact hzero _ ht (by simp [him])
  have hc : HasFDerivAt (𝕜 := ℝ) (fun t : ℝ => fderiv ℝ v (z + (t : ℂ))) 0 0 :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ →L[ℝ] ℝ) (0 : ℝ)).congr_of_eventuallyEq heq
  have hh := congrArg (fun L : ℝ →L[ℝ] (ℂ →L[ℝ] ℝ) => L 1) (hcomp.unique hc)
  simpa only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    Complex.ofReal_one, zero_apply] using hh

theorem fderiv_fderiv_eq_zero_on_flat_seam
    {U : Set ℂ} (hU : IsOpen U) {v : ℂ → ℝ} {B : ℂ → ℂ} {q : ℂ → ℝ}
    (hv : ContDiffOn ℝ ∞ v U) (hB : ContinuousOn B U) (hq : ContinuousOn q U)
    (hpde : ∀ z ∈ U, 0 < z.im →
      Laplacian.laplacian v z + fderiv ℝ v z (B z) + q z * v z = 0)
    (hzero : ∀ z ∈ U, z.im = 0 → v z = 0 ∧ fderiv ℝ v z = 0) :
    ∀ z ∈ U, z.im = 0 → fderiv ℝ (fderiv ℝ v) z = 0 := by
  let L : ℂ → ℝ := fun z =>
    Laplacian.laplacian v z + fderiv ℝ v z (B z) + q z * v z
  have hLc : ContinuousOn L U := by
    have hΔ : ContinuousOn (Laplacian.laplacian v) U := fun z hz =>
      ((hv.contDiffAt (hU.mem_nhds hz)).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).continuousAt_laplacian.continuousWithinAt
    exact (hΔ.add ((hv.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply hB)).add
      (hq.mul hv.continuousOn)
  have hEq : EqOn L (fun _ => 0) (U ∩ {z : ℂ | 0 < z.im}) :=
    fun z hz => hpde z hz.1 hz.2
  have hclosure : U ∩ {z : ℂ | 0 ≤ z.im} ⊆ closure (U ∩ {z : ℂ | 0 < z.im}) := by
    intro z hz
    have hzc : z ∈ closure {z : ℂ | 0 < z.im} := by
      rw [Complex.closure_setOfPred_lt_im]
      exact hz.2
    apply mem_closure_iff.mpr
    intro O hO hzO
    obtain ⟨w, hwOU, hwim⟩ := mem_closure_iff.mp hzc (O ∩ U) (hO.inter hU) ⟨hzO, hz.1⟩
    exact ⟨w, hwOU.1, hwOU.2, hwim⟩
  have hsub : U ∩ {z : ℂ | 0 < z.im} ⊆ U ∩ {z : ℂ | 0 ≤ z.im} :=
    fun z hz => ⟨hz.1, show (0 : ℝ) ≤ z.im from (show (0 : ℝ) < z.im from hz.2).le⟩
  have hEqClosed : EqOn L (fun _ => 0) (U ∩ {z : ℂ | 0 ≤ z.im}) :=
    hEq.of_subset_closure (hLc.mono inter_subset_left) continuousOn_const hsub hclosure
  intro z hz him
  obtain ⟨hv0, hd0⟩ := hzero z hz him
  have hΔ := hEqClosed (show z ∈ U ∩ {z : ℂ | 0 ≤ z.im} from ⟨hz, by simp [him]⟩)
  change Laplacian.laplacian v z + fderiv ℝ v z (B z) + q z * v z = 0 at hΔ
  simp only [hd0, zero_apply, hv0, mul_zero, add_zero] at hΔ
  have h1 : fderiv ℝ (fderiv ℝ v) z 1 = 0 :=
    fderiv_fderiv_tangent_eq_zero hU hv (fun y hy hyim => (hzero y hy hyim).2) hz him
  have hv2 : ContDiffAt ℝ 2 v z := (hv.contDiffAt (hU.mem_nhds hz)).of_le (by simp)
  have hI1 : fderiv ℝ (fderiv ℝ v) z Complex.I 1 = 0 := by
    rw [hv2.isSymmSndFDerivAt (by norm_num) Complex.I (1 : ℂ), h1]
    rfl
  have hII : fderiv ℝ (fderiv ℝ v) z Complex.I Complex.I = 0 := by
    simpa only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, h1, zero_apply, zero_add] using hΔ
  have hI : fderiv ℝ (fderiv ℝ v) z Complex.I = 0 := by
    apply ContinuousLinearMap.ext
    intro t
    have ht : t = t.re • (1 : ℂ) + t.im • Complex.I := by apply Complex.ext <;> simp
    rw [ht, map_add, map_smul, map_smul, hI1, hII]
    simp
  apply ContinuousLinearMap.ext
  intro t
  have ht : t = t.re • (1 : ℂ) + t.im • Complex.I := by apply Complex.ext <;> simp
  rw [ht, map_add, map_smul, map_smul, h1, hI]
  simp

private theorem fderiv_planarGradientSection_eq_zero_of_secondJet_zero
    {v : ℂ → ℝ} {z : ℂ} (hv : ContDiffAt ℝ 2 v z)
    (hd0 : fderiv ℝ v z = 0) (hdd0 : fderiv ℝ (fderiv ℝ v) z = 0) :
    fderiv ℝ (planarGradientSection v) z = 0 := by
  have hd := (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have ha := hd.clm_apply (differentiableAt_const (1 : ℂ))
  have hb := hd.clm_apply (differentiableAt_const Complex.I)
  have hp := (ha.hasFDerivAt.mul_const (2 : ℝ)⁻¹).prodMk
    (hb.hasFDerivAt.neg.mul_const (2 : ℝ)⁻¹)
  have hg := Complex.equivRealProdCLM.symm.hasFDerivAt.comp z hp
  change HasFDerivAt (planarComplexGradient v) _ z at hg
  have hf := hg.prodMk (Complex.ofRealCLM.hasFDerivAt.comp z
    (hv.differentiableAt (by norm_num)).hasFDerivAt)
  change HasFDerivAt (planarGradientSection v) _ z at hf
  rw [hf.fderiv]
  apply ContinuousLinearMap.ext
  intro t
  apply Prod.ext
  · apply Complex.ext <;>
      simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        fderiv_clm_apply, hd, hdd0]
  · simp [ContinuousLinearMap.comp_apply, hd0]

theorem planarGradientSection_zeroExtension_flat_seam
    {U : Set ℂ} (hU : IsOpen U) {v : ℂ → ℝ} {B : ℂ → ℂ} {q : ℂ → ℝ}
    (hv : ContDiffOn ℝ ∞ v U) (hB : ContinuousOn B U) (hq : ContinuousOn q U)
    (hpde : ∀ z ∈ U, 0 < z.im →
      Laplacian.laplacian v z + fderiv ℝ v z (B z) + q z * v z = 0)
    (hzero : ∀ z ∈ U, z.im = 0 → v z = 0 ∧ fderiv ℝ v z = 0)
    {C : ℝ} (hC : ∀ z ∈ U, 0 < z.im →
      ‖planarGradientLinearCoefficient (B z) (q z)‖ +
        ‖planarGradientConjugateCoefficient (B z)‖ ≤ C) :
    let Z := ({z : ℂ | 0 < z.im}).indicator (planarGradientSection v)
    ContDiffOn ℝ 1 Z U ∧ (∀ z ∈ U, ‖complexDbar Z z‖ ≤ C * ‖Z z‖) ∧
      (∀ z : ℂ, 0 < z.im → Z z = planarGradientSection v z) ∧
      (∀ z : ℂ, z.im ≤ 0 → Z z = 0) := by
  classical
  have hs : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hsec : ContDiffOn ℝ 1 (planarGradientSection v) U :=
    (contDiffOn_planarGradientSection hU hv).of_le (by simp)
  have hjets : ∀ z ∈ U ∩ frontier {z : ℂ | 0 < z.im},
      planarGradientSection v z = 0 ∧ fderiv ℝ (planarGradientSection v) z = 0 := by
    intro z hz
    have him : z.im = 0 := by
      simpa only [Complex.frontier_setOfPred_lt_im, mem_ofPred_eq] using hz.2
    obtain ⟨hv0, hd0⟩ := hzero z hz.1 him
    exact ⟨(planarGradientSection_eq_zero_iff v z).mpr ⟨hv0, hd0⟩,
      fderiv_planarGradientSection_eq_zero_of_secondJet_zero
        ((hv.contDiffAt (hU.mem_nhds hz.1)).of_le (by simp)) hd0
        (fderiv_fderiv_eq_zero_on_flat_seam hU hv hB hq hpde hzero z hz.1 him)⟩
  have hbound : ∀ z ∈ U ∩ {z : ℂ | 0 < z.im},
      ‖complexDbar (planarGradientSection v) z‖ ≤ C * ‖planarGradientSection v z‖ := by
    intro z hz
    change ‖(1 / 2 : ℂ) • (fderiv ℝ (planarGradientSection v) z 1 +
      Complex.I • fderiv ℝ (planarGradientSection v) z Complex.I)‖ ≤ _
    rw [planarGradientSection_dbar_eq (B z) (q z)
      ((hv.contDiffAt (hU.mem_nhds hz.1)).of_le (by simp)) (hpde z hz.1 hz.2)]
    have hconj : ‖(starRingEnd ℂ (planarGradientSection v z).1,
        starRingEnd ℂ (planarGradientSection v z).2)‖ = ‖planarGradientSection v z‖ := by
      simp only [Prod.norm_def, Complex.norm_conj]
    calc
      _ ≤ ‖planarGradientLinearCoefficient (B z) (q z) (planarGradientSection v z)‖ +
          ‖planarGradientConjugateCoefficient (B z)
            (starRingEnd ℂ (planarGradientSection v z).1, starRingEnd ℂ (planarGradientSection v z).2)‖ := norm_add_le _ _
      _ ≤ ‖planarGradientLinearCoefficient (B z) (q z)‖ * ‖planarGradientSection v z‖ +
          ‖planarGradientConjugateCoefficient (B z)‖ *
            ‖(starRingEnd ℂ (planarGradientSection v z).1, starRingEnd ℂ (planarGradientSection v z).2)‖ :=
        add_le_add ((planarGradientLinearCoefficient (B z) (q z)).le_opNorm _)
          ((planarGradientConjugateCoefficient (B z)).le_opNorm _)
      _ = (‖planarGradientLinearCoefficient (B z) (q z)‖ +
          ‖planarGradientConjugateCoefficient (B z)‖) * ‖planarGradientSection v z‖ := by
        rw [hconj]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hC z hz.1 hz.2) (norm_nonneg _)
  obtain ⟨hreg, _, hineq⟩ := complexDbar_indicator_of_frontier_firstJet_zero hU hs hsec hjets hbound
  exact ⟨hreg, hineq, fun z hz =>
      indicator_of_mem (show z ∈ {z : ℂ | 0 < z.im} from hz) (planarGradientSection v),
    fun z hz => indicator_of_notMem
      (show z ∉ {z : ℂ | 0 < z.im} from not_lt.mpr hz) (planarGradientSection v)⟩

theorem planarGradientSection_firstJet_zero_of_secondJet_zero
    {w : ℂ → ℝ} {z : ℂ} (hw : ContDiffAt ℝ 2 w z)
    (hw0 : w z = 0) (hd0 : fderiv ℝ w z = 0)
    (hdd0 : fderiv ℝ (fderiv ℝ w) z = 0) :
    planarGradientSection w z = 0 ∧ fderiv ℝ (planarGradientSection w) z = 0 :=
  ⟨(planarGradientSection_eq_zero_iff w z).mpr ⟨hw0, hd0⟩,
    fderiv_planarGradientSection_eq_zero_of_secondJet_zero hw hd0 hdd0⟩

theorem fderiv_fderiv_eq_zero_on_regular_frontier_of_planarScalarOperator
    {U s : Set ℂ} (hU : IsOpen U) (hsU : s ⊆ U)
    {A : ℂ → Matrix (Fin 2) (Fin 2) ℝ} {beta : ℂ → Fin 2 → ℝ} {c w : ℂ → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) U)
    (hbeta : ∀ i, ContDiffOn ℝ ∞ (fun z => beta z i) U)
    (hc : ContDiffOn ℝ ∞ c U) (hw : ContDiffOn ℝ ∞ w U)
    (hpos : ∀ z ∈ U, (A z).PosDef)
    (hpde : ∀ z ∈ s, planarScalarOperator A beta c w z = 0)
    (hzero : ∀ z ∈ U ∩ frontier s, w z = 0 ∧ fderiv ℝ w z = 0)
    (hcurve : ∀ z ∈ U ∩ frontier s, ∃ (γ : ℝ → ℂ) (τ : ℂ),
      γ 0 = z ∧ HasDerivAt γ τ 0 ∧ τ ≠ 0 ∧
        ∀ᶠ t in 𝓝 0, γ t ∈ U ∩ frontier s) :
    ∀ z ∈ U ∩ frontier s, fderiv ℝ (fderiv ℝ w) z = 0 := by
  exact fderiv_fderiv_eq_zero_on_regular_frontier_of_elliptic
    (e := Complex.orthonormalBasisOneI) hU hsU hA hbeta hc hw hpos
    (fun x hx => by
      simpa only [ellipticOperator, planarScalarOperator,
        Complex.coe_orthonormalBasisOneI] using hpde x hx)
    hzero hcurve

theorem fderiv_fderiv_eq_zero_on_flat_seam_of_planarScalarOperator
    {U : Set ℂ} (hU : IsOpen U)
    {A : ℂ → Matrix (Fin 2) (Fin 2) ℝ} {beta : ℂ → Fin 2 → ℝ} {c w : ℂ → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) U)
    (hbeta : ∀ i, ContDiffOn ℝ ∞ (fun z => beta z i) U)
    (hc : ContDiffOn ℝ ∞ c U) (hw : ContDiffOn ℝ ∞ w U)
    (hpos : ∀ z ∈ U, (A z).PosDef)
    (hpde : ∀ z ∈ U, 0 < z.im → planarScalarOperator A beta c w z = 0)
    (hzero : ∀ z ∈ U, z.im = 0 → w z = 0 ∧ fderiv ℝ w z = 0) :
    ∀ z ∈ U, z.im = 0 → fderiv ℝ (fderiv ℝ w) z = 0 := by
  have hfrontEq : frontier ({z : ℂ | 0 < z.im} ∩ U) ∩ U =
      frontier {z : ℂ | 0 < z.im} ∩ U :=
    frontier_inter_open_inter (s := {z : ℂ | 0 < z.im}) (t := U) hU
  have hfront : ∀ x ∈ U, x.im = 0 → x ∈ frontier (U ∩ {z : ℂ | 0 < z.im}) := by
    intro x hx hxim
    have hxH : x ∈ frontier {z : ℂ | 0 < z.im} := by
      rw [Complex.frontier_setOfPred_lt_im]
      exact hxim
    have hxU : x ∈ frontier ({z : ℂ | 0 < z.im} ∩ U) ∩ U := by
      rw [hfrontEq]
      exact ⟨hxH, hx⟩
    simpa only [Set.inter_comm] using hxU.1
  have him_of_mem : ∀ x ∈ U ∩ frontier (U ∩ {z : ℂ | 0 < z.im}), x.im = 0 := by
    intro x hx
    have hx1 : x ∈ frontier ({z : ℂ | 0 < z.im} ∩ U) := by
      simpa only [Set.inter_comm] using hx.2
    have hx2 : x ∈ frontier {z : ℂ | 0 < z.im} ∩ U := by
      rw [← hfrontEq]
      exact ⟨hx1, hx.1⟩
    simpa only [Complex.frontier_setOfPred_lt_im, Set.mem_ofPred_eq] using hx2.1
  intro z hz him
  refine fderiv_fderiv_eq_zero_on_regular_frontier_of_elliptic
    (e := Complex.orthonormalBasisOneI) (A := A) (beta := beta) (c := c) (w := w)
    hU inter_subset_left hA hbeta hc hw hpos ?_ ?_ ?_ z ⟨hz, hfront z hz him⟩
  · intro x hx
    simpa only [ellipticOperator, planarScalarOperator,
      Complex.coe_orthonormalBasisOneI] using hpde x hx.1 hx.2
  · intro x hx
    exact hzero x hx.1 (him_of_mem x hx)
  · intro x hx
    refine ⟨fun t : ℝ => x + (t : ℂ), 1, by simp, ?_, one_ne_zero, ?_⟩
    · simpa using (Complex.ofRealCLM.hasDerivAt.const_add x)
    · have hcont : ContinuousAt (fun t : ℝ => x + (t : ℂ)) 0 := by fun_prop
      have hnearU : ∀ᶠ t : ℝ in 𝓝 0, x + (t : ℂ) ∈ U := by
        exact hcont.preimage_mem_nhds (by simpa using hU.mem_nhds hx.1)
      filter_upwards [hnearU] with t htU
      exact ⟨htU, hfront (x + (t : ℂ)) htU (by simpa using him_of_mem x hx)⟩


end DifferentialGeometry.Analysis
