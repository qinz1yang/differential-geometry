module

public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Tactic.Linarith
public import DifferentialGeometry.Analysis.Calculus.SecondDerivative.Minimum
public import DifferentialGeometry.Analysis.InnerProductSpace.Laplacian
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.ZeroTrace.Composition

@[expose] public section

open Filter Set InnerProductSpace
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem laplacian_nonneg_of_localMin
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hmin : IsLocalMin f x) :
    0 ≤ Laplacian.laplacian f x := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  apply Finset.sum_nonneg
  intro i _
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he (v : E) : fderiv ℝ (fun q => fderiv ℝ f q v) x v =
      fderiv ℝ (fderiv ℝ f) x v v := by
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  rw [← he]
  exact secondDirectional_nonneg_of_localMin hf hmin _

theorem laplacian_nonpos_of_localMax
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hmax : IsLocalMax f x) :
    Laplacian.laplacian f x ≤ 0 := by
  have hn := laplacian_nonneg_of_localMin hf.neg hmax.neg
  change 0 ≤ Laplacian.laplacian (-f) x at hn
  simpa only [laplacian_neg, Pi.neg_apply, neg_nonneg] using hn

theorem le_of_laplacian_pos_of_le_frontier
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {s : Set E} {C : ℝ}
    (hs : IsCompact (closure s)) (hf : UpperSemicontinuousOn f (closure s))
    (hd : ∀ x ∈ interior s, ContDiffAt ℝ 2 f x)
    (hΔ : ∀ x ∈ interior s, 0 < Laplacian.laplacian f x)
    (hb : ∀ x ∈ frontier s, f x ≤ C) : ∀ x ∈ closure s, f x ≤ C := by
  intro x hx
  obtain ⟨y, hy, hmax⟩ := hf.exists_isMaxOn ⟨x, hx⟩ hs
  have hny : y ∉ interior s := by
    intro hyi
    have hm := hmax.isLocalMax (mem_of_superset (isOpen_interior.mem_nhds hyi)
      (interior_subset.trans subset_closure))
    exact (not_lt_of_ge (laplacian_nonpos_of_localMax (hd y hyi) hm)) (hΔ y hyi)
  exact (hmax hx).trans (hb y ⟨hy, hny⟩)

theorem le_of_laplacian_nonneg_of_le_frontier
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {f : E → ℝ} {s : Set E} {C : ℝ}
    (hs : IsCompact (closure s)) (hf : UpperSemicontinuousOn f (closure s))
    (hd : ∀ x ∈ interior s, ContDiffAt ℝ 2 f x)
    (hΔ : ∀ x ∈ interior s, 0 ≤ Laplacian.laplacian f x)
    (hb : ∀ x ∈ frontier s, f x ≤ C) : ∀ x ∈ closure s, f x ≤ C := by
  obtain ⟨R, hR, hbound⟩ := hs.isBounded.exists_pos_norm_le
  intro x hx
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / (R ^ 2 + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hn (y : E) : ContDiffAt ℝ 2 (fun z : E => ‖z‖ ^ 2) y :=
    contDiffAt_id.norm_sq ℝ
  have hcmp := le_of_laplacian_pos_of_le_frontier (f := fun y => f y + δ * ‖y‖ ^ 2)
    (C := C + ε) hs (hf.add (continuousOn_const.mul (continuous_norm.pow 2).continuousOn).upperSemicontinuousOn)
    (fun y hy => (hd y hy).add (contDiffAt_const.mul (hn y))) ?_ ?_ x hx
  · have hnon : 0 ≤ δ * ‖x‖ ^ 2 := mul_nonneg hδ.le (sq_nonneg _)
    linarith
  · intro y hy
    change 0 < Laplacian.laplacian (f + fun z : E => δ * ‖z‖ ^ 2) y
    rw [(hd y hy).laplacian_add (contDiffAt_const.mul (hn y))]
    have hscale : Laplacian.laplacian (fun z : E => δ * ‖z‖ ^ 2) y =
        δ * Laplacian.laplacian (fun z : E => ‖z‖ ^ 2) y :=
      laplacian_smul δ (hn y)
    rw [hscale, InnerProductSpace.laplacian_norm_sq]
    have hdim : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos
    have hp : 0 < δ * (2 * (Module.finrank ℝ E : ℝ)) := by positivity
    linarith [hΔ y hy]
  · intro y hy
    have hys := hbound y hy.1
    have hsquare : ‖y‖ ^ 2 ≤ R ^ 2 := sq_le_sq₀ (norm_nonneg _) hR.le |>.2 hys
    have hmul : δ * ‖y‖ ^ 2 ≤ ε := by
      have hh : δ * (R ^ 2 + 1) = ε := div_mul_cancel₀ ε (by positivity)
      nlinarith
    linarith [hb y hy]

theorem le_of_laplacian_nonneg_on_superlevel_of_le_frontier
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {q : E → ℝ} {s : Set E} {C : ℝ} (hs : IsCompact (closure s))
    (hq : ContinuousOn q (closure s))
    (hd : ∀ x ∈ interior s, C < q x → ContDiffAt ℝ 2 q x)
    (hΔ : ∀ x ∈ interior s, C < q x → 0 ≤ Laplacian.laplacian q x)
    (hb : ∀ x ∈ frontier s, q x ≤ C) : ∀ x ∈ closure s, q x ≤ C := by
  intro x hx
  by_contra hxC
  have hxint : x ∈ interior s := by
    by_contra hxi
    exact hxC (hb x ⟨hx, hxi⟩)
  let U : Set E := interior s ∩ {y | C < q y}
  have hq_at (y : E) (hy : y ∈ interior s) : ContinuousAt q y :=
    (hq y (subset_closure (interior_subset hy))).continuousAt
      (mem_of_superset (isOpen_interior.mem_nhds hy)
        (fun z hz => subset_closure (interior_subset hz)))
  have hUopen : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    exact inter_mem (isOpen_interior.mem_nhds hy.1)
      ((hq_at y hy.1).eventually (isOpen_Ioi.mem_nhds hy.2))
  have hxU : x ∈ U := ⟨hxint, lt_of_not_ge hxC⟩
  have hUsub : closure U ⊆ closure s :=
    (closure_mono (fun y hy => hy.1)).trans (closure_mono interior_subset)
  have hsU : IsCompact (closure U) :=
    hs.of_isClosed_subset isClosed_closure hUsub
  have hqU : ContinuousOn q (closure U) := hq.mono hUsub
  have hdU : ∀ y ∈ interior U, ContDiffAt ℝ 2 q y := by
    intro y hy
    have hyU : y ∈ U := interior_subset hy
    exact hd y hyU.1 hyU.2
  have hΔU : ∀ y ∈ interior U, 0 ≤ Laplacian.laplacian q y := by
    intro y hy
    have hyU : y ∈ U := interior_subset hy
    exact hΔ y hyU.1 hyU.2
  have hbU : ∀ y ∈ frontier U, q y ≤ C := by
    intro y hy
    have hycl : y ∈ closure s := hUsub hy.1
    by_cases hys : y ∈ interior s
    · by_contra hyC
      have hyU : y ∈ U := ⟨hys, lt_of_not_ge hyC⟩
      have hyint : y ∈ interior U := by
        rw [hUopen.interior_eq]
        exact hyU
      exact hy.2 hyint
    · exact hb y ⟨hycl, hys⟩
  have hmax := le_of_laplacian_nonneg_of_le_frontier
    (f := q) (s := U) (C := C) hsU hqU.upperSemicontinuousOn hdU hΔU hbU
  exact hxC (hmax x (subset_closure hxU))

end DifferentialGeometry.Analysis

section WeakMaximumPrincipleSource

section

noncomputable section
open Set Filter MeasureTheory
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Topology ENNReal NNReal ContDiff

namespace DeGiorgi

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem IsSubsolution.ae_le_zero_of_memH01_sub_of_ae_le
    {Ω : Set E} (hd : 2 ≤ d) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {A : EllipticCoeff d Ω} {u v : E → ℝ} (hu : IsSubsolution A u)
    (huv : MemH01 (fun x => u x - v x) Ω)
    (hv : ∀ᵐ x ∂volume.restrict Ω, v x ≤ 0) :
    ∀ᵐ x ∂volume.restrict Ω, u x ≤ 0 := by
  let : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  let hwu := hu.1.someWitness
  let hwuv := huv.1.someWitness
  let v' : E → ℝ := fun x => u x + (-1) * (u x - v x)
  let hwv : MemW1pWitness 2 v' Ω := hwu.add (hwuv.smul (-1))
  have hv' : ∀ᵐ x ∂volume.restrict Ω, v' x ≤ 0 := by
    filter_upwards [hv] with x hx
    dsimp only [v']
    linarith
  have huv' : MemH01 (fun x => u x - v' x) Ω := by
    convert huv using 1
    funext x
    dsimp only [v']
    ring
  have hβder (s : ℝ) : ‖deriv Real.smoothTransition s‖ ≤ Mst := by
    exact_mod_cast smoothTransition_nnnorm_deriv_le s
  let ψ := fun x => Real.smoothTransition (u x)
  have hψ0 : MemH01 ψ Ω :=
    MemW01p.comp_smooth_of_eq_zero_on_datum hΩ hwv huv'
      Real.smoothTransition Real.smoothTransition.contDiff Real.smoothTransition.zero hβder
      (hv'.mono fun x hx => Real.smoothTransition.zero_of_nonpos hx)
  let hψ : MemW1pWitness 2 ψ Ω := hwu.compSmoothBounded hΩ Real.smoothTransition
    Real.smoothTransition.contDiff Real.smoothTransition.zero
    ⟨(Mst : ℝ), by simpa only [Real.norm_eq_abs] using hβder⟩
  have htest := hu.2 hwu ψ hψ0 hψ (fun x => Real.smoothTransition.nonneg _)
  let b := bilinFormIntegrandOfCoeff A hwu hψ
  have hrepr (x : E) : b x = deriv Real.smoothTransition (u x) *
      inner ℝ (hwu.weakGrad x) (matMulE (A.a x) (hwu.weakGrad x)) := by
    change inner ℝ (matMulE (A.a x) (hwu.weakGrad x))
      (deriv Real.smoothTransition (u x) • hwu.weakGrad x) = _
    rw [real_inner_smul_right, real_inner_comm]
  have hβpos (s : ℝ) : 0 ≤ deriv Real.smoothTransition s :=
    Real.smoothTransition.monotone.deriv_nonneg
  have hbpos : 0 ≤ᵐ[volume.restrict Ω] b := by
    filter_upwards [A.coercive] with x hx
    rw [hrepr]
    exact mul_nonneg (hβpos _) ((mul_nonneg A.hlam.le (sq_nonneg _)).trans (hx _))
  have hbint : (∫ x in Ω, b x) = 0 := by
    apply le_antisymm
    · simpa only [bilinFormOfCoeff, b] using htest
    · exact integral_nonneg_of_ae hbpos
  have hbae : b =ᵐ[volume.restrict Ω] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hbpos
      (integrable_bilinFormIntegrandOfCoeff A hwu hψ)).mp hbint
  have hψgrad : hψ.weakGrad =ᵐ[volume.restrict Ω] 0 := by
    filter_upwards [hbae, A.coercive] with x hbx hAx
    have he : deriv Real.smoothTransition (u x) *
        (A.lam * ‖hwu.weakGrad x‖ ^ 2) ≤ 0 := by
      have hm := mul_le_mul_of_nonneg_left (hAx (hwu.weakGrad x)) (hβpos (u x))
      rw [← hrepr, hbx] at hm
      exact hm
    have hz : deriv Real.smoothTransition (u x) = 0 ∨ hwu.weakGrad x = 0 := by
      have hp := hβpos (u x)
      have hg := sq_nonneg ‖hwu.weakGrad x‖
      have hn : deriv Real.smoothTransition (u x) * ‖hwu.weakGrad x‖ ^ 2 = 0 := by
        nlinarith [A.hlam]
      rcases mul_eq_zero.mp hn with hβ | hG
      · exact Or.inl hβ
      · exact Or.inr (norm_eq_zero.mp (sq_eq_zero_iff.mp hG))
    change deriv Real.smoothTransition (u x) • hwu.weakGrad x = 0
    exact hz.elim (fun hβ => by rw [hβ, zero_smul]) (fun hG => by rw [hG, smul_zero])
  have hψLp : gradLpOfWitness hψ = 0 := by
    apply Lp.ext
    filter_upwards [hψ.weakGrad_memLp.coeFn_toLp, hψgrad,
      Lp.coeFn_zero E 2 (volume.restrict Ω)] with x hx hzx h0
    change hψ.weakGrad_memLp.toLp _ x = _
    rw [hx, hzx, h0]
  have hψAE := ae_eq_zero_of_memH01_of_gradLpOfWitness_eq_zero hd hΩ hΩb hψ0 hψ hψLp
  filter_upwards [hψAE] with x hx
  have hx' : Real.smoothTransition (u x) = 0 := by
    simpa only [ψ, Pi.zero_apply] using hx
  exact sub_nonpos.mp (by
    simpa using (Real.smoothTransition.zero_iff_nonpos.mp hx'))

theorem IsHomogeneousWeakSolution.ae_le_of_memH01_sub
    {Ω : Set E} (hd : 2 ≤ d) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {A : EllipticCoeff d Ω} {u h : E → ℝ} (hh : IsHomogeneousWeakSolution A h)
    (hu : MemW1pWitness 2 u Ω) (hhu : MemW01p 2 (fun x => h x - u x) Ω)
    {k : ℝ} (huk : ∀ᵐ x ∂volume.restrict Ω, u x ≤ k) : ∀ᵐ x ∂volume.restrict Ω, h x ≤ k := by
  let : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  let _ := hu
  let hwu := MemW1p.someWitness hh.1
  let hwk := hwu.subConst hΩ k
  have hsub : IsSubsolution A (fun x => h x - k) := by
    refine ⟨hwk.memW1p, ?_⟩
    intro hw' φ hφ0 hφ hφpos
    rw [bilinFormOfCoeff_eq_left hΩ A hw' hwk hφ]
    change bilinFormOfCoeff A hwu hφ ≤ 0
    exact le_of_eq (hh.2 hwu φ hφ0 hφ)
  have hdif : MemH01 (fun x => (h x - k) - (u x - k)) Ω := by
    simpa only [sub_sub_sub_cancel_right] using hhu
  have hle := hsub.ae_le_zero_of_memH01_sub_of_ae_le hd hΩ hΩb hdif
    (huk.mono fun x hx => sub_nonpos.mpr hx)
  filter_upwards [hle] with x hx
  exact sub_nonpos.mp hx

theorem IsHomogeneousWeakSolution.smul
    {Ω : Set E} (hΩ : IsOpen Ω) {A : EllipticCoeff d Ω} {h : E → ℝ}
    (hh : IsHomogeneousWeakSolution A h) (c : ℝ) :
    IsHomogeneousWeakSolution A (fun x => c * h x) := by
  let hw := MemW1p.someWitness hh.1
  refine ⟨(hw.smul c).memW1p, ?_⟩
  intro hc φ hφ0 hφ
  rw [bilinFormOfCoeff_eq_left hΩ A hc (hw.smul c) hφ,
    bilinFormOfCoeff_smul_left, hh.2 hw φ hφ0 hφ, mul_zero]

theorem IsHomogeneousWeakSolution.ae_abs_le_of_memH01_sub
    {Ω : Set E} (hd : 2 ≤ d) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {A : EllipticCoeff d Ω} {u h : E → ℝ} (hh : IsHomogeneousWeakSolution A h)
    (hu : MemW1pWitness 2 u Ω) (hhu : MemW01p 2 (fun x => h x - u x) Ω)
    {k : ℝ} (huk : ∀ᵐ x ∂volume.restrict Ω, |u x| ≤ k) : ∀ᵐ x ∂volume.restrict Ω, |h x| ≤ k := by
  have hup := hh.ae_le_of_memH01_sub hd hΩ hΩb hu hhu
    (huk.mono fun x hx => (le_abs_self _).trans hx)
  have hneg0 : MemW01p 2 (fun x => -1 * h x - -1 * u x) Ω := by
    simpa only [mul_sub] using hhu.smul (-1)
  have hlo := (hh.smul hΩ (-1)).ae_le_of_memH01_sub hd hΩ hΩb (hu.smul (-1)) hneg0
    (huk.mono fun x hx => by have ha := (abs_le.mp hx).1; linarith)
  filter_upwards [hup, hlo] with x hx hy
  exact abs_le.mpr ⟨by linarith, hx⟩

end DeGiorgi

end

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace DeGiorgi

variable {d : ℕ} [NeZero d]
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem IsHomogeneousWeakSolution.subConst
    {Ω : Set V} (hΩ : IsOpen Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {A : EllipticCoeff d Ω} {h : V → ℝ} (hh : IsHomogeneousWeakSolution A h) (c : ℝ) :
    IsHomogeneousWeakSolution A (fun x => h x - c) := by
  let hw := MemW1p.someWitness hh.1
  let hs := hw.subConst hΩ c
  refine ⟨hs.memW1p, ?_⟩
  intro hu φ hφ0 hφ
  rw [bilinFormOfCoeff_eq_left hΩ A hu hs hφ]
  exact hh.2 hw φ hφ0 hφ

theorem IsHomogeneousWeakSolution.ae_abs_sub_le_of_memH01_sub
    {Ω : Set V} (hd : 2 ≤ d) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {A : EllipticCoeff d Ω} {u h : V → ℝ} (hh : IsHomogeneousWeakSolution A h)
    (hu : MemW1pWitness 2 u Ω) (hhu : MemW01p 2 (fun x => h x - u x) Ω)
    (c : ℝ) {k : ℝ} (huk : ∀ᵐ x ∂volume.restrict Ω, |u x - c| ≤ k) :
    ∀ᵐ x ∂volume.restrict Ω, |h x - c| ≤ k := by
  let : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  have htrace : MemW01p 2 (fun x => (h x - c) - (u x - c)) Ω := by
    simpa only [sub_sub_sub_cancel_right] using hhu
  exact (hh.subConst hΩ c).ae_abs_le_of_memH01_sub hd hΩ hΩb (hu.subConst hΩ c) htrace huk

end DeGiorgi

end

end

section

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace DeGiorgi
open DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} [NeZero d]
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem IsSubsolution.ae_le_of_memH01_sub
    {Ω : Set V} (hd : 2 ≤ d) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {A : EllipticCoeff d Ω} {u v : V → ℝ} (hu : IsSubsolution A u)
    (hv : IsSupersolution A v) (huv : MemH01 (fun x => u x - v x) Ω) :
    ∀ᵐ x ∂volume.restrict Ω, u x ≤ v x := by
  let hwu := hu.1.someWitness
  let hwv := hv.1.someWitness
  let hw := hwu.add (hwv.smul (-1))
  have hsub : IsSubsolution A (fun x => u x - v x) := by
    refine ⟨huv.memW1p, ?_⟩
    intro hw' φ hφ0 hφ hφpos
    have hu' := hu.2 hwu φ hφ0 hφ hφpos
    have hv' := hv.2 hwv φ hφ0 hφ hφpos
    let hw'' : MemW1pWitness 2 (fun x => u x - v x) Ω :=
      { memLp := by simpa only [sub_eq_add_neg, neg_one_mul] using hw.memLp
        weakGrad := hw.weakGrad
        weakGrad_component_memLp := hw.weakGrad_component_memLp
        isWeakGrad := by simpa only [sub_eq_add_neg, neg_one_mul] using hw.isWeakGrad }
    rw [bilinFormOfCoeff_eq_left hΩ A hw' hw'' hφ]
    have hsplit : bilinFormOfCoeff A hw'' hφ =
        bilinFormOfCoeff A hwu hφ + -1 * bilinFormOfCoeff A hwv hφ := by
      change bilinFormOfCoeff A hw hφ = _
      rw [bilinFormOfCoeff_add_left, bilinFormOfCoeff_smul_left]
    rw [hsplit]
    linarith
  have hle := hsub.ae_le_zero_of_memH01_sub_of_ae_le hd hΩ hΩb
    (by simpa using huv) (Eventually.of_forall fun x => le_rfl)
  filter_upwards [hle] with x hx
  exact sub_nonpos.mp hx

theorem IsSubsolution.ae_le_zero_of_memH01
    {Ω : Set V} (hd : 2 ≤ d) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {A : EllipticCoeff d Ω} {u : V → ℝ} (hu : IsSubsolution A u)
    (hu0 : MemH01 u Ω) : ∀ᵐ x ∂volume.restrict Ω, u x ≤ 0 := by
  let : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩb.measure_lt_top⟩
  let hz : MemW1pWitness 2 (fun _ : V => (0 : ℝ)) Ω :=
    { memLp := MeasureTheory.MemLp.zero'
      weakGrad := fun _ => 0
      weakGrad_component_memLp := fun _ => MeasureTheory.MemLp.zero'
      isWeakGrad := by
        intro i φ hφ hφc hφs
        simp }
  have hsup : IsSupersolution A (fun _ : V => (0 : ℝ)) := by
    refine ⟨hz.memW1p, ?_⟩
    intro hw φ hφ0 hφ hφpos
    rw [bilinFormOfCoeff_eq_left hΩ A hw hz hφ]
    have hmat (x : V) : matMulE (A.a x) (0 : V) = 0 := by
      ext i
      simp [matMulE_apply]
    simp [bilinFormOfCoeff, bilinFormIntegrandOfCoeff, hz, hmat]
  exact hu.ae_le_of_memH01_sub hd hΩ hΩb hsup (by simpa using hu0)

end DeGiorgi

end

end
end WeakMaximumPrincipleSource
