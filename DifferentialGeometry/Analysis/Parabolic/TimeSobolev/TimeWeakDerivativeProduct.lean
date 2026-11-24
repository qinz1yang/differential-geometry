module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import DifferentialGeometry.Analysis.Integration.Lp.Curry
public import DifferentialGeometry.Analysis.Integration.Lp.ProductL2
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.WeakDerivative.FundamentalTheorem
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivativeProduct
public import DifferentialGeometry.Analysis.Parabolic.WeakEquationTensor
public import Mathlib.MeasureTheory.Function.Holder
public import DifferentialGeometry.Analysis.Integration.Lp.Lifting
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.TimeH1Multiplication

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ν : Measure E} [IsLocallyFiniteMeasure ν] {Ω : Set E}

private theorem lp_eq_zero_of_integral_test_eq_zero
    (hΩ : IsOpen Ω) (w : Lp ℝ 2 (ν.restrict Ω))
    (h : ∀ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ω → ∫ x in Ω, w x * ψ x ∂ν = 0) : w = 0 := by
  apply Lp.ext
  have hw : LocallyIntegrableOn (fun x => w x) Ω ν :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((Lp.memLp w).locallyIntegrable (by norm_num))
  have hz := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hw (by
    intro ψ hψ hψc hψs
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (fun hmem => hx (hψs hmem)), zero_smul])]
    simpa only [smul_eq_mul, mul_comm] using h ψ hψ hψc hψs)
  filter_upwards [ae_restrict_of_ae hz, ae_restrict_mem hΩ.measurableSet, Lp.coeFn_zero ℝ 2 (ν.restrict Ω)] with x hx hxΩ hx0
  rw [hx0]
  exact hx hxΩ

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem tsupport_tensor_mul_subset {η : ℝ → ℝ} {ψ : E → ℝ} :
    tsupport (fun p : ℝ × E => η p.1 * ψ p.2) ⊆ tsupport η ×ˢ tsupport ψ := by
  apply closure_minimal
  · intro p hp
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hp
    exact ⟨subset_tsupport η hp.1, subset_tsupport ψ hp.2⟩
  · exact (isClosed_tsupport η).prod (isClosed_tsupport ψ)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem hasCompactSupport_tensor_mul {η : ℝ → ℝ} {ψ : E → ℝ}
    (hη : HasCompactSupport η) (hψ : HasCompactSupport ψ) :
    HasCompactSupport (fun p : ℝ × E => η p.1 * ψ p.2) :=
  (hη.isCompact.prod hψ.isCompact).of_isClosed_subset (isClosed_tsupport _)
    tsupport_tensor_mul_subset

variable {a b : ℝ}

private theorem weak_deriv_of_spacetime_test_identity
    (hΩ : IsOpen Ω)
    (P : Lp (Lp ℝ 2 (ν.restrict Ω)) 2 (volume.restrict (Icc a b)))
    (R : Lp ℝ 2 ((volume.restrict (Icc a b)).prod (ν.restrict Ω)))
    (hweak : ∀ φ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ p, (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) P) p *
        fderiv ℝ φ p (1, 0) ∂(volume.restrict (Icc a b)).prod (ν.restrict Ω)) =
      -(∫ p, R p * φ p ∂(volume.restrict (Icc a b)).prod (ν.restrict Ω))) :
    let Q := (Lp.uncurry (μ := volume.restrict (Icc a b)) (ν := ν.restrict Ω)
      (E := ℝ) ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).toContinuousLinearMap.adjoint R
    ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
      tsupport η ⊆ Ioo a b →
      ∫ t in Ioo a b, deriv η t • P t = -∫ t in Ioo a b, η t • Q t := by
  intro Q η hη hηc hηs
  let μ := volume.restrict (Icc a b)
  have hηmem : MemLp η 2 μ := hη.continuous.memLp_of_hasCompactSupport hηc
  have hdηmem : MemLp (deriv η) 2 μ :=
    (hη.continuous_deriv (by norm_cast)).memLp_of_hasCompactSupport hηc.deriv
  have hPint : Integrable (fun t => deriv η t • P t) μ :=
    hdηmem.smul (r := 1) (Lp.memLp P) |>.integrable (by norm_num)
  have hQint : Integrable (fun t => η t • Q t) μ :=
    hηmem.smul (r := 1) (Lp.memLp Q) |>.integrable (by norm_num)
  have hspace : (∫ t, deriv η t • P t ∂μ) + (∫ t, η t • Q t ∂μ) = 0 := by
    apply lp_eq_zero_of_integral_test_eq_zero hΩ
    intro ψ hψ hψc hψs
    have hψmem : MemLp ψ 2 (ν.restrict Ω) :=
      hψ.continuous.memLp_of_hasCompactSupport hψc
    let Ψ := hψmem.toLp ψ
    have htensor := hweak (fun p => η p.1 * ψ p.2)
      ((hη.comp contDiff_fst).mul (hψ.comp contDiff_snd))
      (hasCompactSupport_tensor_mul hηc hψc)
      (tsupport_tensor_mul_subset.trans (Set.prod_mono hηs hψs))
    have hproduct (F : Lp ℝ 2 (μ.prod (ν.restrict Ω)))
        (ζ : ℝ → ℝ) (hζ : MemLp ζ 2 μ) :
        (∫ p, (hζ.toLp ζ) p.1 * inner ℝ (F p) (Ψ p.2) ∂μ.prod (ν.restrict Ω)) =
          ∫ p, F p * ζ p.1 * ψ p.2 ∂μ.prod (ν.restrict Ω) := by
      apply integral_congr_ae
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν.restrict Ω)).ae (MemLp.coeFn_toLp hζ),
        (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν.restrict Ω)).ae (MemLp.coeFn_toLp hψmem)] with p hp₁ hp₂
      simp only [hp₁, Ψ, hp₂, RCLike.inner_apply, conj_trivial]
      ring
    have hleft := Lp.integral_inner_eq_integral_uncurry_mul P (hdηmem.toLp (deriv η)) Ψ
    have hright := Lp.integral_inner_uncurryAdjoint_eq_integral_mul R (hηmem.toLp η) Ψ
    rw [hproduct _ _ hdηmem] at hleft
    rw [hproduct _ _ hηmem] at hright
    have hleft' : (∫ t, deriv η t * inner ℝ (P t) Ψ ∂μ) =
        ∫ p, (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) P) p *
          deriv η p.1 * ψ p.2 ∂μ.prod (ν.restrict Ω) := by
      rw [← hleft]
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp hdηmem] with t ht
      rw [ht]
    have hright' : (∫ t, η t * inner ℝ (Q t) Ψ ∂μ) =
        ∫ p, R p * η p.1 * ψ p.2 ∂μ.prod (ν.restrict Ω) := by
      rw [← hright]
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp hηmem] with t ht
      rw [ht]
    have hinner : inner ℝ Ψ ((∫ t, deriv η t • P t ∂μ) +
        (∫ t, η t • Q t ∂μ)) = 0 := by
      rw [inner_add_right, ← integral_inner hPint, ← integral_inner hQint]
      simp_rw [inner_smul_right, ← real_inner_comm Ψ]
      rw [hleft', hright']
      have heq : (∫ p, (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) P) p *
          deriv η p.1 * ψ p.2 ∂μ.prod (ν.restrict Ω)) =
          -(∫ p, R p * η p.1 * ψ p.2 ∂μ.prod (ν.restrict Ω)) := by
        simpa only [fderiv_tensor_mul_time (hη.differentiable (by norm_cast))
          (hψ.differentiable (by norm_cast)), mul_assoc] using htensor
      rw [heq, neg_add_cancel]
    rw [L2.inner_def] at hinner
    rw [← hinner]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hψmem] with x hx
    simp only [Ψ, hx, RCLike.inner_apply, conj_trivial]
  have hset (f : ℝ → Lp ℝ 2 (ν.restrict Ω)) :
      (∫ t in Ioo a b, f t) = ∫ t, f t ∂μ :=
    setIntegral_congr_set Ioo_ae_eq_Icc
  rw [hset, hset]
  exact eq_neg_of_add_eq_zero_left hspace

theorem exists_timeH1_of_spacetime_weak_deriv_on
    (hab : a < b) (hΩ : IsOpen Ω)
    (P : Lp (Lp ℝ 2 (ν.restrict Ω)) 2 (volume.restrict (Icc a b)))
    (R : Lp ℝ 2 ((volume.restrict (Icc a b)).prod (ν.restrict Ω)))
    (hweak : ∀ φ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ p, (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) P) p *
        fderiv ℝ φ p (1, 0) ∂(volume.restrict (Icc a b)).prod (ν.restrict Ω)) =
      -(∫ p, R p * φ p ∂(volume.restrict (Icc a b)).prod (ν.restrict Ω))) :
    let Q := (Lp.uncurry (μ := volume.restrict (Icc a b)) (ν := ν.restrict Ω)
      (E := ℝ) ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).toContinuousLinearMap.adjoint R
    ∃ w : timeH1 (Lp ℝ 2 (ν.restrict Ω)) (b - a),
      (fun t => P (a + t)) =ᵐ[timeMeasure (b - a)] w.toFun ∧
      w.deriv =ᵐ[timeMeasure (b - a)] fun t => Q (a + t) := by
  intro Q
  exact exists_timeH1_of_weak_deriv_on hab (Lp.memLp P) (Lp.memLp Q)
    (weak_deriv_of_spacetime_test_identity hΩ P R hweak)

theorem exists_timeH1_of_spacetime_weak_deriv
    (hab : a < b) (hΩ : IsOpen Ω)
    (U R : Lp ℝ 2 ((volume.restrict (Icc a b)).prod (ν.restrict Ω)))
    (hweak : ∀ φ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ p, U p * fderiv ℝ φ p (1, 0) ∂(volume.restrict (Icc a b)).prod (ν.restrict Ω)) =
        -(∫ p, R p * φ p ∂(volume.restrict (Icc a b)).prod (ν.restrict Ω))) :
    ∃ w : timeH1 (Lp ℝ 2 (ν.restrict Ω)) (b - a),
      ∀ᵐ t ∂timeMeasure (b - a),
        ((w.toFun t : E → ℝ) =ᵐ[ν.restrict Ω] fun x => U (a + t, x)) ∧
        ((w.deriv t : E → ℝ) =ᵐ[ν.restrict Ω] fun x => R (a + t, x)) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : SecondCountableTopology (Lp ℝ 2 (ν.restrict Ω)) := Lp.SecondCountableTopology
  let P := Lp.curry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) U
  have hP : ∀ φ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ p, (Lp.uncurry ℝ (by norm_num) P) p * fderiv ℝ φ p (1, 0)
        ∂(volume.restrict (Icc a b)).prod (ν.restrict Ω)) =
      -(∫ p, R p * φ p ∂(volume.restrict (Icc a b)).prod (ν.restrict Ω)) := by
    simpa only [P, Lp.uncurry_curry] using hweak
  have hex := exists_timeH1_of_spacetime_weak_deriv_on
    (E := E) (ν := ν) (Ω := Ω) (a := a) (b := b)
    hab hΩ P R hP
  obtain ⟨w, hwp, hwd⟩ := hex
  let μ₀ := volume.restrict (Icc a b)
  let ν₀ := ν.restrict Ω
  let hp₀ : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  let Uc : Lp (Lp ℝ 2 ν₀) 2 μ₀ →ₗᵢ[ℝ] Lp ℝ 2 (μ₀.prod ν₀) :=
    Lp.uncurry ℝ hp₀
  have hUc : Function.Surjective Uc := Lp.uncurry_surjective hp₀
  let Euc := LinearIsometryEquiv.ofSurjective Uc hUc
  have hAdj : Uc.toContinuousLinearMap.adjoint =
      (Lp.curry ℝ hp₀).toContinuousLinearEquiv.toContinuousLinearMap :=
    Euc.adjoint_eq_symm
  have hwd₀ : w.deriv =ᵐ[timeMeasure (b - a)]
      fun t => Uc.toContinuousLinearMap.adjoint R (a + t) := by
    simpa only [Uc, μ₀, ν₀] using hwd
  have hwd' : w.deriv =ᵐ[timeMeasure (b - a)]
      fun t => Lp.curry ℝ hp₀ R (a + t) := by
    filter_upwards [hwd₀] with t ht
    rw [ht, hAdj]
    rfl
  have hshift : MeasurePreserving (fun t : ℝ => a + t)
      (timeMeasure (b - a)) (volume.restrict (Icc a b)) := by
    have h := (measurePreserving_add_right volume a).restrict_image_emb
      (Homeomorph.addRight a).isClosedEmbedding.measurableEmbedding (Icc (0 : ℝ) (b - a))
    simpa only [timeMeasure, image_add_const_Icc, zero_add, sub_add_cancel, add_comm a] using h
  refine ⟨w, ?_⟩
  filter_upwards [hwp, hwd',
    hshift.quasiMeasurePreserving.ae (Lp.curry_coeFn (𝕜 := ℝ) (by norm_num) U),
    hshift.quasiMeasurePreserving.ae (Lp.curry_coeFn (𝕜 := ℝ) (by norm_num) R)]
    with t hwt hdt hUt hRt
  constructor
  · rw [← hwt]
    exact hUt
  · rw [hdt]
    exact hRt

open DifferentialGeometry.Analysis.Sobolev.Euclidean

theorem exists_timeH1_of_finite_weak_partial_trees {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {a b : ℝ} (hab : a < b) (hΩ : IsOpen Ω) (K : ℕ)
    (U R : ∀ n : ℕ, (Fin n → Fin d) →
      Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (hUweak : ∀ n < K, ∀ α i, ∀ᵐ t ∂volume.restrict (Icc a b),
      DeGiorgi.HasWeakPartialDeriv i
        (fun x => U (n + 1) (Fin.cons i α) (t, x)) (fun x => U n α (t, x)) Ω)
    (hRweak : ∀ n < K, ∀ α i, ∀ᵐ t ∂volume.restrict (Icc a b),
      DeGiorgi.HasWeakPartialDeriv i
        (fun x => R (n + 1) (Fin.cons i α) (t, x)) (fun x => R n α (t, x)) Ω)
    (hroot : ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ q, U 0 (fun i => Fin.elim0 i) q * fderiv ℝ φ q (1, 0)
        ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) =
        -∫ q, R 0 (fun i => Fin.elim0 i) q * φ q
          ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) :
    ∀ n ≤ K, ∀ α,
      ∃ w : timeH1 (Lp ℝ 2 (volume.restrict Ω)) (b - a),
        ∀ᵐ t ∂timeMeasure (b - a),
          ((w.toFun t : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω]
            fun x => U n α (a + t, x)) ∧
          ((w.deriv t : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω]
            fun x => R n α (a + t, x)) := by
  have hw := integral_fderiv_prod_left_eq_neg_of_finite_weak_partial_trees
    (Z := ℝ) (d := d) (μ := volume.restrict (Icc a b)) (W := Ioo a b) (Ω := Ω) K (1 : ℝ)
    (fun n α q => U n α q) (fun n α q => R n α q)
    (fun n _ α => (Lp.memLp (U n α)).locallyIntegrable (by norm_num))
    (fun n _ α => (Lp.memLp (R n α)).locallyIntegrable (by norm_num)) hUweak hRweak hroot
  intro n hn α
  exact exists_timeH1_of_spacetime_weak_deriv hab hΩ (U n α) (R n α) (hw n hn α)

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev
end

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure ν]

private theorem exists_l2_to_l1_embedding :
    ∃ J : Lp ℝ 2 ν →L[ℝ] Lp ℝ 1 ν,
      Function.Injective J ∧ ∀ z : Lp ℝ 2 ν, J z =ᵐ[ν] z := by
  let h1 : MemLp (fun _ : Y => (1 : ℝ)) 2 ν := memLp_const 1
  let one₂ := h1.toLp (fun _ : Y => (1 : ℝ))
  let B := (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).holderL ν 2 2 1
  let J := B one₂
  have hJ (z : Lp ℝ 2 ν) : J z =ᵐ[ν] z := by
    filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).coeFn_holder
      (r := 1) one₂ z, h1.coeFn_toLp] with x hx h1x
    change J z x = one₂ x * z x at hx
    change one₂ x = 1 at h1x
    simpa only [h1x, one_mul] using hx
  refine ⟨J, ?_, hJ⟩
  intro z w hzw
  apply Lp.ext
  exact (hJ z).symm.trans ((congrArg (fun f : Lp ℝ 1 ν => (f : Y → ℝ)) hzw).eventuallyEq.trans (hJ w))

theorem exists_lp_mul_of_ae_bound [TopologicalSpace.SeparableSpace (Lp ℝ 2 ν)]
    (a : X → Lp ℝ 2 ν) (ha : AEStronglyMeasurable a μ)
    (b : Lp (Lp ℝ 2 ν) 2 μ) {K : ℝ}
    (hbound : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, |a t x| ≤ K) :
    ∃ w : Lp (Lp ℝ 2 ν) 2 μ,
      (∀ᵐ t ∂μ, w t =ᵐ[ν] fun x => a t x * b t x) ∧
      ∀ᵐ t ∂μ, ‖w t‖ ≤ K * ‖b t‖ := by
  obtain ⟨J, hJinj, hJ⟩ := exists_l2_to_l1_embedding (ν := ν)
  let B := (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).holderL ν 2 2 1
  have hg : AEStronglyMeasurable (fun t => B (a t) (b t)) μ :=
    B.aestronglyMeasurable_comp₂ ha (Lp.aestronglyMeasurable b)
  have hex : ∀ᵐ t ∂μ, ∃ e : Lp ℝ 2 ν,
      J e = B (a t) (b t) ∧ ‖e‖ ≤ K * ‖b t‖ := by
    filter_upwards [hbound] with t ht
    have htop : MemLp (fun x => a t x) ∞ ν :=
      memLp_top_of_bound (Lp.aestronglyMeasurable (a t)) K (by simpa only [Real.norm_eq_abs] using ht)
    have hp : MemLp (fun x => a t x * b t x) 2 ν := htop.mul (Lp.memLp (b t))
    let e := hp.toLp (fun x => a t x * b t x)
    refine ⟨e, ?_, ?_⟩
    · apply Lp.ext
      filter_upwards [hJ e, hp.coeFn_toLp,
        (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).coeFn_holder (r := 1) (a t) (b t)]
        with x hjx hex hbx
      change B (a t) (b t) x = a t x * b t x at hbx
      rw [hjx, hex, hbx]
    · apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [hp.coeFn_toLp, ht] with x hx htx
      rw [hx, norm_mul]
      exact mul_le_mul_of_nonneg_right htx (norm_nonneg _)
  obtain ⟨w, hw, hwnorm⟩ := exists_lp_lift_of_ae_exists_norm_le J.continuous hJinj hg
    ((Lp.memLp b).norm.const_mul K) hex
  refine ⟨w, ?_, hwnorm⟩
  filter_upwards [hw] with t ht
  filter_upwards [hJ (w t),
    (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).coeFn_holder (r := 1) (a t) (b t)] with x hjx hbx
  change B (a t) (b t) x = a t x * b t x at hbx
  rw [← hjx, ht, hbx]

end MeasureTheory

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] {T : ℝ}

theorem exists_timeH1_mul_of_ae_bound
    (u v : timeH1 (Lp ℝ 2 μ) T) {K L : ℝ}
    (hu : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂μ, |u.toFun t x| ≤ K)
    (hud : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂μ, |u.deriv t x| ≤ L)
    (w₀ : Lp ℝ 2 μ) (hinit : w₀ =ᵐ[μ] fun x => u.initial x * v.initial x) :
    ∃ w : timeH1 (Lp ℝ 2 μ) T,
      w.initial = w₀ ∧
      (∀ t ∈ Icc (0 : ℝ) T, w.toFun t =ᵐ[μ] fun x => u.toFun t x * v.toFun t x) ∧
      (∀ᵐ t ∂timeMeasure T,
        w.deriv t =ᵐ[μ] fun x => u.deriv t x * v.toFun t x + u.toFun t x * v.deriv t x) := by
  let B := (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).holderL μ 2 2 1
  obtain ⟨J, hJinj, hJ⟩ := MeasureTheory.exists_l2_to_l1_embedding (ν := μ)
  have hv : v.toFunL2 =ᵐ[timeMeasure T] v.toFun := coeFn_ofContinuousOn v.continuousOn_toFun
  obtain ⟨q₁, hq₁, _⟩ := exists_lp_mul_of_ae_bound (fun t => u.deriv t)
    (Lp.aestronglyMeasurable u.deriv) v.toFunL2 hud
  obtain ⟨q₂, hq₂, _⟩ := exists_lp_mul_of_ae_bound u.toFun
    (memLp_of_continuousOn u.continuousOn_toFun).aestronglyMeasurable v.deriv hu
  obtain ⟨z, hz0, hz, hzd⟩ := exists_timeH1_bilin B u v
  let w : timeH1 (Lp ℝ 2 μ) T := timeH1.mk w₀ (q₁ + q₂)
  obtain ⟨Jw, hJw0, hJw, hJwd⟩ := exists_timeH1_comp_clm J w
  have hEq : Jw = z := by
    apply timeH1.ext
    · rw [hJw0, hz0]
      apply Lp.ext
      filter_upwards [hJ w₀, hinit,
        (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).coeFn_holder (r := 1) u.initial v.initial]
        with x hjx hix hbx
      change B u.initial v.initial x = u.initial x * v.initial x at hbx
      change J w₀ x = _
      rw [hjx, hix, hbx]
    · apply Lp.ext
      filter_upwards [hJwd, hzd, hq₁, hq₂, hv, Lp.coeFn_add q₁ q₂] with t hJt hzt hqt₁ hqt₂ hvt hqt
      rw [hJt, hzt]
      change J ((q₁ + q₂) t) = _
      rw [hqt, Pi.add_apply, map_add, ← hvt]
      apply Lp.ext
      filter_upwards [hJ (q₁ t), hJ (q₂ t), hqt₁, hqt₂,
        Lp.coeFn_add (J (q₁ t)) (J (q₂ t)),
        Lp.coeFn_add (B (u.deriv t) (v.toFunL2 t)) (B (u.toFun t) (v.deriv t)),
        (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).coeFn_holder (r := 1) (u.deriv t) (v.toFunL2 t),
        (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).coeFn_holder (r := 1) (u.toFun t) (v.deriv t)]
        with x hj₁ hj₂ hq₁x hq₂x hs₁ hs₂ hb₁ hb₂
      change B (u.deriv t) (v.toFunL2 t) x = u.deriv t x * v.toFunL2 t x at hb₁
      change B (u.toFun t) (v.deriv t) x = u.toFun t x * v.deriv t x at hb₂
      simp only [hs₁, hs₂, Pi.add_apply, hj₁, hj₂, hq₁x, hq₂x, hb₁, hb₂]
  refine ⟨w, rfl, ?_, ?_⟩
  · intro t ht
    have hval : J (w.toFun t) = B (u.toFun t) (v.toFun t) := by
      rw [← hJw t ht, hEq, hz t ht]
    filter_upwards [hJ (w.toFun t),
      (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).coeFn_holder (r := 1) (u.toFun t) (v.toFun t)]
      with x hjx hbx
    change B (u.toFun t) (v.toFun t) x = u.toFun t x * v.toFun t x at hbx
    rw [← hjx, hval, hbx]
  · filter_upwards [hq₁, hq₂, hv, Lp.coeFn_add q₁ q₂] with t hqt₁ hqt₂ hvt hqt
    change (q₁ + q₂) t =ᵐ[μ] _
    rw [hqt, Pi.add_apply]
    filter_upwards [hqt₁, hqt₂, Lp.coeFn_add (q₁ t) (q₂ t)] with x hx₁ hx₂ hx
    simp only [hx, Pi.add_apply, hx₁, hx₂, hvt]

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev
