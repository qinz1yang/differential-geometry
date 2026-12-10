module

public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Rellich.Vector
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.ZeroBoundaryGraph
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.DirichletEnergy.WeakLowerSemicontinuity

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Elliptic.Euclidean

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem integral_sq_eq_norm_sq {v : E → ℝ} (hv : MemLp v 2 (volume.restrict Ω)) :
    (∫ x in Ω, v x ^ 2) = ‖hv.toLp v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

theorem integral_mul_le_norm_mul_norm {f g : E → ℝ} (hf : MemLp f 2 (volume.restrict Ω))
    (hg : MemLp g 2 (volume.restrict Ω)) :
    |∫ x in Ω, f x * g x| ≤ ‖hf.toLp f‖ * ‖hg.toLp g‖ := by
  have h := abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)
  rw [L2.inner_def] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]
  simp [mul_comm]

theorem memLp_weight_mul {c : E → ℝ} (hcm : Measurable c) {B : ℝ}
    (hB : ∀ᵐ x ∂(volume.restrict Ω), |c x| ≤ B) {a : E → ℝ}
    (ha : MemLp a 2 (volume.restrict Ω)) : MemLp (fun x => c x * a x) 2 (volume.restrict Ω) := by
  refine MemLp.of_le_mul (g := a) (c := B) ha
    (hcm.aestronglyMeasurable.mul ha.aestronglyMeasurable) ?_
  filter_upwards [hB] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

theorem integrable_weight_sq {c : E → ℝ} (hcm : Measurable c) {B : ℝ}
    (hB : ∀ᵐ x ∂(volume.restrict Ω), |c x| ≤ B) {a : E → ℝ}
    (ha : MemLp a 2 (volume.restrict Ω)) :
    Integrable (fun x => c x * a x ^ 2) (volume.restrict Ω) := by
  have := (memLp_weight_mul hcm hB ha).integrable_mul ha
  refine this.congr ?_
  filter_upwards with x
  simp [sq, mul_assoc]

theorem abs_integral_weight_sq_sub_le {c : E → ℝ} (hcm : Measurable c) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ᵐ x ∂(volume.restrict Ω), |c x| ≤ B) {a b : E → ℝ}
    (ha : MemLp a 2 (volume.restrict Ω)) (hb : MemLp b 2 (volume.restrict Ω)) :
    |(∫ x in Ω, c x * a x ^ 2) - ∫ x in Ω, c x * b x ^ 2| ≤
      B * ((eLpNorm (fun x => a x - b x) 2 (volume.restrict Ω)).toReal *
        ((eLpNorm a 2 (volume.restrict Ω)).toReal +
          (eLpNorm b 2 (volume.restrict Ω)).toReal)) := by
  have hab : MemLp (fun x => a x - b x) 2 (volume.restrict Ω) := ha.sub hb
  have hsum : MemLp (fun x => a x + b x) 2 (volume.restrict Ω) := ha.add hb
  have hF : MemLp (fun x => c x * (a x - b x)) 2 (volume.restrict Ω) :=
    memLp_weight_mul hcm hB hab
  have hid : (∫ x in Ω, c x * a x ^ 2) - ∫ x in Ω, c x * b x ^ 2 =
      ∫ x in Ω, (c x * (a x - b x)) * (a x + b x) := by
    rw [← integral_sub (integrable_weight_sq hcm hB ha) (integrable_weight_sq hcm hB hb)]
    apply integral_congr_ae
    filter_upwards with x
    ring
  rw [hid]
  refine (integral_mul_le_norm_mul_norm hF hsum).trans ?_
  have h1 : ‖hF.toLp _‖ ≤ B * ‖hab.toLp _‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hF.coeFn_toLp, hab.coeFn_toLp, hB] with x hx hy hz
    rw [hx, hy, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)
  have h2 : ‖hsum.toLp _‖ ≤ ‖ha.toLp a‖ + ‖hb.toLp b‖ := by
    have := norm_add_le (ha.toLp a) (hb.toLp b)
    rwa [← MemLp.toLp_add] at this
  simp only [Lp.norm_toLp] at h1 h2 ⊢
  have hn1 : 0 ≤ (eLpNorm (fun x => a x + b x) 2 (volume.restrict Ω)).toReal :=
    ENNReal.toReal_nonneg
  calc _ ≤ (B * (eLpNorm (fun x => a x - b x) 2 (volume.restrict Ω)).toReal) *
        ((eLpNorm a 2 (volume.restrict Ω)).toReal + (eLpNorm b 2 (volume.restrict Ω)).toReal) :=
        mul_le_mul h1 h2 hn1 (mul_nonneg hB0 ENNReal.toReal_nonneg)
    _ = _ := by ring

variable [NeZero d]

def h01Wit {v : E → ℝ} (hv : DeGiorgi.MemW01p 2 v Ω) : DeGiorgi.MemW1pWitness 2 v Ω :=
  Classical.choose hv.2

omit [NeZero d] in
theorem gradient_coordinate_sum_le {u : E → ℝ}
    (hu : DeGiorgi.MemW1pWitness 2 u Ω) :
    (∑ j : Fin d, eLpNorm (fun x => hu.weakGrad x j) 2 (volume.restrict Ω)) ≤
      ENNReal.ofReal ((d : ℝ) * ‖DeGiorgi.gradLpOfWitness hu‖) := by
  have hnorm : eLpNorm hu.weakGrad 2 (volume.restrict Ω) =
      ENNReal.ofReal ‖DeGiorgi.gradLpOfWitness hu‖ := by
    rw [DeGiorgi.gradLpOfWitness, Lp.norm_toLp,
      ENNReal.ofReal_toReal hu.weakGrad_memLp.eLpNorm_lt_top.ne]
  have hcoord (j : Fin d) : eLpNorm (fun x => hu.weakGrad x j) 2 (volume.restrict Ω) ≤
      ENNReal.ofReal ‖DeGiorgi.gradLpOfWitness hu‖ := by
    rw [← hnorm]
    exact eLpNorm_mono_ae (hu.weakGrad_component_memLp j).aestronglyMeasurable
      (Eventually.of_forall fun x => PiLp.norm_apply_le _ j)
  calc
    _ ≤ ∑ _j : Fin d, ENNReal.ofReal ‖DeGiorgi.gradLpOfWitness hu‖ :=
      Finset.sum_le_sum fun j _ => hcoord j
    _ = ENNReal.ofReal (∑ _j : Fin d, ‖DeGiorgi.gradLpOfWitness hu‖) :=
      (ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _).symm
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

omit [NeZero d] in
theorem gradLp_eq_of_weak (hΩ : IsOpen Ω) {v : E → ℝ} (hw : DeGiorgi.MemW1pWitness 2 v Ω)
    (G : Lp E 2 (volume.restrict Ω))
    (hG : ∀ i : Fin d, DeGiorgi.HasWeakPartialDeriv i (fun x => G x i) v Ω) :
    DeGiorgi.gradLpOfWitness hw = G := by
  have hcoord (i : Fin d) : (fun x => hw.weakGrad x i) =ᵐ[volume.restrict Ω]
      (fun x => G x i) :=
    DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ (hw.isWeakGrad i) (hG i)
      ((hw.weakGrad_component_memLp i).locallyIntegrable (by norm_num))
      (((Lp.memLp G).eval_piLp i).locallyIntegrable (by norm_num))
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hcoord, hw.weakGrad_memLp.coeFn_toLp] with x hx h₁x
  change hw.weakGrad_memLp.toLp hw.weakGrad x = G x
  rw [h₁x]
  exact PiLp.ext hx

theorem exists_limit (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {f : ℕ → E → ℝ} (hf : ∀ n, DeGiorgi.MemW01p 2 (f n) Ω) {R C : ℝ}
    (hR : ∀ n, eLpNorm (f n) 2 (volume.restrict Ω) ≤ ENNReal.ofReal R)
    (hC : ∀ n, ‖DeGiorgi.gradLpOfWitness (h01Wit (hf n))‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (w : E → ℝ) (hw : DeGiorgi.MemW01p 2 w Ω), StrictMono φ ∧
      Tendsto (fun n => eLpNorm (fun x => f (φ n) x - w x) 2 (volume.restrict Ω)) atTop
        (𝓝 0) ∧
      ∀ z, Tendsto (fun n => ⟪DeGiorgi.gradLpOfWitness (h01Wit (hf (φ n))), z⟫_ℝ) atTop
        (𝓝 ⟪DeGiorgi.gradLpOfWitness (h01Wit hw), z⟫_ℝ) := by
  let R' : ℝ := max R ((d : ℝ) * C)
  obtain ⟨φ, v, hφ, hv, hlim⟩ :=
    DifferentialGeometry.Analysis.Sobolev.rellich_kondrachov_W01p_seq_coordinates
    (ι := Unit) hΩ hΩb (p := 2) (by norm_num) (by norm_num) (fun _ n => f n)
    (fun _ n => hf n) (fun _ => R')
    (fun _ n => (hR n).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    (fun _ n => (gradient_coordinate_sum_le (h01Wit (hf n))).trans
      (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (hC n) (Nat.cast_nonneg d)).trans
        (le_max_right _ _))))
  obtain ⟨hw, σ, G, hσ, hGC, hweak, hG⟩ :=
    Sobolev.Euclidean.exists_weakly_convergent_gradients_of_tendsto_eLpNorm hΩ
    (f := fun n => f (φ n)) (v := v ()) (fun n => hf (φ n)) (hv ()) (C := C)
    (fun n => hC (φ n)) (hlim ())
  refine ⟨φ ∘ σ, v (), hw, hφ.comp hσ, (hlim ()).comp hσ.tendsto_atTop, ?_⟩
  rw [gradLp_eq_of_weak hΩ (h01Wit hw) G hG]
  exact hweak

theorem dir_congr (hΩ : IsOpen Ω) {v : E → ℝ} (h₁ h₂ : DeGiorgi.MemW1pWitness 2 v Ω) :
    (∫ x in Ω, ‖h₁.weakGrad x‖ ^ 2) = ∫ x in Ω, ‖h₂.weakGrad x‖ ^ 2 := by
  apply integral_congr_ae
  filter_upwards [DeGiorgi.MemW1pWitness.ae_eq hΩ h₁ h₂] with x hx
  rw [hx]

omit [NeZero d] in
theorem dir_smul {v : E → ℝ} (hv : DeGiorgi.MemW1pWitness 2 v Ω) (c : ℝ) :
    (∫ x in Ω, ‖(hv.smul c).weakGrad x‖ ^ 2) =
      c ^ 2 * ∫ x in Ω, ‖hv.weakGrad x‖ ^ 2 := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  change ‖c • hv.weakGrad x‖ ^ 2 = _
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem norm_sq_le_of_weak {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {V : ℕ → H} {G : H} (hw : ∀ z, Tendsto (fun n => ⟪V n, z⟫_ℝ) atTop (𝓝 ⟪G, z⟫_ℝ))
    {a : ℝ}
    (ha : Tendsto (fun n => ‖V n‖ ^ 2) atTop (𝓝 a)) : ‖G‖ ^ 2 ≤ a := by
  have h1 : Tendsto (fun n => 2 * ⟪V n, G⟫_ℝ - ‖G‖ ^ 2) atTop
      (𝓝 (2 * ⟪G, G⟫_ℝ - ‖G‖ ^ 2)) :=
    ((hw G).const_mul 2).sub_const _
  rw [real_inner_self_eq_norm_sq, show 2 * ‖G‖ ^ 2 - ‖G‖ ^ 2 = ‖G‖ ^ 2 by ring] at h1
  refine le_of_tendsto_of_tendsto h1 ha (Eventually.of_forall fun n => ?_)
  have := sq_nonneg ‖V n - G‖
  have h2 : ‖V n - G‖ ^ 2 = ‖V n‖ ^ 2 - 2 * ⟪V n, G⟫_ℝ + ‖G‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_comm]
    ring
  nlinarith [norm_nonneg (V n - G)]

end DifferentialGeometry.Analysis.Elliptic.Euclidean

section RayleighEulerLagrangeSource

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Elliptic.Euclidean

variable {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
theorem inner_gradLp_eq_integral {u φ : E → ℝ} (hu : DeGiorgi.MemW1pWitness 2 u Ω)
    (hφ : DeGiorgi.MemW1pWitness 2 φ Ω) :
    ⟪DeGiorgi.gradLpOfWitness hu, DeGiorgi.gradLpOfWitness hφ⟫_ℝ =
      ∫ x in Ω, ⟪hu.weakGrad x, hφ.weakGrad x⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.weakGrad_memLp.coeFn_toLp, hφ.weakGrad_memLp.coeFn_toLp] with x hx hy
  change ⟪hu.weakGrad_memLp.toLp hu.weakGrad x, hφ.weakGrad_memLp.toLp hφ.weakGrad x⟫_ℝ = _
  rw [hx, hy]

omit [NeZero d] in
theorem gradLp_add_smul {u φ : E → ℝ} (hu : DeGiorgi.MemW1pWitness 2 u Ω)
    (hφ : DeGiorgi.MemW1pWitness 2 φ Ω) (t : ℝ) :
    DeGiorgi.gradLpOfWitness (hu.add (hφ.smul t)) =
      DeGiorgi.gradLpOfWitness hu + t • DeGiorgi.gradLpOfWitness hφ := by
  apply Lp.ext
  filter_upwards [(hu.add (hφ.smul t)).weakGrad_memLp.coeFn_toLp, hu.weakGrad_memLp.coeFn_toLp,
    hφ.weakGrad_memLp.coeFn_toLp, Lp.coeFn_add (DeGiorgi.gradLpOfWitness hu)
      (t • DeGiorgi.gradLpOfWitness hφ),
    Lp.coeFn_smul t (DeGiorgi.gradLpOfWitness hφ)] with x h1 h2 h3 h4 h5
  change (hu.add (hφ.smul t)).weakGrad_memLp.toLp _ x = _
  rw [h1, h4]
  simp only [Pi.add_apply, h5, Pi.smul_apply]
  change hu.weakGrad x + t • hφ.weakGrad x = _
  congr 1
  · exact h2.symm
  · rw [show (DeGiorgi.gradLpOfWitness hφ) x = hφ.weakGrad x from h3]

omit [NeZero d] in
theorem integral_weight_sq_add {c : E → ℝ} (hcm : Measurable c) {B : ℝ}
    (hB : ∀ᵐ x ∂(volume.restrict Ω), |c x| ≤ B) {a b : E → ℝ}
    (ha : MemLp a 2 (volume.restrict Ω)) (hb : MemLp b 2 (volume.restrict Ω)) (t : ℝ) :
    (∫ x in Ω, c x * (a x + t * b x) ^ 2) = (∫ x in Ω, c x * a x ^ 2) +
      2 * t * (∫ x in Ω, c x * a x * b x) + t ^ 2 * ∫ x in Ω, c x * b x ^ 2 := by
  have h1 := integrable_weight_sq hcm hB ha
  have h2 : Integrable (fun x => c x * a x * b x) (volume.restrict Ω) :=
    (memLp_weight_mul hcm hB ha).integrable_mul hb
  have h3 := integrable_weight_sq hcm hB hb
  have : (fun x => c x * (a x + t * b x) ^ 2) = fun x =>
      (c x * a x ^ 2 + (2 * t) * (c x * a x * b x)) + t ^ 2 * (c x * b x ^ 2) := by
    ext x
    ring
  have hs1 : Integrable (fun x => c x * a x ^ 2 + 2 * t * (c x * a x * b x))
      (volume.restrict Ω) := h1.add (h2.const_mul _)
  rw [this, integral_add hs1 (h3.const_mul _), integral_add h1 (h2.const_mul _),
    integral_const_mul, integral_const_mul]

theorem eq_zero_of_quadratic_nonneg {L M : ℝ} (h : ∀ t : ℝ, 0 ≤ 2 * t * L + t ^ 2 * M) :
    L = 0 := by
  by_contra hL
  have hM : 0 < |M| + 1 := by positivity
  have := h (-L / (|M| + 1))
  have h2 : 2 * (-L / (|M| + 1)) * L + (-L / (|M| + 1)) ^ 2 * M =
      -L ^ 2 / (|M| + 1) ^ 2 * (2 * (|M| + 1) - M) := by
    field_simp
    ring
  rw [h2] at this
  have h3 : 0 < 2 * (|M| + 1) - M := by
    nlinarith [le_abs_self M]
  have h4 : 0 < L ^ 2 := by positivity
  have h5 : 0 < L ^ 2 / (|M| + 1) ^ 2 * (2 * (|M| + 1) - M) := by positivity
  have h6 : -L ^ 2 / (|M| + 1) ^ 2 * (2 * (|M| + 1) - M) =
      -(L ^ 2 / (|M| + 1) ^ 2 * (2 * (|M| + 1) - M)) := by ring
  linarith

theorem weak_euler_lagrange (hΩ : IsOpen Ω) {ρ W : E → ℝ} (hρm : Measurable ρ)
    (hWm : Measurable W) {B : ℝ} (hρB : ∀ x ∈ Ω, |ρ x| ≤ B) (hWB : ∀ x ∈ Ω, |W x| ≤ B)
    {u : E → ℝ} (hu0 : DeGiorgi.MemW01p 2 u Ω) (hu : DeGiorgi.MemW1pWitness 2 u Ω) {μ : ℝ}
    (hN : (∫ x in Ω, ρ x * u x ^ 2) = 1)
    (hQ : (∫ x in Ω, ‖hu.weakGrad x‖ ^ 2) + ∫ x in Ω, W x * u x ^ 2 = μ)
    (hmin : ∀ v : E → ℝ, DeGiorgi.MemW01p 2 v Ω → ∀ hv : DeGiorgi.MemW1pWitness 2 v Ω,
      μ * (∫ x in Ω, ρ x * v x ^ 2) ≤
        (∫ x in Ω, ‖hv.weakGrad x‖ ^ 2) + ∫ x in Ω, W x * v x ^ 2)
    {φ : E → ℝ} (hφ0 : DeGiorgi.MemW01p 2 φ Ω) (hφ : DeGiorgi.MemW1pWitness 2 φ Ω) :
    (∫ x in Ω, ⟪hu.weakGrad x, hφ.weakGrad x⟫_ℝ) =
      ∫ x in Ω, ((μ * ρ x - W x) * u x) * φ x := by
  have hρae : ∀ᵐ x ∂(volume.restrict Ω), |ρ x| ≤ B :=
    ae_restrict_of_forall_mem hΩ.measurableSet hρB
  have hWae : ∀ᵐ x ∂(volume.restrict Ω), |W x| ≤ B :=
    ae_restrict_of_forall_mem hΩ.measurableSet hWB
  have huL := hu.memLp
  have hφL := hφ.memLp
  have hinner := inner_gradLp_eq_integral hu hφ
  have hGsq := Sobolev.Euclidean.norm_gradLpOfWitness_sq_eq_integral hu
  have hHsq := Sobolev.Euclidean.norm_gradLpOfWitness_sq_eq_integral hφ
  have hWuφ : Integrable (fun x => W x * u x * φ x) (volume.restrict Ω) :=
    (memLp_weight_mul hWm hWae huL).integrable_mul hφL
  have hρuφ : Integrable (fun x => ρ x * u x * φ x) (volume.restrict Ω) :=
    (memLp_weight_mul hρm hρae huL).integrable_mul hφL
  have key : ∀ t : ℝ, 0 ≤ 2 * t * (⟪DeGiorgi.gradLpOfWitness hu, DeGiorgi.gradLpOfWitness hφ⟫_ℝ +
      (∫ x in Ω, W x * u x * φ x) - μ * ∫ x in Ω, ρ x * u x * φ x) +
      t ^ 2 * (‖DeGiorgi.gradLpOfWitness hφ‖ ^ 2 + (∫ x in Ω, W x * φ x ^ 2) -
        μ * ∫ x in Ω, ρ x * φ x ^ 2) := by
    intro t
    have hv0 : DeGiorgi.MemW01p 2 (fun x => u x + t * φ x) Ω := hu0.add (hφ0.smul t)
    have h := hmin _ hv0 (hu.add (hφ.smul t))
    rw [← Sobolev.Euclidean.norm_gradLpOfWitness_sq_eq_integral (hu.add (hφ.smul t)), gradLp_add_smul,
      integral_weight_sq_add hWm hWae huL hφL t,
      integral_weight_sq_add hρm hρae huL hφL t] at h
    have hexp : ‖DeGiorgi.gradLpOfWitness hu + t • DeGiorgi.gradLpOfWitness hφ‖ ^ 2 =
        ‖DeGiorgi.gradLpOfWitness hu‖ ^ 2 + 2 * t * ⟪DeGiorgi.gradLpOfWitness hu,
          DeGiorgi.gradLpOfWitness hφ⟫_ℝ + t ^ 2 * ‖DeGiorgi.gradLpOfWitness hφ‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    rw [hexp] at h
    have hμN : μ * (∫ x in Ω, ρ x * u x ^ 2) = μ := by rw [hN, mul_one]
    nlinarith [hμN, hGsq, hQ]
  have hL := eq_zero_of_quadratic_nonneg key
  rw [← hinner]
  have hrhs : (∫ x in Ω, ((μ * ρ x - W x) * u x) * φ x) =
      μ * (∫ x in Ω, ρ x * u x * φ x) - ∫ x in Ω, W x * u x * φ x := by
    rw [← integral_const_mul, ← integral_sub (hρuφ.const_mul μ) hWuφ]
    apply integral_congr_ae
    filter_upwards with x
    ring
  rw [hrhs]
  linarith

end DifferentialGeometry.Analysis.Elliptic.Euclidean

end

end RayleighEulerLagrangeSource
