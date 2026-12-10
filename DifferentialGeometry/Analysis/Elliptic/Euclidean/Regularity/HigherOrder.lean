module

public import DifferentialGeometry.Analysis.Elliptic.Euclidean.Regularity.CoefficientDerivative
public import DifferentialGeometry.Analysis.Elliptic.Euclidean.Regularity.DifferenceQuotient
public import DifferentialGeometry.Analysis.Elliptic.Euclidean.Restriction
public import DifferentialGeometry.Analysis.Elliptic.Euclidean.WeakFormulation
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Commutation
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Divergence
public import DifferentialGeometry.Analysis.Sobolev.Tools.DifferenceQuotient.LocalWeakLimit
public import DifferentialGeometry.External.DeGiorgi.WeakFormulation.ExistenceTheory

public section

section

noncomputable section

open MeasureTheory Set
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Sobolev.Nirenberg.H2Regularity

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem exists_memLp_hasWeakPartialDeriv_weakGrad
    {Omega : Set E} (hOmega : IsOpen Omega)
    {A : DeGiorgi.EllipticCoeff d Omega} {u f : E → ℝ}
    (hu : DeGiorgi.MemW1pWitness 2 u Omega)
    (hf : MemLp f 2 ((volume : Measure E).restrict Omega))
    (hweak : ∀ v, DeGiorgi.MemH01 v Omega →
      ∀ hv : DeGiorgi.MemW1pWitness 2 v Omega,
        DeGiorgi.bilinFormOfCoeff A hu hv =
          ∫ x in Omega, f x * v x ∂(volume : Measure E))
    (B : SmoothEllipticBilinearForm d Set.univ)
    {rho : ℝ} (hrho : rho ≠ 0)
    {eta : E → ℝ} (heta : ContDiff ℝ (⊤ : ℕ∞) eta)
    (heta_cpt : HasCompactSupport eta)
    (heta_range : Set.range eta ⊆ Set.Icc (0 : ℝ) 1)
    {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hK_Omega : Metric.cthickening R₀ (tsupport eta) ⊆ Omega)
    (hcoeff : ∀ x ∈ Metric.cthickening R₀ (tsupport eta),
      ∀ i j : Fin d, A.a x i j = rho * B.a x i j)
    {V : Set E} (hV_open : IsOpen V)
    (heta_one : ∀ x ∈ V, eta x = 1)
    (i k : Fin d) :
    ∃ G : E → ℝ,
      MemLp G 2 ((volume : Measure E).restrict V) ∧
      DeGiorgi.HasWeakPartialDeriv (d := d) k G
        (fun x => hu.weakGrad x i) V := by
  obtain ⟨M, hM, hbound⟩ := exists_eLpNorm_diffQuot_weakGrad_le hOmega hu hf hweak B hrho
    heta heta_cpt heta_range hK_Omega hcoeff hV_open.measurableSet heta_one i k
  have hV_tsupp : closure V ⊆ tsupport eta := by
    apply closure_minimal _ (isClosed_tsupport eta)
    intro x hx
    apply subset_tsupport eta
    change eta x ≠ 0
    rw [heta_one x hx]
    exact one_ne_zero
  have hV_compact : IsCompact (closure V) :=
    heta_cpt.isCompact.of_isClosed_subset isClosed_closure hV_tsupp
  have hroom : Metric.cthickening R₀ (closure V) ⊆ Omega :=
    (Metric.cthickening_subset_of_subset R₀ hV_tsupp).trans hK_Omega
  obtain ⟨G, hG_l2, hG_weak, _hG_norm⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_memLp_hasWeakPartialDeriv_of_uniform_diffQuot_bound
      (d := d) hOmega hV_open hR₀ hroom
      (hu.weakGrad_component_memLp i) k hM
      (fun h _ hle => hbound h hle)
  exact ⟨G, hG_l2, hG_weak⟩

theorem memWkp_two_of_bilinFormOfCoeff_eq_integral_of_cutoff
    {Omega : Set E} (hOmega : IsOpen Omega)
    {A : DeGiorgi.EllipticCoeff d Omega} {u f : E → ℝ}
    (hu : DeGiorgi.MemW1pWitness 2 u Omega)
    (hf : MemLp f 2 ((volume : Measure E).restrict Omega))
    (hweak : ∀ v, DeGiorgi.MemH01 v Omega →
      ∀ hv : DeGiorgi.MemW1pWitness 2 v Omega,
        DeGiorgi.bilinFormOfCoeff A hu hv =
          ∫ x in Omega, f x * v x ∂(volume : Measure E))
    (B : SmoothEllipticBilinearForm d Set.univ)
    {rho : ℝ} (hrho : rho ≠ 0)
    {eta : E → ℝ} (heta : ContDiff ℝ (⊤ : ℕ∞) eta)
    (heta_cpt : HasCompactSupport eta)
    (heta_range : Set.range eta ⊆ Set.Icc (0 : ℝ) 1)
    {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hK_Omega : Metric.cthickening R₀ (tsupport eta) ⊆ Omega)
    (hcoeff : ∀ x ∈ Metric.cthickening R₀ (tsupport eta),
      ∀ i j : Fin d, A.a x i j = rho * B.a x i j)
    {V : Set E} (hV_open : IsOpen V)
    (heta_one : ∀ x ∈ V, eta x = 1) :
    MemWkp (d := d) 2 2 u V := by
  have hV_tsupp : closure V ⊆ tsupport eta := by
    apply closure_minimal _ (isClosed_tsupport eta)
    intro x hx
    apply subset_tsupport eta
    change eta x ≠ 0
    rw [heta_one x hx]
    exact one_ne_zero
  have htsupp_K : tsupport eta ⊆ Metric.cthickening R₀ (tsupport eta) :=
    Metric.self_subset_cthickening (tsupport eta)
  have hV_Omega : V ⊆ Omega :=
    ((subset_closure.trans hV_tsupp).trans htsupp_K).trans hK_Omega
  let huV : DeGiorgi.MemW1pWitness 2 u V := hu.restrict hV_open hV_Omega
  apply MemWkp.of_weakGrad_memWkp (k := 1) (by norm_num) hV_open huV
  intro i
  apply MemWkp.one_iff_memW1p.mpr
  refine ⟨huV.weakGrad_component_memLp i, ?_⟩
  intro k
  obtain ⟨G, hG_l2, hG_weak⟩ :=
    exists_memLp_hasWeakPartialDeriv_weakGrad (d := d) hOmega hu hf hweak B hrho heta heta_cpt heta_range
      hR₀ hK_Omega hcoeff hV_open heta_one i k
  refine ⟨G, hG_l2, ?_⟩
  simpa only [huV, DeGiorgi.MemW1pWitness.restrict] using hG_weak

theorem memWkp_two_of_bilinFormOfCoeff_eq_integral
    {Omega V : Set E} (hOmega : IsOpen Omega)
    (hV : IsOpen V) (hV_cpt : IsCompact (closure V))
    (hV_sub : closure V ⊆ Omega)
    {A : EllipticCoeff d Omega} {u f : E → ℝ}
    (hu : MemW1pWitness 2 u Omega)
    (hf : MemLp f 2 ((volume : Measure E).restrict Omega))
    (hweak : ∀ v, MemH01 v Omega → ∀ hv : MemW1pWitness 2 v Omega,
      bilinFormOfCoeff A hu hv = ∫ x in Omega, f x * v x ∂(volume : Measure E))
    (B : SmoothEllipticBilinearForm d Set.univ)
    {rho : ℝ} (hrho : rho ≠ 0)
    (hcoeff : ∀ x ∈ Omega, ∀ i j : Fin d, A.a x i j = rho * B.a x i j) :
    MemWkp 2 2 u V := by
  obtain ⟨eta, heta, heta_cpt, heta_one, heta_sub, heta_range⟩ :=
    DifferentialGeometry.Analysis.exists_bump_compact hV_cpt hOmega hV_sub
  obtain ⟨R₀, hR₀, hroom⟩ :=
    heta_cpt.isCompact.exists_cthickening_subset_open hOmega heta_sub
  exact memWkp_two_of_bilinFormOfCoeff_eq_integral_of_cutoff hOmega hu hf hweak
    B hrho heta heta_cpt heta_range hR₀ hroom (fun x hx => hcoeff x (hroom hx))
    hV (fun x hx => heta_one.self_of_nhdsSet (subset_closure hx))

theorem IsSolution.memWkp_two_of_cutoff
    {Omega : Set E} (hOmega : IsOpen Omega)
    {A : EllipticCoeff d Omega} {u : E → ℝ} (hsol : IsSolution A u)
    (B : SmoothEllipticBilinearForm d Set.univ)
    {rho : ℝ} (hrho : rho ≠ 0)
    {eta : E → ℝ} (heta : ContDiff ℝ (⊤ : ℕ∞) eta)
    (heta_cpt : HasCompactSupport eta)
    (heta_range : Set.range eta ⊆ Set.Icc (0 : ℝ) 1)
    {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hK_Omega : Metric.cthickening R₀ (tsupport eta) ⊆ Omega)
    (hcoeff : ∀ x ∈ Metric.cthickening R₀ (tsupport eta),
      ∀ i j : Fin d, A.a x i j = rho * B.a x i j)
    {V : Set E} (hV : IsOpen V) (heta_one : ∀ x ∈ V, eta x = 1) :
    MemWkp 2 2 u V := by
  let hu := MemW1p.someWitness hsol.1.1
  apply memWkp_two_of_bilinFormOfCoeff_eq_integral_of_cutoff (f := fun _ => 0)
    hOmega hu (by simp) (fun v hv0 hv => ?_) B hrho heta heta_cpt heta_range
    hR₀ hK_Omega hcoeff hV heta_one
  simpa using hsol.bilinFormOfCoeff_eq_zero hOmega hu hv0 hv

theorem IsSolution.memWkp_two
    {Omega V : Set E} (hOmega : IsOpen Omega)
    (hV : IsOpen V) (hV_cpt : IsCompact (closure V))
    (hV_sub : closure V ⊆ Omega)
    {A : EllipticCoeff d Omega} {u : E → ℝ} (hsol : IsSolution A u)
    (B : SmoothEllipticBilinearForm d Set.univ)
    {rho : ℝ} (hrho : rho ≠ 0)
    (hcoeff : ∀ x ∈ Omega, ∀ i j : Fin d, A.a x i j = rho * B.a x i j) :
    MemWkp 2 2 u V := by
  let hu := MemW1p.someWitness hsol.1.1
  apply memWkp_two_of_bilinFormOfCoeff_eq_integral (f := fun _ => 0)
    hOmega hV hV_cpt hV_sub hu (by simp) (fun v hv0 hv => ?_) B hrho hcoeff
  simpa using hsol.bilinFormOfCoeff_eq_zero hOmega hu hv0 hv

end DeGiorgi

end

end

section

noncomputable section

open MeasureTheory Set Filter
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped ENNReal

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
private theorem weakGrad_apply_ae_eq_chosen
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Omega : Set E} (hOmega : IsOpen Omega)
    {u : E → ℝ} (hu : MemW1pWitness p u Omega) (i : Fin d) :
    (fun x => hu.weakGrad x i) =ᵐ[volume.restrict Omega]
      chosenWeakPartialOrZero p i u Omega :=
  HasWeakPartialDeriv.ae_eq hOmega (hu.isWeakGrad i)
    (chosenWeakPartialOrZero_isWeakPartial_of_mem hu.memW1p i)
    ((hu.weakGrad_component_memLp i).locallyIntegrable hp)
    ((chosenWeakPartialOrZero_memLp_of_mem hu.memW1p i).locallyIntegrable hp)

theorem hasWeakDiv_matMulE_chosenWeakPartialOrZero
    {Omega : Set E} (hOmega : IsOpen Omega)
    {A : EllipticCoeff d Omega} {u f : E → ℝ}
    (hu : MemW1pWitness 2 u Omega)
    (hweak : ∀ v, MemH01 v Omega → ∀ hv : MemW1pWitness 2 v Omega,
      bilinFormOfCoeff A hu hv = ∫ x in Omega, f x * v x)
    (hf : MemW1p 2 f Omega)
    {a : E → Matrix (Fin d) (Fin d) ℝ}
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => a x i j))
    {rho : ℝ} (hcoeff : ∀ x ∈ Omega, ∀ i j : Fin d, A.a x i j = rho * a x i j)
    (hu2 : MemWkp 2 2 u Omega) (l : Fin d)
    (hw : MemW1pWitness 2 (chosenWeakPartialOrZero 2 l u Omega) Omega) :
    HasWeakDiv (fun x => -(chosenWeakPartialOrZero 2 l f Omega x +
      rho * coefficientDerivativeSource 2 a u Omega l x))
      (fun x => matMulE (A.a x) (hw.weakGrad x)) Omega := by
  let F : E → E := fun x => matMulE (A.a x) (hu.weakGrad x)
  let D : E → E := fun x => matMulE (A.a x) (hw.weakGrad x)
  let C : E → E := coefficientDerivativeField 2 a u Omega l
  let G : E → E := fun x => D x + rho • C x
  let df : E → ℝ := chosenWeakPartialOrZero 2 l f Omega
  let g : E → ℝ := coefficientDerivativeSource 2 a u Omega l
  let w : Fin d → E → ℝ := fun j => chosenWeakPartialOrZero 2 j u Omega
  let z : Fin d → E → ℝ := fun j => chosenWeakPartialOrZero 2 l (w j) Omega
  have hF : MemLp F 2 (volume.restrict Omega) := A.memLp_matMulE hu.weakGrad_memLp
  have hD : MemLp D 2 (volume.restrict Omega) := A.memLp_matMulE hw.weakGrad_memLp
  have hdf : MemLp df 2 (volume.restrict Omega) := chosenWeakPartialOrZero_memLp_of_mem hf l
  have hw_mem : ∀ j, MemW1p 2 (w j) Omega :=
    fun j => MemWkp.one_iff_memW1p.mp (hu2.chosenWeakPartial_mem j)
  have hw_loc : ∀ j, LocallyIntegrable (w j) (volume.restrict Omega) :=
    fun j => (chosenWeakPartialOrZero_memLp_of_mem hu2.memW1p j).locallyIntegrable (by norm_num)
  have hz_loc : ∀ j, LocallyIntegrable (z j) (volume.restrict Omega) :=
    fun j => (chosenWeakPartialOrZero_memLp_of_mem (hw_mem j) l).locallyIntegrable (by norm_num)
  have hC_loc : ∀ i : Fin d, LocallyIntegrable (fun x => C x i) (volume.restrict Omega) :=
    locallyIntegrable_coefficientDerivativeField_apply (by norm_num)
      (fun i j => (ha i j).of_le (by norm_cast)) hu2.memW1p l
  have hG_loc : ∀ i : Fin d, LocallyIntegrable (fun x => G x i) (volume.restrict Omega) :=
    fun i => ((hD.continuousLinearMap_comp
      (EuclideanSpace.proj i : E →L[ℝ] ℝ)).locallyIntegrable (by norm_num)).add
      ((hC_loc i).continuous_mul continuous_const)
  have hg_loc : LocallyIntegrable g (volume.restrict Omega) :=
    locallyIntegrable_coefficientDerivativeSource (by norm_num)
      (fun i j => (ha i j).of_le (by norm_cast)) hu2 l
  have hgrad_u := ae_all_iff.mpr
    (fun i => weakGrad_apply_ae_eq_chosen (by norm_num) hOmega hu i)
  have hgrad_w := ae_all_iff.mpr
    (fun i => weakGrad_apply_ae_eq_chosen (by norm_num) hOmega hw i)
  have hcomm := ae_all_iff.mpr
    (fun j => chosenWeakPartialOrZero_comm (by norm_num) hOmega hu2 j l)
  have hda : ∀ i j x,
      (fderiv ℝ (fun y => rho * a y i j) x) (EuclideanSpace.single l 1) =
        rho * (fderiv ℝ (fun y => a y i j) x) (EuclideanSpace.single l 1) := by
    intro i j x
    rw [fderiv_const_mul ((ha i j).differentiable (by simp) x) rho]
    rfl
  have hparts : ∀ i : Fin d,
      HasWeakPartialDeriv l (fun x => G x i) (fun x => F x i) Omega := by
    intro i
    have hsmooth : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun x => rho * a x i j) :=
      fun j => contDiff_const.mul (ha i j)
    have hprod : ∀ j, HasWeakPartialDeriv l
        (fun x => (rho * a x i j) * z j x +
          (fderiv ℝ (fun y => rho * a y i j) x) (EuclideanSpace.single l 1) * w j x)
        (fun x => (rho * a x i j) * w j x) Omega := fun j =>
      (chosenWeakPartialOrZero_isWeakPartial_of_mem (hw_mem j) l).mul_smooth hOmega
        (hsmooth j) (hw_loc j) (hz_loc j)
    have hsum := HasWeakPartialDeriv.finset_sum Finset.univ
      (fun j _ => (hw_loc j).continuous_mul (hsmooth j).continuous)
      (fun j _ => ((hz_loc j).continuous_mul (hsmooth j).continuous).add
        ((hw_loc j).continuous_mul (contDiff_partial_eta (hsmooth j) l).continuous))
      (fun j _ => hprod j)
    apply hsum.congr_ae
    · filter_upwards [hgrad_u, ae_restrict_mem hOmega.measurableSet] with x hx hxO
      simp only [F, matMulE_apply, Matrix.mulVec, dotProduct, hcoeff x hxO, hx, w]
    · filter_upwards [hgrad_w, hcomm, ae_restrict_mem hOmega.measurableSet] with x hx hm hxO
      simp only [G, D, C, Pi.add_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, matMulE_apply,
        Matrix.mulVec, dotProduct, coefficientDerivativeField,
        hcoeff x hxO, hx, z, w, hm, hda, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have hdivF : HasWeakDiv (fun x => -f x) F Omega :=
    (bilinFormOfCoeff_eq_integral_iff_hasWeakDiv hOmega hu hf.1).mp hweak
  have hpartial : HasWeakPartialDeriv l (fun x => -df x) (fun x => -f x) Omega := by
    simpa only [neg_one_mul, smul_eq_mul] using
      (chosenWeakPartialOrZero_isWeakPartial_of_mem hf l).const_smul (-1)
  have hdivG := hdivF.comm hpartial hparts
    (fun i => (hF.continuousLinearMap_comp
      (EuclideanSpace.proj i : E →L[ℝ] ℝ)).locallyIntegrable (by norm_num)) hG_loc
  have hdivC : HasWeakDiv g C Omega :=
    hasWeakDiv_coefficientDerivativeField (by norm_num) hOmega ha hu2 l
  have hdivD : HasWeakDiv (fun x => -(df x + rho * g x)) D Omega := by
    have hsum := hdivG.add (hdivC.const_smul (-rho))
      hG_loc (fun i => (hC_loc i).continuous_mul continuous_const)
      (hdf.neg.locallyIntegrable (by norm_num))
      (hg_loc.continuous_mul continuous_const)
    apply hsum.congr_ae
    · filter_upwards with x
      dsimp only [Pi.add_apply]
      ring
    · filter_upwards with x
      dsimp only [Pi.add_apply, G]
      rw [neg_smul, add_neg_cancel_right]
  exact hdivD

theorem bilinFormOfCoeff_chosenWeakPartialOrZero_eq_integral_of_isSmoothTestOn
    {Omega : Set E} (hOmega : IsOpen Omega)
    {A : EllipticCoeff d Omega} {u f : E → ℝ}
    (hu : MemW1pWitness 2 u Omega)
    (hweak : ∀ v, MemH01 v Omega → ∀ hv : MemW1pWitness 2 v Omega,
      bilinFormOfCoeff A hu hv = ∫ x in Omega, f x * v x)
    (hf : MemW1p 2 f Omega)
    {a : E → Matrix (Fin d) (Fin d) ℝ}
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => a x i j))
    {rho : ℝ} (hcoeff : ∀ x ∈ Omega, ∀ i j : Fin d, A.a x i j = rho * a x i j)
    (hu2 : MemWkp 2 2 u Omega) (l : Fin d)
    (hw : MemW1pWitness 2 (chosenWeakPartialOrZero 2 l u Omega) Omega)
    {phi : E → ℝ} (hphi : IsSmoothTestOn Omega phi) :
    bilinFormOfCoeff A hw (smoothTestWitness hOmega hphi) =
      ∫ x in Omega, (chosenWeakPartialOrZero 2 l f Omega x +
        rho * coefficientDerivativeSource 2 a u Omega l x) * phi x := by
  have h := hasWeakDiv_matMulE_chosenWeakPartialOrZero hOmega hu hweak hf ha hcoeff hu2 l hw
    phi hphi.1 hphi.2.1 hphi.2.2
  simp only [neg_mul, integral_neg, neg_neg] at h
  simpa [bilinFormOfCoeff, bilinFormIntegrandOfCoeff, PiLp.inner_apply,
    smoothTestWitness, smoothGradField, mul_comm] using! h

theorem bilinFormOfCoeff_chosenWeakPartialOrZero_eq_integral
    {Omega : Set E} (hOmega : IsOpen Omega) (hcompact : IsCompact (closure Omega))
    {A : EllipticCoeff d Omega} {u f : E → ℝ}
    (hu : MemW1pWitness 2 u Omega)
    (hweak : ∀ v, MemH01 v Omega → ∀ hv : MemW1pWitness 2 v Omega,
      bilinFormOfCoeff A hu hv = ∫ x in Omega, f x * v x)
    (hf : MemW1p 2 f Omega)
    {a : E → Matrix (Fin d) (Fin d) ℝ}
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => a x i j))
    {rho : ℝ} (hcoeff : ∀ x ∈ Omega, ∀ i j : Fin d, A.a x i j = rho * a x i j)
    (hu2 : MemWkp 2 2 u Omega) (l : Fin d)
    (hw : MemW1pWitness 2 (chosenWeakPartialOrZero 2 l u Omega) Omega)
    (v : E → ℝ) (hv0 : MemH01 v Omega) (hv : MemW1pWitness 2 v Omega) :
    bilinFormOfCoeff A hw hv =
      ∫ x in Omega, (chosenWeakPartialOrZero 2 l f Omega x +
        rho * coefficientDerivativeSource 2 a u Omega l x) * v x :=
  (bilinFormOfCoeff_eq_integral_iff_hasWeakDiv hOmega hw
    ((chosenWeakPartialOrZero_memLp_of_mem hf l).add
      ((memLp_coefficientDerivativeSource hOmega.measurableSet hcompact ha hu2 l).const_mul rho))).mpr
    (hasWeakDiv_matMulE_chosenWeakPartialOrZero hOmega hu hweak hf ha hcoeff hu2 l hw) v hv0 hv

theorem IsSolution.bilinFormOfCoeff_chosenWeakPartialOrZero_eq_integral
    {Omega : Set E} (hOmega : IsOpen Omega) (hcompact : IsCompact (closure Omega))
    {A : EllipticCoeff d Omega} {u : E → ℝ} (hsol : IsSolution A u)
    {a : E → Matrix (Fin d) (Fin d) ℝ}
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => a x i j))
    {rho : ℝ} (hcoeff : ∀ x ∈ Omega, ∀ i j : Fin d, A.a x i j = rho * a x i j)
    (hu2 : MemWkp 2 2 u Omega) (l : Fin d)
    (hw : MemW1pWitness 2 (chosenWeakPartialOrZero 2 l u Omega) Omega)
    (v : E → ℝ) (hv0 : MemH01 v Omega) (hv : MemW1pWitness 2 v Omega) :
    bilinFormOfCoeff A hw hv =
      ∫ x in Omega, (rho * coefficientDerivativeSource 2 a u Omega l x) * v x := by
  let hu := MemW1p.someWitness hu2.memW1p
  have hweak : ∀ z, MemH01 z Omega → ∀ hz : MemW1pWitness 2 z Omega,
      bilinFormOfCoeff A hu hz = ∫ x in Omega, (0 : ℝ) * z x := by
    intro z hz0 hz
    simpa only [zero_mul, integral_zero] using hsol.bilinFormOfCoeff_eq_zero hOmega hu hz0 hz
  rw [DeGiorgi.bilinFormOfCoeff_chosenWeakPartialOrZero_eq_integral hOmega hcompact hu hweak
    (MemWkp_zero_fun (k := 1) (by norm_num) hOmega).memW1p ha hcoeff hu2 l hw v hv0 hv]
  apply integral_congr_ae
  filter_upwards [chosenWeakPartialOrZero_ae_zero_of_ae_zero (p := 2) (by norm_num) hOmega
    (Eventually.of_forall fun _ => rfl) l] with x hx
  rw [hx, zero_add]

end DeGiorgi

end

end

noncomputable section

open MeasureTheory Set
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Sobolev.Nirenberg.H2Regularity
open scoped ENNReal

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem memWkp_add_two_of_bilinFormOfCoeff_eq_integral
    (m : ℕ) {Omega V : Set E} (hOmega : IsOpen Omega)
    (hV_open : IsOpen V) (hV_compact : IsCompact (closure V))
    (hV_Omega : closure V ⊆ Omega)
    {A : EllipticCoeff d Omega} {u f : E → ℝ}
    (hu : MemW1pWitness 2 u Omega)
    (hf : MemWkp (d := d) m 2 f Omega)
    (hweak : ∀ v, MemH01 v Omega →
      ∀ hv : MemW1pWitness 2 v Omega,
        bilinFormOfCoeff A hu hv =
          ∫ x in Omega, f x * v x ∂(volume : Measure E))
    (B : SmoothEllipticBilinearForm d Set.univ)
    {rho : ℝ} (hrho : rho ≠ 0)
    (hcoeff : ∀ x ∈ Omega, ∀ i j : Fin d,
      A.a x i j = rho * B.a x i j) :
    MemWkp (d := d) (m + 2) 2 u V := by
  classical
  induction m generalizing Omega V A u f with
  | zero =>
      apply memWkp_two_of_bilinFormOfCoeff_eq_integral (d := d)
        hOmega hV_open hV_compact hV_Omega
        hu hf.memLp hweak B hrho hcoeff
  | succ m ih =>
      obtain ⟨U, hU_open, hV_U, hU_Omega, hU_compact⟩ :=
        exists_open_between_and_isCompact_closure hV_compact hOmega hV_Omega
      have hU_sub : U ⊆ Omega := subset_closure.trans hU_Omega
      have hV_sub_U : V ⊆ U := subset_closure.trans hV_U
      have hV_sub_Omega : V ⊆ Omega := hV_sub_U.trans hU_sub
      have huU_high : MemWkp (d := d) (m + 2) 2 u U :=
        ih (Omega := Omega) (V := U) (A := A) (u := u) (f := f)
          hOmega hU_open hU_compact hU_Omega hu hf.le_succ hweak hcoeff
      let AU : EllipticCoeff d U := A.restrict hU_sub
      let huU : MemW1pWitness 2 u U := hu.restrict hU_open hU_sub
      have hweakU : ∀ v, MemH01 v U →
          ∀ hv : MemW1pWitness 2 v U,
            bilinFormOfCoeff AU huU hv =
              ∫ x in U, f x * v x ∂(volume : Measure E) := by
        intro v hv0 hv
        simpa only [AU, huU] using
          bilinFormOfCoeff_restrict_eq_integral (d := d)
            hOmega hU_open hU_sub hu hweak hv0 hv
      have hcoeffU : ∀ x ∈ U, ∀ i j : Fin d,
          AU.a x i j = rho * B.a x i j := by
        intro x hx i j
        simpa only [AU, EllipticCoeff.restrict_a] using
          hcoeff x (hU_sub hx) i j
      have hfU : MemWkp (d := d) (m + 1) 2 f U :=
        hf.mono_set (by norm_num : (1 : ℝ≥0∞) ≤ 2)
          hU_open hU_sub
      have hfU1 : MemWkp (d := d) 1 2 f U :=
        hfU.le_of_le (by omega)
      have huU2 : MemWkp (d := d) 2 2 u U :=
        huU_high.le_of_le (by omega)
      rw [show m.succ + 2 = (m + 2) + 1 by omega, MemWkp_succ]
      refine ⟨(hu.restrict hV_open hV_sub_Omega).memW1p, ?_⟩
      intro l
      have hduU1 : MemW1p 2
          (chosenWeakPartialOrZero 2 l u U) U :=
        (huU_high.chosenWeakPartial_mem l).memW1p
      let hw : MemW1pWitness 2
          (chosenWeakPartialOrZero 2 l u U) U := hduU1.someWitness
      let q : E → ℝ := fun x =>
        chosenWeakPartialOrZero 2 l f U x +
          rho * coefficientDerivativeSource 2 B.a u U l x
      have hdf : MemWkp (d := d) m 2
          (chosenWeakPartialOrZero 2 l f U) U :=
        hfU.chosenWeakPartial_mem l
      have hcoeff_source : MemWkp (d := d) m 2
          (coefficientDerivativeSource 2 B.a u U l) U :=
        memWkp_coefficientDerivativeSource m (by norm_num) hU_open hU_compact B.smooth_a huU_high l
      have hq : MemWkp (d := d) m 2 q U := by
        simpa only [q] using MemWkp.add (d := d)
          (by norm_num : (1 : ℝ≥0∞) ≤ 2) hU_open hdf
          (hcoeff_source.const_smul (by norm_num : (1 : ℝ≥0∞) ≤ 2)
            hU_open rho)
      have hdu_weak : ∀ v, MemH01 v U →
          ∀ hv : MemW1pWitness 2 v U,
            bilinFormOfCoeff AU hw hv =
              ∫ x in U, q x * v x ∂(volume : Measure E) := by
        intro v hv0 hv
        simpa only [q] using bilinFormOfCoeff_chosenWeakPartialOrZero_eq_integral
          (d := d) (A := AU) (u := u) (f := f)
          hU_open hU_compact huU hweakU hfU1.memW1p B.smooth_a hcoeffU huU2
          l hw v hv0 hv
      have hdu_high : MemWkp (d := d) (m + 2) 2
          (chosenWeakPartialOrZero 2 l u U) V :=
        ih (Omega := U) (V := V) (A := AU)
          (u := chosenWeakPartialOrZero 2 l u U) (f := q)
          hU_open hV_open hV_compact hV_U hw hq hdu_weak hcoeffU
      have hmono := chosenWeakPartialOrZero_mono_set_ae (d := d)
        (by norm_num : (1 : ℝ≥0∞) ≤ 2) hV_open hV_sub_U huU.memW1p l
      exact (MemWkp_congr_ae (d := d)
        (by norm_num : (1 : ℝ≥0∞) ≤ 2) hV_open hmono).mp hdu_high

theorem IsSolution.memWkp
    (k : ℕ) {Omega V : Set E} (hOmega : IsOpen Omega)
    (hV : IsOpen V) (hcompact : IsCompact (closure V)) (hsub : closure V ⊆ Omega)
    {A : EllipticCoeff d Omega} {u : E → ℝ} (hsol : IsSolution A u)
    (B : SmoothEllipticBilinearForm d Set.univ) {rho : ℝ} (hrho : rho ≠ 0)
    (hcoeff : ∀ x ∈ Omega, ∀ i j : Fin d, A.a x i j = rho * B.a x i j) :
    MemWkp k 2 u V := by
  let hu := MemW1p.someWitness hsol.1.1
  have hweak : ∀ v, MemH01 v Omega → ∀ hv : MemW1pWitness 2 v Omega,
      bilinFormOfCoeff A hu hv = ∫ x in Omega, (0 : ℝ) * v x := by
    intro v hv0 hv
    simpa only [zero_mul, integral_zero] using hsol.bilinFormOfCoeff_eq_zero hOmega hu hv0 hv
  exact (memWkp_add_two_of_bilinFormOfCoeff_eq_integral k hOmega hV hcompact hsub
    hu (MemWkp_zero_fun (by norm_num) hOmega) hweak B hrho hcoeff).le_of_le (by omega)

end DeGiorgi
