module

public import DifferentialGeometry.Analysis.Calculus.DifferentialForms.PlanarPoincare
public import DifferentialGeometry.Analysis.Complex.Beltrami.Conformality
public import DifferentialGeometry.Analysis.Elliptic.Planar.Conductivity.LocalCoordinates
public import DifferentialGeometry.Analysis.Elliptic.Planar.CoordinateChange

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

def planarIsothermalFactor (A : Matrix (Fin 2) (Fin 2) ℝ) (L : ℂ →L[ℝ] ℂ) : ℝ :=
  Complex.normSq (L 1) / A 1 1

theorem planar_principal_contraction_of_beltrami
    (A : Matrix (Fin 2) (Fin 2) ℝ) (L : ℂ →L[ℝ] ℂ)
    (hA : A.PosDef) (hdet : A.det = 1)
    (hBel : complexAntilinearPart L =
      beltramiCoefficient (A 1 1) (A 0 0) (-A 0 1) * complexLinearPart L)
    (H : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) :
    (∑ i : Fin 2, ∑ j : Fin 2, A i j *
      H (L ((![1, Complex.I] : Fin 2 → ℂ) i))
        (L ((![1, Complex.I] : Fin 2 → ℂ) j))) =
      planarIsothermalFactor A L * (H 1 1 + H Complex.I Complex.I) := by
  have hcross : A 1 0 = A 0 1 :=
    (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).apply 0 1
  have hb : 0 < A 1 1 := hA.diag_pos
  have hd : A 1 1 * A 0 0 - (-A 0 1) ^ 2 = 1 := by
    rw [Matrix.det_fin_two, hcross] at hdet
    nlinarith only [hdet]
  have hcols : L 1 + Complex.I * L Complex.I =
      beltramiCoefficient (A 1 1) (A 0 0) (-A 0 1) *
        (L 1 - Complex.I * L Complex.I) := by
    rw [complexAntilinearPart, complexLinearPart, ← mul_div_assoc] at hBel
    exact (div_left_inj' (by norm_num : (2 : ℂ) ≠ 0)).mp hBel
  have hLI : L Complex.I = (((-A 0 1 : ℝ) : ℂ) + Complex.I) / (A 1 1 : ℝ) * L 1 := by
    have hh := (beltrami_eq_iff_metric_columns hb (by rw [hd]; norm_num)
      (L 1) (L Complex.I)).mp hcols
    simpa only [hd, Real.sqrt_one, Complex.ofReal_one, one_mul] using hh
  have hreal : (L Complex.I).re = (-A 0 1 * (L 1).re - (L 1).im) / A 1 1 := by
    rw [hLI]
    simp only [Complex.mul_re, Complex.div_ofReal_re, Complex.div_ofReal_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, add_zero, zero_add]
    ring
  have himag : (L Complex.I).im = ((L 1).re - A 0 1 * (L 1).im) / A 1 1 := by
    rw [hLI]
    simp only [Complex.mul_im, Complex.div_ofReal_re, Complex.div_ofReal_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, add_zero, zero_add]
    ring
  have haa : A 0 0 = (1 + (A 0 1) ^ 2) / A 1 1 :=
    (eq_div_iff hb.ne').mpr (by nlinarith only [hd])
  have hdecomp (z : ℂ) : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  have hH (z t : ℂ) : H z t =
      z.re * t.re * H 1 1 + z.re * t.im * H 1 Complex.I +
        z.im * t.re * H Complex.I 1 + z.im * t.im * H Complex.I Complex.I := by
    calc
      H z t = H (z.re • (1 : ℂ) + z.im • Complex.I)
          (t.re • (1 : ℂ) + t.im • Complex.I) := by rw [← hdecomp z, ← hdecomp t]
      _ = _ := by simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]; ring
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [hH (L 1) (L 1), hH (L 1) (L Complex.I),
    hH (L Complex.I) (L 1), hH (L Complex.I) (L Complex.I)]
  simp only [hcross, haa, hreal, himag, planarIsothermalFactor, Complex.normSq_apply]
  field_simp [hb.ne']
  ring

theorem planarIsothermalFactor_pos
    {A : Matrix (Fin 2) (Fin 2) ℝ} {L : ℂ →L[ℝ] ℂ}
    (hA : A.PosDef) (hL : Function.Injective L) : 0 < planarIsothermalFactor A L := by
  have hne : L 1 ≠ 0 := by
    intro hh
    apply one_ne_zero (α := ℂ)
    exact hL (by simpa only [map_zero] using hh)
  exact div_pos (Complex.normSq_pos.mpr hne) hA.diag_pos

theorem exists_local_scalar_principal_coordinates
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (A : ℂ → Matrix (Fin 2) (Fin 2) ℝ)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) Ω)
    (hpos : ∀ x ∈ Ω, (A x).PosDef) (hdet : ∀ x ∈ Ω, (A x).det = 1)
    {p : ℂ} (hp : p ∈ Ω) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, p ∈ e.source ∧ e.source ⊆ Ω ∧ e p = 0 ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      let lam : ℂ → ℝ := fun x => planarIsothermalFactor (A x) (fderiv ℝ e x)
      (∀ x ∈ e.source, 0 < lam x) ∧
      ∀ x ∈ e.source, ∀ H : ℂ →L[ℝ] ℂ →L[ℝ] ℝ,
        (∑ i : Fin 2, ∑ j : Fin 2, A x i j *
          H (fderiv ℝ e x ((![1, Complex.I] : Fin 2 → ℂ) i))
            (fderiv ℝ e x ((![1, Complex.I] : Fin 2 → ℂ) j))) =
          lam x * (H 1 1 + H Complex.I Complex.I) := by
  obtain ⟨e, hep, heΩ, he0, he, hei, hedet, heBel⟩ :=
    exists_local_isothermal_coordinates hΩ A hA hpos hdet hp
  refine ⟨e, hep, heΩ, he0, he, hei, ?_, ?_⟩
  · intro x hx
    apply planarIsothermalFactor_pos (hpos x (heΩ hx))
    simpa only [Function.Injective, LinearMap.equivOfIsUnitDet_apply] using!
      ((fderiv ℝ e x).toLinearMap.equivOfIsUnitDet
        (isUnit_iff_ne_zero.mpr (hedet x hx).ne')).injective
  · intro x hx H
    exact planar_principal_contraction_of_beltrami (A x) (fderiv ℝ e x)
      (hpos x (heΩ hx)) (hdet x (heΩ hx)) (heBel x hx) H

theorem contDiffOn_planarIsothermalFactor
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {A : ℂ → Matrix (Fin 2) (Fin 2) ℝ} {e : ℂ → ℂ}
    (hA : ContDiffOn ℝ ∞ (fun x => A x 1 1) Ω)
    (he : ContDiffOn ℝ ∞ e Ω) (hpos : ∀ x ∈ Ω, 0 < A x 1 1) :
    ContDiffOn ℝ ∞ (fun x => planarIsothermalFactor (A x) (fderiv ℝ e x)) Ω := by
  have hd := (he.fderiv_of_isOpen (m := ∞) hΩ (by simp)).clm_apply
    (contDiffOn_const (c := (1 : ℂ)))
  have hr := Complex.reCLM.contDiff.comp_contDiffOn hd
  have hi := Complex.imCLM.contDiff.comp_contDiffOn hd
  simpa only [planarIsothermalFactor, Complex.normSq_apply, pow_two] using!
    ((hr.mul hr).add (hi.mul hi)).div hA (fun x hx => (hpos x hx).ne')

theorem exists_local_scalar_principal_coordinates_of_posDef
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (A : ℂ → Matrix (Fin 2) (Fin 2) ℝ)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) Ω)
    (hpos : ∀ x ∈ Ω, (A x).PosDef) {p : ℂ} (hp : p ∈ Ω) :
    ∃ (e : OpenPartialHomeomorph ℂ ℂ) (lam : ℂ → ℝ),
      p ∈ e.source ∧ e.source ⊆ Ω ∧ e p = 0 ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ContDiffOn ℝ ∞ lam e.source ∧ (∀ x ∈ e.source, 0 < lam x) ∧
      ∀ x ∈ e.source, ∀ H : ℂ →L[ℝ] ℂ →L[ℝ] ℝ,
        (∑ i : Fin 2, ∑ j : Fin 2, A x i j *
          H (fderiv ℝ e x ((![1, Complex.I] : Fin 2 → ℂ) i))
            (fderiv ℝ e x ((![1, Complex.I] : Fin 2 → ℂ) j))) =
          lam x * (H 1 1 + H Complex.I Complex.I) := by
  let B : ℂ → Matrix (Fin 2) (Fin 2) ℝ := fun x =>
    planarConductivity (A x 1 1) (A x 0 0) (-A x 0 1)
  let d : ℂ → ℝ := fun x => Real.sqrt (A x 1 1 * A x 0 0 - (-A x 0 1) ^ 2)
  have hcross (x : ℂ) (hx : x ∈ Ω) : A x 1 0 = A x 0 1 :=
    (Matrix.isHermitian_iff_isSymm.mp (hpos x hx).isHermitian).apply 0 1
  have hdet (x : ℂ) (hx : x ∈ Ω) : 0 < A x 1 1 * A x 0 0 - (-A x 0 1) ^ 2 := by
    have hh := (hpos x hx).det_pos
    rw [Matrix.det_fin_two, hcross x hx] at hh
    nlinarith only [hh]
  have hdpos (x : ℂ) (hx : x ∈ Ω) : 0 < d x := Real.sqrt_pos.mpr (hdet x hx)
  have hd : ContDiffOn ℝ ∞ d Ω :=
    (((hA 1 1).mul (hA 0 0)).sub ((hA 0 1).neg.pow 2)).sqrt
      (fun x hx => (hdet x hx).ne')
  have hB (i j : Fin 2) : ContDiffOn ℝ ∞ (fun x => B x i j) Ω :=
    contDiffOn_planarConductivity (hA 1 1) (hA 0 0) (hA 0 1).neg hdet i j
  have hBp (x : ℂ) (hx : x ∈ Ω) : (B x).PosDef :=
    planarConductivity_posDef (hpos x hx).diag_pos (hdet x hx)
  have hBd (x : ℂ) (hx : x ∈ Ω) : (B x).det = 1 :=
    det_planarConductivity (hdet x hx)
  have hAB (x : ℂ) (hx : x ∈ Ω) (i j : Fin 2) : A x i j = d x * B x i j := by
    have hn := (hdpos x hx).ne'
    have hs : Real.sqrt (A x 1 1 * A x 0 0 - (A x 0 1) ^ 2) ≠ 0 := by
      simpa only [d, neg_sq] using hn
    fin_cases i <;> fin_cases j <;>
      simp [B, planarConductivity, d, hcross x hx, hs]
  obtain ⟨e, hep, heΩ, he0, he, hei, hfactor, hprincipal⟩ :=
    exists_local_scalar_principal_coordinates hΩ B hB hBp hBd hp
  let lam : ℂ → ℝ := fun x => d x * planarIsothermalFactor (B x) (fderiv ℝ e x)
  refine ⟨e, lam, hep, heΩ, he0, he, hei, ?_, ?_, ?_⟩
  · exact (hd.mono heΩ).mul
      (contDiffOn_planarIsothermalFactor e.open_source ((hB 1 1).mono heΩ) he
        (fun x hx => (hBp x (heΩ hx)).diag_pos))
  · intro x hx
    exact mul_pos (hdpos x (heΩ hx)) (hfactor x hx)
  · intro x hx H
    simp_rw [hAB x (heΩ hx), mul_assoc, ← Finset.mul_sum]
    rw [hprincipal x hx H]
    exact (mul_assoc _ _ _).symm

theorem exists_local_isothermal_scalar_equation
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (A : ℂ → Matrix (Fin 2) (Fin 2) ℝ)
    (beta : ℂ → Fin 2 → ℝ) (c w : ℂ → ℝ)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) Ω)
    (hbeta : ∀ i, ContDiffOn ℝ ∞ (fun x => beta x i) Ω)
    (hc : ContDiffOn ℝ ∞ c Ω) (hw : ContDiffOn ℝ ∞ w Ω)
    (hpos : ∀ x ∈ Ω, (A x).PosDef)
    (hpde : ∀ x ∈ Ω, planarScalarOperator A beta c w x = 0)
    {p : ℂ} (hp : p ∈ Ω) :
    ∃ (e : OpenPartialHomeomorph ℂ ℂ) (lam : ℂ → ℝ),
      p ∈ e.source ∧ e.source ⊆ Ω ∧ e p = 0 ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ContDiffOn ℝ ∞ lam e.source ∧ (∀ x ∈ e.source, 0 < lam x) ∧
      let v : ℂ → ℝ := fun y => w (e.symm y)
      let drift : ℂ → ℂ := fun y => (lam (e.symm y))⁻¹ •
        planarCoordinateDrift A beta e (e.symm y)
      let potential : ℂ → ℝ := fun y => c (e.symm y) / lam (e.symm y)
      ContDiffOn ℝ ∞ v e.target ∧ ContDiffOn ℝ ∞ drift e.target ∧
      ContDiffOn ℝ ∞ potential e.target ∧
      (∀ y ∈ e.target,
        Laplacian.laplacian v y + fderiv ℝ v y (drift y) + potential y * v y = 0) ∧
      (∀ x ∈ e.source, v (e x) = w x) ∧
      e.target ∩ v ⁻¹' ({0} : Set ℝ) = e '' (e.source ∩ w ⁻¹' ({0} : Set ℝ)) := by
  obtain ⟨e, lam, hep, heΩ, he0, he, hei, hlam, hlampos, hprincipal⟩ :=
    exists_local_scalar_principal_coordinates_of_posDef hΩ A hA hpos hp
  have hresult := planarScalarOperator_eq_zero_in_isothermal_coordinates
    A beta c w e lam ((hw.mono heΩ).of_le (by simp)) (he.of_le (by simp))
    (hei.of_le (by simp)) hlampos hprincipal (fun x hx => hpde x (heΩ hx))
  have hB : ContDiffOn ℝ ∞ (planarCoordinateDrift A beta e) e.source :=
    contDiffOn_planarCoordinateDrift e.open_source
      (fun i j => (hA i j).mono heΩ) (fun i => (hbeta i).mono heΩ) he
  refine ⟨e, lam, hep, heΩ, he0, he, hei, hlam, hlampos, ?_, ?_, ?_, hresult.2⟩
  · exact (hw.mono heΩ).comp hei (fun y hy => e.map_target hy)
  · exact ((hlam.inv (fun x hx => (hlampos x hx).ne')).smul hB).comp hei
      (fun y hy => e.map_target hy)
  · exact ((hc.mono heΩ).div hlam (fun x hx => (hlampos x hx).ne')).comp hei
      (fun y hy => e.map_target hy)

end DifferentialGeometry.Analysis

section C1PrincipalChartSource

set_option autoImplicit false

noncomputable section

open Set Filter Metric
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem planarIsothermalFactor_eq_det_of_beltrami
    {A : Matrix (Fin 2) (Fin 2) ℝ} {L : ℂ →L[ℝ] ℂ}
    (hA : A.PosDef) (hdet : A.det = 1)
    (hBel : complexAntilinearPart L =
      beltramiCoefficient (A 1 1) (A 0 0) (-A 0 1) * complexLinearPart L) :
    planarIsothermalFactor A L = L.det := by
  have hcross : A 1 0 = A 0 1 :=
    (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).apply 0 1
  have hb : 0 < A 1 1 := hA.diag_pos
  have hd : A 1 1 * A 0 0 - (-A 0 1) ^ 2 = 1 := by
    rw [Matrix.det_fin_two, hcross] at hdet
    nlinarith only [hdet]
  have hcols : L 1 + Complex.I * L Complex.I =
      beltramiCoefficient (A 1 1) (A 0 0) (-A 0 1) *
        (L 1 - Complex.I * L Complex.I) := by
    rw [complexAntilinearPart, complexLinearPart, ← mul_div_assoc] at hBel
    exact (div_left_inj' (by norm_num : (2 : ℂ) ≠ 0)).mp hBel
  have hLI : L Complex.I = (((-A 0 1 : ℝ) : ℂ) + Complex.I) / (A 1 1 : ℝ) * L 1 := by
    have hh := (beltrami_eq_iff_metric_columns hb (by rw [hd]; norm_num)
      (L 1) (L Complex.I)).mp hcols
    simpa only [hd, Real.sqrt_one, Complex.ofReal_one, one_mul] using hh
  change planarIsothermalFactor A L = L.toLinearMap.det
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr,
    Complex.coe_basisOneI, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  change planarIsothermalFactor A L =
    (L 1).re * (L Complex.I).im - (L Complex.I).re * (L 1).im
  rw [hLI]
  simp only [planarIsothermalFactor, Complex.normSq_apply, Complex.mul_re,
    Complex.mul_im, Complex.div_ofReal_re, Complex.div_ofReal_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, add_zero, zero_add]
  ring

theorem exists_c1_principal_chart_of_noncritical_weak_conductivity_solution
    {R : ℝ} (hR : 0 < R) (A : ℂ → Matrix (Fin 2) (Fin 2) ℝ)
    (hA : ∀ i j, ContinuousOn (fun z => A z i j) (ball 0 R))
    (hpos : ∀ z ∈ ball 0 R, (A z).PosDef)
    (hdet : ∀ z ∈ ball 0 R, (A z).det = 1)
    (v : V → ℝ) (hv : ContDiffOn ℝ 1 v (ball 0 R))
    (hdiv : DeGiorgi.HasWeakDiv 0
      (fun x => DeGiorgi.matMulE (A (Complex.orthonormalBasisOneI.repr.symm x))
        (DeGiorgi.smoothGradField v x)) (ball 0 R))
    (hgrad : DeGiorgi.smoothGradField v 0 ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ,
      0 ∈ e.source ∧ e.source ⊆ ball 0 R ∧ e 0 = 0 ∧
      ContDiffOn ℝ 1 e e.source ∧ ContDiffOn ℝ 1 e.symm e.target ∧
      (∀ z ∈ e.source, 0 < (fderiv ℝ e z).det) ∧
      ∀ z ∈ e.source, ∀ H : ℂ →L[ℝ] ℂ →L[ℝ] ℝ,
        (∑ i : Fin 2, ∑ j : Fin 2, A z i j *
          H (fderiv ℝ e z ((![1, Complex.I] : Fin 2 → ℂ) i))
            (fderiv ℝ e z ((![1, Complex.I] : Fin 2 → ℂ) j))) =
          (fderiv ℝ e z).det * (H 1 1 + H Complex.I Complex.I) := by
  let L := Complex.orthonormalBasisOneI.repr
  let K : V → Matrix (Fin 2) (Fin 2) ℝ := fun x => A (L.symm x)
  let F : V → V := fun x => DeGiorgi.matMulE (K x) (DeGiorgi.smoothGradField v x)
  have hLball {x : V} (hx : x ∈ ball 0 R) : L.symm x ∈ ball 0 R := by
    simpa only [mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hx
  have hflux : ContinuousOn F (ball 0 R) := by
    change ContinuousOn (fun x => WithLp.toLp 2 (fun i : Fin 2 =>
      ∑ j : Fin 2, K x i j * fderiv ℝ v x (EuclideanSpace.single j 1))) (ball 0 R)
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp_continuousOn
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_finsetSum
    intro j _
    exact ((hA i j).comp L.symm.continuous.continuousOn (fun x hx => hLball hx)).mul
      ((hv.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_apply continuousOn_const)
  obtain ⟨s, hs, _, hds⟩ :=
    exists_contDiff_one_streamFunction_direct_of_continuousOn_hasWeakDiv_zero 0 R hR hflux hdiv
  have hhalf : ball (0 : V) (R / 2) ⊆ ball 0 R := ball_subset_ball (by linarith)
  have h0 : L (0 : ℂ) ∈ ball (0 : V) (R / 2) := by
    simpa only [map_zero] using mem_ball_self (half_pos hR)
  obtain ⟨e, he0, hehalf, he, hei, heq⟩ := exists_localInverse_of_conductivity_stream
    one_ne_zero isOpen_ball (hv.mono hhalf) hs h0
    (by simpa only [K, L, map_zero] using hpos 0 (mem_ball_self hR))
    (hds _ h0) (by simpa only [L, map_zero] using hgrad)
  have heR : e.source ⊆ ball 0 R := by
    intro z hz
    have hh := hhalf (hehalf hz)
    simpa only [mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hh
  have hmap : (e : ℂ → ℂ) = fun z => (v (L z) : ℂ) + (s (L z) : ℂ) * Complex.I :=
    funext heq
  have hedet : 0 < (fderiv ℝ e 0).toLinearMap.det := by
    rw [hmap]
    apply det_fderiv_pos_of_conductivity_stream
      (by simpa only [K, L, map_zero] using hpos 0 (mem_ball_self hR))
      ((hv.differentiableOn one_ne_zero).differentiableAt
        (isOpen_ball.mem_nhds (hhalf h0))) (hds _ h0)
    simpa only [L, map_zero] using hgrad
  have heBel : ∀ z ∈ e.source, complexAntilinearPart (fderiv ℝ e z) =
      beltramiCoefficient (A z 1 1) (A z 0 0) (-A z 0 1) *
        complexLinearPart (fderiv ℝ e z) := by
    intro z hz
    rw [hmap]
    have hd := hds (L z) (hehalf hz)
    have hh := beltrami_fderiv_of_unit_determinant_conductivity_stream (A := K)
      (by simpa only [K, L, LinearIsometryEquiv.symm_apply_apply] using hpos z (heR hz))
      (by simpa only [K, L, LinearIsometryEquiv.symm_apply_apply] using hdet z (heR hz))
      ((hv.differentiableOn one_ne_zero).differentiableAt
        (isOpen_ball.mem_nhds (hhalf (hehalf hz)))) hd
    simpa only [K, L, LinearIsometryEquiv.symm_apply_apply] using hh
  obtain ⟨f, hf0, hfR, hfzero, hf, hfi, _, _, hfBel, hfdet⟩ :=
    exists_normalized_translate_beltrami (U := ball (0 : ℂ) R) (μ := fun z =>
      beltramiCoefficient (A z 1 1) (A z 0 0) (-A z 0 1)) e 0 he0
      (by
        intro z hz
        change (0 : ℂ) + z ∈ ball 0 R
        simpa only [zero_add] using heR hz) he hei
      (by simpa only [zero_add] using heBel) hedet
  obtain ⟨U, hU, h0U, _, hUdet⟩ := exists_open_det_fderiv_pos
    (hf.contDiffAt (f.open_source.mem_nhds hf0)) (f.open_source.mem_nhds hf0) hfdet
  let g := f.restrOpen U hU
  refine ⟨g, ⟨hf0, h0U⟩, fun z hz => hfR hz.1, hfzero,
    hf.mono (fun z hz => hz.1), hfi.mono (fun z hz => hz.1), ?_, ?_⟩
  · intro z hz
    exact hUdet z hz.2
  · intro z hz H
    have hB := hfBel z hz.1
    have hp := hpos z (hfR hz.1)
    have hd := hdet z (hfR hz.1)
    change (∑ i : Fin 2, ∑ j : Fin 2, A z i j *
      H (fderiv ℝ f z ((![1, Complex.I] : Fin 2 → ℂ) i))
        (fderiv ℝ f z ((![1, Complex.I] : Fin 2 → ℂ) j))) =
      (fderiv ℝ f z).det * (H 1 1 + H Complex.I Complex.I)
    rw [← planarIsothermalFactor_eq_det_of_beltrami hp hd hB]
    exact planar_principal_contraction_of_beltrami (A z) (fderiv ℝ f z) hp hd hB H

end DifferentialGeometry.Analysis

end

end C1PrincipalChartSource
