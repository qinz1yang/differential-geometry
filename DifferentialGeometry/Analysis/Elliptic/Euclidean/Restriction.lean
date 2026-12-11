module

public import DifferentialGeometry.External.DeGiorgi.Localization
public import DifferentialGeometry.External.DeGiorgi.SobolevSpace.Approximation

@[expose] public section

section

noncomputable section

open MeasureTheory

namespace DeGiorgi

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

private noncomputable def zeroExtendWitness
    {Omega W : Set E} (hOmega : IsOpen Omega) (hW : IsOpen W)
    {v : E → ℝ} (hv0 : MemH01 v W)
    (hv : MemW1pWitness 2 v W) :
    MemW1pWitness 2 (W.indicator v) Omega where
  memLp := by
    have hglobal : MemLp (W.indicator v) 2 (volume : Measure E) :=
      (memLp_indicator_iff_restrict hW.measurableSet.nullMeasurableSet).mpr hv.memLp
    exact hglobal.restrict Omega
  weakGrad := fun x => WithLp.toLp 2 fun i => W.indicator (fun y => hv.weakGrad y i) x
  weakGrad_component_memLp := by
    intro i
    have hglobal : MemLp (W.indicator (fun y => hv.weakGrad y i)) 2
        (volume : Measure E) :=
      (memLp_indicator_iff_restrict hW.measurableSet.nullMeasurableSet).mpr (hv.weakGrad_component_memLp i)
    exact hglobal.restrict Omega
  isWeakGrad := by
    intro i
    let : NeZero d := ⟨Nat.ne_zero_of_lt i.isLt⟩
    let hv0Real : MemW01p (ENNReal.ofReal (2 : ℝ)) v W := by simpa using hv0
    let hvReal : MemW1pWitness (ENNReal.ofReal (2 : ℝ)) v W :=
      { memLp := by simpa using hv.memLp
        weakGrad := hv.weakGrad
        weakGrad_component_memLp := by
          intro j
          simpa using hv.weakGrad_component_memLp j
        isWeakGrad := hv.isWeakGrad }
    let hExt := zeroExtendMemW1pWitnessP hW (p := 2) (by norm_num) hv0Real hvReal
    exact (hExt.restrict hOmega (Set.subset_univ Omega)).isWeakGrad i

@[simp] private theorem zeroExtendWitness_weakGrad_apply
    {Omega W : Set E} (hOmega : IsOpen Omega) (hW : IsOpen W)
    {v : E → ℝ} (hv0 : MemH01 v W)
    (hv : MemW1pWitness 2 v W) (x : E) (i : Fin d) :
    (zeroExtendWitness hOmega hW hv0 hv).weakGrad x i =
      W.indicator (fun y => hv.weakGrad y i) x := rfl

theorem MemH01.indicator_of_subset
    {Omega W : Set E} (hOmega : IsOpen Omega) (hW : IsOpen W)
    (hsub : W ⊆ Omega) {v : E → ℝ}
    (hv0 : MemH01 v W) :
    MemH01 (W.indicator v) Omega := by
  classical
  rcases hv0 with
    ⟨hv_mem, hw, phi, hphi_smooth, hphi_compact, hphi_sub,
      hphi_fun, hphi_grad⟩
  let hv0' : MemH01 v W :=
    ⟨hv_mem, hw, phi, hphi_smooth, hphi_compact, hphi_sub,
      hphi_fun, hphi_grad⟩
  let hExt : MemW1pWitness 2 (W.indicator v) Omega :=
    zeroExtendWitness (d := d) hOmega hW hv0' hw
  refine ⟨hExt.memW1p, hExt, phi, hphi_smooth, hphi_compact, ?_, ?_, ?_⟩
  · intro n
    exact (hphi_sub n).trans hsub
  · have hEq :
        (fun n => eLpNorm (fun x => phi n x - W.indicator v x) 2
          ((volume : Measure E).restrict Omega)) =
        fun n => eLpNorm (fun x => phi n x - v x) 2
          ((volume : Measure E).restrict W) := by
      funext n
      have hFn :
          (fun x => phi n x - W.indicator v x) =
            W.indicator (fun x => phi n x - v x) := by
        funext x
        by_cases hx : x ∈ W
        · simp [hx]
        · have hphi_zero : phi n x = 0 :=
            zero_outside_of_tsupport_subset (hphi_sub n) hx
          simp [hx, hphi_zero]
      rw [hFn, MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict
        (μ := (volume : Measure E).restrict Omega) hW.measurableSet.nullMeasurableSet]
      rw [Measure.restrict_restrict_of_subset hsub]
    rw [hEq]
    exact hphi_fun
  · intro i
    have hEq :
        (fun n => eLpNorm
          (fun x => (fderiv ℝ (phi n) x) (EuclideanSpace.single i 1) -
            hExt.weakGrad x i) 2
          ((volume : Measure E).restrict Omega)) =
        fun n => eLpNorm
          (fun x => (fderiv ℝ (phi n) x) (EuclideanSpace.single i 1) -
            hw.weakGrad x i) 2
          ((volume : Measure E).restrict W) := by
      funext n
      have hFn :
          (fun x => (fderiv ℝ (phi n) x) (EuclideanSpace.single i 1) -
            hExt.weakGrad x i) =
            W.indicator (fun x =>
              (fderiv ℝ (phi n) x) (EuclideanSpace.single i 1) -
                hw.weakGrad x i) := by
        funext x
        by_cases hx : x ∈ W
        · simp [hExt, zeroExtendWitness_weakGrad_apply, hx]
        · have hdx :
              (fderiv ℝ (phi n) x) (EuclideanSpace.single i 1) = 0 :=
            zero_outside_of_tsupport_subset
              ((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i (1 : ℝ))).trans
                (hphi_sub n)) hx
          simp [hExt, zeroExtendWitness_weakGrad_apply, hx, hdx]
      rw [hFn, MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict
        (μ := (volume : Measure E).restrict Omega) hW.measurableSet.nullMeasurableSet]
      rw [Measure.restrict_restrict_of_subset hsub]
    rw [hEq]
    exact hphi_grad i

end DeGiorgi

end

end

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

private noncomputable def zeroExtendTestWitness
    {Omega W : Set E} (hOmega : IsOpen Omega) (hW : IsOpen W)
    {v : E → ℝ} (hv0 : MemH01 v W)
    (hv : MemW1pWitness 2 v W) :
    MemW1pWitness 2 (W.indicator v) Omega := by
  let hv0Real : MemW01p (ENNReal.ofReal (2 : ℝ)) v W := by
    simpa using hv0
  let hvReal : MemW1pWitness (ENNReal.ofReal (2 : ℝ)) v W :=
    { memLp := by simpa using hv.memLp
      weakGrad := hv.weakGrad
      weakGrad_component_memLp := by
        intro i
        simpa using hv.weakGrad_component_memLp i
      isWeakGrad := hv.isWeakGrad }
  let hExtRaw : MemW1pWitness (ENNReal.ofReal (2 : ℝ))
      (W.indicator v) Set.univ :=
    zeroExtendMemW1pWitnessP (d := d) hW
      (p := 2) (by norm_num) hv0Real hvReal
  let hExt := hExtRaw.restrict hOmega (Set.subset_univ Omega)
  exact
    { memLp := by simpa using hExt.memLp
      weakGrad := hExt.weakGrad
      weakGrad_component_memLp := by
        intro i
        simpa using hExt.weakGrad_component_memLp i
      isWeakGrad := hExt.isWeakGrad }

@[simp] private theorem zeroExtendTestWitness_weakGrad_apply
    {Omega W : Set E} (hOmega : IsOpen Omega) (hW : IsOpen W)
    {v : E → ℝ} (hv0 : MemH01 v W)
    (hv : MemW1pWitness 2 v W) (x : E) (i : Fin d) :
    (zeroExtendTestWitness (d := d) hOmega hW hv0 hv).weakGrad x i =
      W.indicator (fun y => hv.weakGrad y i) x := by
  simp [zeroExtendTestWitness, zeroExtendMemW1pWitnessP, MemW1pWitness.restrict]

private theorem bilinFormOfCoeff_restrict_eq_zeroExtend
    {Omega W : Set E} (hOmega : IsOpen Omega) (hW : IsOpen W)
    (hsub : W ⊆ Omega) (A : EllipticCoeff d Omega)
    {u v : E → ℝ} (hu : MemW1pWitness 2 u Omega)
    (hv0 : MemH01 v W)
    (hv : MemW1pWitness 2 v W) :
    bilinFormOfCoeff (A.restrict hsub)
        (hu.restrict hW hsub) hv =
      bilinFormOfCoeff A hu
        (zeroExtendTestWitness (d := d) hOmega hW hv0 hv) := by
  let hExt : MemW1pWitness 2 (W.indicator v) Omega :=
    zeroExtendTestWitness (d := d) hOmega hW hv0 hv
  let A' : EllipticCoeff d W := A.restrict hsub
  let hu' : MemW1pWitness 2 u W := hu.restrict hW hsub
  let small : E → ℝ := fun x =>
    bilinFormIntegrandOfCoeff A' hu' hv x
  have hEq : (W.indicator small) =ᵐ[(volume : Measure E).restrict Omega]
      fun x => bilinFormIntegrandOfCoeff A hu hExt x := by
    filter_upwards with x
    by_cases hx : x ∈ W
    · have hgrad : hExt.weakGrad x = hv.weakGrad x := by
        apply PiLp.ext
        intro i
        simp [hExt, zeroExtendTestWitness_weakGrad_apply, hx]
      simp [A', hu', small, hExt, hgrad, EllipticCoeff.restrict,
        MemW1pWitness.restrict, hx,
        bilinFormIntegrandOfCoeff]
    · have hgrad : hExt.weakGrad x = 0 := by
        apply PiLp.ext
        intro i
        simp [hExt, zeroExtendTestWitness_weakGrad_apply, hx]
      simp [A', hu', small, hExt, hgrad, EllipticCoeff.restrict,
        MemW1pWitness.restrict, hx,
        bilinFormIntegrandOfCoeff]
  calc
    bilinFormOfCoeff A' hu' hv =
        ∫ x in W, small x ∂((volume : Measure E).restrict Omega) := by
          simp [bilinFormOfCoeff, small,
            Measure.restrict_restrict_of_subset hsub]
    _ = ∫ x, W.indicator small x ∂((volume : Measure E).restrict Omega) := by
          symm
          exact integral_indicator hW.measurableSet
    _ = ∫ x, bilinFormIntegrandOfCoeff A hu hExt x
          ∂((volume : Measure E).restrict Omega) := integral_congr_ae hEq
    _ = bilinFormOfCoeff A hu hExt := rfl

theorem bilinFormOfCoeff_restrict_eq_integral
    {Omega W : Set E} (hOmega : IsOpen Omega) (hW : IsOpen W)
    (hsub : W ⊆ Omega)
    {A : EllipticCoeff d Omega} {u f v : E → ℝ}
    (hu : MemW1pWitness 2 u Omega)
    (hweak : ∀ z, MemH01 z Omega →
      ∀ hz : MemW1pWitness 2 z Omega,
        bilinFormOfCoeff A hu hz =
          ∫ x in Omega, f x * z x ∂(volume : Measure E))
    (hv0 : MemH01 v W)
    (hv : MemW1pWitness 2 v W) :
    bilinFormOfCoeff (A.restrict hsub)
        (hu.restrict hW hsub) hv =
      ∫ x in W, f x * v x ∂(volume : Measure E) := by
  let hExt : MemW1pWitness 2 (W.indicator v) Omega :=
    zeroExtendTestWitness (d := d) hOmega hW hv0 hv
  have hExt0 : MemH01 (W.indicator v) Omega :=
    MemH01.indicator_of_subset hOmega hW hsub hv0
  calc
    bilinFormOfCoeff (A.restrict hsub)
        (hu.restrict hW hsub) hv =
        bilinFormOfCoeff A hu hExt :=
      bilinFormOfCoeff_restrict_eq_zeroExtend (d := d) hOmega hW hsub A hu hv0 hv
    _ = ∫ x in Omega, f x * W.indicator v x
          ∂(volume : Measure E) := hweak _ hExt0 hExt
    _ = ∫ x, W.indicator (fun y => f y * v y) x
          ∂((volume : Measure E).restrict Omega) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ W <;> simp [hx]
    _ = ∫ x in W, f x * v x ∂((volume : Measure E).restrict Omega) :=
      integral_indicator hW.measurableSet
    _ = ∫ x in W, f x * v x ∂(volume : Measure E) := by
      rw [Measure.restrict_restrict_of_subset hsub]

end DeGiorgi
