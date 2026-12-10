module

public import DifferentialGeometry.Analysis.Parabolic.Euclidean.Nondivergence.LowerOrder
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear

@[expose] public section

section

open Filter

namespace DifferentialGeometry.Analysis.Parabolic.Euclidean.Cutoff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem iteratedFDeriv_two_smul_apply_of_hasFDerivAt
    {χ : E → ℝ} {u : E → F} {x : E}
    {dχ : E → E →L[ℝ] ℝ} {d2χ : E → E →L[ℝ] E →L[ℝ] ℝ}
    {du : E → E →L[ℝ] F} {d2u : E → E →L[ℝ] E →L[ℝ] F}
    (hχ : ∀ᶠ y in nhds x, HasFDerivAt χ (dχ y) y)
    (hdχ : ∀ᶠ y in nhds x, HasFDerivAt dχ (d2χ y) y)
    (hu : ∀ᶠ y in nhds x, HasFDerivAt u (du y) y)
    (hdu : ∀ᶠ y in nhds x, HasFDerivAt du (d2u y) y)
    (v w : E) :
    iteratedFDeriv ℝ 2 (fun y => χ y • u y) x ![v, w] =
      χ x • d2u x v w + dχ x v • du x w + dχ x w • du x v +
        d2χ x v w • u x := by
  have hχeq : fderiv ℝ χ =ᶠ[nhds x] dχ := by
    filter_upwards [hχ] with y hy
    exact hy.fderiv
  have hueq : fderiv ℝ u =ᶠ[nhds x] du := by
    filter_upwards [hu] with y hy
    exact hy.fderiv
  have hdχ_f : HasFDerivAt (fderiv ℝ χ) (d2χ x) x :=
    hχeq.hasFDerivAt_iff.mpr hdχ.self_of_nhds
  have hdu_f : HasFDerivAt (fderiv ℝ u) (d2u x) x :=
    hueq.hasFDerivAt_iff.mpr hdu.self_of_nhds
  have hd2χeq : fderiv ℝ (fderiv ℝ χ) x = d2χ x := by
    rw [hχeq.fderiv_eq, hdχ.self_of_nhds.fderiv]
  have hd2ueq : fderiv ℝ (fderiv ℝ u) x = d2u x := by
    rw [hueq.fderiv_eq, hdu.self_of_nhds.fderiv]
  have hderiv : fderiv ℝ (fun y => χ y • u y) =ᶠ[nhds x]
      fun y => χ y • fderiv ℝ u y + (fderiv ℝ χ y).smulRight (u y) := by
    filter_upwards [hχ, hu] with y hyχ hyu
    exact fderiv_smul hyχ.differentiableAt hyu.differentiableAt
  rw [iteratedFDeriv_two_apply, hderiv.fderiv_eq]
  have hsplit : (fun y => χ y • fderiv ℝ u y + (fderiv ℝ χ y).smulRight (u y)) =
      (fun y => χ y • fderiv ℝ u y) +
        (fun y => (fderiv ℝ χ y).smulRight (u y)) := rfl
  rw [hsplit, fderiv_add]
  · rw [show (fun y => χ y • fderiv ℝ u y) = χ • fderiv ℝ u from rfl,
      fderiv_smul (𝕜 := ℝ) (c := χ) (f := fderiv ℝ u) (x := x)
        hχ.self_of_nhds.differentiableAt hdu_f.differentiableAt]
    rw [show (fun y => (fderiv ℝ χ y).smulRight (u y)) =
        fun y => (ContinuousLinearMap.smulRightL ℝ E F) (fderiv ℝ χ y) (u y)
        from rfl,
      ContinuousLinearMap.fderiv_of_bilinear
        (ContinuousLinearMap.smulRightL ℝ E F) hdχ_f.differentiableAt
        hu.self_of_nhds.differentiableAt]
    simp only [add_apply, _root_.smul_apply, ContinuousLinearMap.precompR_apply,
      ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.smulRightL_apply_apply,
      ContinuousLinearMap.smulRight_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ContinuousLinearMap.comp_apply, hd2χeq, hd2ueq,
      hχ.self_of_nhds.fderiv, hu.self_of_nhds.fderiv]
    module
  · exact hχ.self_of_nhds.differentiableAt.smul hdu_f.differentiableAt
  · exact ((ContinuousLinearMap.smulRightL ℝ E F).hasFDerivAt_of_bilinear
      hdχ_f hu.self_of_nhds).differentiableAt

theorem iteratedFDeriv_two_smul_apply
    {χ : E → ℝ} {u : E → F} {x : E}
    (hχ : ContDiffAt ℝ 2 χ x) (hu : ContDiffAt ℝ 2 u x) (v w : E) :
    iteratedFDeriv ℝ 2 (fun y => χ y • u y) x ![v, w] =
      χ x • iteratedFDeriv ℝ 2 u x ![v, w] +
        fderiv ℝ χ x v • fderiv ℝ u x w +
        fderiv ℝ χ x w • fderiv ℝ u x v +
        iteratedFDeriv ℝ 2 χ x ![v, w] • u x := by
  have hχe : ∀ᶠ y in nhds x, HasFDerivAt χ (fderiv ℝ χ y) y :=
    (hχ.eventually (by norm_num)).mono fun y hy =>
      (hy.differentiableAt (by norm_num)).hasFDerivAt
  have hχe2 : ∀ᶠ y in nhds x,
      HasFDerivAt (fderiv ℝ χ) (fderiv ℝ (fderiv ℝ χ) y) y :=
    (hχ.eventually (by norm_num)).mono fun y hy =>
      ((hy.fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)).hasFDerivAt
  have hue : ∀ᶠ y in nhds x, HasFDerivAt u (fderiv ℝ u y) y :=
    (hu.eventually (by norm_num)).mono fun y hy =>
      (hy.differentiableAt (by norm_num)).hasFDerivAt
  have hue2 : ∀ᶠ y in nhds x,
      HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) y) y :=
    (hu.eventually (by norm_num)).mono fun y hy =>
      ((hy.fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)).hasFDerivAt
  have h := iteratedFDeriv_two_smul_apply_of_hasFDerivAt (χ := χ) (u := u) (x := x)
    (dχ := fderiv ℝ χ) (d2χ := fderiv ℝ (fderiv ℝ χ))
    (du := fderiv ℝ u) (d2u := fderiv ℝ (fderiv ℝ u))
    hχe hχe2 hue hue2 v w
  simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] using h

end DifferentialGeometry.Analysis.Parabolic.Euclidean.Cutoff

end

noncomputable section

open Matrix Real Set
open scoped NNReal RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.Euclidean

open DifferentialGeometry.Analysis.Schauder

abbrev Cutoff.Basic.Euc (n : Type*) := EuclideanSpace Real n

variable {n F : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [NormedAddCommGroup F] [NormedSpace Real F]

def parabolicCutoffValue
    (chi : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Real)
    (u : Real → Parabolic.Euclidean.Cutoff.Basic.Euc n → F) : Real → Parabolic.Euclidean.Cutoff.Basic.Euc n → F :=
  fun t x ↦ chi (parabolicPoint t x) • u t x

def parabolicCutoffSpatialJet1
    (chi : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Real)
    (dchi : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] Real)
    (u : Real → Parabolic.Euclidean.Cutoff.Basic.Euc n → F)
    (du : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] F)
    (p : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n)) : Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] F :=
  chi p • du p + (dchi p).smulRight (u p.time p.space)

def parabolicCutoffSpatialJet2
    (chi : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Real)
    (dchi : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] Real)
    (d2chi : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) →
      Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] Real)
    (u : Real → Parabolic.Euclidean.Cutoff.Basic.Euc n → F)
    (du : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] F)
    (d2u : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) →
      Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] F)
    (p : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n)) :
    Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] F :=
  chi p • d2u p +
    (ContinuousLinearMap.smulRightL Real (Parabolic.Euclidean.Cutoff.Basic.Euc n)
      (Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] F)) (dchi p) (du p) +
    (ContinuousLinearMap.precompR (Parabolic.Euclidean.Cutoff.Basic.Euc n)
      (ContinuousLinearMap.smulRightL Real (Parabolic.Euclidean.Cutoff.Basic.Euc n) F))
        (dchi p) (du p) +
    (ContinuousLinearMap.precompL (Parabolic.Euclidean.Cutoff.Basic.Euc n)
      (ContinuousLinearMap.smulRightL Real (Parabolic.Euclidean.Cutoff.Basic.Euc n) F))
        (d2chi p) (u p.time p.space)

def parabolicCutoffTimeDerivative
    (chi dtimeChi : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Real)
    (u : Real → Parabolic.Euclidean.Cutoff.Basic.Euc n → F)
    (dtimeU : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → F)
    (p : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n)) : F :=
  chi p • dtimeU p + dtimeChi p • u p.time p.space

def parabolicMatrixCutoffCommutator
    (a : n → n → ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Real)
    (dchi : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] Real)
    (d2chi : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) →
      Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] Real)
    (u : Real → Parabolic.Euclidean.Cutoff.Basic.Euc n → F)
    (du : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] F) :
    ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → F :=
  fun p ↦ ∑ i, ∑ j,
    ((a i j p * dchi p (EuclideanSpace.basisFun n Real i)) •
        du p (EuclideanSpace.basisFun n Real j) +
      (a i j p * dchi p (EuclideanSpace.basisFun n Real j)) •
        du p (EuclideanSpace.basisFun n Real i) +
      (a i j p * d2chi p (EuclideanSpace.basisFun n Real i)
        (EuclideanSpace.basisFun n Real j)) • u p.time p.space)

def parabolicCutoffOperatorCommutator
    (a : n → n → ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Real)
    (dtimeChi : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Real)
    (dchi : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] Real)
    (d2chi : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) →
      Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] Real)
    (u : Real → Parabolic.Euclidean.Cutoff.Basic.Euc n → F)
    (du : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] F) :
    ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → F :=
  fun p ↦ dtimeChi p • u p.time p.space -
    parabolicMatrixCutoffCommutator a dchi d2chi u du p

def parabolicDriftCutoffCommutator
    (b : n → ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Real)
    (dchi : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] Real)
    (u : Real → Parabolic.Euclidean.Cutoff.Basic.Euc n → F) : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → F :=
  fun p ↦ ∑ i,
    (b i p * dchi p (EuclideanSpace.basisFun n Real i)) •
      u p.time p.space

def parabolicNondivergenceCutoffCommutator
    (a : n → n → ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Real)
    (b : n → ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Real)
    (dtimeChi : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Real)
    (dchi : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] Real)
    (d2chi : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) →
      Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] Real)
    (u : Real → Parabolic.Euclidean.Cutoff.Basic.Euc n → F)
    (du : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] F) :
    ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → F :=
  parabolicCutoffOperatorCommutator a dtimeChi dchi d2chi u du -
    parabolicDriftCutoffCommutator b dchi u

omit [Fintype n] [DecidableEq n] [Nonempty n] in
@[simp]
theorem parabolicCutoffValue_apply
    (chi : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Real)
    (u : Real → Parabolic.Euclidean.Cutoff.Basic.Euc n → F) (t : Real) (x : Parabolic.Euclidean.Cutoff.Basic.Euc n) :
    parabolicCutoffValue chi u t x =
      chi (parabolicPoint t x) • u t x := rfl

omit [Fintype n] [DecidableEq n] [Nonempty n] in
@[simp]
theorem parabolicCutoffSpatialJet1_apply
    (chi : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Real)
    (dchi : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] Real)
    (u : Real → Parabolic.Euclidean.Cutoff.Basic.Euc n → F)
    (du : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] F)
    (p : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n)) :
    parabolicCutoffSpatialJet1 chi dchi u du p =
      chi p • du p + (dchi p).smulRight (u p.time p.space) := rfl

omit [Fintype n] [DecidableEq n] [Nonempty n] in
theorem parabolicCutoffValue_hasFDerivAt
    [Finite n]
    (chi : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Real)
    (dchi : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] Real)
    (u : Real → Parabolic.Euclidean.Cutoff.Basic.Euc n → F)
    (du : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] F)
    (t : Real) (x : Parabolic.Euclidean.Cutoff.Basic.Euc n)
    (hchi : HasFDerivAt (fun y ↦ chi (parabolicPoint t y))
      (dchi (parabolicPoint t x)) x)
    (hu : HasFDerivAt (u t) (du (parabolicPoint t x)) x) :
    HasFDerivAt (parabolicCutoffValue chi u t)
      (parabolicCutoffSpatialJet1 chi dchi u du
        (parabolicPoint t x)) x := by
  let _ := Fintype.ofFinite n
  change HasFDerivAt (fun y ↦ chi (parabolicPoint t y) • u t y)
    (chi (parabolicPoint t x) • du (parabolicPoint t x) +
      (dchi (parabolicPoint t x)).smulRight (u t x)) x
  exact hchi.smul hu

omit [DecidableEq n] [Nonempty n] in
theorem parabolicCutoffSpatialJet1_hasFDerivAt
    (chi : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Real)
    (dchi : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] Real)
    (d2chi : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) →
      Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] Real)
    (u : Real → Parabolic.Euclidean.Cutoff.Basic.Euc n → F)
    (du : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] F)
    (d2u : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) →
      Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] F)
    (t : Real) (x : Parabolic.Euclidean.Cutoff.Basic.Euc n)
    (hchi : HasFDerivAt (fun y ↦ chi (parabolicPoint t y))
      (dchi (parabolicPoint t x)) x)
    (hdchi : HasFDerivAt (fun y ↦ dchi (parabolicPoint t y))
      (d2chi (parabolicPoint t x)) x)
    (hu : HasFDerivAt (u t) (du (parabolicPoint t x)) x)
    (hdu : HasFDerivAt (fun y ↦ du (parabolicPoint t y))
      (d2u (parabolicPoint t x)) x) :
    HasFDerivAt
      (fun y ↦ parabolicCutoffSpatialJet1 chi dchi u du
        (parabolicPoint t y))
      (parabolicCutoffSpatialJet2 chi dchi d2chi u du d2u
        (parabolicPoint t x)) x := by
  have hleft := hchi.smul hdu
  have hright :=
    (ContinuousLinearMap.smulRightL Real (Parabolic.Euclidean.Cutoff.Basic.Euc n) F).hasFDerivAt_of_bilinear
      hdchi hu
  change HasFDerivAt
    (fun y ↦ chi (parabolicPoint t y) • du (parabolicPoint t y) +
      (dchi (parabolicPoint t y)).smulRight (u t y)) _ x
  simpa only [parabolicCutoffSpatialJet2, add_assoc] using!
    hleft.add hright

omit [DecidableEq n] [Nonempty n] in
theorem hessianCurryEquiv_parabolicSpatialJet_two_cutoff
    (chi : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Real)
    (dchi : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] Real)
    (d2chi : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) →
      Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] Real)
    (u : Real → Parabolic.Euclidean.Cutoff.Basic.Euc n → F)
    (du : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] F)
    (d2u : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) →
      Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] F)
    (t : Real)
    (hchi : ∀ x, HasFDerivAt (fun y ↦ chi (parabolicPoint t y))
      (dchi (parabolicPoint t x)) x)
    (hdchi : ∀ x, HasFDerivAt (fun y ↦ dchi (parabolicPoint t y))
      (d2chi (parabolicPoint t x)) x)
    (hu : ∀ x, HasFDerivAt (u t) (du (parabolicPoint t x)) x)
    (hdu : ∀ x, HasFDerivAt (fun y ↦ du (parabolicPoint t y))
      (d2u (parabolicPoint t x)) x)
    (x : Parabolic.Euclidean.Cutoff.Basic.Euc n) :
    hessianCurryEquiv (Parabolic.Euclidean.Cutoff.Basic.Euc n) F
        (parabolicSpatialJet 2 (parabolicCutoffValue chi u)
          (parabolicPoint t x)) =
      parabolicCutoffSpatialJet2 chi dchi d2chi u du d2u
        (parabolicPoint t x) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  unfold parabolicSpatialJet parabolicCutoffValue
  simp only [parabolicPoint_time, parabolicPoint_space]
  rw [hessianCurryEquiv_iteratedFDeriv_two_eq_fderiv]
  rw [show fderiv Real (fderiv Real (fun y ↦ chi (parabolicPoint t y) • u t y)) x v w =
      iteratedFDeriv Real 2 (fun y ↦ chi (parabolicPoint t y) • u t y) x ![v, w] by
    rw [iteratedFDeriv_two_apply]
    simp]
  rw [DifferentialGeometry.Analysis.Parabolic.Euclidean.Cutoff.iteratedFDeriv_two_smul_apply_of_hasFDerivAt
    (χ := fun y ↦ chi (parabolicPoint t y)) (u := u t)
    (dχ := fun y ↦ dchi (parabolicPoint t y))
    (d2χ := fun y ↦ d2chi (parabolicPoint t y))
    (du := fun y ↦ du (parabolicPoint t y))
    (d2u := fun y ↦ d2u (parabolicPoint t y))
    (Filter.Eventually.of_forall fun y ↦ hchi y)
    (Filter.Eventually.of_forall fun y ↦ hdchi y)
    (Filter.Eventually.of_forall fun y ↦ hu y)
    (Filter.Eventually.of_forall fun y ↦ hdu y) v w]
  simp only [parabolicCutoffSpatialJet2, parabolicPoint_time, parabolicPoint_space,
    _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRightL_apply_apply,
    ContinuousLinearMap.precompR_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.precompL_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply]

omit [DecidableEq n] [Nonempty n] in
theorem hessianCurryEquiv_parabolicSpatialJet_two_of_hasFDerivAt
    (u : Real → Parabolic.Euclidean.Cutoff.Basic.Euc n → F)
    (du : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] F)
    (d2u : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) →
      Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] F)
    (t : Real)
    (hu : ∀ x, HasFDerivAt (u t) (du (parabolicPoint t x)) x)
    (hdu : ∀ x, HasFDerivAt (fun y ↦ du (parabolicPoint t y))
      (d2u (parabolicPoint t x)) x)
    (x : Parabolic.Euclidean.Cutoff.Basic.Euc n) :
    hessianCurryEquiv (Parabolic.Euclidean.Cutoff.Basic.Euc n) F
        (parabolicSpatialJet 2 u (parabolicPoint t x)) =
      d2u (parabolicPoint t x) := by
  exact hessianCurryEquiv_iteratedFDeriv_two
    (u t) (fun y ↦ du (parabolicPoint t y))
      (fun y ↦ d2u (parabolicPoint t y)) hu hdu x

omit [Fintype n] [DecidableEq n] [Nonempty n] in
theorem parabolicTimeDerivative_cutoff
    (chi dtimeChi : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Real)
    (u : Real → Parabolic.Euclidean.Cutoff.Basic.Euc n → F)
    (dtimeU : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → F)
    (p : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n))
    (hchi : HasDerivAt (fun t ↦ chi (parabolicPoint t p.space))
      (dtimeChi p) p.time)
    (hu : HasDerivAt (fun t ↦ u t p.space) (dtimeU p) p.time) :
    parabolicTimeDerivative (parabolicCutoffValue chi u) p =
      parabolicCutoffTimeDerivative chi dtimeChi u dtimeU p := by
  have hprod : HasDerivAt
      (fun t ↦ parabolicCutoffValue chi u t p.space)
      (chi p • dtimeU p + dtimeChi p • u p.time p.space) p.time := by
    simpa only [parabolicCutoffValue_apply, Pi.smul_apply,
      parabolicPoint_time, parabolicPoint_space, parabolicPoint_time_space,
      add_comm] using! hchi.smul hu
  unfold parabolicTimeDerivative parabolicCutoffTimeDerivative
  rw [hprod.hasFDerivAt.fderiv]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul]

omit [DecidableEq n] [Nonempty n] in
theorem matrixLap_parabolicCutoffSpatialJet2
    (a : n → n → ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Real)
    (chi : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Real)
    (dchi : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] Real)
    (d2chi : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) →
      Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] Real)
    (u : Real → Parabolic.Euclidean.Cutoff.Basic.Euc n → F)
    (du : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] F)
    (d2u : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) →
      Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] F)
    (p : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n)) :
    matrixLap (fun i j ↦ a i j p)
        (parabolicCutoffSpatialJet2 chi dchi d2chi u du d2u p) =
      chi p • matrixLap (fun i j ↦ a i j p) (d2u p) +
        parabolicMatrixCutoffCommutator a dchi d2chi u du p := by
  simp only [matrixLap, parabolicCutoffSpatialJet2,
    parabolicMatrixCutoffCommutator, _root_.add_apply,
    _root_.smul_apply,
    ContinuousLinearMap.precompR, ContinuousLinearMap.precompL,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.smulRightL_apply_apply]
  simp_rw [Finset.smul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [ContinuousLinearMap.smulRight_apply, _root_.smul_apply,
    smul_add, smul_smul]
  module

omit [DecidableEq n] [Nonempty n] in
theorem parabolicVariableMatrixOperator_cutoff
    (a : n → n → ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Real)
    (chi dtimeChi : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Real)
    (dchi : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] Real)
    (d2chi : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) →
      Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] Real)
    (u : Real → Parabolic.Euclidean.Cutoff.Basic.Euc n → F)
    (du : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] F)
    (d2u : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) →
      Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] F)
    (dtimeU : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → F)
    (p : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n))
    (hchi : ∀ x, HasFDerivAt
      (fun y ↦ chi (parabolicPoint p.time y))
      (dchi (parabolicPoint p.time x)) x)
    (hdchi : ∀ x, HasFDerivAt
      (fun y ↦ dchi (parabolicPoint p.time y))
      (d2chi (parabolicPoint p.time x)) x)
    (hu : ∀ x, HasFDerivAt (u p.time)
      (du (parabolicPoint p.time x)) x)
    (hdu : ∀ x, HasFDerivAt
      (fun y ↦ du (parabolicPoint p.time y))
      (d2u (parabolicPoint p.time x)) x)
    (hchiTime : HasDerivAt (fun t ↦ chi (parabolicPoint t p.space))
      (dtimeChi p) p.time)
    (huTime : HasDerivAt (fun t ↦ u t p.space) (dtimeU p) p.time) :
    parabolicVariableMatrixOperator a (parabolicCutoffValue chi u) p =
      chi p • parabolicVariableMatrixOperator a u p +
        parabolicCutoffOperatorCommutator
          a dtimeChi dchi d2chi u du p := by
  have hcutHessian :
      hessianCurryEquiv (Parabolic.Euclidean.Cutoff.Basic.Euc n) F
          (parabolicSpatialJet 2 (parabolicCutoffValue chi u) p) =
        parabolicCutoffSpatialJet2 chi dchi d2chi u du d2u p := by
    simpa only [parabolicPoint_time_space] using
      hessianCurryEquiv_parabolicSpatialJet_two_cutoff
        chi dchi d2chi u du d2u p.time hchi hdchi hu hdu p.space
  have huHessian :
      hessianCurryEquiv (Parabolic.Euclidean.Cutoff.Basic.Euc n) F (parabolicSpatialJet 2 u p) = d2u p := by
    simpa only [parabolicPoint_time_space] using
      hessianCurryEquiv_parabolicSpatialJet_two_of_hasFDerivAt
        u du d2u p.time hu hdu p.space
  have huTimeEq : parabolicTimeDerivative u p = dtimeU p := by
    unfold parabolicTimeDerivative
    rw [huTime.hasFDerivAt.fderiv]
    simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  unfold parabolicVariableMatrixOperator parabolicVariableMatrixLap
  rw [parabolicTimeDerivative_cutoff chi dtimeChi u dtimeU p
      hchiTime huTime,
    hcutHessian, matrixLap_parabolicCutoffSpatialJet2, huHessian,
    huTimeEq]
  unfold parabolicCutoffTimeDerivative parabolicCutoffOperatorCommutator
  module

omit [DecidableEq n] [Nonempty n] in
theorem parabolicGradientComponent_cutoff
    (chi : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Real)
    (dchi : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] Real)
    (u : Real → Parabolic.Euclidean.Cutoff.Basic.Euc n → F)
    (du : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] F)
    (i : n) (p : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n))
    (hchi : HasFDerivAt
      (fun y ↦ chi (parabolicPoint p.time y)) (dchi p) p.space)
    (hu : HasFDerivAt (u p.time) (du p) p.space) :
    parabolicGradientComponent (parabolicCutoffValue chi u) i p =
      chi p • parabolicGradientComponent u i p +
        dchi p (EuclideanSpace.basisFun n Real i) •
          u p.time p.space := by
  have hcut : HasFDerivAt
      (parabolicCutoffValue chi u p.time)
      (parabolicCutoffSpatialJet1 chi dchi u du p) p.space := by
    simpa only [parabolicPoint_time_space] using
      parabolicCutoffValue_hasFDerivAt chi dchi u du p.time p.space
        hchi hu
  simp only [parabolicGradientComponent_apply, parabolicSpatialJet,
    continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply,
    hcut.fderiv, hu.fderiv, parabolicCutoffSpatialJet1_apply,
    _root_.add_apply, _root_.smul_apply, Fin.snoc_zero]
  rfl

omit [DecidableEq n] [Nonempty n] in
theorem parabolicDriftTerm_cutoff
    (b : n → ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Real)
    (chi : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Real)
    (dchi : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] Real)
    (u : Real → Parabolic.Euclidean.Cutoff.Basic.Euc n → F)
    (du : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] F)
    (p : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n))
    (hchi : HasFDerivAt
      (fun y ↦ chi (parabolicPoint p.time y)) (dchi p) p.space)
    (hu : HasFDerivAt (u p.time) (du p) p.space) :
    parabolicDriftTerm b (parabolicCutoffValue chi u) p =
      chi p • parabolicDriftTerm b u p +
        parabolicDriftCutoffCommutator b dchi u p := by
  unfold parabolicDriftTerm parabolicDriftCutoffCommutator
  simp_rw [parabolicGradientComponent_cutoff chi dchi u du _ p hchi hu]
  simp only [smul_add, smul_smul, Finset.sum_add_distrib,
    Finset.smul_sum]
  have hcomm : ∀ i, b i p * chi p = chi p * b i p :=
    fun i ↦ mul_comm _ _
  simp_rw [hcomm]

omit [Fintype n] [DecidableEq n] [Nonempty n] in
theorem parabolicPotentialTerm_cutoff
    (c : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Real)
    (chi : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Real)
    (u : Real → Parabolic.Euclidean.Cutoff.Basic.Euc n → F)
    (p : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n)) :
    parabolicPotentialTerm c (parabolicCutoffValue chi u) p =
      chi p • parabolicPotentialTerm c u p := by
  unfold parabolicPotentialTerm parabolicCutoffValue
  rw [parabolicPoint_time_space]
  rw [smul_smul, smul_smul, mul_comm (c p) (chi p)]

omit [DecidableEq n] [Nonempty n] in
theorem parabolicNondivergenceOperator_cutoff
    (a : n → n → ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Real)
    (b : n → ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Real)
    (c chi dtimeChi : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Real)
    (dchi : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] Real)
    (d2chi : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) →
      Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] Real)
    (u : Real → Parabolic.Euclidean.Cutoff.Basic.Euc n → F)
    (du : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] F)
    (d2u : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) →
      Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] Parabolic.Euclidean.Cutoff.Basic.Euc n →L[Real] F)
    (dtimeU : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n) → F)
    (p : ParabolicPoint (Parabolic.Euclidean.Cutoff.Basic.Euc n))
    (hchi : ∀ x, HasFDerivAt
      (fun y ↦ chi (parabolicPoint p.time y))
      (dchi (parabolicPoint p.time x)) x)
    (hdchi : ∀ x, HasFDerivAt
      (fun y ↦ dchi (parabolicPoint p.time y))
      (d2chi (parabolicPoint p.time x)) x)
    (hu : ∀ x, HasFDerivAt (u p.time)
      (du (parabolicPoint p.time x)) x)
    (hdu : ∀ x, HasFDerivAt
      (fun y ↦ du (parabolicPoint p.time y))
      (d2u (parabolicPoint p.time x)) x)
    (hchiTime : HasDerivAt (fun t ↦ chi (parabolicPoint t p.space))
      (dtimeChi p) p.time)
    (huTime : HasDerivAt (fun t ↦ u t p.space) (dtimeU p) p.time) :
    parabolicNondivergenceOperator a b c
        (parabolicCutoffValue chi u) p =
      chi p • parabolicNondivergenceOperator a b c u p +
        parabolicNondivergenceCutoffCommutator
          a b dtimeChi dchi d2chi u du p := by
  have hchiAt : HasFDerivAt
      (fun y ↦ chi (parabolicPoint p.time y)) (dchi p) p.space := by
    simpa only [parabolicPoint_time_space] using hchi p.space
  have huAt : HasFDerivAt (u p.time) (du p) p.space := by
    simpa only [parabolicPoint_time_space] using hu p.space
  unfold parabolicNondivergenceOperator
  rw [Pi.sub_apply,
    parabolicVariableMatrixOperator_cutoff a chi dtimeChi dchi d2chi
      u du d2u dtimeU p hchi hdchi hu hdu hchiTime huTime]
  unfold parabolicLowerOrderTerm
  rw [Pi.add_apply, parabolicDriftTerm_cutoff b chi dchi u du p
      hchiAt huAt,
    parabolicPotentialTerm_cutoff c chi u p]
  unfold parabolicNondivergenceCutoffCommutator
  simp only [Pi.add_apply, Pi.sub_apply, smul_add, smul_sub]
  module

end DifferentialGeometry.Analysis.Parabolic.Euclidean

end
