module

public import DifferentialGeometry.Analysis.Schauder.Cutoff.Elliptic.Ball
public import DifferentialGeometry.Analysis.Schauder.Cutoff.Elliptic.BallHessian
public import DifferentialGeometry.Analysis.Schauder.Cutoff.Bounds.SecondJet
public import DifferentialGeometry.Analysis.Schauder.Cutoff.Product
public import DifferentialGeometry.Analysis.Schauder.Elliptic.VariableCoefficient.Cutoff
public import DifferentialGeometry.Analysis.Schauder.Holder.Localization

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.Schauder

variable {V F : Type*}
  [NormedAddCommGroup V] [NormedSpace Real V]
  [NormedAddCommGroup F] [NormedSpace Real F]

def cutoffValueSupConst
    (chi : BoundedContinuousFunction V Real)
    (u : BoundedContinuousFunction V F) : NNReal :=
  ‖chi‖₊ * ‖u‖₊

omit [NormedSpace Real V] in
theorem norm_cutoffValue_le
    (chi : BoundedContinuousFunction V Real)
    (u : BoundedContinuousFunction V F) :
    ‖cutoffValue chi u‖ ≤ cutoffValueSupConst chi u := by
  simpa only [cutoffValue, cutoffValueSupConst, NNReal.coe_mul,
    coe_nnNorm] using norm_smul_le chi u

def cutoffValueHolderConst
    (Kchi Ku : NNReal)
    (chi : BoundedContinuousFunction V Real)
    (u : BoundedContinuousFunction V F) : NNReal :=
  ‖chi‖₊ * Ku + ‖u‖₊ * Kchi

omit [NormedSpace Real V] in
theorem cutoffValue_holderWith
    {alpha Kchi Ku : NNReal}
    (chi : BoundedContinuousFunction V Real)
    (u : BoundedContinuousFunction V F)
    (hchi : HolderWith Kchi alpha (chi : V → Real))
    (hu : HolderWith Ku alpha (u : V → F)) :
    HolderWith (cutoffValueHolderConst Kchi Ku chi u) alpha
      (cutoffValue chi u : V → F) := by
  intro x y
  change edist (((chi : V → Real) • (u : V → F)) x)
    (((chi : V → Real) • (u : V → F)) y) ≤
      ↑(‖chi‖₊ * Ku + ‖u‖₊ * Kchi) * edist x y ^ (alpha : Real)
  exact (holderWith_smul_of_norm_le hchi hu
    (fun z ↦ by simpa using chi.norm_coe_le_norm z)
    (fun z ↦ by simpa using u.norm_coe_le_norm z)) x y

end DifferentialGeometry.Analysis.Schauder

end

noncomputable section

open Real Set
open scoped BoundedContinuousFunction NNReal RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Schauder

variable {n F : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [NormedAddCommGroup F] [NormedSpace Real F] [CompleteSpace F]

def variableCutoffSourceSupConst
    (A : n → n → NNReal) (Mdchi Mdu Md2chi Mu : NNReal)
    (chi : BoundedContinuousFunction (EuclideanSpace ℝ n) Real)
    (f : BoundedContinuousFunction (EuclideanSpace ℝ n) F) : NNReal :=
  cutoffValueSupConst chi f +
    matrixCutoffCommutatorSupConst A Mdchi Mdu Md2chi Mu

def variableCutoffSourceHolderConst
    (A Ka : n → n → NNReal)
    (Kchi Kf Kdchi Kdu Kd2chi Ku Mdchi Mdu Md2chi Mu : NNReal)
    (chi : BoundedContinuousFunction (EuclideanSpace ℝ n) Real)
    (f : BoundedContinuousFunction (EuclideanSpace ℝ n) F) : NNReal :=
  cutoffValueHolderConst Kchi Kf chi f +
    matrixCutoffCommutatorHolderConst A Ka
      Kdchi Kdu Kd2chi Ku Mdchi Mdu Md2chi Mu

theorem variable_coefficient_interior_schauder_estimate_of_cutoffJet2_control_on
    {s U : Set (EuclideanSpace ℝ n)} (hU : IsOpen U) (hsU : s ⊆ U)
    (coefficientSet : Set (EuclideanSpace ℝ n))
    {alpha Kchi Kf Kdchi Kdu Kd2chi Ku Mdchi Mdu Md2chi Mu
      Kd2w Md2w : NNReal}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (a : n → n → BoundedContinuousFunction (EuclideanSpace ℝ n) Real) (x0 : EuclideanSpace ℝ n)
    (hA : Matrix.PosDef (fun i j ↦ a i j x0))
    (chi : BoundedContinuousFunction (EuclideanSpace ℝ n) Real)
    (dchi : BoundedContinuousFunction (EuclideanSpace ℝ n) (EuclideanSpace ℝ n →L[Real] Real))
    (d2chi : BoundedContinuousFunction (EuclideanSpace ℝ n)
      (EuclideanSpace ℝ n →L[Real] EuclideanSpace ℝ n →L[Real] Real))
    (f u : BoundedContinuousFunction (EuclideanSpace ℝ n) F)
    (du : BoundedContinuousFunction (EuclideanSpace ℝ n) (EuclideanSpace ℝ n →L[Real] F))
    (d2u : BoundedContinuousFunction (EuclideanSpace ℝ n)
      (EuclideanSpace ℝ n →L[Real] EuclideanSpace ℝ n →L[Real] F))
    (hchiOne : ∀ x ∈ U, chi x = 1)
    (hchi : ∀ x, HasFDerivAt (chi : EuclideanSpace ℝ n → Real) (dchi x) x)
    (hdchi : ∀ x,
      HasFDerivAt (dchi : EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[Real] Real) (d2chi x) x)
    (hu : ∀ x, HasFDerivAt (u : EuclideanSpace ℝ n → F) (du x) x)
    (hdu : ∀ x,
      HasFDerivAt (du : EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[Real] F) (d2u x) x)
    (hsource : ∀ x, chi x ≠ 0 → variableMatrixLap a d2u x = f x)
    (A Ka omega : n → n → NNReal)
    (ha : ∀ i j, HolderWith (Ka i j) alpha
      (coefficientSet.domRestrict (a i j : EuclideanSpace ℝ n → Real)))
    (homega : ∀ i j x, x ∈ coefficientSet →
      ‖a i j x0 - a i j x‖ ≤ omega i j)
    (haNorm : ∀ i j x, x ∈ coefficientSet → ‖a i j x‖ ≤ A i j)
    (hchiHolder : HolderWith Kchi alpha (chi : EuclideanSpace ℝ n → Real))
    (hfHolder : HolderWith Kf alpha (f : EuclideanSpace ℝ n → F))
    (hdchiHolder : HolderWith Kdchi alpha
      (dchi : EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[Real] Real))
    (hduHolder : HolderWith Kdu alpha
      (du : EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[Real] F))
    (hd2chiHolder : HolderWith Kd2chi alpha
      (d2chi : EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[Real] EuclideanSpace ℝ n →L[Real] Real))
    (huHolder : HolderWith Ku alpha (u : EuclideanSpace ℝ n → F))
    (hdchiNorm : ∀ x, ‖dchi x‖ ≤ Mdchi)
    (hduNorm : ∀ x, ‖du x‖ ≤ Mdu)
    (hd2chiNorm : ∀ x, ‖d2chi x‖ ≤ Md2chi)
    (huNorm : ∀ x, ‖u x‖ ≤ Mu)
    (hchiSupport : ∀ x, x ∉ coefficientSet → chi x = 0)
    (hdchiSupport : ∀ x, x ∉ coefficientSet → dchi x = 0)
    (hd2chiSupport : ∀ x, x ∉ coefficientSet → d2chi x = 0)
    (hd2wNorm : ∀ x,
      ‖cutoffJet2 chi dchi d2chi u du d2u x‖ ≤ Md2w)
    (hd2wHolder : HolderWith Kd2w alpha
      (cutoffJet2 chi dchi d2chi u du d2u :
        EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[Real] EuclideanSpace ℝ n →L[Real] F))
    (hsmall : spdLaplacianSchauderDefectConst
      (fun i j ↦ a i j x0) hA alpha
        (∑ i, ∑ j, (omega i j + Ka i j))
        (∑ i, ∑ j, omega i j) < 1) :
    eContDiffHolderGaugeOn 2 alpha s (u : EuclideanSpace ℝ n → F) ≤
      ((spdLaplacianSchauderConst (fun i j ↦ a i j x0) hA alpha
        (variableCutoffSourceHolderConst A Ka
          Kchi Kf Kdchi Kdu Kd2chi Ku Mdchi Mdu Md2chi Mu chi f)
        (variableCutoffSourceSupConst A Mdchi Mdu Md2chi Mu chi f)
        (cutoffValue chi u)) /
        (1 - spdLaplacianSchauderDefectConst
          (fun i j ↦ a i j x0) hA alpha
            (∑ i, ∑ j, (omega i j + Ka i j))
            (∑ i, ∑ j, omega i j)) : NNReal) := by
  let w := cutoffValue chi u
  let dw := cutoffJet1 chi dchi u du
  let d2w := cutoffJet2 chi dchi d2chi u du d2u
  have hd2wSupport : ∀ x, x ∉ coefficientSet → d2w x = 0 :=
    fun x hx ↦ cutoffJet2_eq_zero_of_cutoff_eq_zero chi dchi d2chi u du d2u x
      (hchiSupport x hx) (hdchiSupport x hx) (hd2chiSupport x hx)
  have hw : ∀ x, HasFDerivAt (w : EuclideanSpace ℝ n → F) (dw x) x :=
    cutoffValue_hasFDerivAt chi dchi u du hchi hu
  have hdw : ∀ x,
      HasFDerivAt (dw : EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[Real] F) (d2w x) x :=
    cutoffJet1_hasFDerivAt chi dchi d2chi u du d2u hchi hdchi hu hdu
  have hcutoffSource : cutoffValue chi (variableMatrixLap a d2u) =
      cutoffValue chi f := by
    ext x
    by_cases hx : chi x = 0
    · simp only [cutoffValue_apply, hx, zero_smul]
    · rw [cutoffValue_apply, cutoffValue_apply, hsource x hx]
  have hoperator : variableMatrixLap a d2w =
      cutoffValue chi f + matrixCutoffCommutator a dchi d2chi u du := by
    rw [show d2w = cutoffJet2 chi dchi d2chi u du d2u from rfl,
      variableMatrixLap_cutoffJet2, hcutoffSource]
  have hsourceBound : ‖variableMatrixLap a d2w‖ ≤
      variableCutoffSourceSupConst A Mdchi Mdu Md2chi Mu chi f := by
    rw [hoperator]
    exact (norm_add_le _ _).trans (add_le_add (norm_cutoffValue_le chi f)
      (norm_matrixCutoffCommutator_le_of_support coefficientSet a dchi d2chi u du
        A Mdchi Mdu Md2chi Mu haNorm hdchiNorm hduNorm hd2chiNorm huNorm
        hdchiSupport hd2chiSupport))
  have hsourceHolder : HolderWith
      (variableCutoffSourceHolderConst A Ka
        Kchi Kf Kdchi Kdu Kd2chi Ku Mdchi Mdu Md2chi Mu chi f)
      alpha (variableMatrixLap a d2w : EuclideanSpace ℝ n → F) := by
    rw [hoperator]
    exact (cutoffValue_holderWith chi f hchiHolder hfHolder).add
      (matrixCutoffCommutator_holderWith_of_support coefficientSet
        a dchi d2chi u du
        A Ka Mdchi Mdu Md2chi Mu ha hdchiHolder hduHolder
        hd2chiHolder huHolder haNorm hdchiNorm hduNorm hd2chiNorm huNorm
        hdchiSupport hd2chiSupport)
  have hglobal := variable_coefficient_schauder_estimate_of_small_oscillation_on
    halpha0 halpha1 coefficientSet a x0 hA w dw d2w hw hdw
    hsourceBound hsourceHolder Ka omega ha homega hd2wNorm hd2wHolder
    hd2wSupport hsmall
  have heq : Set.EqOn (u : EuclideanSpace ℝ n → F) (w : EuclideanSpace ℝ n → F) U := by
    intro x hx
    rw [show w x = cutoffValue chi u x from rfl, cutoffValue_apply,
      hchiOne x hx, one_smul]
  exact (eContDiffHolderGaugeOn_congr_of_eqOn_open hU hsU heq 2 alpha).trans_le
    ((eContDiffHolderGaugeOn_mono (Set.subset_univ s)
      2 alpha (w : EuclideanSpace ℝ n → F)).trans hglobal)

theorem variable_coefficient_interior_schauder_estimate_of_cutoffJet2_control
    {s U : Set (EuclideanSpace ℝ n)} (hU : IsOpen U) (hsU : s ⊆ U)
    {alpha Kchi Kf Kdchi Kdu Kd2chi Ku Mdchi Mdu Md2chi Mu
      Kd2w Md2w : NNReal}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (a : n → n → BoundedContinuousFunction (EuclideanSpace ℝ n) Real) (x0 : EuclideanSpace ℝ n)
    (hA : Matrix.PosDef (fun i j ↦ a i j x0))
    (chi : BoundedContinuousFunction (EuclideanSpace ℝ n) Real)
    (dchi : BoundedContinuousFunction (EuclideanSpace ℝ n) (EuclideanSpace ℝ n →L[Real] Real))
    (d2chi : BoundedContinuousFunction (EuclideanSpace ℝ n)
      (EuclideanSpace ℝ n →L[Real] EuclideanSpace ℝ n →L[Real] Real))
    (f u : BoundedContinuousFunction (EuclideanSpace ℝ n) F)
    (du : BoundedContinuousFunction (EuclideanSpace ℝ n) (EuclideanSpace ℝ n →L[Real] F))
    (d2u : BoundedContinuousFunction (EuclideanSpace ℝ n)
      (EuclideanSpace ℝ n →L[Real] EuclideanSpace ℝ n →L[Real] F))
    (hchiOne : ∀ x ∈ U, chi x = 1)
    (hchi : ∀ x, HasFDerivAt (chi : EuclideanSpace ℝ n → Real) (dchi x) x)
    (hdchi : ∀ x,
      HasFDerivAt (dchi : EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[Real] Real) (d2chi x) x)
    (hu : ∀ x, HasFDerivAt (u : EuclideanSpace ℝ n → F) (du x) x)
    (hdu : ∀ x,
      HasFDerivAt (du : EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[Real] F) (d2u x) x)
    (hsource : ∀ x, chi x ≠ 0 → variableMatrixLap a d2u x = f x)
    (A Ka omega : n → n → NNReal)
    (ha : ∀ i j, HolderWith (Ka i j) alpha (a i j : EuclideanSpace ℝ n → Real))
    (homega : ∀ i j x, ‖a i j x0 - a i j x‖ ≤ omega i j)
    (haNorm : ∀ i j x, ‖a i j x‖ ≤ A i j)
    (hchiHolder : HolderWith Kchi alpha (chi : EuclideanSpace ℝ n → Real))
    (hfHolder : HolderWith Kf alpha (f : EuclideanSpace ℝ n → F))
    (hdchiHolder : HolderWith Kdchi alpha
      (dchi : EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[Real] Real))
    (hduHolder : HolderWith Kdu alpha
      (du : EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[Real] F))
    (hd2chiHolder : HolderWith Kd2chi alpha
      (d2chi : EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[Real] EuclideanSpace ℝ n →L[Real] Real))
    (huHolder : HolderWith Ku alpha (u : EuclideanSpace ℝ n → F))
    (hdchiNorm : ∀ x, ‖dchi x‖ ≤ Mdchi)
    (hduNorm : ∀ x, ‖du x‖ ≤ Mdu)
    (hd2chiNorm : ∀ x, ‖d2chi x‖ ≤ Md2chi)
    (huNorm : ∀ x, ‖u x‖ ≤ Mu)
    (hd2wNorm : ∀ x,
      ‖cutoffJet2 chi dchi d2chi u du d2u x‖ ≤ Md2w)
    (hd2wHolder : HolderWith Kd2w alpha
      (cutoffJet2 chi dchi d2chi u du d2u :
        EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[Real] EuclideanSpace ℝ n →L[Real] F))
    (hsmall : spdLaplacianSchauderDefectConst
      (fun i j ↦ a i j x0) hA alpha
        (∑ i, ∑ j, (omega i j + Ka i j))
        (∑ i, ∑ j, omega i j) < 1) :
    eContDiffHolderGaugeOn 2 alpha s (u : EuclideanSpace ℝ n → F) ≤
      ((spdLaplacianSchauderConst (fun i j ↦ a i j x0) hA alpha
        (variableCutoffSourceHolderConst A Ka
          Kchi Kf Kdchi Kdu Kd2chi Ku Mdchi Mdu Md2chi Mu chi f)
        (variableCutoffSourceSupConst A Mdchi Mdu Md2chi Mu chi f)
        (cutoffValue chi u)) /
        (1 - spdLaplacianSchauderDefectConst
          (fun i j ↦ a i j x0) hA alpha
            (∑ i, ∑ j, (omega i j + Ka i j))
            (∑ i, ∑ j, omega i j)) : NNReal) := by
  apply variable_coefficient_interior_schauder_estimate_of_cutoffJet2_control_on
    hU hsU Set.univ halpha0 halpha1 a x0 hA chi dchi d2chi f u du d2u
    hchiOne hchi hdchi hu hdu hsource A Ka omega
  · exact fun i j ↦ (ha i j).holderOnWith Set.univ |>.holderWith
  · exact fun i j x _ ↦ homega i j x
  · exact fun i j x _ ↦ haNorm i j x
  · exact hchiHolder
  · exact hfHolder
  · exact hdchiHolder
  · exact hduHolder
  · exact hd2chiHolder
  · exact huHolder
  · exact hdchiNorm
  · exact hduNorm
  · exact hd2chiNorm
  · exact huNorm
  · exact fun x hx ↦ (hx (Set.mem_univ x)).elim
  · exact fun x hx ↦ (hx (Set.mem_univ x)).elim
  · exact fun x hx ↦ (hx (Set.mem_univ x)).elim
  · exact hd2wNorm
  · exact hd2wHolder
  · exact hsmall

theorem variable_coefficient_interior_schauder_estimate_of_cutoff
    {s U : Set (EuclideanSpace ℝ n)} (hU : IsOpen U) (hsU : s ⊆ U)
    {alpha Kchi Kf Kdchi Kdu Kd2chi Ku Kd2u
      Mchi Mdchi Mdu Md2chi Mu Md2u : NNReal}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (a : n → n → BoundedContinuousFunction (EuclideanSpace ℝ n) Real) (x0 : EuclideanSpace ℝ n)
    (hA : Matrix.PosDef (fun i j ↦ a i j x0))
    (chi : BoundedContinuousFunction (EuclideanSpace ℝ n) Real)
    (dchi : BoundedContinuousFunction (EuclideanSpace ℝ n) (EuclideanSpace ℝ n →L[Real] Real))
    (d2chi : BoundedContinuousFunction (EuclideanSpace ℝ n)
      (EuclideanSpace ℝ n →L[Real] EuclideanSpace ℝ n →L[Real] Real))
    (f u : BoundedContinuousFunction (EuclideanSpace ℝ n) F)
    (du : BoundedContinuousFunction (EuclideanSpace ℝ n) (EuclideanSpace ℝ n →L[Real] F))
    (d2u : BoundedContinuousFunction (EuclideanSpace ℝ n)
      (EuclideanSpace ℝ n →L[Real] EuclideanSpace ℝ n →L[Real] F))
    (hchiOne : ∀ x ∈ U, chi x = 1)
    (hchi : ∀ x, HasFDerivAt (chi : EuclideanSpace ℝ n → Real) (dchi x) x)
    (hdchi : ∀ x,
      HasFDerivAt (dchi : EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[Real] Real) (d2chi x) x)
    (hu : ∀ x, HasFDerivAt (u : EuclideanSpace ℝ n → F) (du x) x)
    (hdu : ∀ x,
      HasFDerivAt (du : EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[Real] F) (d2u x) x)
    (hsource : ∀ x, chi x ≠ 0 → variableMatrixLap a d2u x = f x)
    (A Ka omega : n → n → NNReal)
    (ha : ∀ i j, HolderWith (Ka i j) alpha (a i j : EuclideanSpace ℝ n → Real))
    (homega : ∀ i j x, ‖a i j x0 - a i j x‖ ≤ omega i j)
    (haNorm : ∀ i j x, ‖a i j x‖ ≤ A i j)
    (hchiHolder : HolderWith Kchi alpha (chi : EuclideanSpace ℝ n → Real))
    (hfHolder : HolderWith Kf alpha (f : EuclideanSpace ℝ n → F))
    (hdchiHolder : HolderWith Kdchi alpha
      (dchi : EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[Real] Real))
    (hduHolder : HolderWith Kdu alpha
      (du : EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[Real] F))
    (hd2chiHolder : HolderWith Kd2chi alpha
      (d2chi : EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[Real] EuclideanSpace ℝ n →L[Real] Real))
    (huHolder : HolderWith Ku alpha (u : EuclideanSpace ℝ n → F))
    (hd2uHolder : HolderWith Kd2u alpha
      (d2u : EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[Real] EuclideanSpace ℝ n →L[Real] F))
    (hchiNorm : ∀ x, ‖chi x‖ ≤ Mchi)
    (hdchiNorm : ∀ x, ‖dchi x‖ ≤ Mdchi)
    (hduNorm : ∀ x, ‖du x‖ ≤ Mdu)
    (hd2chiNorm : ∀ x, ‖d2chi x‖ ≤ Md2chi)
    (huNorm : ∀ x, ‖u x‖ ≤ Mu)
    (hd2uNorm : ∀ x, ‖d2u x‖ ≤ Md2u)
    (hsmall : spdLaplacianSchauderDefectConst
      (fun i j ↦ a i j x0) hA alpha
        (∑ i, ∑ j, (omega i j + Ka i j))
        (∑ i, ∑ j, omega i j) < 1) :
    eContDiffHolderGaugeOn 2 alpha s (u : EuclideanSpace ℝ n → F) ≤
      ((spdLaplacianSchauderConst (fun i j ↦ a i j x0) hA alpha
        (variableCutoffSourceHolderConst A Ka
          Kchi Kf Kdchi Kdu Kd2chi Ku Mdchi Mdu Md2chi Mu chi f)
        (variableCutoffSourceSupConst A Mdchi Mdu Md2chi Mu chi f)
        (cutoffValue chi u)) /
        (1 - spdLaplacianSchauderDefectConst
          (fun i j ↦ a i j x0) hA alpha
            (∑ i, ∑ j, (omega i j + Ka i j))
            (∑ i, ∑ j, omega i j)) : NNReal) := by
  apply variable_coefficient_interior_schauder_estimate_of_cutoffJet2_control
    (Kd2w := cutoffJet2HolderConst
      Kchi Kdchi Kd2chi Ku Kdu Kd2u
      Mchi Mdchi Md2chi Mu Mdu Md2u)
    (Md2w := cutoffJet2SupConst Mchi Mdchi Md2chi Mu Mdu Md2u)
    hU hsU halpha0 halpha1 a x0 hA chi dchi d2chi f u du d2u
    hchiOne hchi hdchi hu hdu hsource A Ka omega ha homega haNorm
    hchiHolder hfHolder hdchiHolder hduHolder hd2chiHolder huHolder
    hdchiNorm hduNorm hd2chiNorm huNorm
  · exact norm_cutoffJet2_le chi dchi d2chi u du d2u
      Mchi Mdchi Md2chi Mu Mdu Md2u hchiNorm hdchiNorm hd2chiNorm
      huNorm hduNorm hd2uNorm
  · exact cutoffJet2_holderWith chi dchi d2chi u du d2u
      hchiHolder hdchiHolder hd2chiHolder huHolder hduHolder hd2uHolder
      hchiNorm hdchiNorm hd2chiNorm huNorm hduNorm hd2uNorm
  · exact hsmall

end DifferentialGeometry.Analysis.Schauder

end

noncomputable section

open Real Set
open scoped BoundedContinuousFunction NNReal RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Schauder

variable {n F : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [NormedAddCommGroup F] [NormedSpace Real F] [CompleteSpace F]

def variableBallCutoffSourceSupConst
    (center : EuclideanSpace ℝ n) {r R : Real} (hr : 0 ≤ r) (hrR : r < R)
    (A : n → n → NNReal)
    (f u : BoundedContinuousFunction (EuclideanSpace ℝ n) F)
    (du : BoundedContinuousFunction (EuclideanSpace ℝ n) (EuclideanSpace ℝ n →L[Real] F)) : NNReal :=
  variableCutoffSourceSupConst A
    ‖ballCutoffFDerivBoundedContinuousFunction center hr hrR‖₊ ‖du‖₊
    (Real.toNNReal (ballCutoffFDeriv2Bound r R)) ‖u‖₊
    (ballCutoffBoundedContinuousFunction center hr hrR) f

def variableBallCutoffSourceHolderConst
    (center : EuclideanSpace ℝ n) {r R : Real} (hr : 0 ≤ r) (hrR : r < R)
    (A Ka : n → n → NNReal) (Kf Kdu Kd2chi Ku : NNReal)
    (f u : BoundedContinuousFunction (EuclideanSpace ℝ n) F)
    (du : BoundedContinuousFunction (EuclideanSpace ℝ n) (EuclideanSpace ℝ n →L[Real] F)) : NNReal :=
  variableCutoffSourceHolderConst A Ka
    (ballCutoffHolderConst r R) Kf
    (ballCutoffFDerivHolderConst r R) Kdu Kd2chi Ku
    ‖ballCutoffFDerivBoundedContinuousFunction center hr hrR‖₊ ‖du‖₊
    (Real.toNNReal (ballCutoffFDeriv2Bound r R)) ‖u‖₊
    (ballCutoffBoundedContinuousFunction center hr hrR) f

def variableBallInteriorSchauderConst
    (center : EuclideanSpace ℝ n) {r R : Real} (hr : 0 ≤ r) (hrR : r < R)
    (a : n → n → BoundedContinuousFunction (EuclideanSpace ℝ n) Real) (x0 : EuclideanSpace ℝ n)
    (hA : Matrix.PosDef (fun i j ↦ a i j x0))
    (alpha : NNReal) (A Ka omega : n → n → NNReal)
    (Kf Kdu Kd2chi Ku : NNReal)
    (f u : BoundedContinuousFunction (EuclideanSpace ℝ n) F)
    (du : BoundedContinuousFunction (EuclideanSpace ℝ n) (EuclideanSpace ℝ n →L[Real] F)) : NNReal :=
  (spdLaplacianSchauderConst (fun i j ↦ a i j x0) hA alpha
      (variableBallCutoffSourceHolderConst center hr hrR
        A Ka Kf Kdu Kd2chi Ku f u du)
      (variableBallCutoffSourceSupConst center hr hrR A f u du)
      (cutoffValue (ballCutoffBoundedContinuousFunction center hr hrR) u)) /
    (1 - spdLaplacianSchauderDefectConst
      (fun i j ↦ a i j x0) hA alpha
        (∑ i, ∑ j, (omega i j + Ka i j))
        (∑ i, ∑ j, omega i j))

theorem variable_coefficient_ball_interior_schauder_estimate_of_cutoffJet2_control
    {center : EuclideanSpace ℝ n} {rho r R : Real}
    (hrho : 0 ≤ rho) (hrhor : rho < r) (hrR : r < R)
    {alpha Kf Kdu Kd2chi Ku Kd2w Md2w : NNReal}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (a : n → n → BoundedContinuousFunction (EuclideanSpace ℝ n) Real) (x0 : EuclideanSpace ℝ n)
    (hA : Matrix.PosDef (fun i j ↦ a i j x0))
    (f u : BoundedContinuousFunction (EuclideanSpace ℝ n) F)
    (du : BoundedContinuousFunction (EuclideanSpace ℝ n) (EuclideanSpace ℝ n →L[Real] F))
    (d2u : BoundedContinuousFunction (EuclideanSpace ℝ n)
      (EuclideanSpace ℝ n →L[Real] EuclideanSpace ℝ n →L[Real] F))
    (hu : ∀ x, HasFDerivAt (u : EuclideanSpace ℝ n → F) (du x) x)
    (hdu : ∀ x,
      HasFDerivAt (du : EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[Real] F) (d2u x) x)
    (hsource : ∀ x ∈ Metric.ball center R,
      variableMatrixLap a d2u x = f x)
    (Ka omega : n → n → NNReal)
    (ha : ∀ i j, HolderWith (Ka i j) alpha (a i j : EuclideanSpace ℝ n → Real))
    (homega : ∀ i j x, ‖a i j x0 - a i j x‖ ≤ omega i j)
    (hfHolder : HolderWith Kf alpha (f : EuclideanSpace ℝ n → F))
    (hduHolder : HolderWith Kdu alpha
      (du : EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[Real] F))
    (hd2chiHolder : HolderWith Kd2chi alpha
      (ballCutoffFDeriv2BoundedContinuousFunction center (hrho.trans hrhor.le) hrR :
        EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[Real] EuclideanSpace ℝ n →L[Real] Real))
    (huHolder : HolderWith Ku alpha (u : EuclideanSpace ℝ n → F))
    (hd2wNorm : ∀ x,
      ‖cutoffJet2
        (ballCutoffBoundedContinuousFunction center (hrho.trans hrhor.le) hrR)
        (ballCutoffFDerivBoundedContinuousFunction center (hrho.trans hrhor.le) hrR)
        (ballCutoffFDeriv2BoundedContinuousFunction center (hrho.trans hrhor.le) hrR)
        u du d2u x‖ ≤ Md2w)
    (hd2wHolder : HolderWith Kd2w alpha
      (cutoffJet2
        (ballCutoffBoundedContinuousFunction center (hrho.trans hrhor.le) hrR)
        (ballCutoffFDerivBoundedContinuousFunction center (hrho.trans hrhor.le) hrR)
        (ballCutoffFDeriv2BoundedContinuousFunction center (hrho.trans hrhor.le) hrR)
        u du d2u : EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[Real] EuclideanSpace ℝ n →L[Real] F))
    (hsmall : spdLaplacianSchauderDefectConst
      (fun i j ↦ a i j x0) hA alpha
        (∑ i, ∑ j, (omega i j + Ka i j))
        (∑ i, ∑ j, omega i j) < 1) :
    eContDiffHolderGaugeOn 2 alpha (Metric.closedBall center rho)
        (u : EuclideanSpace ℝ n → F) ≤
      variableBallInteriorSchauderConst center (hrho.trans hrhor.le) hrR
        a x0 hA alpha (fun i j ↦ ‖a i j‖₊) Ka omega
        Kf Kdu Kd2chi Ku f u du := by
  let hr : 0 ≤ r := hrho.trans hrhor.le
  let chi := ballCutoffBoundedContinuousFunction center hr hrR
  let dchi := ballCutoffFDerivBoundedContinuousFunction center hr hrR
  let d2chi := ballCutoffFDeriv2BoundedContinuousFunction center hr hrR
  have hsU : Metric.closedBall center rho ⊆ Metric.ball center r := by
    intro x hx
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt hrhor)
  have hchiOne : ∀ x ∈ Metric.ball center r, chi x = 1 := by
    intro x hx
    exact ballCutoff_eq_one_of_mem_closedBall hr hrR
      (Metric.ball_subset_closedBall hx)
  have hchi : ∀ x, HasFDerivAt (chi : EuclideanSpace ℝ n → Real) (dchi x) x :=
    hasFDerivAt_ballCutoff center r R
  have hdchi : ∀ x,
      HasFDerivAt (dchi : EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[Real] Real) (d2chi x) x :=
    hasFDerivAt_ballCutoffFDeriv center r R
  have hsource' : ∀ x, chi x ≠ 0 → variableMatrixLap a d2u x = f x := by
    intro x hx
    apply hsource x
    by_contra hxball
    exact hx (ballCutoff_eq_zero_of_not_mem_ball hr hrR hxball)
  apply variable_coefficient_interior_schauder_estimate_of_cutoffJet2_control
    (s := Metric.closedBall center rho) (U := Metric.ball center r)
    (Kchi := ballCutoffHolderConst r R)
    (Kdchi := ballCutoffFDerivHolderConst r R)
    (Mdchi := ‖dchi‖₊) (Mdu := ‖du‖₊)
    (Md2chi := Real.toNNReal (ballCutoffFDeriv2Bound r R)) (Mu := ‖u‖₊)
    Metric.isOpen_ball hsU halpha0 halpha1 a x0 hA chi dchi d2chi
    f u du d2u hchiOne hchi hdchi hu hdu hsource'
    (fun i j ↦ ‖a i j‖₊) Ka omega ha homega
  · exact fun i j x ↦ by simpa only [coe_nnNorm] using (a i j).norm_coe_le_norm x
  · exact ballCutoff_holderWith hr hrR halpha0.le halpha1.le
  · exact hfHolder
  · exact ballCutoffFDeriv_holderWith hr hrR halpha0.le halpha1.le
  · exact hduHolder
  · exact hd2chiHolder
  · exact huHolder
  · exact fun x ↦ by simpa only [coe_nnNorm] using dchi.norm_coe_le_norm x
  · exact fun x ↦ by simpa only [coe_nnNorm] using du.norm_coe_le_norm x
  · intro x
    change ‖ballCutoffFDeriv2 center r R x‖ ≤
      (Real.toNNReal (ballCutoffFDeriv2Bound r R) : Real)
    rw [Real.coe_toNNReal _ (ballCutoffFDeriv2Bound_nonneg hr hrR)]
    exact norm_ballCutoffFDeriv2_le hr hrR x
  · exact fun x ↦ by simpa only [coe_nnNorm] using u.norm_coe_le_norm x
  · exact hd2wNorm
  · exact hd2wHolder
  · exact hsmall

theorem variable_coefficient_ball_interior_schauder_estimate_of_global_small_coefficient_oscillation
    {center : EuclideanSpace ℝ n} {rho r R : Real}
    (hrho : 0 ≤ rho) (hrhor : rho < r) (hrR : r < R)
    {alpha Kf Kdu Ku Kd2u Md2u : NNReal}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (a : n → n → BoundedContinuousFunction (EuclideanSpace ℝ n) Real) (x0 : EuclideanSpace ℝ n)
    (hA : Matrix.PosDef (fun i j ↦ a i j x0))
    (f u : BoundedContinuousFunction (EuclideanSpace ℝ n) F)
    (du : BoundedContinuousFunction (EuclideanSpace ℝ n) (EuclideanSpace ℝ n →L[Real] F))
    (d2u : BoundedContinuousFunction (EuclideanSpace ℝ n)
      (EuclideanSpace ℝ n →L[Real] EuclideanSpace ℝ n →L[Real] F))
    (hu : ∀ x, HasFDerivAt (u : EuclideanSpace ℝ n → F) (du x) x)
    (hdu : ∀ x,
      HasFDerivAt (du : EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[Real] F) (d2u x) x)
    (hsource : ∀ x ∈ Metric.ball center R,
      variableMatrixLap a d2u x = f x)
    (Ka omega : n → n → NNReal)
    (ha : ∀ i j, HolderWith (Ka i j) alpha (a i j : EuclideanSpace ℝ n → Real))
    (homega : ∀ i j x, ‖a i j x0 - a i j x‖ ≤ omega i j)
    (hfHolder : HolderWith Kf alpha (f : EuclideanSpace ℝ n → F))
    (hduHolder : HolderWith Kdu alpha
      (du : EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[Real] F))
    (huHolder : HolderWith Ku alpha (u : EuclideanSpace ℝ n → F))
    (hd2uHolder : HolderWith Kd2u alpha
      (d2u : EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[Real] EuclideanSpace ℝ n →L[Real] F))
    (hd2uNorm : ∀ x, ‖d2u x‖ ≤ Md2u)
    (hsmall : spdLaplacianSchauderDefectConst
      (fun i j ↦ a i j x0) hA alpha
        (∑ i, ∑ j, (omega i j + Ka i j))
        (∑ i, ∑ j, omega i j) < 1) :
    eContDiffHolderGaugeOn 2 alpha (Metric.closedBall center rho)
        (u : EuclideanSpace ℝ n → F) ≤
      variableBallInteriorSchauderConst center (hrho.trans hrhor.le) hrR
        a x0 hA alpha (fun i j ↦ ‖a i j‖₊) Ka omega Kf Kdu
        (ballCutoffFDeriv2HolderConst center (hrho.trans hrhor.le) hrR)
        Ku f u du := by
  let hr : 0 ≤ r := hrho.trans hrhor.le
  let chi := ballCutoffBoundedContinuousFunction center hr hrR
  let dchi := ballCutoffFDerivBoundedContinuousFunction center hr hrR
  let d2chi := ballCutoffFDeriv2BoundedContinuousFunction center hr hrR
  let Kchi := ballCutoffHolderConst r R
  let Kdchi := ballCutoffFDerivHolderConst r R
  let Kd2chi := ballCutoffFDeriv2HolderConst center hr hrR
  let Mdchi := ‖dchi‖₊
  let Md2chi := Real.toNNReal (ballCutoffFDeriv2Bound r R)
  let Kd2w := cutoffJet2HolderConst
    Kchi Kdchi Kd2chi Ku Kdu Kd2u
    1 Mdchi Md2chi ‖u‖₊ ‖du‖₊ Md2u
  let Md2w := cutoffJet2SupConst 1 Mdchi Md2chi ‖u‖₊ ‖du‖₊ Md2u
  have hchiNorm : ∀ x, ‖chi x‖ ≤ (1 : NNReal) := by
    intro x
    rw [show chi x = ballCutoff center r R x from rfl, Real.norm_eq_abs,
      abs_of_nonneg (ballCutoff_mem_Icc center r R x).1]
    simpa only [NNReal.coe_one] using (ballCutoff_mem_Icc center r R x).2
  have hdchiNorm : ∀ x, ‖dchi x‖ ≤ Mdchi :=
    fun x ↦ by
      change ‖dchi x‖ ≤ (‖dchi‖₊ : ℝ)
      exact dchi.norm_coe_le_norm x
  have hd2chiNorm : ∀ x, ‖d2chi x‖ ≤ Md2chi := by
    intro x
    change ‖ballCutoffFDeriv2 center r R x‖ ≤
      (Real.toNNReal (ballCutoffFDeriv2Bound r R) : Real)
    rw [Real.coe_toNNReal _ (ballCutoffFDeriv2Bound_nonneg hr hrR)]
    exact norm_ballCutoffFDeriv2_le hr hrR x
  have huNorm : ∀ x, ‖u x‖ ≤ ‖u‖₊ :=
    fun x ↦ by simpa only [coe_nnNorm] using u.norm_coe_le_norm x
  have hduNorm : ∀ x, ‖du x‖ ≤ ‖du‖₊ :=
    fun x ↦ by simpa only [coe_nnNorm] using du.norm_coe_le_norm x
  apply variable_coefficient_ball_interior_schauder_estimate_of_cutoffJet2_control
    (Kd2chi := Kd2chi) (Kd2w := Kd2w) (Md2w := Md2w)
    hrho hrhor hrR halpha0 halpha1 a x0 hA f u du d2u hu hdu hsource
    Ka omega ha homega hfHolder hduHolder
  · exact ballCutoffFDeriv2_holderWith hr hrR halpha0.le halpha1.le
  · exact huHolder
  · exact fun x ↦ norm_cutoffJet2_le chi dchi d2chi u du d2u
      1 Mdchi Md2chi ‖u‖₊ ‖du‖₊ Md2u hchiNorm hdchiNorm hd2chiNorm
      huNorm hduNorm hd2uNorm x
  · exact cutoffJet2_holderWith chi dchi d2chi u du d2u
      (ballCutoff_holderWith hr hrR halpha0.le halpha1.le)
      (ballCutoffFDeriv_holderWith hr hrR halpha0.le halpha1.le)
      (ballCutoffFDeriv2_holderWith hr hrR halpha0.le halpha1.le)
      huHolder hduHolder hd2uHolder hchiNorm hdchiNorm hd2chiNorm
      huNorm hduNorm hd2uNorm
  · exact hsmall

theorem variable_coefficient_ball_interior_schauder_estimate_of_coefficient_oscillation
    {center : EuclideanSpace ℝ n} {rho r R : Real}
    (hrho : 0 ≤ rho) (hrhor : rho < r) (hrR : r < R)
    {alpha Kf Kdu Ku Kd2u Md2u : NNReal}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (a : n → n → BoundedContinuousFunction (EuclideanSpace ℝ n) Real)
    (hA : Matrix.PosDef (fun i j ↦ a i j center))
    (f u : BoundedContinuousFunction (EuclideanSpace ℝ n) F)
    (du : BoundedContinuousFunction (EuclideanSpace ℝ n) (EuclideanSpace ℝ n →L[Real] F))
    (d2u : BoundedContinuousFunction (EuclideanSpace ℝ n)
      (EuclideanSpace ℝ n →L[Real] EuclideanSpace ℝ n →L[Real] F))
    (hu : ∀ x, HasFDerivAt (u : EuclideanSpace ℝ n → F) (du x) x)
    (hdu : ∀ x,
      HasFDerivAt (du : EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[Real] F) (d2u x) x)
    (hsource : ∀ x ∈ Metric.ball center R,
      variableMatrixLap a d2u x = f x)
    (A Ka omega : n → n → NNReal)
    (ha : ∀ i j, HolderWith (Ka i j) alpha
      ((Metric.ball center R).domRestrict (a i j : EuclideanSpace ℝ n → Real)))
    (homega : ∀ i j x, x ∈ Metric.ball center R →
      ‖a i j center - a i j x‖ ≤ omega i j)
    (haNorm : ∀ i j x, x ∈ Metric.ball center R →
      ‖a i j x‖ ≤ A i j)
    (hfHolder : HolderWith Kf alpha (f : EuclideanSpace ℝ n → F))
    (hduHolder : HolderWith Kdu alpha
      (du : EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[Real] F))
    (huHolder : HolderWith Ku alpha (u : EuclideanSpace ℝ n → F))
    (hd2uHolder : HolderWith Kd2u alpha
      (d2u : EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[Real] EuclideanSpace ℝ n →L[Real] F))
    (hd2uNorm : ∀ x, ‖d2u x‖ ≤ Md2u)
    (hsmall : spdLaplacianSchauderDefectConst
      (fun i j ↦ a i j center) hA alpha
        (∑ i, ∑ j, (omega i j + Ka i j))
        (∑ i, ∑ j, omega i j) < 1) :
    eContDiffHolderGaugeOn 2 alpha (Metric.closedBall center rho)
        (u : EuclideanSpace ℝ n → F) ≤
      variableBallInteriorSchauderConst center (hrho.trans hrhor.le) hrR
        a center hA alpha A Ka omega Kf Kdu
        (ballCutoffFDeriv2HolderConst center (hrho.trans hrhor.le) hrR)
        Ku f u du := by
  let hr : 0 ≤ r := hrho.trans hrhor.le
  let chi := ballCutoffBoundedContinuousFunction center hr hrR
  let dchi := ballCutoffFDerivBoundedContinuousFunction center hr hrR
  let d2chi := ballCutoffFDeriv2BoundedContinuousFunction center hr hrR
  let Kchi := ballCutoffHolderConst r R
  let Kdchi := ballCutoffFDerivHolderConst r R
  let Kd2chi := ballCutoffFDeriv2HolderConst center hr hrR
  let Mdchi := ‖dchi‖₊
  let Md2chi := Real.toNNReal (ballCutoffFDeriv2Bound r R)
  let Kd2w := cutoffJet2HolderConst
    Kchi Kdchi Kd2chi Ku Kdu Kd2u
    1 Mdchi Md2chi ‖u‖₊ ‖du‖₊ Md2u
  let Md2w := cutoffJet2SupConst 1 Mdchi Md2chi ‖u‖₊ ‖du‖₊ Md2u
  have hsU : Metric.closedBall center rho ⊆ Metric.ball center r := by
    intro x hx
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt hrhor)
  have hchiOne : ∀ x ∈ Metric.ball center r, chi x = 1 := by
    intro x hx
    exact ballCutoff_eq_one_of_mem_closedBall hr hrR
      (Metric.ball_subset_closedBall hx)
  have hchi : ∀ x, HasFDerivAt (chi : EuclideanSpace ℝ n → Real) (dchi x) x :=
    hasFDerivAt_ballCutoff center r R
  have hdchi : ∀ x,
      HasFDerivAt (dchi : EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[Real] Real) (d2chi x) x :=
    hasFDerivAt_ballCutoffFDeriv center r R
  have hsource' : ∀ x, chi x ≠ 0 → variableMatrixLap a d2u x = f x := by
    intro x hx
    apply hsource x
    by_contra hxball
    exact hx (ballCutoff_eq_zero_of_not_mem_ball hr hrR hxball)
  have hchiNorm : ∀ x, ‖chi x‖ ≤ (1 : NNReal) := by
    intro x
    rw [show chi x = ballCutoff center r R x from rfl, Real.norm_eq_abs,
      abs_of_nonneg (ballCutoff_mem_Icc center r R x).1]
    simpa only [NNReal.coe_one] using (ballCutoff_mem_Icc center r R x).2
  have hdchiNorm : ∀ x, ‖dchi x‖ ≤ Mdchi :=
    fun x ↦ by
      change ‖dchi x‖ ≤ (‖dchi‖₊ : ℝ)
      exact dchi.norm_coe_le_norm x
  have hd2chiNorm : ∀ x, ‖d2chi x‖ ≤ Md2chi := by
    intro x
    change ‖ballCutoffFDeriv2 center r R x‖ ≤
      (Real.toNNReal (ballCutoffFDeriv2Bound r R) : Real)
    rw [Real.coe_toNNReal _ (ballCutoffFDeriv2Bound_nonneg hr hrR)]
    exact norm_ballCutoffFDeriv2_le hr hrR x
  have huNorm : ∀ x, ‖u x‖ ≤ ‖u‖₊ :=
    fun x ↦ by simpa only [coe_nnNorm] using u.norm_coe_le_norm x
  have hduNorm : ∀ x, ‖du x‖ ≤ ‖du‖₊ :=
    fun x ↦ by simpa only [coe_nnNorm] using du.norm_coe_le_norm x
  have hKchi : HolderWith Kchi alpha (chi : EuclideanSpace ℝ n → Real) :=
    ballCutoff_holderWith hr hrR halpha0.le halpha1.le
  have hKdchi : HolderWith Kdchi alpha (dchi : EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[Real] Real) :=
    ballCutoffFDeriv_holderWith hr hrR halpha0.le halpha1.le
  have hKd2chi : HolderWith Kd2chi alpha
      (d2chi : EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[Real] EuclideanSpace ℝ n →L[Real] Real) :=
    ballCutoffFDeriv2_holderWith hr hrR halpha0.le halpha1.le
  have hchiSupport : ∀ x, x ∉ Metric.ball center R → chi x = 0 := by
    intro x hx
    exact ballCutoff_eq_zero_of_not_mem_ball hr hrR hx
  have hdchiSupport : ∀ x, x ∉ Metric.ball center R → dchi x = 0 := by
    intro x hx
    exact ballCutoffFDeriv_eq_zero_of_not_mem_ball hr hrR hx
  have hd2chiSupport : ∀ x, x ∉ Metric.ball center R → d2chi x = 0 := by
    intro x hx
    exact ballCutoffFDeriv2_eq_zero_of_not_mem_ball hr hrR hx
  apply variable_coefficient_interior_schauder_estimate_of_cutoffJet2_control_on
    (s := Metric.closedBall center rho) (U := Metric.ball center r)
    (Kchi := Kchi) (Kdchi := Kdchi) (Kd2chi := Kd2chi)
    (Mdchi := Mdchi) (Mdu := ‖du‖₊) (Md2chi := Md2chi) (Mu := ‖u‖₊)
    (Kd2w := Kd2w) (Md2w := Md2w)
    Metric.isOpen_ball hsU (Metric.ball center R) halpha0 halpha1
    a center hA chi dchi d2chi f u du d2u hchiOne hchi hdchi hu hdu
    hsource' A Ka omega ha homega haNorm
  · exact hKchi
  · exact hfHolder
  · exact hKdchi
  · exact hduHolder
  · exact hKd2chi
  · exact huHolder
  · exact hdchiNorm
  · exact hduNorm
  · exact hd2chiNorm
  · exact huNorm
  · exact hchiSupport
  · exact hdchiSupport
  · exact hd2chiSupport
  · exact fun x ↦ norm_cutoffJet2_le chi dchi d2chi u du d2u
      1 Mdchi Md2chi ‖u‖₊ ‖du‖₊ Md2u hchiNorm hdchiNorm hd2chiNorm
      huNorm hduNorm hd2uNorm x
  · exact cutoffJet2_holderWith chi dchi d2chi u du d2u
      hKchi hKdchi hKd2chi
      huHolder hduHolder hd2uHolder hchiNorm hdchiNorm hd2chiNorm
      huNorm hduNorm hd2uNorm
  · exact hsmall

theorem variable_coefficient_ball_interior_schauder_estimate_of_small_coefficient_oscillation
    {center : EuclideanSpace ℝ n} {rho r R : Real}
    (hrho : 0 ≤ rho) (hrhor : rho < r) (hrR : r < R)
    {alpha Kf Kdu Ku Kd2u Md2u : NNReal}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (a : n → n → BoundedContinuousFunction (EuclideanSpace ℝ n) Real)
    (hA : Matrix.PosDef (fun i j ↦ a i j center))
    (f u : BoundedContinuousFunction (EuclideanSpace ℝ n) F)
    (du : BoundedContinuousFunction (EuclideanSpace ℝ n) (EuclideanSpace ℝ n →L[Real] F))
    (d2u : BoundedContinuousFunction (EuclideanSpace ℝ n)
      (EuclideanSpace ℝ n →L[Real] EuclideanSpace ℝ n →L[Real] F))
    (hu : ∀ x, HasFDerivAt (u : EuclideanSpace ℝ n → F) (du x) x)
    (hdu : ∀ x,
      HasFDerivAt (du : EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[Real] F) (d2u x) x)
    (hsource : ∀ x ∈ Metric.ball center R,
      variableMatrixLap a d2u x = f x)
    (A Ka : n → n → NNReal)
    (ha : ∀ i j, HolderWith (Ka i j) alpha
      ((Metric.ball center R).domRestrict (a i j : EuclideanSpace ℝ n → Real)))
    (haNorm : ∀ i j x, x ∈ Metric.ball center R →
      ‖a i j x‖ ≤ A i j)
    (hfHolder : HolderWith Kf alpha (f : EuclideanSpace ℝ n → F))
    (hduHolder : HolderWith Kdu alpha
      (du : EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[Real] F))
    (huHolder : HolderWith Ku alpha (u : EuclideanSpace ℝ n → F))
    (hd2uHolder : HolderWith Kd2u alpha
      (d2u : EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[Real] EuclideanSpace ℝ n →L[Real] F))
    (hd2uNorm : ∀ x, ‖d2u x‖ ≤ Md2u)
    (hsmall : spdLaplacianSchauderDefectConst
      (fun i j ↦ a i j center) hA alpha
        (∑ i, ∑ j,
          (holderBallOscillationConst R alpha (Ka i j) + Ka i j))
        (∑ i, ∑ j, holderBallOscillationConst R alpha (Ka i j)) < 1) :
    eContDiffHolderGaugeOn 2 alpha (Metric.closedBall center rho)
        (u : EuclideanSpace ℝ n → F) ≤
      variableBallInteriorSchauderConst center (hrho.trans hrhor.le) hrR
        a center hA alpha A Ka
        (fun i j ↦ holderBallOscillationConst R alpha (Ka i j))
        Kf Kdu
        (ballCutoffFDeriv2HolderConst center (hrho.trans hrhor.le) hrR)
        Ku f u du := by
  have hR : 0 < R := (hrho.trans_lt hrhor).trans hrR
  apply variable_coefficient_ball_interior_schauder_estimate_of_coefficient_oscillation
    hrho hrhor hrR halpha0 halpha1 a hA f u du d2u hu hdu hsource
    A Ka (fun i j ↦ holderBallOscillationConst R alpha (Ka i j)) ha
  · exact fun i j x hx ↦
      norm_sub_le_holderBallOscillationConst_of_mem_ball hR (ha i j) hx
  · exact haNorm
  · exact hfHolder
  · exact hduHolder
  · exact huHolder
  · exact hd2uHolder
  · exact hd2uNorm
  · exact hsmall

end DifferentialGeometry.Analysis.Schauder

end
