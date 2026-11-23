module

public import DifferentialGeometry.Analysis.Schauder.Cutoff.Elliptic.Ball
public import DifferentialGeometry.Analysis.Schauder.Cutoff.Elliptic.Existence
public import DifferentialGeometry.Analysis.Schauder.Cutoff.Elliptic.Laplacian
public import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate

@[expose] public section

noncomputable section

open Real Set
open scoped NNReal RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Schauder

open DifferentialGeometry.Analysis.Parabolic.Euclidean

variable {V F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace Real V] [FiniteDimensional Real V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
  [NormedAddCommGroup F] [NormedSpace Real F] [CompleteSpace F]

def interiorLaplacianSchauderConst
    (alpha Kchi Kdchi Klapchi Ku Kdu Kf : NNReal)
    (chi : BoundedContinuousFunction V Real)
    (dchi : BoundedContinuousFunction V (V →L[Real] Real))
    (d2chi : BoundedContinuousFunction V (V →L[Real] V →L[Real] Real))
    (u : BoundedContinuousFunction V F)
    (du : BoundedContinuousFunction V (V →L[Real] F))
    (d2u : BoundedContinuousFunction V (V →L[Real] V →L[Real] F)) : NNReal :=
  laplacianSchauderConst alpha
    (cutoffLaplacianHolderConst Kchi Kdchi Klapchi Ku Kdu Kf
      chi dchi d2chi u du d2u)
    (cutoffLaplacianSupConst chi dchi d2chi u du d2u)
    (cutoffValue chi u)

theorem interior_laplacian_schauder_estimate_of_cutoff
    {s U : Set V} (hU : IsOpen U) (hsU : s ⊆ U)
    {alpha Kchi Kdchi Klapchi Ku Kdu Kf : NNReal}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (chi : BoundedContinuousFunction V Real)
    (dchi : BoundedContinuousFunction V (V →L[Real] Real))
    (d2chi : BoundedContinuousFunction V (V →L[Real] V →L[Real] Real))
    (u : BoundedContinuousFunction V F)
    (du : BoundedContinuousFunction V (V →L[Real] F))
    (d2u : BoundedContinuousFunction V (V →L[Real] V →L[Real] F))
    (hchi_one : ∀ x ∈ U, chi x = 1)
    (hchi : ∀ x, HasFDerivAt (chi : V → Real) (dchi x) x)
    (hdchi : ∀ x,
      HasFDerivAt (dchi : V → V →L[Real] Real) (d2chi x) x)
    (hu : ∀ x, HasFDerivAt (u : V → F) (du x) x)
    (hdu : ∀ x,
      HasFDerivAt (du : V → V →L[Real] F) (d2u x) x)
    (hchiHolder : HolderWith Kchi alpha (chi : V → Real))
    (hdchiHolder : HolderWith Kdchi alpha (dchi : V → V →L[Real] Real))
    (hlapchiHolder : HolderWith Klapchi alpha (coreLap d2chi : V → Real))
    (huHolder : HolderWith Ku alpha (u : V → F))
    (hduHolder : HolderWith Kdu alpha (du : V → V →L[Real] F))
    (hfHolder : HolderWith Kf alpha (coreLap d2u : V → F)) :
    eContDiffHolderGaugeOn 2 alpha s (u : V → F) ≤
      interiorLaplacianSchauderConst alpha Kchi Kdchi Klapchi Ku Kdu Kf
        chi dchi d2chi u du d2u := by
  have hw : ∀ x,
      HasFDerivAt (cutoffValue chi u : V → F)
        (cutoffJet1 chi dchi u du x) x :=
    cutoffValue_hasFDerivAt chi dchi u du hchi hu
  have hdw : ∀ x,
      HasFDerivAt (cutoffJet1 chi dchi u du : V → V →L[Real] F)
        (cutoffJet2 chi dchi d2chi u du d2u x) x :=
    cutoffJet1_hasFDerivAt chi dchi d2chi u du d2u hchi hdchi hu hdu
  have hbound :
      ‖cutoffLaplacian chi dchi d2chi u du d2u‖ ≤
        cutoffLaplacianSupConst chi dchi d2chi u du d2u :=
    NNReal.coe_le_coe.mpr (nnnorm_cutoffLaplacian_le chi dchi d2chi u du d2u)
  have hholder := cutoffLaplacian_holderWith chi dchi d2chi u du d2u
    hchiHolder hdchiHolder hlapchiHolder huHolder hduHolder hfHolder
  have hglobal := laplacian_schauder_estimate halpha0 halpha1
    (cutoffValue chi u) (cutoffJet1 chi dchi u du)
    (cutoffJet2 chi dchi d2chi u du d2u) hw hdw hbound hholder
  have heq : Set.EqOn (u : V → F) (cutoffValue chi u : V → F) U := by
    intro x hx
    rw [cutoffValue_apply, hchi_one x hx, one_smul]
  exact (le_of_eq (eContDiffHolderGaugeOn_congr_of_eqOn_open hU hsU heq 2 alpha)).trans
    ((eContDiffHolderGaugeOn_mono (Set.subset_univ s)
      2 alpha (cutoffValue chi u : V → F)).trans hglobal)

theorem exists_interior_laplacian_schauder_bound
    {K Omega : Set V} (hK : IsCompact K) (hOmega : IsOpen Omega)
    (hKOmega : K ⊆ Omega) {alpha Kf : NNReal}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (u : BoundedContinuousFunction V F)
    (du : BoundedContinuousFunction V (V →L[Real] F))
    (d2u : BoundedContinuousFunction V (V →L[Real] V →L[Real] F))
    (hu : ∀ x, HasFDerivAt (u : V → F) (du x) x)
    (hdu : ∀ x,
      HasFDerivAt (du : V → V →L[Real] F) (d2u x) x)
    (hfHolder : HolderWith Kf alpha (coreLap d2u : V → F)) :
    ∃ C : NNReal, eContDiffHolderGaugeOn 2 alpha K (u : V → F) ≤ C := by
  let Ku := max (2 * ‖u‖₊) ‖du‖₊
  have huHolder : HolderWith Ku alpha (u : V → F) :=
    holderWith_of_hasFDerivAt_of_norm_le (M := ‖u‖₊) (N := ‖du‖₊)
      halpha0.le halpha1.le hu
      (fun x ↦ u.norm_coe_le_norm x) (fun x ↦ du.norm_coe_le_norm x)
  let Kdu := max (2 * ‖du‖₊) ‖d2u‖₊
  have hduHolder : HolderWith Kdu alpha (du : V → V →L[Real] F) :=
    holderWith_of_hasFDerivAt_of_norm_le (M := ‖du‖₊) (N := ‖d2u‖₊)
      halpha0.le halpha1.le hdu
      (fun x ↦ du.norm_coe_le_norm x) (fun x ↦ d2u.norm_coe_le_norm x)
  obtain ⟨U, chi, dchi, d2chi, Kchi, Kdchi, Klapchi,
    hU, hKU, hchiOne, hchiSupport, hchiRange,
    hchi, hdchi, hchiHolder, hdchiHolder, hlapchiHolder⟩ :=
      exists_schauder_cutoff hK hOmega hKOmega halpha0.le halpha1.le
  let C := interiorLaplacianSchauderConst
    alpha Kchi Kdchi Klapchi Ku Kdu Kf chi dchi d2chi u du d2u
  refine ⟨C, ?_⟩
  exact interior_laplacian_schauder_estimate_of_cutoff hU hKU
    halpha0 halpha1 chi dchi d2chi u du d2u hchiOne
    hchi hdchi hu hdu hchiHolder hdchiHolder hlapchiHolder
    huHolder hduHolder hfHolder

end DifferentialGeometry.Analysis.Schauder

end

section

noncomputable section

open Real Set
open scoped NNReal RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Schauder

open DifferentialGeometry.Analysis.Parabolic.Euclidean

variable {V F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace Real V] [FiniteDimensional Real V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
  [NormedAddCommGroup F] [NormedSpace Real F] [CompleteSpace F]

def ballInteriorLaplacianSchauderConst
    (center : V) {r R : Real} (hr : 0 ≤ r) (hrR : r < R)
    (alpha Ku Kdu Kf : NNReal)
    (u : BoundedContinuousFunction V F)
    (du : BoundedContinuousFunction V (V →L[Real] F))
    (d2u : BoundedContinuousFunction V (V →L[Real] V →L[Real] F)) : NNReal :=
  interiorLaplacianSchauderConst alpha
    (ballCutoffHolderConst r R)
    (ballCutoffFDerivHolderConst r R)
    (ballCutoffLaplacianHolderConst (V := V) r R)
    Ku Kdu Kf
    (ballCutoffBoundedContinuousFunction center hr hrR)
    (ballCutoffFDerivBoundedContinuousFunction center hr hrR)
    (ballCutoffFDeriv2BoundedContinuousFunction center hr hrR)
    u du d2u

theorem ball_interior_laplacian_schauder_estimate
    {center : V} {rho r R : Real}
    (hrho : 0 ≤ rho) (hrhor : rho < r) (hrR : r < R)
    {alpha Ku Kdu Kf : NNReal}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (u : BoundedContinuousFunction V F)
    (du : BoundedContinuousFunction V (V →L[Real] F))
    (d2u : BoundedContinuousFunction V (V →L[Real] V →L[Real] F))
    (hu : ∀ x, HasFDerivAt (u : V → F) (du x) x)
    (hdu : ∀ x,
      HasFDerivAt (du : V → V →L[Real] F) (d2u x) x)
    (huHolder : HolderWith Ku alpha (u : V → F))
    (hduHolder : HolderWith Kdu alpha (du : V → V →L[Real] F))
    (hfHolder : HolderWith Kf alpha (coreLap d2u : V → F)) :
    eContDiffHolderGaugeOn 2 alpha (Metric.closedBall center rho) (u : V → F) ≤
      ballInteriorLaplacianSchauderConst center (hrho.trans hrhor.le) hrR
        alpha Ku Kdu Kf u du d2u :=
  let chi := ballCutoffBoundedContinuousFunction center (hrho.trans hrhor.le) hrR
  let dchi := ballCutoffFDerivBoundedContinuousFunction center (hrho.trans hrhor.le) hrR
  let d2chi := ballCutoffFDeriv2BoundedContinuousFunction center (hrho.trans hrhor.le) hrR
  interior_laplacian_schauder_estimate_of_cutoff
    (s := Metric.closedBall center rho) (U := Metric.ball center r)
    Metric.isOpen_ball
    (fun x hx => Metric.mem_ball.mpr
      ((Metric.mem_closedBall.mp hx).trans_lt hrhor))
    halpha0 halpha1 chi dchi d2chi u du d2u
    (fun x hx => ballCutoff_eq_one_of_mem_closedBall
      (hrho.trans hrhor.le) hrR (Metric.ball_subset_closedBall hx))
    (fun x => hasFDerivAt_ballCutoff center r R x)
    (fun x => hasFDerivAt_ballCutoffFDeriv center r R x)
    hu hdu
    (ballCutoff_holderWith (hrho.trans hrhor.le) hrR halpha0.le halpha1.le)
    (ballCutoffFDeriv_holderWith
      (hrho.trans hrhor.le) hrR halpha0.le halpha1.le)
    (by
      rw [funext fun x => coreLap_ballCutoffFDeriv2BoundedContinuousFunction
        center (hrho.trans hrhor.le) hrR x]
      exact ballCutoffLaplacian_holderWith (V := V) (center := center)
        (hrho.trans hrhor.le) hrR halpha0.le halpha1.le)
    huHolder hduHolder hfHolder

theorem ball_interior_laplacian_schauder_estimate_midpoint
    {center : V} {rho R : Real} (hrho : 0 ≤ rho) (hrhoR : rho < R)
    {alpha Ku Kdu Kf : NNReal}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (u : BoundedContinuousFunction V F)
    (du : BoundedContinuousFunction V (V →L[Real] F))
    (d2u : BoundedContinuousFunction V (V →L[Real] V →L[Real] F))
    (hu : ∀ x, HasFDerivAt (u : V → F) (du x) x)
    (hdu : ∀ x,
      HasFDerivAt (du : V → V →L[Real] F) (d2u x) x)
    (huHolder : HolderWith Ku alpha (u : V → F))
    (hduHolder : HolderWith Kdu alpha (du : V → V →L[Real] F))
    (hfHolder : HolderWith Kf alpha (coreLap d2u : V → F)) :
    eContDiffHolderGaugeOn 2 alpha (Metric.closedBall center rho) (u : V → F) ≤
      ballInteriorLaplacianSchauderConst center
        (show 0 ≤ (rho + R) / 2 by nlinarith)
        (show (rho + R) / 2 < R by nlinarith)
        alpha Ku Kdu Kf u du d2u :=
  ball_interior_laplacian_schauder_estimate hrho
    (show rho < (rho + R) / 2 by linarith)
    (show (rho + R) / 2 < R by linarith)
    halpha0 halpha1 u du d2u hu hdu huHolder hduHolder hfHolder

end DifferentialGeometry.Analysis.Schauder

end

end
