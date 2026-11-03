module

public import DifferentialGeometry.Analysis.Schauder.Cutoff.Elliptic.Ball
public import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Interior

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
