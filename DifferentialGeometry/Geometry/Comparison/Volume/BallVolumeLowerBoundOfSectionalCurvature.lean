module

public import DifferentialGeometry.Geometry.Collapse.RescaledLimits.ModifiedScale
public import DifferentialGeometry.Geometry.Comparison.Volume.ModelVolumeBounds
public import DifferentialGeometry.Geometry.Comparison.Volume.RiemannianBallVolumeComparison
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Collapse
open scoped ENNReal Manifold ContDiff

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

theorem ballVolume_small_of_sec (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete (I := I) g) (hdim : Module.finrank ℝ E = 3) (p : M)
    {q w s R : ℝ} (hq : 0 ≤ q) (hs : 0 < s) (hsR : s ≤ R)
    (hsec : ∀ z ∈ riemannianBallOf g p R, SectionalBoundedBelowAt g z (-(q ^ 2)))
    (hvol : ENNReal.ofReal (w * R ^ 3) ≤ DifferentialGeometry.Geometry.Collapse.ballVolume g p R) :
    ENNReal.ofReal (w * s ^ 3 / Real.exp (2 * q * R)) ≤ DifferentialGeometry.Geometry.Collapse.ballVolume g p s := by
  rcases le_or_gt w 0 with hw | hw
  · have hle : w * s ^ 3 / Real.exp (2 * q * R) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hw (by positivity))
        (Real.exp_pos _).le
    rw [ENNReal.ofReal_of_nonpos hle]
    exact bot_le
  have hR : 0 < R := hs.trans_le hsR
  have hcross := ballVolume_cross_endpoint_of_sectional_three g hg hdim p (sq_nonneg q) hs hsR
    hsec
  have heu := sectionalThree_euclidean_le_model (κ := q ^ 2) (sq_nonneg q) hs.le
  have hup :=
    DifferentialGeometry.Geometry.Comparison.modelVolume_neg_sq_le_euclidean_mul_exp
      (n := 3) (by norm_num) hq hR.le
  have hω := euclideanUnitBallVolume_pos 3
  set A : ℝ := euclideanUnitBallVolume 3 * R ^ 3 * Real.exp (2 * q * R) with hA
  have hApos : 0 < A := by positivity
  have hexp : 0 < Real.exp (2 * q * R) := Real.exp_pos _
  have heq : ENNReal.ofReal (w * s ^ 3 / Real.exp (2 * q * R)) * ENNReal.ofReal A =
      ENNReal.ofReal (w * R ^ 3) * ENNReal.ofReal (euclideanUnitBallVolume 3 * s ^ 3) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hA]
    field_simp
  have hchain : ENNReal.ofReal A * ENNReal.ofReal (w * s ^ 3 / Real.exp (2 * q * R)) ≤
      ENNReal.ofReal A * DifferentialGeometry.Geometry.Collapse.ballVolume g p s := by
    rw [mul_comm, heq]
    calc ENNReal.ofReal (w * R ^ 3) * ENNReal.ofReal (euclideanUnitBallVolume 3 * s ^ 3)
        ≤ DifferentialGeometry.Geometry.Collapse.ballVolume g p R * ENNReal.ofReal (modelVolume (-(q ^ 2)) 3 s) :=
          mul_le_mul' hvol (ENNReal.ofReal_le_ofReal heu)
      _ ≤ ENNReal.ofReal (modelVolume (-(q ^ 2)) 3 R) * DifferentialGeometry.Geometry.Collapse.ballVolume g p s := hcross
      _ ≤ ENNReal.ofReal A * DifferentialGeometry.Geometry.Collapse.ballVolume g p s :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hup) le_rfl
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hApos).ne' ENNReal.ofReal_ne_top).mp
    hchain

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
