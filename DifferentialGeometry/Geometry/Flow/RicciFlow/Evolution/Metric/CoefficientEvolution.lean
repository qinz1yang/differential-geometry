module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import DifferentialGeometry.Analysis.Calculus.Matrix.Inverse
public import DifferentialGeometry.Analysis.LinearAlgebra.MatrixInverseDerivative
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle _root_.Manifold Filter Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem ancient_metric_hasDerivWithinAt
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {b t : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (ht : t ≤ b) (x : M) (v w : TangentSpace I x) :
    HasDerivWithinAt (fun s => (S.base.metric s).inner x v w)
      (-2 * S.ricciAt t x (vec2 v w)) (Iic b) t := by
  have hint (s : ℝ) (hs : s < b) :
      HasDerivAt (fun r => (S.base.metric r).inner x v w)
        (-2 * S.ricciAt s x (vec2 v w)) s :=
    metricDerivAt S hS ⟨s, by rwa [hregular]⟩ x v w
  rcases ht.lt_or_eq with htb | htb
  · exact (hint t htb).hasDerivWithinAt
  · subst t
    have hRic : ContinuousOn (fun s => S.ricciAt s x (vec2 v w)) D.carrier := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact hS.ricciCont.eval_continuous (P := {s : ℝ // s ∈ D.carrier})
        (τ := Subtype.val) (b := fun _ => x) continuous_subtype_val
        (fun s => s.2) continuous_const (v := fun i _ => vec2 v w i)
        (fun _ => continuous_const)
    have hb : b ∈ D.carrier := by simp only [hcarrier, mem_Iic, le_refl]
    have hmetric := hS.smoothMetric.coeff_cont x v w b hb
    have hrhs : ContinuousWithinAt (fun s => -2 * S.ricciAt s x (vec2 v w))
        (Iio b) b :=
      continuousWithinAt_const.mul ((hRic b hb).mono (by
        rw [hcarrier]; exact Iio_subset_Iic_self))
    refine hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ioo (b - 1) b)
      (fun s hs => (hint s hs.2).differentiableAt.differentiableWithinAt)
      (hmetric.mono (by rw [hcarrier]; exact fun _ hs => hs.2.le))
      (Ioo_mem_nhdsLT (by linarith : b - 1 < b)) ?_
    exact hrhs.tendsto.congr'
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT (by linarith : b - 1 < b))
        fun s hs => (hint s hs.2).deriv).symm

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
