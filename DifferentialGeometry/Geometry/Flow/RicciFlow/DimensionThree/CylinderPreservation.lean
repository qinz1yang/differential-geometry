module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.CurvatureNullity
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureNullityRank
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Cylinder
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.IsApply
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.RingTheory.TotallySplit
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

noncomputable section

open Bundle Set
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

private local instance leviCivitaConnection_isContMDiff
    (g : SmoothRiemannianMetric (I.prod 𝓘(ℝ)) (M × ℝ)) :
    CovariantDerivative.ContMDiffCovariantDerivative (leviCivitaConnection g) ∞ :=
  LeviCivita_isContMDiff g

theorem curvatureOperatorImageAt_finrank_le_one_of_initial_cylinder
    {D : RealTimeInterval} (S : SolutionOn (I := I.prod 𝓘(ℝ)) (M := M × ℝ) D)
    (hS : IsSolutionOn S) {a₀ a b : ℝ} (hbuffer : a₀ < a) (hab : a < b)
    (hslab : Icc a₀ b ⊆ D.carrier) (hreg : Ioc a₀ b ⊆ D.regular)
    (hcomplete : RiemannianMetricComplete (S.base.metric a₀))
    (hcurv : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a₀ b, ∀ x,
      normSq0S (S.base.metric t) x 4 (S.base.rm04 t x) ≤ K)
    (hRic : ∀ t ∈ Icc a b, ∀ x (v : TangentSpace (I.prod 𝓘(ℝ)) x),
      0 ≤ ricciTensor (S.base.metric t) x v v)
    (hdim : Module.finrank ℝ E = 2)
    (g : SmoothRiemannianMetric I M) (hinitial : S.base.metric a = cylinderMetric g) :
    ∀ t ∈ Icc a b, ∀ x,
      Module.finrank ℝ (curvatureOperatorImageAt (S.base.metric t) x
        (metricAlgebraicCurvatureTensorAt (S.base.metric t) x)) ≤ 1 := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hnorm := normGradSqFun_height_eq_one_of_initial_cylinder S hS hbuffer hab hslab hreg
    hcomplete hcurv hRic g hinitial
  have hparallel := covariantDerivative_gradFun_height_eq_zero_of_initial_cylinder S hS
    hbuffer hab hslab hreg hcomplete hcurv hRic g hinitial
  intro t ht x
  simp only [LeviCivita_eq_leviCivitaConnection] at hparallel
  have hdim3 : Module.finrank ℝ (E × ℝ) = 3 := by
    rw [Module.finrank_prod, hdim, Module.finrank_self]
  have hnull : gradFun (S.base.metric t) Prod.snd x ∈
      curvatureOperatorImageAnnihilatorAt (S.base.metric t) x
        (metricAlgebraicCurvatureTensorAt (S.base.metric t) x) := by
    apply (mem_curvatureOperatorImageAnnihilatorAt_iff_tensor04StandardAt_eq_zero _ _ _ _).mpr
    intro u v w
    unfold tensor04StandardAt metricAlgebraicCurvatureTensorAt
    rw [metricRm04At_inner]
    change (S.base.metric t).inner x
      (riemannOp (leviCivitaConnection (S.base.metric t)) x u v
        (gradFun (S.base.metric t) Prod.snd x)) w = 0
    have hz := riemannOp_apply_eq_zero_of_covApply_eq_smul
      (cov := leviCivitaConnection (S.base.metric t))
      (LeviCivita_torsion_eq_zero (S.base.metric t))
      (Z := fun y => gradFun (S.base.metric t) Prod.snd y)
      (by simpa only [gradient_eq_gradFun] using
        gradientFun_smooth (S.base.metric t) contMDiff_snd) (c := 0)
      (fun z q => by rw [hparallel t ht z]; simp) x u v
    rw [hz]
    simp
  unfold metricAlgebraicCurvatureTensorAt
  rw [DimensionThree.curvatureOperatorImageAt_finrank_eq_of_unit_curvature_nullity
    (S.base.metric t) x hdim3 (gradFun (S.base.metric t) Prod.snd x) hnull (hnorm t ht x)]
  split <;> omega

end DifferentialGeometry.RicciFlow
