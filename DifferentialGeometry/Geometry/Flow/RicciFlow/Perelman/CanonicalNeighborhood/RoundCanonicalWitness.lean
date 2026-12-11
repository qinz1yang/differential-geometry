module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RoundCanonicalWitness.Defs
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.ConstCurvature
public import DifferentialGeometry.Geometry.Metric.Convergence.ComparisonReflexive
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PositiveSectionalLowerBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Stationary
public import DifferentialGeometry.Geometry.Curvature.ConstantSectional
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.BasisPoints
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.NatCast
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Module.Connected
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.MinMax
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.Compact
import all Mathlib.Topology.Order.OrderClosed
import all Mathlib.Topology.VectorBundle.Constructions

open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RoundCanonicalWitness

public section

noncomputable section

open DifferentialGeometry.Geometry.Curvature.DimensionThree

open scoped Manifold ContDiff ENNReal Topology
open scoped Bundle
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison.Distance
open DifferentialGeometry.Topology.Homotopy.LoopModel
open _root_.Bundle

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.roundSphereThree_constant_curvature :
    ∀ z (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z),
      metricRm04At roundSphereThreeMetric z (fun i : Fin 4 => ![v, w, w, v] i) =
        (1 / 6 : ℝ) * (roundSphereThreeMetric.inner z v v *
          roundSphereThreeMetric.inner z w w -
          (roundSphereThreeMetric.inner z v w) ^ 2) := by
  intro z v w
  have hvec : (fun i : Fin 4 => ![v, w, w, v] i) = vec4 v w w v := by
    funext i
    fin_cases i <;> simp [vec4]
  rw [hvec, ← metricRm04StandardAt_apply]
  simp only [roundSphereThreeMetric]
  rw [DifferentialGeometry.Geometry.Curvature.metricRmStandard_scale (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 6 (by norm_num)
      (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)) z v w w v,
    roundMetric_sec_value (E := EuclideanSpace ℝ (Fin 4)) (n := 3) z v w]
  simp only [scaleMetric_inner]
  ring

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.roundSphereThree_scalar_one (z : RoundSphereThree) :
    metricScalarAt roundSphereThreeMetric z = 1 := by
  rw [metricScalarAt_of_constant_sectional roundSphereThreeMetric z (1 / 6)
    (fun u v => by
      have hfun : (fun i : Fin 4 => ![u, v, v, u] i) = vec4 u v v u := by
        funext i
        fin_cases i <;> simp [vec4]
      simpa only [metricRm04StandardAt_apply, hfun] using
        DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.roundSphereThree_constant_curvature z u v)]
  norm_num

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.exists_roundSphereThree_ball_eq_univ (x : RoundSphereThree) :
    ∃ R : ℝ, 0 < R ∧
      (Set.univ : Set RoundSphereThree) ⊆ riemannianBallOf roundSphereThreeMetric x R := by
  let : RiemannianBundle (fun y : RoundSphereThree => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y) :=
    ⟨roundSphereThreeMetric.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle ThreeSpace
      (fun y : RoundSphereThree => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y) :=
    ⟨roundSphereThreeMetric.inner, roundSphereThreeMetric.contMDiff.continuous,
      fun _ _ _ => rfl⟩
  have hfin : ∀ y : RoundSphereThree,
      Manifold.riemannianEDist DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x y ≠ ⊤ := by
    intro y
    change riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) roundSphereThreeMetric x y ≠ ⊤
    exact riemannianEDistOf_ne_top (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) roundSphereThreeMetric x y
  have hcontOn := continuousOn_riemannianEDist_toReal_on_finite
    (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) roundSphereThreeMetric x
  have hfinite_set : {q : RoundSphereThree |
      Manifold.riemannianEDist DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x q ≠ (⊤ : ℝ≥0∞)} = Set.univ := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact hfin q
  have hcont : Continuous (fun y : RoundSphereThree =>
      (Manifold.riemannianEDist DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x y).toReal) :=
    continuousOn_univ.mp (by simpa only [hfinite_set] using hcontOn)
  obtain ⟨y₀, _, hmax⟩ :=
    isCompact_univ.exists_isMaxOn (Set.univ_nonempty) hcont.continuousOn
  refine ⟨max ((Manifold.riemannianEDist DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x y₀).toReal) 1 + 1,
    by positivity, fun y hy => ?_⟩
  change Manifold.riemannianEDist DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x y <
    ENNReal.ofReal (max ((Manifold.riemannianEDist DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x y₀).toReal) 1 + 1)
  apply (ENNReal.lt_ofReal_iff_toReal_lt (hfin y)).mpr
  have hle : (Manifold.riemannianEDist DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x y).toReal ≤
      max ((Manifold.riemannianEDist DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x y₀).toReal) 1 :=
    (hmax trivial).trans (le_max_left _ _)
  exact hle.trans_lt (lt_add_one _)

theorem roundSphereThree_solution_scalar (t : ℝ)
    (x : RoundSphereThree) :
    (roundSphereThreeSolution).scalar t x = 1 := by
  change metricScalarAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) roundSphereThreeMetric x = 1
  exact DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.roundSphereThree_scalar_one x

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.roundSphereThree_secLower_zero :
    SecLower roundSphereThreeMetric 0 (Set.univ : Set RoundSphereThree) := by
  intro y hy v w
  rw [zero_mul]
  exact metricRm04At_vec4_nonneg_of_constant_nonnegative_curvature roundSphereThreeMetric y
    (c := 1 / 6) (by norm_num) (fun a b => by
      have hvec : (fun i : Fin 4 => ![a, b, b, a] i) = vec4 a b b a := by
        funext i
        fin_cases i <;> simp [vec4]
      rw [← hvec]
      exact DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.roundSphereThree_constant_curvature y a b) v w

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.roundSphereThree_curvatureOperatorLowerBoundAt (y : RoundSphereThree) :
    curvatureOperatorLowerBoundAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) roundSphereThreeMetric y
      (metricAlgebraicCurvatureTensorAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := RoundSphereThree)
        roundSphereThreeMetric y) 0 := by
  simpa using (secLower_iff_curvatureOperatorLowerBoundAt (M := RoundSphereThree)
    roundSphereThreeMetric (by simp [ThreeSpace]) 0 Set.univ).mp
      DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.roundSphereThree_secLower_zero y trivial

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.one_le_sqrt_three : (1 : ℝ) ≤ Real.sqrt 3 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]

theorem roundSphereThree_scalarDifferential_zero (x : RoundSphereThree)
    (v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) :
    Evolution.Curvature.scalarDifferential (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
      (roundSphereThreeSolution) 0 x v = 0 := by
  simp only [Evolution.Curvature.scalarDifferential]
  have h : (fun y : RoundSphereThree =>
      (roundSphereThreeSolution).scalar 0 y) = fun _ => 1 := by
    funext y
    exact roundSphereThree_solution_scalar _ y
  rw [h, mfderiv_const]
  rfl

theorem roundSphereThree_time_derivative_zero (x : RoundSphereThree) :
    derivWithin (fun s : ℝ =>
      (roundSphereThreeSolution).scalar s x) (Set.Iic 0) 0 = 0 := by
  have h : (fun s : ℝ =>
      (roundSphereThreeSolution).scalar s x) = fun _ => 1 := by
    funext s
    exact roundSphereThree_solution_scalar _ x
  rw [h]
  simp

theorem nonempty_roundComponent_roundSphereThree {eps : ℝ} (heps : 0 < eps)
    (x : RoundSphereThree) :
    Nonempty (RoundComponent (roundSphereThreeSolution)
      eps x 0 Set.univ) := by
  have hQ : 0 < (roundSphereThreeSolution).scalar 0 x := by
    rw [roundSphereThree_solution_scalar]
    norm_num
  refine ⟨{
    Z := RoundSphereThree
    topology := inferInstance
    charted := inferInstance
    smooth := inferInstance
    t2 := inferInstance
    compact := inferInstance
    connected := inferInstance
    metric := roundSphereThreeMetric
    p := x
    scalar_one := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.roundSphereThree_scalar_one
    constant_curvature := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.roundSphereThree_constant_curvature
    map := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) RoundSphereThree
    source_eq := rfl
    target_eq := rfl
    center_eq := rfl
    Q_pos := hQ
    comparison := ?_
    metric_bounds := ?_ }⟩
  · convert DifferentialGeometry.Geometry.Metric.Convergence.metricComparisonOnRefl (M := RoundSphereThree)
      (g := fun _ => roundSphereThreeMetric)
      Set.univ ({0} : Set ℝ) (⌈eps⁻¹⌉₊) heps using 1
    funext s
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    have hs : (roundSphereThreeSolution).scalar 0 x = 1 :=
      roundSphereThree_solution_scalar _ x
    change (roundSphereThreeSolution).scalar 0 x *
        roundSphereThreeMetric.inner y v w = roundSphereThreeMetric.inner y v w
    rw [hs, one_mul]
  · intro z v
    have hmap : ((↑(DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) RoundSphereThree).toPartialEquiv) :
        RoundSphereThree → RoundSphereThree) = id := by
      funext y
      rfl
    rw [hmap]
    simp only [mfderiv_id, ContinuousLinearMap.id_apply, id_eq]
    rw [roundSphereThree_solution_scalar]
    simp only [roundSphereThreeSolution, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.const]
    simp only [one_mul]
    have hnn : 0 ≤ roundSphereThreeMetric.inner z v v :=
      metric_inner_self_nonneg roundSphereThreeMetric z v
    constructor <;> linarith

theorem exists_canonicalWitness_roundSphereThree (x : RoundSphereThree)
    {eps : ℝ} (heps : 0 < eps) (heps_one : eps < 1) :
    ∃ C1 C2 : ℝ, 1 ≤ C1 ∧ 1 ≤ C2 ∧
      Nonempty (CanonicalWitness (roundSphereThreeSolution) (Analysis.TimeInterval.RealTimeInterval.univ 0)
        eps C1 C2 x 0) := by
  obtain ⟨R, hRpos, hRball⟩ := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.exists_roundSphereThree_ball_eq_univ x
  obtain ⟨RC⟩ := nonempty_roundComponent_roundSphereThree heps x
  have hQ : 0 < (roundSphereThreeSolution).scalar 0 x := by
    simpa only [roundSphereThree_solution_scalar] using (zero_lt_one : (0 : ℝ) < 1)
  have hmax_one : 1 ≤ max R 1 := le_max_right R 1
  have hmax_nonneg : 0 ≤ max R 1 := zero_le_one.trans hmax_one
  refine ⟨max R 1, Real.sqrt 3, le_max_right _ _, DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.one_le_sqrt_three, ?_⟩
  refine ⟨{
    Q_pos := hQ
    time_mem := Set.mem_univ 0
    eps_pos := heps
    eps_lt_one := heps_one
    domain := roundSphereThreeCompactDomain
    center_inside := by
      change x ∈ interior (Set.univ : Set RoundSphereThree)
      simp only [interior_univ, Set.mem_univ]
    radius := max R 1
    radius_lower := ?_
    radius_upper := ?_
    ball_inside := ?_
    inside_ball := ?_
    scalar_bounds := ?_
    rm_bound := ?_
    alternative := CanonicalAlternative.round
      (PreconnectedSpace.connectedComponent_eq_univ x).symm RC
    volume := by
      intro hv
      cases hv
    gradient := ?_
    time_derivative := ?_ }⟩
  · rw [roundSphereThree_solution_scalar]
    simpa only [Real.sqrt_one, inv_one, div_one] using hmax_one
  · rw [roundSphereThree_solution_scalar]
    simp only [Real.sqrt_one, div_one, le_refl]
  · intro y hy
    exact Set.mem_univ y
  · intro y hy
    exact riemannianBallOf_mono (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) roundSphereThreeMetric x
      (by
        apply (le_max_left R 1).trans
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 by norm_num) hmax_nonneg)
      (hRball hy)
  · intro y hy
    rw [roundSphereThree_solution_scalar, roundSphereThree_solution_scalar]
    constructor
    · simpa only [mul_one] using inv_le_one_of_one_le₀ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.one_le_sqrt_three
    · simpa only [mul_one] using DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.one_le_sqrt_three
  · intro y hy
    rw [roundSphereThree_solution_scalar]
    have hnn : curvatureOperatorLowerBoundAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
        ((roundSphereThreeSolution).metric 0) y
        (metricAlgebraicCurvatureTensorAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := RoundSphereThree)
          ((roundSphereThreeSolution).metric 0) y) 0 := by
      change curvatureOperatorLowerBoundAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) roundSphereThreeMetric y
        (metricAlgebraicCurvatureTensorAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := RoundSphereThree)
          roundSphereThreeMetric y) 0
      exact DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.roundSphereThree_curvatureOperatorLowerBoundAt y
    have hbound := sqrt_rmNormSq_le_sqrt_three_mul_scalar_of_curvatureOperatorNonneg
      (S := roundSphereThreeSolution) (by simp [ThreeSpace])
      0 y hnn
    simpa only [roundSphereThree_solution_scalar, one_mul] using hbound
  · intro v
    rw [roundSphereThree_scalarDifferential_zero, roundSphereThree_solution_scalar]
    simp only [abs_zero, Real.sqrt_one, mul_one]
    exact mul_nonneg (Real.sqrt_nonneg 3) (Real.sqrt_nonneg _)
  · change |derivWithin
        (fun s => (roundSphereThreeSolution).scalar s x)
        (Set.Iic 0) 0| ≤ Real.sqrt 3 *
      ((roundSphereThreeSolution).scalar 0 x) ^ 2
    rw [roundSphereThree_time_derivative_zero, roundSphereThree_solution_scalar]
    simpa only [abs_zero, one_pow, mul_one] using Real.sqrt_nonneg 3

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
