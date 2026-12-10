module

public import DifferentialGeometry.Analysis.Calculus.Multilinear
public import DifferentialGeometry.Geometry.Curvature.QuadraticTensor
public import DifferentialGeometry.Geometry.Curvature.RicciAction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.ThreeQuadratic

public section

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle
open DifferentialGeometry.Geometry.Coordinates
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.TensorField
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] in
private theorem curvatureQuadraticCombination_coord
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : ℝ) (x : M) (m : Fin 4 → CoordinateIdx (𝕜 := ℝ) E) :
    curvatureQuadraticCombination (S.metric t) (S.rm04 t) x
        (fun q => coordBasisAt (I := I) x (m q)) =
      bComp (coordInv S x t x) (rmComp S x t x) (m 0) (m 1) (m 2) (m 3) -
        bComp (coordInv S x t x) (rmComp S x t x) (m 0) (m 1) (m 3) (m 2) +
        bComp (coordInv S x t x) (rmComp S x t x) (m 0) (m 2) (m 1) (m 3) -
        bComp (coordInv S x t x) (rmComp S x t x) (m 0) (m 3) (m 1) (m 2) := by
  let basis := coordBasisAt (I := I) x
  let gInv := coordInv S x t x
  have hbasis : basis = coordinateFrameAtToBasis (I := I) x := by
    ext i
    simp [basis]
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) (S.metric t) x basis gInv := by
    rw [hbasis]
    exact coordInvReal S x t
  have hRm (i j k l : CoordinateIdx (𝕜 := ℝ) E) :
      Coordinates.component0S (I := I) basis (S.rm04 t x) ![i, j, k, l] =
        rmComp S x t x i j k l := by
    change S.rm04 t x _ = S.rm04 t x _
    congr 1
    funext q
    fin_cases q <;> simp [basis, coordBasisAt_coe, vec4]
  have hB (a b c d : CoordinateIdx (𝕜 := ℝ) E) :
      bComp gInv (rmComp S x t x) a b c d =
        ∑ f, ∑ r, ∑ e, ∑ q, gInv f r * gInv e q *
          rmComp S x t x a e b f * rmComp S x t x c q d r := by
    unfold bComp
    rw [DifferentialGeometry.Analysis.Multilinear.sum_rotate4_two]
    refine Finset.sum_congr rfl fun f _ => ?_
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.sum_congr rfl fun e _ => ?_
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  have hcomp := curvatureQuadraticCombination_component
    (S.metric t) basis gInv hinv (S.rm04 t) m
  simp only [hRm] at hcomp
  rw [← hB, ← hB, ← hB, ← hB] at hcomp
  exact hcomp

private theorem ricciDrift04_coord
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : ℝ) (x : M) (m : Fin 4 → CoordinateIdx (𝕜 := ℝ) E) :
    ricciDrift (S.metric t) x
        (fun q => coordBasisAt (I := I) x (m q)) =
      rmDrift (ricciOneUpCompInFrame S (coordInv S x)
        (coordinateFrameAt (I := I) x) t x) (rmComp S x t x)
        (m 0) (m 1) (m 2) (m 3) := by
  let basis := coordBasisAt (I := I) x
  let gInv := coordInv S x t x
  have hbasis : basis = coordinateFrameAtToBasis (I := I) x := by
    ext i
    simp [basis]
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) (S.metric t) x basis gInv := by
    rw [hbasis]
    exact coordInvReal S x t
  have hv : vec4 (I := I) (basis (m 0)) (basis (m 1)) (basis (m 2)) (basis (m 3)) =
      fun q => coordBasisAt (I := I) x (m q) := by
    funext q
    fin_cases q <;> rfl
  have hc := ricciDrift_comp (S.metric t) basis gInv hinv
    (m 0) (m 1) (m 2) (m 3)
  rw [hv] at hc
  change ricciDrift (S.metric t) x _ = _ at hc
  rw [hc]
  simp only [rmDrift, ricciOneUpCompInFrame, ricciCompInFrame, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt, rmComp, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04_apply,
    basis, gInv, coordBasisAt_coe]

theorem riemann_tensor_hasDerivAt_of_solution
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S D) (t : D.RegularTime) (x : M) :
    HasDerivAt (fun s => S.rm04 s x)
      (DifferentialGeometry.Geometry.Operator.roughLap0SField (S.metric t) (S.rm04 t) x -
        (2 : ℝ) • curvatureQuadraticCombination (S.metric t) (S.rm04 t) x -
        ricciDrift (S.metric t) x) (t : ℝ) := by
  let e := tensor0SSpaceFiberContinuousLinearEquiv (I := I) 4 x
  let rhs := DifferentialGeometry.Geometry.Operator.roughLap0SField (S.metric t) (S.rm04 t) x -
    (2 : ℝ) • curvatureQuadraticCombination (S.metric t) (S.rm04 t) x -
    ricciDrift (S.metric t) x
  have h : HasDerivAt (fun s => e (S.rm04 s x)) (e rhs) (t : ℝ) := by
    apply ContinuousMultilinearMap.hasDerivAt_of_basis_eval (coordBasisAt (I := I) x)
    intro m
    have hcoord := riemann_hasDerivAt_three_quadratic_of_solution S hS x t m
    simp only [solutionCurvatureComponents_apply, ← coordBasisAt_coe] at hcoord
    refine hcoord.congr_deriv ?_
    change _ = rhs (fun q => coordBasisAt (I := I) x (m q))
    dsimp only [rhs]
    simp only [Tensor0SSpace.sub_apply, Tensor0SSpace.smul_apply, smul_eq_mul]
    rw [curvatureQuadraticCombination_coord, ricciDrift04_coord,
      rmQuad_eq_b _ (rm04SymmOfSolution S x t x)
        (coordInvSymmOn S x t (coordinateFrameAt_mem (I := I) x))]
    have hlap := rm04LapFam_real S (t : ℝ) x (m 0) (m 1) (m 2) (m 3)
    have hv : vec4 (I := I)
        (coordBasisAt (I := I) x (m 0)) (coordBasisAt (I := I) x (m 1))
        (coordBasisAt (I := I) x (m 2)) (coordBasisAt (I := I) x (m 3)) =
        fun q => coordBasisAt (I := I) x (m q) := by
      funext q
      fin_cases q <;> rfl
    rw [hv] at hlap
    change rmLap _ _ _ _ _ _ = _ at hlap
    rw [hlap]
    ring
  have h' := e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (t : ℝ) h
  change HasDerivAt (fun s => S.rm04 s x) rhs (t : ℝ) at h'
  exact h'

theorem riemann_hasDerivAt_of_solution
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S D) (t : D.RegularTime) (x : M)
    (v : Fin 4 → TangentSpace I x) :
    HasDerivAt (fun s => S.rm04 s x v)
      (DifferentialGeometry.Geometry.Operator.roughLap0SField (S.metric t) (S.rm04 t) x v -
        2 * curvatureQuadraticCombination (S.metric t) (S.rm04 t) x v -
        ricciDrift (S.metric t) x v) (t : ℝ) := by
  let e := tensor0SSpaceFiberContinuousLinearEquiv (I := I) 4 x
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ v
  have h := (ev.comp e.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt
    (t : ℝ) (riemann_tensor_hasDerivAt_of_solution S hS t x)
  change HasDerivAt (fun s => S.rm04 s x v)
    ((DifferentialGeometry.Geometry.Operator.roughLap0SField (S.metric t) (S.rm04 t) x -
      (2 : ℝ) • curvatureQuadraticCombination (S.metric t) (S.rm04 t) x -
      ricciDrift (S.metric t) x) v) (t : ℝ) at h
  simpa only [Tensor0SSpace.sub_apply, Tensor0SSpace.smul_apply, smul_eq_mul] using h

theorem riemann_differentiableAt_of_solution
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S D) (t : D.RegularTime) (x : M) :
    DifferentiableAt ℝ (fun s => S.rm04 s x) (t : ℝ) :=
  (riemann_tensor_hasDerivAt_of_solution S hS t x).differentiableAt

end DifferentialGeometry.RicciFlow
