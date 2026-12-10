module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.HeatEquation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Regularity.Coordinates

public section

open DifferentialGeometry.Geometry.Connection

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle Set DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

open DifferentialGeometry.Geometry.Coordinates
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] [IsManifold I 1 M] [IsManifold I 2 M]
variable [T2Space M] [BoundarylessManifold I M]

theorem towerNorm_joint
    {alpha omega : Real} {hAlphaOmega : alpha < omega}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    (hS : IsSolutionOn (I := I) S (Analysis.TimeInterval.RealTimeInterval.closedOpen alpha omega hAlphaOmega)) (k : Nat) :
    ContMDiffOn ((modelWithCornersSelf Real Real).prod I)
      (modelWithCornersSelf Real Real) ∞
      (fun p : Real × M => nablaKRm04NormSqIntrinsic (I := I) S k p.1 p.2)
      ((Analysis.TimeInterval.RealTimeInterval.closedOpen alpha omega hAlphaOmega).regular ×ˢ
        (Set.univ : Set M)) := by
  classical
  intro p hp
  let x0 : M := p.2
  let frame := coordinateFrameAt (I := I) x0
  let t : Analysis.TimeInterval.RealTimeInterval.RegularTime
      (Analysis.TimeInterval.RealTimeInterval.closedOpen alpha omega hAlphaOmega) := ⟨p.1, hp.1⟩
  have hx : p.2 ∈ coordinateFrameSet (I := I) x0 := by
    simpa only [x0] using coordinateFrameAt_mem (I := I) p.2
  have hdomain :
      (Analysis.TimeInterval.RealTimeInterval.closedOpen alpha omega hAlphaOmega).regular ×ˢ
          coordinateFrameSet (I := I) x0 ∈ nhds p :=
    prod_mem_nhds
      ((Analysis.TimeInterval.RealTimeInterval.closedOpen alpha omega hAlphaOmega).regular_isOpen.mem_nhds hp.1)
      ((coordinateFrameSet_open (I := I) x0).mem_nhds hx)
  have hinv (i j : CoordinateIdx (𝕜 := Real) E) :
      ContMDiffAt ((modelWithCornersSelf Real Real).prod I)
        (modelWithCornersSelf Real Real) ∞
        (fun q : Real × M => coordInv (I := I) S x0 q.1 q.2 i j) p := by
    simpa only [t] using coordInvSmoothAt (I := I) S hS x0 t p.2 hx i j
  have hcomp (slots : Fin (4 + k) -> CoordinateIdx (𝕜 := Real) E) :
      ContMDiffAt ((modelWithCornersSelf Real Real).prod I)
        (modelWithCornersSelf Real Real) ∞
        (fun q : Real × M => tensor0SComponent (I := I)
          (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S q.1 k q.2)
          (fun i => frame i q.2) slots) p := by
    have hsmooth := coordTowerSmooth (I := I) hS x0 t p.2
      (self_mem_chartLeviCivitaGoodSet (I := I) p.2) k slots
    refine hsmooth.congr_of_eventuallyEq ?_
    filter_upwards [hdomain] with q hq
    have hargs :
        (fun a => frame (slots a) q.2) =
          frameTuple (coordinateFrameAt (I := I) x0) q.2 slots := by
      funext a
      rfl
    rw [tensor0SComponent_apply, hargs]
    exact (iteratedRmComp_eq_nablaKRm04Field
      (I := I) S x0 q.1 k hq.2 slots).symm
  have hcontract :
      ContMDiffAt ((modelWithCornersSelf Real Real).prod I)
        (modelWithCornersSelf Real Real) ∞
        (fun q : Real × M =>
          ∑ I0 : Fin (4 + k) -> CoordinateIdx (𝕜 := Real) E,
            ∑ J0 : Fin (4 + k) -> CoordinateIdx (𝕜 := Real) E,
              (∏ a : Fin (4 + k), coordInv (I := I) S x0 q.1 q.2 (I0 a) (J0 a)) *
                tensor0SComponent (I := I)
                  (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S q.1 k q.2)
                  (fun i => frame i q.2) I0 *
                tensor0SComponent (I := I)
                  (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S q.1 k q.2)
                  (fun i => frame i q.2) J0) p := by
    refine ContMDiffAt.sum fun I0 _ => ContMDiffAt.sum fun J0 _ => ?_
    have hprod :
        ContMDiffAt ((modelWithCornersSelf Real Real).prod I)
          (modelWithCornersSelf Real Real) ∞
          (fun q : Real × M =>
            ∏ a : Fin (4 + k),
              coordInv (I := I) S x0 q.1 q.2 (I0 a) (J0 a)) p :=
      ContMDiffAt.prod fun a _ => hinv (I0 a) (J0 a)
    exact (hprod.mul (hcomp I0)).mul (hcomp J0)
  refine (hcontract.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hdomain] with q hq
  let basis := coordinateFrameAtBasis (I := I) x0 hq.2
  have hinvBasis : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis
      (I := I) (S.metric q.1) q.2 basis
      (fun i j => coordInv (I := I) S x0 q.1 q.2 i j) := by
    simpa only [basis, coordInv, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family] using
      (MetricCompatibility.gInvBasisAt (I := I) (S.metric q.1) x0 hq.2)
  change normSq0S (I := I) (S.metric q.1) q.2 (4 + k)
      (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S q.1 k q.2) = _
  rw [normSq0S_eq_coord (I := I) (S.metric q.1) q.2 (4 + k)
    basis (fun i j => coordInv (I := I) S x0 q.1 q.2 i j) hinvBasis]
  simp only [coordInner0S, basis, coordinateFrameAt_basis_apply, frame]


end DifferentialGeometry.RicciFlow
