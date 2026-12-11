module

public import DifferentialGeometry.Geometry.Curvature.Bounds.RicciOperatorNorm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.StarSum.SolutionResidual
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.StarSum.TowerEquation

public section

open DifferentialGeometry.Analysis.Parabolic (towerReactionSum TowerHeatBoundOn)

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable [I.Boundaryless]
variable [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M]
variable [T2Space M] [BoundarylessManifold I M]

theorem towerHeatBoundOn_of_solution
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (k : Nat) :
    TowerHeatBoundOn (D := D)
      (nablaKRm04NormSqIntrinsic (I := I) S)
      (nablaKNormLap (I := I) S)
      (rmTowerCost (Module.finrank Real E) k) k := by
  classical
  let D' := D
  let S' := S
  change TowerHeatBoundOn (D := D')
    (nablaKRm04NormSqIntrinsic (I := I) S')
    (nablaKNormLap (I := I) S')
    (rmTowerCost (Module.finrank Real E) k) k
  have hS' : IsSolutionOn (I := I) S' D := by
    simpa only [S'] using hS
  intro t x
  let Idx := Fin (Module.finrank Real E)
  obtain ⟨T, hTcost, hpoint⟩ := rmResidual_cost (I := I) S' hS' k t
  obtain ⟨basis, horth, hcompDt⟩ := hpoint x
  let gInv : Real → Idx → Idx → Real := fun r =>
    DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric.basisInvMetric (I := I) (S'.metric r) x basis
  have hinv : ∀ r : Real,
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) (S'.metric r) x basis (gInv r) := by
    intro r
    simpa only [gInv] using
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.basisInvMetric_isInverse (I := I) (S'.metric r) x basis
  have hinvId : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) (S'.metric (t : Real)) x basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_identity_of_orthonormal
      (I := I) (S'.metric (t : Real)) basis horth
  have hgInv : gInv (t : Real) = DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis.unique (I := I) (S'.metric (t : Real)) x basis _ _
      (hinv (t : Real)) hinvId
  let ric : Idx → Idx → Real := fun i j =>
    S'.ricciAt (t : Real) x (vec2 (I := I) (basis i) (basis j))
  have hgInvDt : ∀ i j : Idx,
      HasDerivWithinAt (fun r : Real => gInv r i j)
        (2 * (∑ p : Idx, ∑ q : Idx,
          gInv (t : Real) i p * gInv (t : Real) j q * ric p q))
        D'.carrier (t : Real) := by
    intro i j
    let gdot : Idx → Idx → Real := fun p q => (-2 : Real) * ric p q
    have hraw : HasDerivAt (fun r : Real => gInv r i j)
        (-(∑ p : Idx, ∑ q : Idx,
          gInv (t : Real) i p * gdot p q * gInv (t : Real) q j)) (t : Real) := by
      simpa only [gInv] using
        hasDerivAt_basisInvMetric (I := I) (fun r => S'.metric r) gdot basis
          (fun p q => by
            change HasDerivAt
              (fun r => (S'.metric r).inner x (basis p) (basis q))
              ((-2 : Real) * S'.ricciAt (t : Real) x
                (vec2 (I := I) (basis p) (basis q))) (t : Real)
            exact metricDerivAt (I := I) S' hS' t x (basis p) (basis q)) i j
    have hterm :
        (∑ p : Idx, ∑ q : Idx,
          gInv (t : Real) i p * gdot p q * gInv (t : Real) q j) =
          ∑ p : Idx, ∑ q : Idx, (-2 : Real) *
            (gInv (t : Real) i p * gInv (t : Real) j q * ric p q) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [gInv]
      rw [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.basisInvMetric_symm (I := I) (S'.metric (t : Real)) x basis q j]
      dsimp only [gdot]
      ring
    have hfactor :
        (∑ p : Idx, ∑ q : Idx, (-2 : Real) *
          (gInv (t : Real) i p * gInv (t : Real) j q * ric p q)) =
          (-2 : Real) * (∑ p : Idx, ∑ q : Idx,
            gInv (t : Real) i p * gInv (t : Real) j q * ric p q) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
    apply (hraw.congr_deriv ?_).hasDerivWithinAt
    rw [hterm, hfactor]
    ring
  let Tdot : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (4 + k) x :=
    metricTrace0S2TensorInBasis (I := I) basis (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx))
        (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S' (t : Real) (k + 2) x) + T x
  have hT : ∀ I0 : Fin (4 + k) → Idx,
      HasDerivWithinAt
        (fun r : Real => tensor0SComponent (I := I)
          (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S' r k x) (fun i => basis i) I0)
        (tensor0SComponent (I := I) Tdot (fun i => basis i) I0)
        D'.carrier (t : Real) := by
    intro I0
    simpa only [Tdot] using hcompDt I0
  have hst (j : Nat) : stNormSq (I := I) S' (t : Real) j x basis =
      nablaKRm04NormSqIntrinsic (I := I) S' j (t : Real) x := by
    simpa only [stNormSq, nablaKRm04NormSqIntrinsic] using
      (compNormSqMulti_orthoBasis_eq_normSq0S (I := I)
        (S'.metric (t : Real)) basis horth
        (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S' (t : Real) j x))
  have hresid : ∀ m : Fin (4 + k) → Idx,
      |tensor0SComponent (I := I)
          (Tdot - metricTrace0S2TensorInBasis (I := I) basis (gInv (t : Real))
            (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S' (t : Real) (k + 2) x))
          (fun i => basis i) m| ≤
        rmResidualCost (Module.finrank Real E) k *
          ∑ j ∈ Finset.range (k + 1),
            Real.sqrt (nablaKRm04NormSqIntrinsic (I := I) S' j (t : Real) x) *
            Real.sqrt (nablaKRm04NormSqIntrinsic (I := I) S' (k - j) (t : Real) x) := by
    intro m
    have hcancel :
        Tdot - metricTrace0S2TensorInBasis (I := I) basis (gInv (t : Real))
            (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S' (t : Real) (k + 2) x) = T x := by
      rw [hgInv]
      dsimp only [Tdot]
      abel
    rw [hcancel]
    simpa only [hst, tensor0SComponent_apply] using
      hTcost.bound x basis (by
        simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric] using horth) m
  have hlevel : DifferentialGeometry.Geometry.TensorField.Coordinates.compNormSqMulti (fun I0 : Fin (4 + k) → Idx =>
      tensor0SComponent (I := I) (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S' (t : Real) k x)
        (fun i => basis i) I0) ≤
      nablaKRm04NormSqIntrinsic (I := I) S' k (t : Real) x := by
    exact le_of_eq (by
      simpa only [tensor0SComponent_apply, nablaKRm04NormSqIntrinsic] using
        (compNormSqMulti_orthoBasis_eq_normSq0S (I := I)
          (S'.metric (t : Real)) basis horth
          (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S' (t : Real) k x)))
  have hRic : ∀ p q : Idx, |ric p q| ≤
      (Fintype.card Idx : Real) *
        Real.sqrt (nablaKRm04NormSqIntrinsic (I := I) S' 0 (t : Real) x) := by
    intro p q
    change |metricRicciAt (I := I) (S'.metric (t : Real)) x
        (vec2 (I := I) (basis p) (basis q))| ≤
      (Fintype.card (Fin (Module.finrank ℝ E)) : Real) *
        Real.sqrt (normSq0S (I := I) (S'.metric (t : Real)) x 4
          (metricRm04At (I := I) (S'.metric (t : Real)) x))
    exact metricRicciComp_le (I := I) (g := S'.metric (t : Real))
      basis horth p q
  have hheat := nablaKNormHeatAt (I := I) S' k t x basis gInv ric Tdot
    (fun r => by simpa only [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis, DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis] using hinv r)
    hT hgInvDt
  have hreact0 := nablaKReactionAt_le (I := I) S' (t : Real) x basis
    (gInv (t : Real)) ric Tdot
    (nablaKRm04NormSqIntrinsic (I := I) S')
    horth hgInv hlevel hRic
    (rmResidualCost (Module.finrank Real E) k) hTcost.nonneg hresid
  have hreact : |nablaKReactionAt (I := I) S' k (t : Real) x basis
      (gInv (t : Real)) ric Tdot| ≤
      towerReactionSum (M := M) (nablaKRm04NormSqIntrinsic (I := I) S')
        (rmTowerCost (Module.finrank Real E) k) k (t : Real) x := by
    simpa only [rmTowerCost, Idx, Fintype.card_fin] using hreact0
  refine ⟨nablaKNormLap (I := I) S' k (t : Real) x +
      (-2 * nablaKRm04NormSqIntrinsic (I := I) S' (k + 1) (t : Real) x +
        nablaKReactionAt (I := I) S' k (t : Real) x basis
          (gInv (t : Real)) ric Tdot), hheat, ?_⟩
  linarith [le_abs_self (nablaKReactionAt (I := I) S' k (t : Real) x basis
    (gInv (t : Real)) ric Tdot), hreact]


end DifferentialGeometry.RicciFlow
