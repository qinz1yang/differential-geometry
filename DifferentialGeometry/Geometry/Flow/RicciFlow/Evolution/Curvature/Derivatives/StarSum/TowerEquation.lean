module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.ReactionEstimate
public import DifferentialGeometry.Geometry.Curvature.Algebraic.SlotContraction
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

@[expose] public section

open DifferentialGeometry.Analysis.Parabolic (towerReactionSum TowerHeatBoundOn)

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.RicciFlow

attribute [local instance] Fintype.ofFinite Classical.propDecidable

open _root_.Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.Measure
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nablaKReactionAt_le
    [Module.Finite ℝ E]
    {k : ℕ} {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : Real) (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv ric : Idx → Idx → Real)
    (Tdot : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (4 + k) x)
    (w : ℕ → Real → M → Real)
    (horth : ∀ i j : Idx,
      (S.base.metric t).inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (hgInv : gInv = identityInvMetric (Idx := Idx))
    (hlevel : compNormSqMulti (fun I0 : Fin (4 + k) → Idx =>
        tensor0SComponent (I := I) (nablaKRm04Field (I := I) S t k x)
          (fun i => basis i) I0) ≤ w k t x)
    (hRic : ∀ p q : Idx, |ric p q| ≤
      (Fintype.card Idx : Real) * Real.sqrt (w 0 t x))
    (Cres : Real) (hCres : 0 ≤ Cres)
    (hresid : ∀ m : Fin (4 + k) → Idx,
      |tensor0SComponent (I := I)
          (Tdot - metricTrace0S2TensorInBasis (I := I) basis gInv
            (nablaKRm04Field (I := I) S t (k + 2) x))
          (fun i => basis i) m| ≤
        Cres * ∑ j ∈ Finset.range (k + 1),
          Real.sqrt (w j t x) * Real.sqrt (w (k - j) t x)) :
    |nablaKReactionAt (I := I) S k t x basis gInv ric Tdot| ≤
      towerReactionSum (M := M) w
        (2 * Real.sqrt ((Fintype.card (Fin (4 + k) → Idx) : Real)) *
          (((4 + k : ℕ) : Real) * (Fintype.card Idx : Real) ^ 2 + Cres)) k t x := by
  rw [nablaKReactionAt_eq (I := I) S k t x basis gInv ric Tdot horth hgInv]
  refine le_trans (reaction_contract_le
    (fun I0 : Fin (4 + k) → Idx =>
      tensor0SComponent (I := I) (nablaKRm04Field (I := I) S t k x)
        (fun i => basis i) I0)
    (fun m : Fin (4 + k) → Idx =>
      tensor0SComponent (I := I)
        (Tdot - metricTrace0S2TensorInBasis (I := I) basis gInv
          (nablaKRm04Field (I := I) S t (k + 2) x))
        (fun i => basis i) m)
    ric (fun j => w j t x) hlevel hRic Cres hCres hresid) ?_
  rw [towerReactionSum]
  refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
  ring

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nablaKReaction_le
    [Module.Finite ℝ E]
    {k : ℕ} {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (basis : (x : M) → Module.Basis Idx Real (TangentSpace I x))
    (gInv : Real → M → Idx → Idx → Real)
    (ric : Real → M → Idx → Idx → Real)
    (Tdot : Real → (x : M) → Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (4 + k)
      x)
    (t : Real) (x : M) (w : ℕ → Real → M → Real)
    (horth : ∀ i j : Idx,
      (S.base.metric t).inner x (basis x i) (basis x j) = if i = j then (1 : Real) else 0)
    (hgInv : gInv t x = identityInvMetric (Idx := Idx))
    (hlevel : compNormSqMulti (fun I0 : Fin (4 + k) → Idx =>
        tensor0SComponent (I := I) (nablaKRm04Field (I := I) S t k x) (fun i => basis x i) I0)
        ≤ w k t x)
    (hRic : ∀ p q : Idx, |ric t x p q| ≤ (Fintype.card Idx : Real) * Real.sqrt (w 0 t x))
    (Cres : Real) (hCres : 0 ≤ Cres)
    (hresid : ∀ m : Fin (4 + k) → Idx,
        |tensor0SComponent (I := I)
            (Tdot t x - metricTrace0S2TensorInBasis (I := I) (basis x) (gInv t x)
              (nablaKRm04Field (I := I) S t (k + 2) x)) (fun i => basis x i) m|
          ≤ Cres * ∑ j ∈ Finset.range (k + 1),
              Real.sqrt (w j t x) * Real.sqrt (w (k - j) t x)) :
    |nablaKRm04ReactionIntrinsic (I := I) S k basis gInv ric Tdot t x|
      ≤ towerReactionSum (M := M) w
          (2 * Real.sqrt ((Fintype.card (Fin (4 + k) → Idx) : Real)) *
            (((4 + k : ℕ) : Real) * (Fintype.card Idx : Real) ^ 2 + Cres)) k t x := by
  change |nablaKReactionAt (I := I) S k t x (basis x) (gInv t x)
      (ric t x) (Tdot t x)| ≤ _
  exact nablaKReactionAt_le (I := I) S t x (basis x) (gInv t x) (ric t x)
    (Tdot t x) w horth hgInv hlevel hRic Cres hCres hresid

omit [TopologicalSpace M] [SigmaCompactSpace M] [T2Space M] in
theorem towerHeatBoundOn_of_heatReact
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {w wLap : ℕ → Real → M → Real}
    {c : Real} {k : ℕ}
    {nablaKRmNormLap reaction : Real → M → Real}
    (hHeatEq : NablaRm04NormHeatEquationOn (D := D) (w k) nablaKRmNormLap (w (k + 1)) reaction)
    (hReact : ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
        (x : M),
      |reaction (t : Real) x| ≤ towerReactionSum (M := M) w c k (t : Real) x)
    (hLap : ∀ (t : Real) (x : M), nablaKRmNormLap t x = wLap k t x) :
    TowerHeatBoundOn (D := D) w wLap c k := by
  intro t x
  refine ⟨nablaKRmNormLap (↑t) x + (-2 * w (k + 1) (↑t) x + reaction (↑t) x), hHeatEq t x, ?_⟩
  rw [hLap]
  linarith [le_abs_self (reaction (↑t) x), hReact t x]

end DifferentialGeometry.RicciFlow
