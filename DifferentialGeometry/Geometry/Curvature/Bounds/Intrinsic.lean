module

public import DifferentialGeometry.Geometry.Connection.Convergence.Components
public import DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.Control
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

public section

open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open _root_.Bundle DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Geometry.Coordinates.Connection
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative

open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
variable [VectorBundle Real E (TangentSpace I : M → Type _)]
variable [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]

omit [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem tower_bound_to_intrinsic
    (gRef : SmoothRiemannianMetric I M)
    (T T' : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
    (frame : Idx → (x : M) → TangentSpace I x) {u : Set M}
    (hframe : IsLocalFrameOn I E (1 : WithTop ℕ∞) frame u) (hu : IsOpen u)
    {y : M} (hy : y ∈ u)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) gRef y (hframe.toBasisAt hy)
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)))
    (N : ℕ) (Cpp Cppp : Real)
    (hbound :
      compL2 (iterCovComp (I := I) frame
          (fun y' => christoffelSymbolInFrame
            (leviCivitaConnection (I := I) gRef) frame hframe y')
          (frameComp0S (I := I) T frame) N y) ≤
        Cpp * compL2 (iterCovComp (I := I) frame
          (fun y' => christoffelSymbolInFrame
            (leviCivitaConnection (I := I) gRef) frame hframe y')
          (frameComp0S (I := I) T' frame) N y) + Cppp) :
    Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) gRef y (2 + N)
        (iterCov (I := I) gRef 2 T N y)) ≤
      Cpp * Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) gRef y (2 + N)
        (iterCov (I := I) gRef 2 T' N y)) + Cppp := by
  rw [← Metric.Convergence.compL2_tower_eq (I := I) gRef T frame hframe hu hy hinv N,
    ← Metric.Convergence.compL2_tower_eq (I := I) gRef T' frame hframe hu hy hinv N]
  exact hbound

omit [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem aN_intrinsic_point
    (g gRef : SmoothRiemannianMetric I M)
    (frame : Idx → (x : M) → TangentSpace I x) {u : Set M}
    (hframe : IsLocalFrameOn I E (1 : WithTop ℕ∞) frame u) (hu : IsOpen u)
    (hframeS : ∀ d : Idx, ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => TotalSpace.mk' E (E := TangentSpace I) y (frame d y)) u)
    (hchrG : ∀ d i j : Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun y => christoffelSymbolInFrame
        (leviCivitaConnection (I := I) g) frame hframe y d i j) u)
    (hchrH : ∀ d i j : Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun y => christoffelSymbolInFrame
        (leviCivitaConnection (I := I) gRef) frame hframe y d i j) u)
    (hgsm : ∀ k : Fin (1 + 1) → Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun y => frameComp0S (I := I) (metricTensorField (I := I) g) frame y k) u)
    (Ginv : M → (Fin (1 + 1) → Idx) → Real)
    (hinv : ∀ x ∈ u, ∀ c e : Idx,
      (∑ l : Idx, frameComp0S (I := I) (metricTensorField (I := I) g) frame x
          (Fin.snoc (fun _ : Fin 1 => l) c) *
        Ginv x (Fin.snoc (fun _ : Fin 1 => e) l)) = if c = e then 1 else 0)
    (C0 : Real) (hGinv : ∀ x ∈ u, compL2 (Ginv x) ≤ C0)
    (hRicSm : ∀ k : Fin 2 → Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun y => frameComp0S (I := I)
        (DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection
          (I := I) (M := M) (leviCivitaConnection (I := I) g)
          (leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I) (M := M) g))
        frame y k) u)
    (N : ℕ) (hN : 1 ≤ N)
    (Kg : Real) (hKg0 : 0 ≤ Kg)
    (hgB : ∀ x ∈ u, ∀ j, 1 ≤ j → j ≤ N - 1 →
      compL2 (iterCovComp (I := I) frame
        (fun y' => christoffelSymbolInFrame
          (leviCivitaConnection (I := I) gRef) frame hframe y')
        (frameComp0S (I := I) (metricTensorField (I := I) g) frame) j x) ≤ Kg)
    (KShi : Real) (hKShi0 : 0 ≤ KShi)
    (hShi : ∀ z ∈ u, ∀ s : ℕ, s ≤ N →
      compL2 (iterCovComp (I := I) frame
        (fun y' => christoffelSymbolInFrame
          (leviCivitaConnection (I := I) g) frame hframe y')
        (frameComp0S (I := I)
          (DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection
            (I := I) (M := M) (leviCivitaConnection (I := I) g)
            (leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I) (M := M) g))
          frame) s z) ≤ KShi)
    {y : M} (hy : y ∈ u)
    (hinvON : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) gRef y (hframe.toBasisAt hy)
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx))) :
    ∃ Cpp Cppp : Real, 0 ≤ Cpp ∧ 0 ≤ Cppp ∧
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) gRef y (2 + N)
        (iterCov (I := I) gRef 2
          (DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection
            (I := I) (M := M) (leviCivitaConnection (I := I) g)
            (leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I) (M := M) g))
          N y)) ≤
        Cpp * Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) gRef y (2 + N)
          (iterCov (I := I) gRef 2 (metricTensorField (I := I) g) N y)) + Cppp := by
  classical
  let chrG : M → Idx → Idx → Idx → Real := fun y' => christoffelSymbolInFrame
    (leviCivitaConnection (I := I) g) frame hframe y'
  let chrH : M → Idx → Idx → Idx → Real := fun y' => christoffelSymbolInFrame
    (leviCivitaConnection (I := I) gRef) frame hframe y'
  let gComp : M → (Fin (1 + 1) → Idx) → Real :=
    frameComp0S (I := I) (metricTensorField (I := I) g) frame
  let ricSec := DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection
    (I := I) (M := M) (leviCivitaConnection (I := I) g)
    (leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I) (M := M) g)
  let ricComp : M → (Fin (1 + 1) → Idx) → Real := frameComp0S (I := I) ricSec frame
  let diff : M → (Fin (2 + 1) → Idx) → Real := Metric.Convergence.christoffelDifferenceField chrG chrH
  have hBd : ∀ c : ℕ, ∃ Bc, 0 ≤ Bc ∧ (c < N - 1 → ∀ z ∈ u,
      compL2 (Metric.Convergence.iterCovCompU (I := I) frame chrH diff c z) ≤ Bc) := by
    intro c
    by_cases hc : c < N - 1
    · obtain ⟨C, hC0, hCb⟩ := exists_connection_difference_component_bound_in_frame hu gRef frame hframe hframeS hchrH
        C0 Kg c
      have hCb' := hCb g hchrG hgsm Ginv hinv hGinv
        (fun x hx j h1 h2 => hgB x hx j h1 (by omega))
      refine ⟨C * (1 + Kg), mul_nonneg hC0 (by linarith), fun _ z hz => ?_⟩
      have hg := hgB z hz (c + 1) (by omega) (by omega)
      have hcb := hCb' z hz
      exact le_trans hcb (mul_le_mul_of_nonneg_left
        (show 1 + compL2 (iterCovComp (I := I) frame chrH gComp (c + 1) z) ≤ 1 + Kg by
          linarith) hC0)
    · exact ⟨0, le_rfl, fun h => absurd h hc⟩
  choose B hB0 hBb using hBd
  obtain ⟨Ctop, hCtop0, htopForMetric⟩ := exists_connection_difference_component_bound_in_frame hu gRef frame hframe hframeS hchrH
    C0 Kg (N - 1)
  have htop := htopForMetric g hchrG hgsm Ginv hinv hGinv hgB
  have hDtop : ∀ x ∈ u,
      compL2 (Metric.Convergence.iterCovCompU (I := I) frame chrH diff (N - 1) x) ≤
        Ctop * (1 + compL2 (iterCovComp (I := I) frame chrH gComp N x)) := by
    intro x hx
    have h := htop x hx
    rwa [show N - 1 + 1 = N from by omega] at h
  obtain ⟨Cpp, Cppp, hpp0, hppp0, hcomponentsForMetric⟩ := aN_component (r₀ := 2) (rg := 2)
    hu frame chrH hframeS hchrH N hN B hB0 Ctop hCtop0 KShi hKShi0
  have hcomp := hcomponentsForMetric chrG hchrG ricComp hRicSm hBb gComp hDtop hShi
  exact ⟨Cpp, Cppp, hpp0, hppp0,
    tower_bound_to_intrinsic gRef ricSec (metricTensorField (I := I) g) frame hframe hu hy hinvON N Cpp Cppp (hcomp y hy)⟩

end DifferentialGeometry.Geometry.Curvature
