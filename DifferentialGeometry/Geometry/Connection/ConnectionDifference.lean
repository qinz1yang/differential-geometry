module

public import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.Agreement.Nabla0SFunAgreement
public import DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.Basic

@[expose] public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]

local instance (g : SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivative (leviCivitaConnection (I := I) g) ∞ :=
  LeviCivita_isContMDiff (I := I) g

noncomputable def connectionDifferenceSlotInsertion {s : ℕ} {x : M}
    (A : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (T : Tensor0SBundle.Tensor0SSpace s I x) (v : TangentSpace I x)
    (m : Fin s → TangentSpace I x) : ℝ :=
  -∑ i : Fin s, T (Function.update m i (A (m i) v))

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem covariantDerivative_eq_add_connectionDifference_slotInsertion
    (g₀ g₁ : SmoothRiemannianMetric I M) {s : ℕ}
    (T : Π x : M, Tensor0SBundle.Tensor0SSpace s I x)
    (hT : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel s ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel s ℝ E)
        (E := fun y : M => Tensor0SBundle.Tensor0SSpace s I y) x (T x)))
    (V : Fin s → Π x : M, TangentSpace I x)
    (hV : ∀ i, ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E (E := fun y : M => TangentSpace I y) x (V i x)))
    (X : Π x : M, TangentSpace I x)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E (E := fun y : M => TangentSpace I y) x (X x)))
    (x : M) :
    Tensor0SBundle.Tensor0SSpace.eval
        (Tensor0SNabla.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g₁)
          T x (X x)) (fun i => V i x) =
      Tensor0SBundle.Tensor0SSpace.eval
          (Tensor0SNabla.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g₀)
            T x (X x)) (fun i => V i x) +
        connectionDifferenceSlotInsertion (s := s) (x := x)
          (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x) (T x) (X x)
          (fun i => V i x) := by
  classical
  have h₁ := tensor0SCovariantDerivative_eval
    (I := I) (M := M) (leviCivitaConnection (I := I) g₁) s T V X hT hV hX x
  have h₀ := tensor0SCovariantDerivative_eval
    (I := I) (M := M) (leviCivitaConnection (I := I) g₀) s T V X hT hV hX x
  rw [h₁, h₀]
  rw [connectionDifferenceSlotInsertion]
  have hsum : (∑ a : Fin s,
      Tensor0SBundle.Tensor0SSpace.eval (T x)
        (Function.update (fun b : Fin s => V b x) a
          ((leviCivitaConnection (I := I) g₁) (fun y => V a y) x (X x)))) =
      (∑ a : Fin s,
        Tensor0SBundle.Tensor0SSpace.eval (T x)
          (Function.update (fun b : Fin s => V b x) a
            ((leviCivitaConnection (I := I) g₀) (fun y => V a y) x (X x)))) +
        ∑ a : Fin s,
          Tensor0SBundle.Tensor0SSpace.eval (T x)
            (Function.update (fun b : Fin s => V b x) a
              ((RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x)
                (V a x) (X x))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro a _
    have hA : (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x)
        (V a x) (X x) =
        (leviCivitaConnection (I := I) g₁) (fun y => V a y) x (X x) -
          (leviCivitaConnection (I := I) g₀) (fun y => V a y) x (X x) :=
      RicciFlow.DeTurck.connectionDifference_apply (I := I) g₁ g₀
        ((hV a).mdifferentiableAt (by simp)) (X x)
    rw [hA]
    have hsub : Tensor0SBundle.Tensor0SSpace.eval (T x)
          (Function.update (fun b : Fin s => V b x) a
            ((leviCivitaConnection (I := I) g₁) (fun y => V a y) x (X x))) -
        Tensor0SBundle.Tensor0SSpace.eval (T x)
          (Function.update (fun b : Fin s => V b x) a
            ((leviCivitaConnection (I := I) g₀) (fun y => V a y) x (X x))) =
        Tensor0SBundle.Tensor0SSpace.eval (T x)
          (Function.update (fun b : Fin s => V b x) a
            ((leviCivitaConnection (I := I) g₁) (fun y => V a y) x (X x) -
              (leviCivitaConnection (I := I) g₀) (fun y => V a y) x (X x))) :=
      ContinuousMultilinearMap.map_update_sub (T x)
        (fun b : Fin s => V b x) a
        ((leviCivitaConnection (I := I) g₁) (fun y => V a y) x (X x))
        ((leviCivitaConnection (I := I) g₀) (fun y => V a y) x (X x)) |>.symm
    linear_combination hsub
  rw [hsum]
  abel

end Connection
end Geometry
end DifferentialGeometry
