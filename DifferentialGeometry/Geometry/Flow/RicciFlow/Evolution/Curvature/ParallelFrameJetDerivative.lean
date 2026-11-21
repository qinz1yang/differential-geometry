module

public import Mathlib.Topology.Algebra.MvPolynomial
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.IteratedCovariantDerivativeFields
public import DifferentialGeometry.Topology.Manifold.PrescribedDifferential

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle _root_.Manifold Filter Set DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators _root_.Bundle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [IsManifold I 1 M] [IsManifold I 2 M] [T2Space M]

theorem mvfderiv_nablaKRm04Field_frameComp {D : RealTimeInterval} {n : ℕ}
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (k : ℕ) (x : M) (w : TangentSpace I x)
    (V : Fin n → (y : M) → TangentSpace I y) (τ : Fin (4 + k) → Fin n)
    (hVpar : ∀ a, ((S.family.connection t) (V a) x) w = 0)
    (hVs : ∀ a, ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1
      (fun y => (⟨y, V a y⟩ : TotalSpace E (TangentSpace I : M → Type _))) x) :
    mvfderiv I (fun p => nablaKRm04Field (I := I) S t k p (fun a => V (τ a) p)) x w =
      nablaKRm04Field (I := I) S t (k + 1) x (Fin.cons w (fun a => V (τ a) x)) := by
  classical
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := TangentSpace I) x w
  have hstep := TotalNabla0SRealizes.eval_C1_slots
    (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
    (cov := S.family.connection t) (α := nablaKRm04Field (I := I) S t k)
    (nablaAlpha := nablaKRm04Field (I := I) S t (k + 1))
    (nablaKRm04Field_realizes (I := I) S t k) X
    (fun a : Fin (4 + k) => V (τ a)) x
    (fun a => hVs (τ a))
  rw [hX] at hstep
  have hzero : ∀ a : Fin (4 + k),
      (nablaKRm04Field (I := I) S t k x)
        (Function.update (fun b : Fin (4 + k) => V (τ b) x) a
          (((S.family.connection t) (V (τ a)) x) w)) = 0 := by
    intro a
    rw [hVpar (τ a)]
    exact MultilinearMap.map_update_zero
      ((nablaKRm04Field (I := I) S t k x).toMultilinearMap) _ a
  rw [Finset.sum_eq_zero (fun a _ => hzero a), sub_zero] at hstep
  exact hstep.symm

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
