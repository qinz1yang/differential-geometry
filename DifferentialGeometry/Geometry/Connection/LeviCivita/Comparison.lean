import DifferentialGeometry.Geometry.Connection.LeviCivita.Characterization.Torsion
import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Defs
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry
namespace Geometry
namespace Connection

open Bundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompleteSpace E]

def metricCovDerivComp
    {Idx : Type*}
    (g : SmoothRiemannianMetric I M)
    (nabla : CovariantDerivative I E (TangentSpace I : M → Type _))
    (frame : Idx → (x : M) → TangentSpace I x)
    (x : M) (i j l : Idx) : ℝ :=
  mvfderiv (I := I)
      (fun y : M => g.inner y (frame j y) (frame l y)) x (frame i x) -
    g.inner x (nabla (frame j) x (frame i x)) (frame l x) -
    g.inner x (frame j x) (nabla (frame l) x (frame i x))

theorem two_mul_leviCivita_sub_connection_inner_eq_metricCovDeriv_sum
    {g : SmoothRiemannianMetric I M}
    {nabla nabla' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (h : IsLeviCivita nabla g) (h' : IsTorsionFree nabla')
    {Idx : Type*}
    (frame : Idx → (x : M) → TangentSpace I x) {u : Set M}
    (hframe : IsLocalFrameOn I E 1 frame u) (hu : IsOpen u) {x : M} (hx : x ∈ u)
    (i j l : Idx) :
    2 * g.inner x
        ((nabla (frame j) x) (frame i x) - (nabla' (frame j) x) (frame i x))
        (frame l x) =
      metricCovDerivComp (I := I) g nabla' frame x i j l +
        metricCovDerivComp (I := I) g nabla' frame x j i l -
          metricCovDerivComp (I := I) g nabla' frame x l i j := by
  have hfi : MDiffAt (T% (frame i)) x :=
    (hframe.contMDiffAt hu hx i).mdifferentiableAt one_ne_zero
  have hfj : MDiffAt (T% (frame j)) x :=
    (hframe.contMDiffAt hu hx j).mdifferentiableAt one_ne_zero
  have hfl : MDiffAt (T% (frame l)) x :=
    (hframe.contMDiffAt hu hx l).mdifferentiableAt one_ne_zero
  have hA :
      mvfderiv (I := I) (fun y : M => g.inner y (frame j y) (frame l y)) x
          (frame i x) =
        g.inner x ((nabla (frame j) x) (frame i x)) (frame l x) +
          g.inner x (frame j x) ((nabla (frame l) x) (frame i x)) :=
    h.1.mvfderiv_inner (I := I) (Y := frame j) (Z := frame l) (frame i x) hfj hfl
  have hB :
      mvfderiv (I := I) (fun y : M => g.inner y (frame i y) (frame l y)) x
          (frame j x) =
        g.inner x ((nabla (frame i) x) (frame j x)) (frame l x) +
          g.inner x (frame i x) ((nabla (frame l) x) (frame j x)) :=
    h.1.mvfderiv_inner (I := I) (Y := frame i) (Z := frame l) (frame j x) hfi hfl
  have hC :
      mvfderiv (I := I) (fun y : M => g.inner y (frame i y) (frame j y)) x
          (frame l x) =
        g.inner x ((nabla (frame i) x) (frame l x)) (frame j x) +
          g.inner x (frame i x) ((nabla (frame j) x) (frame l x)) :=
    h.1.mvfderiv_inner (I := I) (Y := frame i) (Z := frame j) (frame l x) hfi hfj
  let S : Idx → Idx → Idx → ℝ := fun i j l =>
    g.inner x
      ((nabla (frame j) x) (frame i x) - (nabla' (frame j) x) (frame i x))
      (frame l x)
  have hDijl :
      metricCovDerivComp (I := I) g nabla' frame x i j l = S i j l + S i l j := by
    unfold metricCovDerivComp S
    rw [hA]
    rw [g.symm x ((nabla (frame l) x) (frame i x) - (nabla' (frame l) x) (frame i x))
      (frame j x)]
    simp only [map_sub, sub_apply]
    abel
  have hDjil :
      metricCovDerivComp (I := I) g nabla' frame x j i l = S j i l + S j l i := by
    unfold metricCovDerivComp S
    rw [hB]
    rw [g.symm x ((nabla (frame l) x) (frame j x) - (nabla' (frame l) x) (frame j x))
      (frame i x)]
    simp only [map_sub, sub_apply]
    abel
  have hDlij :
      metricCovDerivComp (I := I) g nabla' frame x l i j = S l i j + S l j i := by
    unfold metricCovDerivComp S
    rw [hC]
    rw [g.symm x ((nabla (frame j) x) (frame l x) - (nabla' (frame j) x) (frame l x))
      (frame i x)]
    simp only [map_sub, sub_apply]
    abel
  have hSij : S i j l = S j i l := by
    have ht := torsion_free_apply (I := I) h.2 (X := frame i) (Y := frame j) hfi hfj
    have ht' := torsion_free_apply (I := I) h' (X := frame i) (Y := frame j) hfi hfj
    have hconn :
        (nabla (frame j) x) (frame i x) - (nabla' (frame j) x) (frame i x) =
          (nabla (frame i) x) (frame j x) - (nabla' (frame i) x) (frame j x) := by
      have hsame : (nabla (frame j) x) (frame i x) - (nabla (frame i) x) (frame j x) =
          (nabla' (frame j) x) (frame i x) - (nabla' (frame i) x) (frame j x) :=
        ht.trans ht'.symm
      have hsum : (nabla (frame j) x) (frame i x) + (nabla' (frame i) x) (frame j x) =
          (nabla (frame i) x) (frame j x) + (nabla' (frame j) x) (frame i x) := by
        rw [sub_eq_sub_iff_add_eq_add] at hsame
        simpa [add_comm, add_left_comm, add_assoc] using hsame
      rw [sub_eq_sub_iff_add_eq_add]
      simpa [add_comm, add_left_comm, add_assoc] using hsum
    unfold S
    rw [hconn]
  have hSil : S i l j = S l i j := by
    have ht := torsion_free_apply (I := I) h.2 (X := frame i) (Y := frame l) hfi hfl
    have ht' := torsion_free_apply (I := I) h' (X := frame i) (Y := frame l) hfi hfl
    have hconn :
        (nabla (frame l) x) (frame i x) - (nabla' (frame l) x) (frame i x) =
          (nabla (frame i) x) (frame l x) - (nabla' (frame i) x) (frame l x) := by
      have hsame : (nabla (frame l) x) (frame i x) - (nabla (frame i) x) (frame l x) =
          (nabla' (frame l) x) (frame i x) - (nabla' (frame i) x) (frame l x) :=
        ht.trans ht'.symm
      have hsum : (nabla (frame l) x) (frame i x) + (nabla' (frame i) x) (frame l x) =
          (nabla (frame i) x) (frame l x) + (nabla' (frame l) x) (frame i x) := by
        rw [sub_eq_sub_iff_add_eq_add] at hsame
        simpa [add_comm, add_left_comm, add_assoc] using hsame
      rw [sub_eq_sub_iff_add_eq_add]
      simpa [add_comm, add_left_comm, add_assoc] using hsum
    unfold S
    rw [hconn]
  have hSjl : S j l i = S l j i := by
    have ht := torsion_free_apply (I := I) h.2 (X := frame j) (Y := frame l) hfj hfl
    have ht' := torsion_free_apply (I := I) h' (X := frame j) (Y := frame l) hfj hfl
    have hconn :
        (nabla (frame l) x) (frame j x) - (nabla' (frame l) x) (frame j x) =
          (nabla (frame j) x) (frame l x) - (nabla' (frame j) x) (frame l x) := by
      have hsame : (nabla (frame l) x) (frame j x) - (nabla (frame j) x) (frame l x) =
          (nabla' (frame l) x) (frame j x) - (nabla' (frame j) x) (frame l x) :=
        ht.trans ht'.symm
      have hsum : (nabla (frame l) x) (frame j x) + (nabla' (frame j) x) (frame l x) =
          (nabla (frame j) x) (frame l x) + (nabla' (frame l) x) (frame j x) := by
        rw [sub_eq_sub_iff_add_eq_add] at hsame
        simpa [add_comm, add_left_comm, add_assoc] using hsame
      rw [sub_eq_sub_iff_add_eq_add]
      simpa [add_comm, add_left_comm, add_assoc] using hsum
    unfold S
    rw [hconn]
  rw [hDijl, hDjil, hDlij]
  change 2 * S i j l = (S i j l + S i l j) + (S j i l + S j l i) -
    (S l i j + S l j i)
  rw [hSij, hSil, hSjl]
  ring

end Connection
end Geometry
end DifferentialGeometry
