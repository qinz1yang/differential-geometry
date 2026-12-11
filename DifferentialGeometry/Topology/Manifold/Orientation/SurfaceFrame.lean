module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.LinearAlgebra.Orientation
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.LocallyConstant.Basic
public import DifferentialGeometry.Topology.Manifold.Orientation.OrientationFrame

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Topology.Manifold.Orientation

open Bundle _root_.Manifold Set Module
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

structure SurfaceOrientation where
  orientation : (x : M) → Orientation ℝ (TangentSpace I x) (Fin 2)
  locally_constant : ∀ p x : M,
    ∀ hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet,
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∃ hU : U ⊆ (trivializationAt E (TangentSpace I) p).baseSet,
      ∀ y : M, ∀ hy : y ∈ U,
        Orientation.map (Fin 2)
            ((trivializationAt E (TangentSpace I) p).linearEquivAt ℝ y (hU hy))
            (orientation y) =
          Orientation.map (Fin 2)
            ((trivializationAt E (TangentSpace I) p).linearEquivAt ℝ x hx)
            (orientation x)

variable {I M}

private theorem continuousAt_basis_det {X : Type*} [TopologicalSpace X]
    (A : Basis (Fin 2) ℝ E) (v : X → Fin 2 → E) {a : X}
    (hv : ∀ i, ContinuousAt (fun x => v x i) a) :
    ContinuousAt (fun x => A.det (v x)) a := by
  have hmat : ContinuousAt (fun x => A.toMatrix (v x)) a := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    exact (continuous_apply i).continuousAt.comp
      (A.equivFunL.continuous.continuousAt.comp (hv j))
  exact (continuous_id.matrix_det).continuousAt.comp hmat

theorem SurfaceOrientation.isLocallyConstant_frame_agrees
    (o : SurfaceOrientation I M) {X : Type*} [TopologicalSpace X]
    (γ : X → M) (hγ : Continuous γ)
    (b : (x : X) → Basis (Fin 2) ℝ (TangentSpace I (γ x)))
    (hb : ∀ i : Fin 2, Continuous (fun x =>
      TotalSpace.mk' E (E := TangentSpace I) (γ x) (b x i))) :
    IsLocallyConstant (fun x => o.orientation (γ x) = (b x).orientation) :=
  DifferentialGeometry.Topology.Manifold.frame_agreement_isLocallyConstant
    I o.orientation o.locally_constant hγ b hb

theorem SurfaceOrientation.frame_orientation_eq_of_loop
    (o : SurfaceOrientation I M) {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] (γ : X → M) (hγ : Continuous γ)
    (b : (x : X) → Basis (Fin 2) ℝ (TangentSpace I (γ x)))
    (hb : ∀ i : Fin 2, Continuous (fun x =>
      TotalSpace.mk' E (E := TangentSpace I) (γ x) (b x i)))
    (a z : X) (hloop : γ a = γ z) :
    (b a).orientation = (b z).orientation := by
  have hsign := (DifferentialGeometry.Topology.Manifold.frame_agreement_isLocallyConstant
    I o.orientation o.locally_constant hγ b hb).apply_eq_of_preconnectedSpace a z
  have ho : o.orientation (γ a) = o.orientation (γ z) := by rw [hloop]
  by_cases ha : o.orientation (γ a) = (b a).orientation
  · have hz : o.orientation (γ z) = (b z).orientation := (Iff.of_eq hsign).mp ha
    exact ha.symm.trans (ho.trans hz)
  · have hz : o.orientation (γ z) ≠ (b z).orientation := fun hz =>
      ha ((Iff.of_eq hsign).mpr hz)
    have hna := ((b a).orientation_ne_iff_eq_neg (o.orientation (γ a))).mp ha
    have hnz := ((b z).orientation_ne_iff_eq_neg (o.orientation (γ z))).mp hz
    apply neg_injective
    exact hna.symm.trans (ho.trans hnz)

end DifferentialGeometry.Topology.Manifold.Orientation

end
