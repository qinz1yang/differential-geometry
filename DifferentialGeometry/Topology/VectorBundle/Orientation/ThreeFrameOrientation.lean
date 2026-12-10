module

public import DifferentialGeometry.Topology.Manifold.Background
public import DifferentialGeometry.Topology.VectorBundle.Orientation.FrameTransport

public section



set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Topology.VectorBundle

open Bundle _root_.Manifold Set Module
open DifferentialGeometry.Topology.Manifold.Background
open scoped _root_.Manifold ContDiff _root_.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold ThreeModel ∞ M]

theorem three_orientation_isLocallyConstant_frame_agrees
    (o : TangentOrientationSection M) {X : Type*} [TopologicalSpace X]
    (γ : X → M) (hγ : Continuous γ)
    (b : (x : X) → Basis (Fin 3) ℝ (TangentSpace ThreeModel (γ x)))
    (hb : ∀ i : Fin 3, Continuous (fun x =>
      TotalSpace.mk' DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (E := TangentSpace ThreeModel) (γ x) (b x i))) :
    IsLocallyConstant (fun x => o.orientation (γ x) = (b x).orientation) := by
  have hdim : Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 := by simp
  let O : DifferentialGeometry.ManifoldOrientation ThreeModel M 3 :=
    { dimension_eq := hdim
      orientation := o.orientation
      locally_constant := o.locally_constant }
  have ho : DifferentialGeometry.Topology.Orientation.VectorBundle.IsCompatibleOrientation (F := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
      (TangentSpace ThreeModel) o.orientation :=
    DifferentialGeometry.Topology.Manifold.isCompatibleOrientation_of_manifoldOrientation
      (I := ThreeModel) (M := M) O
  have h := DifferentialGeometry.Topology.Orientation.VectorBundle.isLocallyConstant_frame_orientation
    (tangentBundleCore ThreeModel M) hdim γ hγ o.orientation ho b hb
  have hfun : (fun x => o.orientation (γ x) = (b x).orientation) =
      (fun x => (b x).orientation = o.orientation (γ x)) := by
    funext x
    exact propext eq_comm
  rw [hfun]
  exact h

theorem three_orientation_frame_orientation_eq_of_loop
    (o : TangentOrientationSection M) {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] (γ : X → M) (hγ : Continuous γ)
    (b : (x : X) → Basis (Fin 3) ℝ (TangentSpace ThreeModel (γ x)))
    (hb : ∀ i : Fin 3, Continuous (fun x =>
      TotalSpace.mk' DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (E := TangentSpace ThreeModel) (γ x) (b x i)))
    (a z : X) (hloop : γ a = γ z) :
    (b a).orientation = (b z).orientation := by
  have hsign := (three_orientation_isLocallyConstant_frame_agrees o γ hγ b hb).apply_eq_of_preconnectedSpace a z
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

end DifferentialGeometry.Topology.VectorBundle

end
