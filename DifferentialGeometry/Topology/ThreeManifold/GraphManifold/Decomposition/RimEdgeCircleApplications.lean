import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimEdgeCircle

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

variable {W : CompactCarrier.{u}}

def EdgeComponentModels.edgeLayer_GRND {P : EdgeBundle W} (M : EdgeComponentModels P)
    (Hd : Fin M.intervalCount → EdgeHandle W) : EdgeLayer W :=
  ⟨M.intervalCount, Hd, M.circleCount, M.edgeCirclePiece_of_circleTriv_GRND⟩

def EdgeComponentModels.edgeComponentsLink_GRND {P : EdgeBundle W} (M : EdgeComponentModels P)
    (Hd : Fin M.intervalCount → EdgeHandle W)
    (hwhole : ∀ i, range (Hd i).map = P.wholeComponent (M.componentEquiv (.inl i)))
    (hproj : ∀ i w t, ∃ hx : (Hd i).map (w, t) ∈ P.source,
      P.proj ⟨(Hd i).map (w, t), hx⟩ = M.intervalBase i t)
    (hdisk : ∀ i t, range (fun w => (Hd i).map (w, t)) = P.disk (M.intervalBase i t))
    (hrim : ∀ i t, (fun w => (Hd i).map (w, t)) '' diskRim = P.rim (M.intervalBase i t)) :
    EdgeComponentsLink P M (M.edgeLayer_GRND Hd) where
  handleEquiv := Equiv.refl _
  circleEquiv := Equiv.refl _
  handle_whole := hwhole
  circle_whole := M.edgeCirclePiece_whole_GRND
  handle_proj := hproj
  handle_disk := hdisk
  handle_rim := hrim
  circle_proj := M.edgeCirclePiece_proj_GRND
  circle_disk := M.edgeCirclePiece_disk_GRND
  circle_rim := M.edgeCirclePiece_rim_GRND

theorem EdgeComponentModels.exists_edgeComponentsLink_GRND {P : EdgeBundle W}
    (M : EdgeComponentModels P) (Hd : Fin M.intervalCount → EdgeHandle W)
    (hwhole : ∀ i, range (Hd i).map = P.wholeComponent (M.componentEquiv (.inl i)))
    (hproj : ∀ i w t, ∃ hx : (Hd i).map (w, t) ∈ P.source,
      P.proj ⟨(Hd i).map (w, t), hx⟩ = M.intervalBase i t)
    (hdisk : ∀ i t, range (fun w => (Hd i).map (w, t)) = P.disk (M.intervalBase i t))
    (hrim : ∀ i t, (fun w => (Hd i).map (w, t)) '' diskRim = P.rim (M.intervalBase i t)) :
    ∃ L : EdgeComponentsLink P M
        ⟨M.intervalCount, Hd, M.circleCount, M.edgeCirclePiece_of_circleTriv_GRND⟩,
      (∀ h, L.handleEquiv h = h) ∧ ∀ j, L.circleEquiv j = j :=
  ⟨M.edgeComponentsLink_GRND Hd hwhole hproj hdisk hrim, fun _ => rfl, fun _ => rfl⟩

theorem EdgeComponentModels.nonempty_edgeComponentsLink_intervalTriv_GRND {P : EdgeBundle W}
    (M : EdgeComponentModels P) :
    Nonempty (EdgeComponentsLink P M (M.edgeLayer_GRND M.intervalTriv)) :=
  ⟨M.edgeComponentsLink_GRND M.intervalTriv M.intervalTriv_range M.intervalTriv_proj
    M.intervalTriv_disk M.intervalTriv_rim⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0
