module

public import DifferentialGeometry.Geometry.Collapse.BoundaryMemberModel
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RawGraphPresentationLiftAlong

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Manifold Set
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem nonempty_boundaryModel_oriented (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
    (g : SmoothRiemannianMetric W.model W.Carrier) {K : ℕ} {δ : ℝ}
    (B : NearlyCuspidalBoundary W g K δ) :
    ∃ M : BoundaryCuspModel W g B,
      M.ψ.preservesOrientation M.W₀.orientation W.orientation := by
  let S : SmallManifoldModel (I := W.model) W.Carrier := smallManifoldModel
  have kS : CompactSpace S.Carrier := S.diffeo.toHomeomorph.symm.compactSpace
  obtain ⟨o₀, ho⟩ := S.exists_orientation W.orientation
  let W₀ : CompactCarrier.{0} := { kind := W.kind, Carrier := S.Carrier, orientation := o₀ }
  let ψ : W₀.Carrier ≃ₘ⟮W₀.model, W.model⟯ W.Carrier := S.diffeo
  have cS : ConnectedSpace W₀.Carrier := (ψ.toHomeomorph.connectedSpace_iff).mpr inferInstance
  refine ⟨{
    W₀ := W₀
    connected₀ := cS
    ψ := ψ
    g₀ := Diffeomorph.pullbackMetricCross g ψ
    metric_eq := rfl
    B₀ := B.pullback ψ
    count_eq := rfl
    component_eq := fun i => image_preimage_eq _ ψ.surjective
    collar_toFun := fun i => by
      funext q
      exact ψ.apply_symm_apply _
    collar_cusp := fun i => rfl }, ?_⟩
  have h' := Diffeomorph.preservesOrientation_symm ho
  have he : S.diffeo.symm.symm = S.diffeo := by
    ext x
    rfl
  rw [he] at h'
  exact h'

theorem a01_boundary_lift (K : ℕ) (A : ℝ → ℝ)
    (h0 : ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < Riemannian.euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier) (B : NearlyCuspidalBoundary W g K w₀),
        boundaryVolumeCollapsed W g w₀ → Riemannian.curvatureDerivativesControlled g K A w₀ →
        ∃ G : RawGraphPresentation W, ∃ e : Fin B.count ≃ Fin G.externalCount,
          ∀ i, Set.range (G.external.torusMap (e i)) = B.component i) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < Riemannian.euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier) (B : NearlyCuspidalBoundary W g K w₀),
        boundaryVolumeCollapsed W g w₀ → Riemannian.curvatureDerivativesControlled g K A w₀ →
        ∃ G : RawGraphPresentation W, ∃ e : Fin B.count ≃ Fin G.externalCount,
          ∀ i, Set.range (G.external.torusMap (e i)) = B.component i := by
  obtain ⟨w₀, hw₀, hwu, H⟩ := h0
  refine ⟨w₀, hw₀, hwu, fun W _ g B hvc hcd => ?_⟩
  obtain ⟨M, hψ⟩ := nonempty_boundaryModel_oriented W g B
  have := M.connected₀
  obtain ⟨G₀, e₀, he₀⟩ := H M.W₀ M.g₀ M.B₀ (BoundaryModel.boundaryVolumeCollapsed_iff.mpr hvc)
    (BoundaryModel.curvatureDerivativesControlled_iff.mpr hcd)
  refine ⟨G₀.liftAlong M.ψ hψ, (finCongr M.count_eq.symm).trans e₀, fun i => ?_⟩
  refine (RawGraphPresentation.liftAlong_range G₀ M.ψ hψ
    (e₀ (finCongr M.count_eq.symm i))).trans ?_
  rw [he₀ (finCongr M.count_eq.symm i), M.component_eq (finCongr M.count_eq.symm i)]
  exact congrArg B.component (Fin.ext rfl)

end DifferentialGeometry.Geometry.Collapse
