module

public import DifferentialGeometry.Topology.Covering.SmoothLift
public import DifferentialGeometry.Topology.Covering.Smooth.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

theorem exists_universalCover_diffeomorph_lift {E₀ H₀ X E H M : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [TopologicalSpace H₀] [TopologicalSpace X] [ChartedSpace H₀ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I₀ : ModelWithCorners ℝ E₀ H₀} [I₀.Boundaryless] [IsManifold I₀ ∞ X]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    [LocallyPathConnectedSpace M]
    [DifferentialGeometry.Geometry.Riemannian.Topology.SemilocallySimplyConnectedSpace M]
    [Inhabited M] (cover : X → M) (hcov : IsCoveringMap cover)
    (hloc : IsLocalDiffeomorph I₀ I ∞ cover) (hsmooth : ContMDiff I₀ I ∞ cover)
    [SimplyConnectedSpace X] (p₀ : X)
    (n₀ : DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M)
    (hbase : DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover.proj n₀ = cover p₀) :
    ∃ Lift : X ≃ₘ⟮I₀, I⟯ DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M,
      (∀ x, DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover.proj (Lift x) =
        cover x) ∧ Lift p₀ = n₀ := by
  let _ : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨F, hF0, hFproj, hFsmooth⟩ :=
    exists_smooth_lift_of_simplyConnected
      (DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover.proj_isCoveringMap (X := M))
      (DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover.proj_localDiffeo (I := I))
      cover hsmooth p₀ n₀ hbase
  obtain ⟨G, hG0, hGproj, hGsmooth⟩ :=
    exists_smooth_lift_of_simplyConnected
      hcov hloc
      (DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover.proj (X := M))
      (DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover.proj_contMDiff (I := I))
      n₀ p₀ hbase.symm
  have hfunF : (fun x : X =>
      DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover.proj (F x)) = cover :=
    funext fun x => hFproj x
  have hGF : (fun x : X => G (F x)) = id :=
    hcov.eq_of_comp_eq
      (G.continuous.comp F.continuous) continuous_id
      (funext fun x => by
        change cover (G (F x)) = cover x
        rw [hGproj (F x), hFproj x])
      p₀ (by change G (F p₀) = p₀; rw [hF0, hG0])
  have hFG : (fun y : DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M =>
      F (G y)) = id :=
    (DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover.proj_isCoveringMap (X := M)).eq_of_comp_eq
      (F.continuous.comp G.continuous) continuous_id
      (funext fun y => by
        change DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover.proj (F (G y)) =
          DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover.proj y
        rw [hFproj (G y), hGproj y])
      n₀ (by change F (G n₀) = n₀; rw [hG0, hF0])
  have hGF' : ∀ x : X, G (F x) = x := fun x => congrFun hGF x
  have hFG' : ∀ y : DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M,
      F (G y) = y := fun y => congrFun hFG y
  let Lift : X ≃ₘ⟮I₀, I⟯ DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M :=
    { toFun := F
      invFun := G
      left_inv := hGF'
      right_inv := hFG'
      contMDiff_toFun := hFsmooth
      contMDiff_invFun := hGsmooth }
  have hLift_proj : ∀ x : X,
      DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover.proj (Lift x) = cover x :=
    fun x => hFproj x
  exact ⟨Lift, hLift_proj, hF0⟩

end DifferentialGeometry.Topology
