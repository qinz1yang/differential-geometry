module

public import DifferentialGeometry.Geometry.Curvature.OrientationCover
public import DifferentialGeometry.Geometry.Geodesic.ParallelOrientation
public import DifferentialGeometry.Geometry.Geodesic.SyngeReturnDeterminant
public import DifferentialGeometry.Topology.Manifold.OrientationCoverComponents
public import DifferentialGeometry.Topology.Manifold.OrientationCoverOriented
public import DifferentialGeometry.Geometry.Curvature.UniversalCover
public import DifferentialGeometry.Geometry.Metric.UniversalCover.Compact
public import DifferentialGeometry.Topology.Covering.TrivialFundamentalGroup
public import DifferentialGeometry.Topology.Covering.UniversalDeckGroup
public import DifferentialGeometry.Topology.Manifold.UniversalCoverOrientation

public section

section
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction
open DifferentialGeometry.Topology.Orientation.VectorBundle
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Geodesic

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

theorem synge_weinstein_fixed_point {n : ℕ} (hdim : Module.finrank ℝ E = n) (hn : 2 ≤ n)
    (g : SmoothRiemannianMetric I M) (hsec : HasPositiveSectionalCurvature g)
    (o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin n))
    (ho : IsCompatibleOrientation (F := E) (TangentSpace I) o)
    (F : M ≃ₘ⟮I, I⟯ M)
    (hF : ∀ p (v w : TangentSpace I p),
      g.inner (F p) (mfderiv I I F p v) (mfderiv I I F p w) = g.inner p v w)
    (hsign : (Even n ∧ ∀ p, Orientation.map (Fin n)
        (F.mfderivToContinuousLinearEquiv (by decide) p).toLinearEquiv (o p) = o (F p)) ∨
      (Odd n ∧ ∀ p, Orientation.map (Fin n)
        (F.mfderivToContinuousLinearEquiv (by decide) p).toLinearEquiv (o p) = -o (F p))) :
    ∃ p : M, F p = p := by
  let : NeZero n := ⟨by omega⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  by_contra hnot
  have hfree : ∀ p, F p ≠ p := fun p hp => hnot ⟨p, hp⟩
  obtain ⟨L, γ, hL, hγ, _, htw, _, _, _, hdet⟩ :=
    exists_minimal_twisted_geodesic_with_return_det_eq g hsec F hF hfree
  let P := parallelTransportLinearEquivOnIcc (I := I) g γ (hγ.of_le (by decide)) hL
  let D := (F.mfderivToContinuousLinearEquiv (by decide) (γ 0)).toLinearEquiv
  let A : TangentSpace I (γ 0) ≃ₗ[ℝ] TangentSpace I (γ 0) := D.trans P.symm
  have hP : Orientation.map (Fin n) P (o (γ 0)) = o (γ L) :=
    parallelTransport_preserves_orientation hdim g γ hγ hL o ho
  have hPi : Orientation.map (Fin n) P.symm (o (γ L)) = o (γ 0) :=
    (congrArg (Orientation.map (Fin n) P).symm hP).symm.trans
      ((Orientation.map (Fin n) P).symm_apply_apply _)
  have hbase : (o (F (γ 0)) : Orientation ℝ E (Fin n)) = o (γ L) := by
    rw [htw]
  have hpow : A.toLinearMap.det = (-1 : ℝ) ^ (n - 1) := by
    simpa only [A, D, P, hdim] using hdet
  rcases hsign with ⟨heven, hsign⟩ | ⟨hodd, hsign⟩
  · have hD : Orientation.map (Fin n) D (o (γ 0)) = o (γ L) :=
      (hsign (γ 0)).trans hbase
    have hA : Orientation.map (Fin n) A (o (γ 0)) = o (γ 0) :=
      (map_orientation_trans_between D P.symm (o (γ 0))).symm.trans
        ((congrArg (Orientation.map (Fin n) P.symm) hD).trans hPi)
    have hpos := ((o (γ 0)).map_eq_iff_det_pos A (by
      rw [Fintype.card_fin]
      exact hdim.symm)).mp hA
    have hodd' : Odd (n - 1) := Nat.Even.sub_odd (by omega) heven odd_one
    rw [hpow, hodd'.neg_one_pow] at hpos
    norm_num at hpos
  · have hD : Orientation.map (Fin n) D (o (γ 0)) = -o (γ L) :=
      (hsign (γ 0)).trans (congrArg (fun q : Orientation ℝ E (Fin n) => -q) hbase)
    have hA : Orientation.map (Fin n) A (o (γ 0)) = -o (γ 0) := by
      exact (map_orientation_trans_between D P.symm (o (γ 0))).symm.trans
        ((congrArg (Orientation.map (Fin n) P.symm) hD).trans
          ((Orientation.map_neg _ _).trans (congrArg (fun q => -q) hPi)))
    have hneg := ((o (γ 0)).map_eq_neg_iff_det_neg A (by
      rw [Fintype.card_fin]
      exact hdim.symm)).mp hA
    have heven' : Even (n - 1) := Nat.Odd.sub_odd hodd odd_one
    rw [hpow, heven'.neg_one_pow] at hneg
    norm_num at hneg

end DifferentialGeometry.Geometry

end
end

section
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry
open DifferentialGeometry.Topology.Orientation.VectorBundle
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Metric

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

theorem synge_orientable_of_odd_dim {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (hn : 3 ≤ n) (hodd : Odd n) (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hsec : HasPositiveSectionalCurvature g) :
    ∃ o : ∀ x : M, Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin n),
      IsCompatibleOrientation (F := E) (TangentSpace 𝓘(ℝ, E)) o := by
  by_contra hno
  let := tangentOrientationChartedSpace (M := M) hdim
  let := tangentOrientation_isManifold (M := M) hdim
  let := tangentOrientationCover_t2Space (M := M) hdim
  let := tangentOrientationCover_compactSpace (M := M) hdim
  let := tangentOrientationCover_connected_of_nonorientable hdim hno
  obtain ⟨z, hz⟩ := synge_weinstein_fixed_point hdim (by omega)
    (tangentOrientationMetric g hdim) (hsec.tangentOrientationMetric hdim)
    (tangentOrientationCanonical hdim) (tangentOrientationCanonical_compatible hdim)
    (tangentOrientationDeckDiffeomorph hdim) (tangentOrientationDeck_isometry g hdim)
    (Or.inr ⟨hodd, tangentOrientationDeck_reverses_canonical hdim⟩)
  exact tangentOrientationDeck_ne_self hdim z hz

theorem synge_orientable_three_dim (hdim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hsec : HasPositiveSectionalCurvature g) :
    ∃ o : ∀ x : M, Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin 3),
      IsCompatibleOrientation (F := E) (TangentSpace 𝓘(ℝ, E)) o :=
  synge_orientable_of_odd_dim hdim le_rfl (by decide) g hsec

end DifferentialGeometry.Geometry
end
end

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.Covering

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

theorem synge_simplyConnected_of_even_dim {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (hn : 2 ≤ n) (heven : Even n) (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hsec : HasPositiveSectionalCurvature g)
    (horient : ∃ o : ∀ x : M, Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin n),
      DifferentialGeometry.Topology.Orientation.VectorBundle.IsCompatibleOrientation (F := E) (TangentSpace 𝓘(ℝ, E)) o) :
    SimplyConnectedSpace M := by
  let : Inhabited M := ⟨Classical.choice inferInstance⟩
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
  let : SemilocallySimplyConnectedSpace M :=
    DifferentialGeometry.Topology.Covering.manifold_semilocallySimplyConnectedSpace
      (I := 𝓘(ℝ, E))
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  let : CompactSpace (UniversalCover M) :=
    DifferentialGeometry.Geometry.Metric.UniversalCover.universalCover_compactSpace_of_positiveSectional g hsec (hdim ▸ hn)
  let h := UniversalCover.liftedMetric (I := 𝓘(ℝ, E)) g
  obtain ⟨o, ho⟩ := horient
  let o' := universalCoverOrientation o
  have ho' := universalCoverOrientation_compatible hdim o ho
  have hcurv : HasPositiveSectionalCurvature h := hsec.universalCoverMetric
  have htrivial (a : FundamentalGroup M (default : M)) : a = 1 := by
    obtain ⟨x, hx⟩ := synge_weinstein_fixed_point hdim hn h hcurv o' ho'
      (UniversalCover.deckDiffeo (I := 𝓘(ℝ, E)) a)
      (UniversalCover.deck_inner g a)
      (Or.inl ⟨heven, universalCoverDeck_preserves_orientation o a⟩)
    have hdeck : fundamentalGroupToDeck a = 1 :=
      deckGroup_eq_one_of_fixed_point UniversalCover.proj_isCoveringMap
        (fundamentalGroupToDeck a) x hx
    apply fundamentalGroupToDeck_injective
    simpa only [map_one] using hdeck
  let : Subsingleton (FundamentalGroup M (default : M)) :=
    ⟨fun a b => (htrivial a).trans (htrivial b).symm⟩
  exact DifferentialGeometry.Topology.simplyConnectedSpace_of_subsingleton_fundamentalGroup (default : M)

end DifferentialGeometry.Geometry
