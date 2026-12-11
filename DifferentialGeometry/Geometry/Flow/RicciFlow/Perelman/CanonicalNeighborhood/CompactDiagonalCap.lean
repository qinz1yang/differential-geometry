module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BackwardDiagonalCap
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CapExteriorBall
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.CylinderDiagonalProjectiveSlice

public section

section

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel
open KappaSolutions
open DifferentialGeometry.Topology.SphereSeparation

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

theorem exists_diagonal_basepoint_canonical_transport_with_compact_exterior
    (F : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) [CompactSpace F.M]
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {rho : ℕ → ℕ}
    (Phi : Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps (backwardSliceSequence F tau htau q) P rho)
    (Sm : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M)) (hSm : IsSolutionOn Sm Neck.ancientTimeInterval)
    [PreconnectedSpace P.M] (hcomplete : RiemannianMetricComplete (Sm.metric 0))
    (d : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient ≃ₘ⟮Neck.CylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ P.M)
    (hmetric : ∀ t : ℝ, ∀ ht : t ≤ 0,
      localPullMetric (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (Sm.metric t) d) DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap
        DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_isLocalDiffeomorph =
          Metric.Cylinder.scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num)))
    (b : ℝ) (hsigma : ∀ i, 0 < tau (rho i) + b)
    (hcompare : ∀ K : Set P.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ delta : ℝ, 0 < delta → ∀ᶠ i in atTop,
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn Sm.metric
          (fun s => scaleMetric (tau (rho i) + b)⁻¹ (inv_pos.mpr (hsigma i))
            (F.S.metric (-tau (rho i) + (tau (rho i) + b) * s)))
          (Phi.map i) K (Icc (-A) 0) order delta))
    {alpha : ℝ} (ha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11) :
    ∃ p : Neck.Cylinder, d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap p) = P.basepoint ∧
      ∃ L r C rsource Csource : ℝ, (Neck.neckModelTolerance alpha)⁻¹ < L ∧ |p.2| < L ∧ 1 ≤ r ∧ 1 ≤ C ∧ 1 < rsource ∧ rsource ≤ max r 2 ∧ 1 ≤ Csource ∧
        let U := d '' (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-(L + 1)) (L + 1)))
        ∃ cap : LocalCap Sm Neck.ancientTimeInterval (Neck.neckModelTolerance alpha) (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap p)) 0 U,
          cap.core.carrier = d '' (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-L) L)) ∧
          cap.tube = d '' (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc L (L + 1))) ∧
          (∀ z : Neck.Cylinder, cap.tubeMap z = d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (z.1, L + z.2))) ∧
          cap.chain.count = 1 ∧
          (∀ j, cap.chain.centers j = d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (p.1, L)) ∧
            (∀ z : Neck.Cylinder, (cap.chain.necks j).map z = d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (z.1, z.2 + L))) ∧
            cap.chain.lo j = 0 ∧ cap.chain.hi j = 1) ∧
          (∀ y ∈ cap.tube, 40000 < Neck.metricDistance (Sm.metric 0) P.basepoint y) ∧
          (∃ K : CanonicalWitness Sm Neck.ancientTimeInterval (Neck.neckModelTolerance alpha) r C (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap p)) 0,
            K.domain.carrier = U ∧ K.radius = r ∧
            ∃ cap' depth, K.alternative = CanonicalAlternative.cap cap' depth ∧ HEq cap' cap) ∧
          Tendsto (fun i => (tau (rho i) + b) * F.S.scalar (-tau (rho i)) (q (rho i))) atTop (𝓝 1) ∧
          ∃ B : Set P.M, IsCompact B ∧ U ⊆ interior B ∧
            ∀ᶠ i in atTop, B ⊆ Phi.source i ∧
              ∃ cap' : LocalCap F.S Neck.ancientTimeInterval (2 * alpha) (q (rho i)) (-tau (rho i)) (Phi.map i '' U),
                cap'.core.carrier = Phi.map i '' cap.core.carrier ∧
                cap'.tube = Phi.map i '' cap.tube ∧
                cap'.tubeMap = cap.tubeMap.trans (Phi.partialDiffeomorph i) ∧
                cap'.chain.count = 1 ∧
                (∀ j, cap'.chain.centers j = Phi.map i (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (p.1, L))) ∧
                  (∀ z : Neck.Cylinder, (cap'.chain.necks j).map z = Phi.map i (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (z.1, z.2 + L)))) ∧
                  cap'.chain.lo j = 0 ∧ cap'.chain.hi j = 1) ∧
                (∀ y ∈ cap'.tube, 10000 / Real.sqrt (F.S.scalar (-tau (rho i)) (q (rho i))) ≤
                  Neck.metricDistance (F.S.metric (-tau (rho i))) (q (rho i)) y) ∧
                ∃ Ks : CanonicalWitness F.S Neck.ancientTimeInterval (2 * alpha) (2 * max r 2) Csource (q (rho i)) (-tau (rho i)),
                  Ks.domain.carrier = Phi.map i '' U ∧ Ks.radius = Real.sqrt (tau (rho i) + b) * rsource ∧
                  (∃ cap'' depth, Ks.alternative = CanonicalAlternative.cap cap'' depth ∧ HEq cap'' cap') ∧
                  IsConnected (Phi.map i '' U)ᶜ ∧ IsCompact (closure (Phi.map i '' U)ᶜ) ∧
                  Nonempty (SmoothSideClosure (Phi.map i '' U)ᶜ (frontier (Phi.map i '' U))) ∧
                  range (fun z : Sphere 2 => Phi.map i (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (z, L + 1)))) =
                    frontier (Phi.map i '' U) ∧
                  Manifold.IsSmoothEmbedding Neck.SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞
                    (fun z : Sphere 2 => Phi.map i (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (z, L + 1)))) := by
  let _ : ConnectedSpace F.M := hF.connected
  obtain ⟨p, hpbase, L, r, C, rsource, Csource, hL, hpL, hr, hC, hrs, hrsC, hCs,
      cap, hcore, htube, hmap, hcount, hchain, hfar, hK, hlim, B, hBc, hUB, hcaps⟩ :=
    exists_diagonal_basepoint_canonical_transport F hF tau htau q Phi Sm hSm hcomplete
      d hmetric b hsigma hcompare ha hsmall
  refine ⟨p, hpbase, L, r, C, rsource, Csource, hL, hpL, hr, hC, hrs, hrsC, hCs,
    cap, hcore, htube, hmap, hcount, hchain, hfar, hK, hlim, B, hBc, hUB, ?_⟩
  filter_upwards [hcaps] with i hci
  obtain ⟨hBi, cap', hcore', htube', hmap', hcount', hchain', hdepth', Ks, hKs, hrad, hcap⟩ := hci
  have hboundary (z : Sphere 2) : cap'.tubeMap (z, 1) =
      Phi.map i (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (z, L + 1))) := by
    rw [hmap']
    change Phi.map i (cap.tubeMap (z, 1)) = _
    rw [hmap (z, 1)]
  have hrange : range (fun z : Sphere 2 => Phi.map i (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (z, L + 1)))) =
      frontier (Phi.map i '' (d '' (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-(L + 1)) (L + 1))))) := by
    simpa only [hboundary] using cap'.range_outer_boundary_eq
  have hemb : Manifold.IsSmoothEmbedding Neck.SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞
      (fun z : Sphere 2 => Phi.map i (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (z, L + 1)))) := by
    simpa only [hboundary] using cap'.outer_boundary_isSmoothEmbedding
  have hexterior := cap'.complementary_region
  exact ⟨hBi, cap', hcore', htube', hmap', hcount', hchain', hdepth', Ks, hKs, hrad, hcap,
    hexterior.2.1, hexterior.2.2.1, cap'.nonempty_smoothSideClosure_compl, hrange, hemb⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end

section

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel
open KappaSolutions
open DifferentialGeometry.Topology.SphereSeparation

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

theorem exists_diagonal_basepoint_canonical_transport_with_exterior_ball
    (F : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) [CompactSpace F.M]
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {rho : ℕ → ℕ}
    (Phi : Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps (backwardSliceSequence F tau htau q) P rho)
    (Sm : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M)) (hSm : IsSolutionOn Sm Neck.ancientTimeInterval)
    [PreconnectedSpace P.M] (hcomplete : RiemannianMetricComplete (Sm.metric 0))
    (d : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient ≃ₘ⟮Neck.CylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ P.M)
    (hmetric : ∀ t : ℝ, ∀ ht : t ≤ 0,
      localPullMetric (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (Sm.metric t) d) DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap
        DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_isLocalDiffeomorph =
          Metric.Cylinder.scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num)))
    (b : ℝ) (hsigma : ∀ i, 0 < tau (rho i) + b)
    (hcompare : ∀ K : Set P.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ delta : ℝ, 0 < delta → ∀ᶠ i in atTop,
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn Sm.metric
          (fun s => scaleMetric (tau (rho i) + b)⁻¹ (inv_pos.mpr (hsigma i))
            (F.S.metric (-tau (rho i) + (tau (rho i) + b) * s)))
          (Phi.map i) K (Icc (-A) 0) order delta))
    {alpha : ℝ} (ha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11) :
    ∃ p : Neck.Cylinder, d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap p) = P.basepoint ∧
      ∃ L r C rsource Csource : ℝ, (Neck.neckModelTolerance alpha)⁻¹ < L ∧ |p.2| < L ∧ 1 ≤ r ∧ 1 ≤ C ∧ 1 < rsource ∧ rsource ≤ max r 2 ∧ 1 ≤ Csource ∧
        let U := d '' (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-(L + 1)) (L + 1)))
        ∃ cap : LocalCap Sm Neck.ancientTimeInterval (Neck.neckModelTolerance alpha) (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap p)) 0 U,
          cap.core.carrier = d '' (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-L) L)) ∧
          cap.tube = d '' (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc L (L + 1))) ∧
          (∀ z : Neck.Cylinder, cap.tubeMap z = d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (z.1, L + z.2))) ∧
          cap.chain.count = 1 ∧
          (∀ j, cap.chain.centers j = d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (p.1, L)) ∧
            (∀ z : Neck.Cylinder, (cap.chain.necks j).map z = d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (z.1, z.2 + L))) ∧
            cap.chain.lo j = 0 ∧ cap.chain.hi j = 1) ∧
          (∀ y ∈ cap.tube, 40000 < Neck.metricDistance (Sm.metric 0) P.basepoint y) ∧
          (∃ K : CanonicalWitness Sm Neck.ancientTimeInterval (Neck.neckModelTolerance alpha) r C (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap p)) 0,
            K.domain.carrier = U ∧ K.radius = r ∧
            ∃ cap' depth, K.alternative = CanonicalAlternative.cap cap' depth ∧ HEq cap' cap) ∧
          Tendsto (fun i => (tau (rho i) + b) * F.S.scalar (-tau (rho i)) (q (rho i))) atTop (𝓝 1) ∧
          ∃ B : Set P.M, IsCompact B ∧ U ⊆ interior B ∧
            ∀ᶠ i in atTop, B ⊆ Phi.source i ∧
              ∃ cap' : LocalCap F.S Neck.ancientTimeInterval (2 * alpha) (q (rho i)) (-tau (rho i)) (Phi.map i '' U),
                cap'.core.carrier = Phi.map i '' cap.core.carrier ∧
                cap'.tube = Phi.map i '' cap.tube ∧
                cap'.tubeMap = cap.tubeMap.trans (Phi.partialDiffeomorph i) ∧
                cap'.chain.count = 1 ∧
                (∀ j, cap'.chain.centers j = Phi.map i (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (p.1, L))) ∧
                  (∀ z : Neck.Cylinder, (cap'.chain.necks j).map z = Phi.map i (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (z.1, z.2 + L)))) ∧
                  cap'.chain.lo j = 0 ∧ cap'.chain.hi j = 1) ∧
                (∀ y ∈ cap'.tube, 10000 / Real.sqrt (F.S.scalar (-tau (rho i)) (q (rho i))) ≤
                  Neck.metricDistance (F.S.metric (-tau (rho i))) (q (rho i)) y) ∧
                ∃ Ks : CanonicalWitness F.S Neck.ancientTimeInterval (2 * alpha) (2 * max r 2) Csource (q (rho i)) (-tau (rho i)),
                  Ks.domain.carrier = Phi.map i '' U ∧ Ks.radius = Real.sqrt (tau (rho i) + b) * rsource ∧
                  (∃ cap'' depth, Ks.alternative = CanonicalAlternative.cap cap'' depth ∧ HEq cap'' cap') ∧
                  IsConnected (Phi.map i '' U)ᶜ ∧ IsCompact (closure (Phi.map i '' U)ᶜ) ∧
                  Nonempty (SmoothSideClosure (Phi.map i '' U)ᶜ (frontier (Phi.map i '' U))) ∧
                  range (fun z : Sphere 2 => Phi.map i (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (z, L + 1)))) =
                    frontier (Phi.map i '' U) ∧
                  Manifold.IsSmoothEmbedding Neck.SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞
                    (fun z : Sphere 2 => Phi.map i (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (z, L + 1)))) ∧
                  ∃ G : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ThreeSpace F.M ∞,
                    Metric.closedBall (0 : ThreeSpace) 1 ⊆ G.source ∧
                    G '' Metric.ball (0 : ThreeSpace) 1 = (Phi.map i '' U)ᶜ ∧
                    G '' Metric.closedBall (0 : ThreeSpace) 1 = closure (Phi.map i '' U)ᶜ ∧
                    G '' Metric.sphere (0 : ThreeSpace) 1 = frontier (Phi.map i '' U) := by
  obtain ⟨p, hpbase, L, r, C, rsource, Csource, hL, hpL, hr, hC, hrs, hrsC, hCs,
      cap, hcore, htube, hmap, hcount, hchain, hfar, hK, hlim, B, hBc, hUB, hcaps⟩ :=
    exists_diagonal_basepoint_canonical_transport_with_compact_exterior F hF tau htau q Phi Sm hSm hcomplete
      d hmetric b hsigma hcompare ha hsmall
  refine ⟨p, hpbase, L, r, C, rsource, Csource, hL, hpL, hr, hC, hrs, hrsC, hCs,
    cap, hcore, htube, hmap, hcount, hchain, hfar, hK, hlim, B, hBc, hUB, ?_⟩
  filter_upwards [hcaps] with i hci
  obtain ⟨hBi, cap', hcore', htube', hmap', hcount', hchain', hdepth', Ks, hKs, hrad, hcap,
    hextconn, hextcompact, hsmooth, hboundary, hemb⟩ := hci
  have hsource : d '' (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-(L + 1)) (L + 1))) ⊆
      (Phi.partialDiffeomorph i).source := hUB.trans (interior_subset.trans hBi)
  have hL1 : 0 ≤ L + 1 := by
    have hpos := (inv_pos.mpr (Neck.neckModelTolerance_pos ha)).trans hL
    linarith
  obtain ⟨rp, hrp, _hrpmap, _hrange, hrpU⟩ := DifferentialGeometry.Geometry.Metric.RicciSoliton.exists_projective_slice_diagonal_image
    d (Phi.partialDiffeomorph i) hL1 hsource
  have hball := cap'.exists_exterior_ball_of_compact_ancientKappa_of_projective_slice F hF rp hrp hrpU
  exact ⟨hBi, cap', hcore', htube', hmap', hcount', hchain', hdepth', Ks, hKs, hrad, hcap,
    hextconn, hextcompact, hsmooth, hboundary, hemb, hball⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end

section

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel
open KappaSolutions
open DifferentialGeometry.Topology.SphereSeparation

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

theorem exists_diagonal_basepoint_canonical_transport_with_projective_presentation
    (F : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) [CompactSpace F.M]
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {rho : ℕ → ℕ}
    (Phi : Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps (backwardSliceSequence F tau htau q) P rho)
    (Sm : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M)) (hSm : IsSolutionOn Sm Neck.ancientTimeInterval)
    [PreconnectedSpace P.M] (hcomplete : RiemannianMetricComplete (Sm.metric 0))
    (d : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient ≃ₘ⟮Neck.CylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ P.M)
    (hmetric : ∀ t : ℝ, ∀ ht : t ≤ 0,
      localPullMetric (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (Sm.metric t) d) DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap
        DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_isLocalDiffeomorph =
          Metric.Cylinder.scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num)))
    (b : ℝ) (hsigma : ∀ i, 0 < tau (rho i) + b)
    (hcompare : ∀ K : Set P.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ delta : ℝ, 0 < delta → ∀ᶠ i in atTop,
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn Sm.metric
          (fun s => scaleMetric (tau (rho i) + b)⁻¹ (inv_pos.mpr (hsigma i))
            (F.S.metric (-tau (rho i) + (tau (rho i) + b) * s)))
          (Phi.map i) K (Icc (-A) 0) order delta))
    {alpha : ℝ} (ha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11) :
    ∃ p : Neck.Cylinder, d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap p) = P.basepoint ∧
      ∃ L r C rsource Csource : ℝ, (Neck.neckModelTolerance alpha)⁻¹ < L ∧ |p.2| < L ∧ 1 ≤ r ∧ 1 ≤ C ∧ 1 < rsource ∧ rsource ≤ max r 2 ∧ 1 ≤ Csource ∧
        let U := d '' (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-(L + 1)) (L + 1)))
        ∃ cap : LocalCap Sm Neck.ancientTimeInterval (Neck.neckModelTolerance alpha) (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap p)) 0 U,
          cap.core.carrier = d '' (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-L) L)) ∧
          cap.tube = d '' (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc L (L + 1))) ∧
          (∀ z : Neck.Cylinder, cap.tubeMap z = d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (z.1, L + z.2))) ∧
          cap.chain.count = 1 ∧
          (∀ j, cap.chain.centers j = d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (p.1, L)) ∧
            (∀ z : Neck.Cylinder, (cap.chain.necks j).map z = d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (z.1, z.2 + L))) ∧
            cap.chain.lo j = 0 ∧ cap.chain.hi j = 1) ∧
          (∀ y ∈ cap.tube, 40000 < Neck.metricDistance (Sm.metric 0) P.basepoint y) ∧
          (∃ K : CanonicalWitness Sm Neck.ancientTimeInterval (Neck.neckModelTolerance alpha) r C (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap p)) 0,
            K.domain.carrier = U ∧ K.radius = r ∧
            ∃ cap' depth, K.alternative = CanonicalAlternative.cap cap' depth ∧ HEq cap' cap) ∧
          Tendsto (fun i => (tau (rho i) + b) * F.S.scalar (-tau (rho i)) (q (rho i))) atTop (𝓝 1) ∧
          ∃ B : Set P.M, IsCompact B ∧ U ⊆ interior B ∧
            ∀ᶠ i in atTop, B ⊆ Phi.source i ∧
              ∃ cap' : LocalCap F.S Neck.ancientTimeInterval (2 * alpha) (q (rho i)) (-tau (rho i)) (Phi.map i '' U),
                cap'.core.carrier = Phi.map i '' cap.core.carrier ∧
                cap'.tube = Phi.map i '' cap.tube ∧
                cap'.tubeMap = cap.tubeMap.trans (Phi.partialDiffeomorph i) ∧
                cap'.chain.count = 1 ∧
                (∀ j, cap'.chain.centers j = Phi.map i (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (p.1, L))) ∧
                  (∀ z : Neck.Cylinder, (cap'.chain.necks j).map z = Phi.map i (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (z.1, z.2 + L)))) ∧
                  cap'.chain.lo j = 0 ∧ cap'.chain.hi j = 1) ∧
                (∀ y ∈ cap'.tube, 10000 / Real.sqrt (F.S.scalar (-tau (rho i)) (q (rho i))) ≤
                  Neck.metricDistance (F.S.metric (-tau (rho i))) (q (rho i)) y) ∧
                ∃ Ks : CanonicalWitness F.S Neck.ancientTimeInterval (2 * alpha) (2 * max r 2) Csource (q (rho i)) (-tau (rho i)),
                  Ks.domain.carrier = Phi.map i '' U ∧ Ks.radius = Real.sqrt (tau (rho i) + b) * rsource ∧
                  (∃ cap'' depth, Ks.alternative = CanonicalAlternative.cap cap'' depth ∧ HEq cap'' cap') ∧
                  IsConnected (Phi.map i '' U)ᶜ ∧ IsCompact (closure (Phi.map i '' U)ᶜ) ∧
                  Nonempty (SmoothSideClosure (Phi.map i '' U)ᶜ (frontier (Phi.map i '' U))) ∧
                  range (fun z : Sphere 2 => Phi.map i (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (z, L + 1)))) =
                    frontier (Phi.map i '' U) ∧
                  Manifold.IsSmoothEmbedding Neck.SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞
                    (fun z : Sphere 2 => Phi.map i (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (z, L + 1)))) ∧
                  ∃ G : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ThreeSpace F.M ∞,
                    Metric.closedBall (0 : ThreeSpace) 1 ⊆ G.source ∧
                    G '' Metric.ball (0 : ThreeSpace) 1 = (Phi.map i '' U)ᶜ ∧
                    G '' Metric.closedBall (0 : ThreeSpace) 1 = closure (Phi.map i '' U)ᶜ ∧
                    G '' Metric.sphere (0 : ThreeSpace) 1 = frontier (Phi.map i '' U) ∧
                    ∃ e : RealProjectiveThreeSpace ≃ₘ⟮DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ F.M,
                      (∀ z : Neck.Cylinder, z ∈ univ ×ˢ Icc (-(L + 1)) (L + 1) →
                        e (Geometry.cylinderDiagonalQuotientDiffeomorph (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap z)).val =
                          Phi.map i (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap z))) ∧
                      (∀ z : Neck.Cylinder, z.2 ∈ Icc (0 : ℝ) 1 →
                        e (Geometry.cylinderDiagonalQuotientDiffeomorph
                          (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (z.1, L + z.2))).val = cap'.tubeMap z) ∧
                      ∃ pr : DifferentialGeometry.Topology.ThreeManifold.ProjectivePresentation F.M,
                        (∀ a : Sphere 3, pr.quotient a = e (realProjectiveSpaceQuotientMap a)) ∧
                        ∃ D : ThreeSpace ≃ₘ⟮DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ ThreeSpace,
                          D '' Metric.closedBall (0 : ThreeSpace) 1 = Metric.closedBall (0 : ThreeSpace) 1 ∧
                          (∀ z ∈ Metric.closedBall (0 : ThreeSpace) 1,
                            e (realProjectiveThreeAffineBallMap (L + 1) z) = G (D z)) := by
  obtain ⟨p, hpbase, L, r, C, rsource, Csource, hL, hpL, hr, hC, hrs, hrsC, hCs,
      cap, hcore, htube, hmap, hcount, hchain, hfar, hK, hlim, B, hBc, hUB, hcaps⟩ :=
    exists_diagonal_basepoint_canonical_transport_with_exterior_ball F hF tau htau q Phi Sm hSm hcomplete
      d hmetric b hsigma hcompare ha hsmall
  refine ⟨p, hpbase, L, r, C, rsource, Csource, hL, hpL, hr, hC, hrs, hrsC, hCs,
    cap, hcore, htube, hmap, hcount, hchain, hfar, hK, hlim, B, hBc, hUB, ?_⟩
  filter_upwards [hcaps] with i hci
  obtain ⟨hBi, cap', hcore', htube', hmap', hcount', hchain', hdepth', Ks, hKs, hrad, hcap,
    hextconn, hextcompact, hsmooth, hboundary, hemb, G, hG, hGo, hGc, hGs⟩ := hci
  have hsource : d '' (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-(L + 1)) (L + 1))) ⊆
      (Phi.partialDiffeomorph i).source := hUB.trans (interior_subset.trans hBi)
  have hL0 : 0 ≤ L := (abs_nonneg p.2).trans hpL.le
  have hL1 : 0 < L + 1 := add_pos_of_nonneg_of_pos hL0 zero_lt_one
  obtain ⟨e, heSlab, pr, hpr, D, hD, heG⟩ := DifferentialGeometry.Topology.ThreeManifold.exists_projectivePresentation_of_diagonal_slab_and_exterior_ball
    d (Phi.partialDiffeomorph i) hL1 hsource G hG hGo
  have htransport (z : Neck.Cylinder) :
      cap'.tubeMap z = Phi.map i (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (z.1, L + z.2))) := by
    rw [hmap']
    change Phi.map i (cap.tubeMap z) = _
    exact congrArg (Phi.map i) (hmap z)
  have heTube (z : Neck.Cylinder) (hz : z.2 ∈ Icc (0 : ℝ) 1) :
      e (Geometry.cylinderDiagonalQuotientDiffeomorph
        (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (z.1, L + z.2))).val = cap'.tubeMap z := by
    have hzSlab : (z.1, L + z.2) ∈ univ ×ˢ Icc (-(L + 1)) (L + 1) :=
      ⟨mem_univ _, (neg_nonpos.mpr hL1.le).trans (add_nonneg hL0 hz.1),
        add_le_add (le_refl L) hz.2⟩
    exact (heSlab (z.1, L + z.2) hzSlab).trans (htransport z).symm
  exact ⟨hBi, cap', hcore', htube', hmap', hcount', hchain', hdepth', Ks, hKs, hrad, hcap,
    hextconn, hextcompact, hsmooth, hboundary, hemb, G, hG, hGo, hGc, hGs, e, heSlab, heTube,
    pr, hpr, D, hD, (by simpa only [realProjectiveThreeAffineBall_apply] using heG)⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end
