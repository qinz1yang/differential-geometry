module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BackwardDiagonalChain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SelectedBackwardNecks
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.ShrinkerMass

@[expose] public section

section
set_option autoImplicit false

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Surgery.Topology (ThreeSpace)
open DifferentialGeometry.Geometry.Metric.RicciSoliton

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_poleEndpoint_strongNecks_or_quotient_tube_chains_of_not_round
    (F : PointedFlowData.{u, 0, 0} Topology.Manifold.ThreeSpaceModel ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F)
    (hnotround : ¬ IsShrinkingSphericalSpaceFormFlow F) (p : F.M)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (hescape : Tendsto tau atTop atTop) :
    ∃ (b : ℝ) (_ : b < 0) (hbmem : b ∈ ancientTimeInterval.carrier)
      (q : ℕ → F.M) (N : ℕ) (hsigma : ∀ i, 0 < tau (i + N) + b)
      (P : PointedRiemannianManifold.{u, 0, 0} Topology.Manifold.ThreeSpaceModel) (phi : ℕ → ℕ)
      (Phi : PointedCGHMaps
        (poleEndpointRescaledFlowSeq F hF.carrier_eq hF.regular_eq b hbmem
          (fun i => tau (i + N)) (fun i => q (i + N)) hsigma) P phi)
      (R : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel P.M) (bf : BumpFamily Phi)
      (hsrc : SourceIsSigmaCompact Phi) (htgt : TargetIsSigmaCompact Phi)
      (co : HalfLineMetricConvergenceData Phi R bf hsrc htgt),
      StrictMono phi ∧ R = P.metric ∧ RiemannianMetricComplete R ∧ ConnectedSpace P.M ∧
      (∀ s : ℝ, s ≤ 0 →
        MetricComplete ({ P with metric := co.gInf s } : PointedRiemannianManifold Topology.Manifold.ThreeSpaceModel)) ∧
      IsSolutionOn ({ base := { metric := co.gInf } } :
        SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := P.M) ancientTimeInterval) ∧
      (∃ f : C^∞⟮Topology.Manifold.ThreeSpaceModel, P.M; ℝ⟯, gradientRicciSoliton (co.gInf 0) f 1 ∧
        IsHamiltonNormalizedPotential (co.gInf 0) f ∧
        normalizedShrinkerMass (co.gInf 0) f = asymptoticReducedVolume F.S b p ∧
        normalizedShrinkerMass (co.gInf 0) f < 1 ∧
        NoncompactSpace P.M ∧
        NoncompactShrinkerIsometryModels
          ({ P with metric := co.gInf 0 } : PointedRiemannianManifold Topology.Manifold.ThreeSpaceModel) (co.gInf 0) f ∧
        ((∃ d : SpatialNeckCylinder ≃ₘ⟮SpatialNeckCylinderModel, Topology.Manifold.ThreeSpaceModel⟯ P.M,
      (∀ t : ℝ, ∀ ht : t ≤ 0, Diffeomorph.pullbackMetricCross (co.gInf t) d =
        Metric.Cylinder.scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num))) ∧
      (∀ x : SpatialNeckCylinder, f (d x) = 1 + x.2 ^ 2 / 4) ∧
      let z := d.symm P.basepoint
      let e := (Metric.Cylinder.cylinderLineTranslation z.2).trans d
      e (z.1, 0) = P.basepoint ∧
        (∀ y : SpatialNeckCylinder, e y = d (y.1, y.2 + z.2)) ∧
        (∀ y : SpatialNeckCylinder, f (e y) = 1 + (y.2 + z.2) ^ 2 / 4) ∧
        ∀ eps : ℝ, 0 < eps → eps < 1 / 11 → ∀ᶠ i in atTop,
          ∃ nk : StrongNeck F.S eps (q (phi (co.φ i) + N)) (-tau (phi (co.φ i) + N)),
            nk.map.source = spatialNeckBuffer eps ∧
            nk.map.target = (Phi.map (co.φ i) ∘ e) '' (spatialNeckBuffer eps : Set SpatialNeckCylinder) ∧
            nk.center = z.1 ∧
            (∀ y : spatialNeckBuffer eps, nk.map y.val = Phi.map (co.φ i) (e (y : SpatialNeckCylinder))) ∧
            nk.map '' (univ ×ˢ ({0} : Set ℝ)) =
              (Phi.map (co.φ i) ∘ e) '' (univ ×ˢ ({0} : Set ℝ))) ∨
    (∃ d : (DifferentialGeometry.RealProjectivePlane × ℝ) ≃ₘ⟮SpatialNeckCylinderModel, Topology.Manifold.ThreeSpaceModel⟯ P.M,
      (∀ t : ℝ, ∀ ht : t ≤ 0,
        localPullMetric (Diffeomorph.pullbackMetricCross (co.gInf t)
          (cylinderAntipodalQuotientDiffeomorph.trans d)) cylinderAntipodalQuotientMap
          cylinderAntipodalQuotientMap_isLocalDiffeomorph =
            Metric.Cylinder.scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num))) ∧
      ∀ x : DifferentialGeometry.RealProjectivePlane × ℝ, f (d x) = 1 + x.2 ^ 2 / 4) ∨
    (∃ d : DifferentialGeometry.Geometry.CylinderDiagonalQuotient ≃ₘ⟮SpatialNeckCylinderModel, Topology.Manifold.ThreeSpaceModel⟯ P.M,
      (∀ t : ℝ, ∀ ht : t ≤ 0,
        localPullMetric (Diffeomorph.pullbackMetricCross (co.gInf t) d) cylinderDiagonalQuotientMap
          cylinderDiagonalQuotientMap_isLocalDiffeomorph =
            Metric.Cylinder.scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num))) ∧
      (∀ x : DifferentialGeometry.Geometry.CylinderDiagonalQuotient,
        f (d x) = cylinderDiagonalQuotientPotential x) ∧
      ∀ alpha : ℝ, 0 < alpha → 2 * alpha < 1 / 11 → ∀ y : Surgery.Topology.Sphere 2,
        ∀ L R : ℝ, (Neck.neckModelTolerance alpha)⁻¹ < L → L < R → R - L < (2 * alpha)⁻¹ →
        ∃ nk : StrongNeck (co.pointedFlow Phi rfl Subset.rfl).S (Neck.neckModelTolerance alpha)
            (d (cylinderDiagonalQuotientMap (y, L))) 0,
          nk.map.source = univ ×ˢ Ioi (-L) ∧
          (∀ z : Neck.Cylinder, nk.map z = d (cylinderDiagonalQuotientMap (z.1, z.2 + L))) ∧
          ∀ᶠ i in atTop, ∃ ns : StrongNeck F.S (2 * alpha)
              (Phi.map (co.φ i) (d (cylinderDiagonalQuotientMap (y, L)))) (-tau (phi (co.φ i) + N)),
            ns.map = nk.map.trans (Phi.partialDiffeomorph (co.φ i)) ∧
            univ ×ˢ Icc (0 : ℝ) (R - L) ⊆ ns.map.source ∧
            ∃ chain : OrderedNeckChain F.S (2 * alpha) (-tau (phi (co.φ i) + N))
                (Phi.map (co.φ i) '' (d '' (cylinderDiagonalQuotientMap '' (univ ×ˢ Icc L R)))),
              chain.count = 1 ∧ ∀ j, chain.centers j = Phi.map (co.φ i) (d (cylinderDiagonalQuotientMap (y, L))) ∧
                (chain.necks j).map = ns.map ∧
                chain.lo j = 0 ∧ chain.hi j = R - L))) ∧
      (∀ y : P.M, 0 < metricScalarAt (co.gInf 0) y) ∧
      IsAncientKappaSolution kappa (co.pointedFlow Phi rfl Subset.rfl) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ x : P.M, ∀ v w : TangentSpace Topology.Manifold.ThreeSpaceModel x,
        (co.gInf t).inner x v w = (co.gInf 0).inner x v w -
          2 * t * ricciTensor (co.gInf 0) x v w) ∧
      (∀ a c : ℝ, a ≤ c → c ≤ 0 → ∀ K : Set P.M, IsCompact K →
        ∀ order : ℕ, ∀ eps : ℝ, 0 < eps → ∀ᶠ i in atTop,
          Nonempty (Metric.Comparison.MetricComparisonOn co.gInf
            (fun s => scaleMetric (tau (phi (co.φ i) + N) + b)⁻¹
              (inv_pos.mpr (hsigma (phi (co.φ i))))
              (F.S.base.metric (-tau (phi (co.φ i) + N) +
                (tau (phi (co.φ i) + N) + b) * s)))
            (Phi.map (co.φ i)) K (Icc a c) order eps)) ∧
      (∀ K : Set P.M, IsCompact K → ∀ order : ℕ, ∀ eps : ℝ, 0 < eps → ∀ᶠ i in atTop,
        Nonempty (Metric.Comparison.MetricComparisonOn (fun theta => co.gInf (1 - theta))
          (backwardScaledMetric F.S (tau (phi (co.φ i) + N)) (htau (phi (co.φ i) + N)))
          (Phi.map (co.φ i)) K (Icc (1 : ℝ) 3) order eps)) ∧
      ∃ Psi : PointedRiemannianConvergenceMaps (backwardSliceSequence F tau htau q)
          ({ P with metric := co.gInf 0 } : PointedRiemannianManifold Topology.Manifold.ThreeSpaceModel)
          (fun i => phi (co.φ i) + N),
        (∀ i, Psi.partialDiffeomorph i = Phi.partialDiffeomorph (co.φ i)) ∧
        ∃ C : MetricConvergenceData Psi,
          (∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Psi i) ∧
          (∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric) := by
  obtain ⟨b, hb, hbmem, hdata⟩ :=
    exists_poleEndpoint_strongNecks_or_quotient_models_of_not_round F hF hnotround p tau htau hescape
  refine ⟨b, hb, hbmem, ?_⟩
  obtain ⟨q, N, hsigma, hdata⟩ := hdata
  refine ⟨q, N, hsigma, ?_⟩
  obtain ⟨P, phi, Phi, hdata⟩ := hdata
  refine ⟨P, phi, Phi, ?_⟩
  obtain ⟨R, bf, hsrc, htgt, co, hdata⟩ := hdata
  refine ⟨R, bf, hsrc, htgt, co, ?_⟩
  obtain ⟨hphi, hRP, hR, hconn, hcomplete, hsolution, hf, hrest⟩ := hdata
  refine ⟨hphi, hRP, hR, hconn, hcomplete, hsolution, ?_, hrest⟩
  obtain ⟨f, hsol, hnormal, hmass, hmasslt, hnoncompact, hmodels, hcases⟩ := hf
  refine ⟨f, hsol, hnormal, hmass, hmasslt, hnoncompact, hmodels, ?_⟩
  rcases hcases with hunquotiented | hantipodal | ⟨d, hd, hf⟩
  · exact Or.inl hunquotiented
  · exact Or.inr (Or.inl hantipodal)
  · refine Or.inr (Or.inr ⟨d, hd, hf, ?_⟩)
    obtain ⟨hscalar, hG, hflow, hcomparison, hback, Psi, hPsi, C, hC, href⟩ := hrest
    have hmapeq (i : ℕ) : Psi.map i = Phi.map (co.φ i) := by
      funext y
      exact congrArg (fun e => e y) (hPsi i)
    have hcompPsi : ∀ K : Set P.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
        ∀ delta : ℝ, 0 < delta → ∀ᶠ i in atTop,
          Nonempty (Metric.Comparison.MetricComparisonOn co.gInf
            (fun s => scaleMetric (tau (phi (co.φ i) + N) + b)⁻¹
              (inv_pos.mpr (hsigma (phi (co.φ i))))
              (F.S.base.metric (-tau (phi (co.φ i) + N) + (tau (phi (co.φ i) + N) + b) * s)))
            (Psi.map i) K (Icc (-A) 0) order delta) := by
      intro K hK A hA order delta hdelta
      simpa only [hmapeq] using
        hcomparison (-A) 0 (neg_nonpos.mpr hA.le) le_rfl K hK order delta hdelta
    intro alpha ha hsmall y L R hL hLR hwidth
    have hh := exists_diagonal_tube_chain_of_backward_comparisons F tau htau q Psi
      (co.pointedFlow Phi rfl Subset.rfl).S hsolution d hd b
      (fun i => hsigma (phi (co.φ i))) hcompPsi ha hsmall y L R hL hLR hwidth
    obtain ⟨nk, hsource, hmap, hchains⟩ := hh
    refine ⟨nk, hsource, hmap, ?_⟩
    filter_upwards [hchains] with i hi
    have hm := hmapeq i
    rw [hm] at hi
    obtain ⟨ns, hns, hinside, chain, hcount, hchain⟩ := hi
    refine ⟨ns, ?_, hinside, chain, hcount, hchain⟩
    exact hns.trans (congrArg (fun e => nk.map.trans e) (hPsi i))

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end
