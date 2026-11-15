module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.StrongNeckModel
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.StrongNeckSides
public import DifferentialGeometry.Geometry.Neck.SpatialNeckOutwardSubsequence

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature (RealTimeInterval)
open DifferentialGeometry.Geometry.Riemannian (IsMetricNorm)
open DifferentialGeometry.RicciFlow.Surgery.Topology (ThreeSpace)
open DifferentialGeometry.Topology.SphereSeparation (axialZero)
open KappaSolutions (SpatialNeckSphere SpatialNeckWitness SpatialNeckSideData StrongNeckWitness
  spatialNeckBuffer spatialNeckCentralDomain spatialNeckControlEpsilon)

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type u} [MetricSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun q : M => TangentSpace Topology.Manifold.ThreeSpaceModel q)]
  [IsRiemannianManifold Topology.Manifold.ThreeSpaceModel M]
  {D : RealTimeInterval} {S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) D}
  {h : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M}
  {marks : ℕ → SpatialNeckSphere} {centers : ℕ → M} {eps eta t : ℝ}

theorem exists_strongNeck_compactSide_contains_compact_of_disjoint_escaping_family
    (spatial : ∀ i : ℕ, SpatialNeckWitness h (marks i) (centers i) eta)
    (sides : ∀ i : ℕ, SpatialNeckSideData (spatial i))
    (strong : ∀ i : ℕ, StrongNeckWitness S (marks i) (centers i) t eps)
    (hsphere : ∀ i : ℕ,
      (strong i).embedding '' spatialNeckCentralDomain eps = (spatial i).centralSphere)
    (hEnorm : IsMetricNorm (I := Topology.Manifold.ThreeSpaceModel) h)
    (heta : eta ≤ spatialNeckControlEpsilon) (heps : eps < 1 / 11)
    (hsec : DifferentialGeometry.Geometry.HasNonnegativeSectionalCurvature (I := Topology.Manifold.ThreeSpaceModel) h)
    {c : ℝ≥0 → M} (hc : Isometry c)
    (hcores : Pairwise (fun i j : ℕ => Disjoint (spatial i).core (spatial j).core))
    (hescape : Tendsto centers atTop (cocompact M))
    (ψ : Diffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel M ThreeSpace ∞) (K : Set M) (hK : IsCompact K) :
    ∃ (i : ℕ) (nk : StrongNeck S eps (centers i) t),
      K ⊆ (nk.bicollarSides ψ (axialZero (inv_pos.mpr nk.eps_pos))).compactSide ∧
      nk.map.source = spatialNeckBuffer eps ∧
      nk.map.target = range (strong i).embedding ∧
      nk.center = marks i ∧
      (∀ z : spatialNeckBuffer eps, nk.map z.val = (strong i).embedding z) ∧
      nk.map '' (univ ×ˢ ({0} : Set ℝ)) = (spatial i).centralSphere := by
  let _ : IsContinuousRiemannianBundle ThreeSpace (fun q : M => TangentSpace Topology.Manifold.ThreeSpaceModel q) :=
    hEnorm.isContinuousRiemannianBundle
  obtain ⟨phi, _, _, hexhaust⟩ :=
    Geometry.Neck.exists_outward_spatialNeck_exhaustion spatial sides
      hEnorm heta hsec hc hcores hescape
  obtain ⟨n, hn⟩ := (hexhaust K hK).exists
  obtain ⟨nk, hsource, htarget, hcenter, hmap, hcentral⟩ :=
    (strong (phi n)).exists_strongNeck heps
  have hsphereNk : nk.map '' (univ ×ˢ ({0} : Set ℝ)) =
      (spatial (phi n)).centralSphere := hcentral.trans (hsphere (phi n))
  have hside :=
    (nk.bicollar_zero_sides_eq_of_centralSphere_eq ψ (sides (phi n)) hsphereNk).1
  refine ⟨phi n, nk, ?_, hsource, htarget, hcenter, hmap, hsphereNk⟩
  rw [hside]
  exact hn

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
