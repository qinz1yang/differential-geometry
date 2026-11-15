module

public import Batteries.Tactic.OpenPrivate
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalProperEnd
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Neck.SmoothSavedEnd
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Neck.SmoothSavedEnd

@[expose] public section

noncomputable section
open Set Manifold
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u v

open DifferentialGeometry.Geometry.Neck (exists_smooth_saved_end_charts)

theorem exists_spatial_neck_smooth_saved_end_decomposition_of_canonical_witnesses_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [PreconnectedSpace M] [NoncompactSpace M]
          [SigmaCompactSpace M] (D : Geometry.Curvature.RealTimeInterval)
          (S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) D) (C1 C2 t : ℝ) (W : Set M),
          IsCompact W → closure (interior W) = W → IsPreconnected (interior W) →
          ∀ (ι : Type v) [Finite ι] (point : ι → M) (neck : ∀ i, Geometry.Neck.SpatialNeck (S.base.metric t) eps (point i))
          (level : ι → ℝ), (∀ i, |level i| ≤ 4) →
          Pairwise (fun i j => Disjoint (range (fun q => (neck i).map (q, level i)))
            (range (fun q => (neck j).map (q, level j)))) →
          frontier W = ⋃ i, range (fun q => (neck i).map (q, level i)) →
          ∀ anchor ∈ W,
          (∀ x : M, x ∉ interior W → Nonempty (CanonicalWitness S eps C1 C2 x t)) →
          (∀ x : M, x ∉ interior W → C2 * S.scalar t anchor < S.scalar t x) →
          (∀ B : ℝ, IsCompact {x : M | S.scalar t x ≤ B}) →
          ∃ (K : Set M) (m : ℕ) (origin : Fin m → ι) (Θ : Fin m → Geometry.Neck.Cylinder → M)
            (charts : ChartedSpace (EuclideanHalfSpace 3) K)
            (collar : ∀ i, DifferentialGeometry.Topology.SmoothTwoSidedCollar SphereModel Topology.Manifold.ThreeSpaceModel
              (fun z => Θ i (z, 0))),
            W ⊆ K ∧ IsCompact K ∧ IsConnected K ∧ closure (interior K) = K ∧ 0 < m ∧
            Function.Injective origin ∧ frontier K ⊆ frontier W ∧
            (∀ i z, Θ i (z, 0) = (neck (origin i)).map (z, level (origin i))) ∧
            (∀ i, ContMDiffOn Geometry.Neck.CylinderModel Topology.Manifold.ThreeSpaceModel ∞ (Θ i) (univ ×ˢ Ici (0 : ℝ)) ∧
              InjOn (Θ i) (univ ×ˢ Ici (0 : ℝ)) ∧
              IsProperMap (fun z : Sphere 2 × ℝ≥0 => Θ i (z.1, z.2.val)) ∧
              (let U : TopologicalSpace.Opens Geometry.Neck.Cylinder :=
                ⟨univ ×ˢ Ioi (0 : ℝ), isOpen_univ.prod isOpen_Ioi⟩
               IsSmoothEmbedding Geometry.Neck.CylinderModel Topology.Manifold.ThreeSpaceModel ∞ (fun z : U => Θ i z)) ∧
              Θ i '' (univ ×ˢ Ici (0 : ℝ)) ∩ K = range (fun z => Θ i (z, 0)) ∧
              (∀ B : ℝ, ∃ T : ℝ≥0, ∀ (z : Sphere 2) (s : ℝ≥0),
                T ≤ s → B < S.scalar t (Θ i (z, s.val))) ∧
              ∃ (p : M) (nk : Geometry.Neck.SpatialNeck (S.base.metric t) eps p)
                (P : PartialDiffeomorph Geometry.Neck.CylinderModel Topology.Manifold.ThreeSpaceModel Geometry.Neck.Cylinder M ∞),
                p ∈ range (fun z => Θ i (z, 0)) ∧
                univ ×ˢ Icc (0 : ℝ) 1 ⊆ P.source ∧
                (∀ z t, t ∈ Icc (0 : ℝ) 1 → Θ i (z, t) = P (z, t)) ∧
                P '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) ∧
                (∀ z t, t ∈ Icc (-(collar i).radius) (collar i).radius → (z, t) ∈ P.source) ∧
                ∀ z : Sphere 2 ×
                    DifferentialGeometry.Topology.symmetricOpenInterval (collar i).radius,
                  (collar i).toFun z = P (z.1, z.2.val)) ∧
            Pairwise (fun i j => Disjoint (Θ i '' (univ ×ˢ Ici (0 : ℝ)))
              (Θ j '' (univ ×ˢ Ici (0 : ℝ)))) ∧
            frontier K = ⋃ i, range (fun z => Θ i (z, 0)) ∧
            K ∪ (⋃ i, Θ i '' (univ ×ˢ Ici (0 : ℝ))) = univ ∧
            (let _ := charts
             IsManifold (𝓡∂ 3) ∞ K ∧
               IsSmoothEmbedding (𝓡∂ 3) Topology.Manifold.ThreeSpaceModel ∞ (Subtype.val : K → M) ∧
               (∀ x : K, (𝓡∂ 3).IsBoundaryPoint x ↔ x.val ∈ frontier K) ∧
               (∀ x : K, (𝓡∂ 3).IsInteriorPoint x ↔ x.val ∈ interior K) ∧
               Subtype.val '' ((𝓡∂ 3).boundary K) = frontier K ∧
               Subtype.val '' ((𝓡∂ 3).interior K) = interior K) ∧
            ∀ i, (collar i).radius < 1 ∧
              (∀ z : Sphere 2 ×
                  DifferentialGeometry.Topology.symmetricOpenInterval (collar i).radius,
                (collar i).toFun z ∈ K ↔ z.2.val ≤ 0) ∧
              (∀ z : Sphere 2 ×
                  DifferentialGeometry.Topology.symmetricOpenInterval (collar i).radius,
                z.2.val < 0 → (collar i).toFun z ∈ interior K) ∧
              ∀ z : Sphere 2 ×
                  DifferentialGeometry.Topology.symmetricOpenInterval (collar i).radius,
                0 ≤ z.2.val → (collar i).toFun z = Θ i (z.1, z.2.val) := by
  obtain ⟨eta, heta, hproduce⟩ := exists_spatial_neck_saved_end_decomposition_of_canonical_witnesses_tolerance.{u, v}
  refine ⟨eta, heta, ?_⟩
  intro eps heps M _ _ _ _ _ _ _ D S C1 C2 t W hW hreg hconn ι _ point neck level hlevel hpair
    hfront anchor ha hcanonical hgap hscalar
  obtain ⟨K, m, origin, Θ, hWK, hK, hKconn, hKreg, hm, horigin, hfrontW, hzero,
    hends, hdisjoint, hfrontK, hcover⟩ :=
    hproduce eps heps M D S C1 C2 t W hW hreg hconn ι point neck level hlevel hpair
      hfront anchor ha hcanonical hgap hscalar
  obtain ⟨charts, collar, hends', hcharts, hcollar⟩ :=
    exists_smooth_saved_end_charts (S.base.metric t) eps K m Θ hKreg hends hdisjoint hfrontK
  exact ⟨K, m, origin, Θ, charts, collar, hWK, hK, hKconn, hKreg, hm, horigin,
    hfrontW, hzero, hends', hdisjoint, hfrontK, hcover, hcharts, hcollar⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
