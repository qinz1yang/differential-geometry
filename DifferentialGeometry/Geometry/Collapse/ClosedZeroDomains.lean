module

public import DifferentialGeometry.Geometry.Collapse.ClosedModelCusp
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainOrientedRowsSource
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainDihedralInhabitant
public import DifferentialGeometry.Geometry.Collapse.Fibration.ZeroDomainDecomposition

public section

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition (pieceBoundary)

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem ClosedChainOrientedRowsSource.exists_zeroDomains {K : ℕ}
    {T : ClosedStaticThresholds (earlyDataShared K)} {R : ClosedStaticRegister (earlyDataShared K) T}
    {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier}
    {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ} (S : ClosedChainOrientedRowsSource K R M δ εr Λz)
    (hεr : εr < 1 / 2)
    (Q : ∀ k : S.F.family.zero.finite_centres.toFinset, SelectedSmoothCore.{u, 0}
      {z | (S.F.family.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z ≤ 2 / 5}) :
    ∃ (D : ZeroDomains W) (κ : Fin D.count ≃ S.F.family.zero.finite_centres.toFinset),
      ∀ j : Fin D.count,
        range (D.piece j).map = M.ψ '' zspDomain
            S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily S.F.family.zero (κ j)
            S.chain.toStageChainWithPlanes.E ∧
        pieceBoundary (D.piece j) = M.ψ '' zspFace
            S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily S.F.family.zero (κ j)
            S.chain.toStageChainWithPlanes.E ∧
        (∃ N : Set M.X, IsOpen N ∧ zspFace
            S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily S.F.family.zero (κ j)
            S.chain.toStageChainWithPlanes.E ⊆ N ∧ (D.near j : Set W.Carrier) = M.ψ '' N ∧
          ∀ z ∈ N, D.ratio j (M.ψ z) =
            ((S.chain.toStageChainWithPlanes.E z (.inr (.inr (.inr (.inl (κ j)))))).fst : ℝ²) 0 /
              (S.chain.toStageChainWithPlanes.E z (.inr (.inr (.inr (.inl (κ j)))))).snd - 2 / 5) ∧
        ((D.model j).isRight = true ↔ (Q (κ j)).IsClosed) := by
  obtain ⟨D, κ, -, h⟩ := S.chain.toStageChainWithPlanes.zeroDomains_of_zero_exits hεr M.ψ
    M.boundary_empty Q
  exact ⟨D, κ, h⟩

attribute [local instance] dihedralTinyMetricSpace

theorem exists_zeroExitData_dihedralTiny (Kj : ℕ) :
    ∃ (Ξ Γ S eg c cw : Fin 3 → ℝ) (β₂ γc Lmax σs ζ : ℝ) (h : β₂ ≤ 1 / 4)
      (C : StageChainWithAdjustmentBound (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h) Kj Ξ Γ S eg c cw
        (1 / 100000)),
      Nonempty (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).zero.finite_centres.toFinset ∧
      ∃ (F : (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).zero.finite_centres.toFinset →
          dihedralZeroSource → ℝ) (N : (dihedralTinyBetaFamily β₂ γc Lmax σs ζ
            h).zero.finite_centres.toFinset → Set dihedralZeroSource),
        (∀ k, {x | F k x ≤ 0} = zspDomain
          (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).toLocalChartFamily
          (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).zero k C.toChain.E) ∧
        (∀ k, ∀ z ∈ N k, F k z = ((C.toChain.E z (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
          (C.toChain.E z (.inr (.inr (.inr (.inl k))))).snd - 2 / 5) := by
  obtain ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C, -, -, -, -, -⟩ :=
    exists_stageChainWithAdjustmentBound_dihedralTiny Kj (cadj := 1 / 100000) (by norm_num)
  obtain ⟨k, hk, -⟩ := Set.mem_iUnion₂.mp
    ((dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).zero.covers_stratum
      (dihedralTiny_mem_stratum_zero (dihedralTinyRowBeta_le h) dihedralTinyBase))
  have hk : k ∈
      (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).zero.finite_centres.toFinset :=
    (Set.Finite.mem_toFinset _).mpr hk
  obtain ⟨-, F, N, -, -, -, -, -, hle, -, -, -, -, hFeq⟩ :=
    C.toStageChainWithPlanes.exists_zero_domain_definers (by norm_num : (0 : ℝ) < 1 / 2)
  exact ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C, ⟨⟨k, hk⟩⟩, F, N,
    hle, hFeq⟩

end DifferentialGeometry.Geometry.Collapse
