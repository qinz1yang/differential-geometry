module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyZeroSublevelSelectedSmoothCore
public import DifferentialGeometry.Geometry.Collapse.ClosedStageExports
public import DifferentialGeometry.Geometry.Collapse.Fibration.ZeroDomainDecomposition
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.RowsLinkKernel

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition (pieceBoundary)

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem ClosedChainOrientedRowsSource.zero_eq_ratio {K : ℕ}
    {T : ClosedStaticThresholds (earlyDataShared K)} {R : ClosedStaticRegister (earlyDataShared K) T}
    {W : CompactCarrier.{0}} {g : SmoothRiemannianMetric W.model W.Carrier}
    {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ} (S : ClosedChainOrientedRowsSource K R M δ εr Λz)
    (k : S.ZeroCentreIndex) (z : M.X) : S.zero k z =
      ((S.chain.toStageChainWithPlanes.E z (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
        (S.chain.toStageChainWithPlanes.E z (.inr (.inr (.inr (.inl k))))).snd - 2 / 5 := by
  unfold ClosedChainOrientedRowsSource.zero StageChainWithPlanes.E
  generalize S.chain.toChain.E z = e
  rfl

def ClosedChainOrientedRowsSource.zeroDomainExitOfExits {K : ℕ}
    {T : ClosedStaticThresholds (earlyDataShared K)} {R : ClosedStaticRegister (earlyDataShared K) T}
    {W : CompactCarrier.{0}} {g : SmoothRiemannianMetric W.model W.Carrier}
    {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ} (S : ClosedChainOrientedRowsSource K R M δ εr Λz)
    {A : S.ZeroCentreIndex → Set M.X} (Q : ∀ k, SelectedSmoothCore.{0, 0} (A k))
    (Ψ : S.ZeroCentreIndex → M.X ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.X) (N : S.ZeroCentreIndex → Set M.X)
    (F : S.ZeroCentreIndex → M.X → ℝ)
    (hΨ : ∀ k, Ψ k '' A k = S.zeroDomain k)
    (hdisj : ∀ k k', k ≠ k' → Disjoint (S.zeroDomain k) (S.zeroDomain k'))
    (hN : ∀ k, IsOpen (N k)) (hFs : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (F k))
    (hreg : ∀ k x, F k x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (F k) x ≠ 0)
    (hle : ∀ k, {x | F k x ≤ 0} = S.zeroDomain k)
    (hfr : ∀ k, {x | F k x = 0} = frontier (S.zeroDomain k))
    (hzn : ∀ k, {x | F k x = 0} ⊆ N k) (hFeq : ∀ k, ∀ z ∈ N k, F k z = S.zero k z)
    (hin : ∀ k, S.zeroInnerBall k ⊆ interior (S.zeroDomain k))
    (hout : ∀ k, S.zeroDomain k ⊆ S.zeroOuterBall k) : ZeroDomainExit S := by
  refine ⟨zeroDomainsOfExits (ι := S.ZeroCentreIndex) M.ψ M.boundary_empty Q Ψ S.zeroDomain N F
    hΨ hdisj hN hFs hreg hle hfr hzn, ?_⟩
  refine DifferentialGeometry.Topology.GraphManifold.zero_link_of_exits M.ψ.toEquiv _
    S.zeroDomain S.zeroInnerBall S.zeroOuterBall S.zero
    (by exact finEquivOfFintype _) F N ?_ ?_ ?_ ?_ ?_ ?_ hN ?_ hFeq
  · exact fun i => zeroDomainsOfExits_range M.ψ M.boundary_empty Q Ψ _ N F hΨ hdisj hN hFs
      hreg hle hfr hzn i
  · intro i
    refine (zeroDomainsOfExits (ι := S.ZeroCentreIndex) M.ψ M.boundary_empty Q Ψ S.zeroDomain N F
      hΨ hdisj hN hFs hreg hle hfr hzn).boundary_eq i |>.trans ?_
    exact (M.ψ.image_eq_preimage_symm (F (finEquivOfFintype _ i) ⁻¹' {0})).symm.trans
      (congrArg (fun B => M.ψ '' B) (hfr (finEquivOfFintype _ i)))
  · intro i
    exact (image_mono (hin _)).trans
      (M.ψ.toHomeomorph.image_interior (S.zeroDomain (finEquivOfFintype _ i))).subset
  · exact fun i => image_mono (hout _)
  · exact fun i x => rfl
  · exact fun i => rfl
  · intro k
    rw [← hfr k]
    exact hzn k

theorem ClosedChainOrientedRowsSource.nonempty_zeroDomainExit {K : ℕ}
    {T : ClosedStaticThresholds (earlyDataShared K)} {R : ClosedStaticRegister (earlyDataShared K) T}
    {W : CompactCarrier.{0}} {g : SmoothRiemannianMetric W.model W.Carrier}
    {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ} (S : ClosedChainOrientedRowsSource K R M δ εr Λz)
    (hεr : εr < 1 / 2) : Nonempty (ZeroDomainExit S) := by
  have he : R.later.err.co.e₀ ≤ 1 / 1000 := (R.later.e₀_lt.trans_le (min_le_left _ _)).le
  let Q : ∀ k : S.ZeroCentreIndex, SelectedSmoothCore.{0, 0}
      {z | (S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero.zero k.1
        ((Set.Finite.mem_toFinset _).mp k.2)).radial z ≤ 2 / 5} := fun k =>
    (S.F.family.nonempty_selectedSmoothCore ((Set.Finite.mem_toFinset _).mp k.2)
      ⟨by norm_num1, by norm_num1⟩).some
  obtain ⟨Ψ, F, N, hΨ, hdisj, hN, hFs, hreg, hle, hfr, hzn, hzf, hFN, hFeq⟩ :=
    S.chain.toStageChainWithPlanes.exists_zero_domain_definers hεr
  have hZB := S.chain.toStageChainWithPlanes.zeroDomain_radius_bounds hεr he
  exact ⟨S.zeroDomainExitOfExits Q Ψ N F hΨ hdisj hN hFs hreg hle hfr hzn
    (fun k z hz => (hFeq k z hz).trans (S.zero_eq_ratio k z).symm)
    (fun k => (hZB k).1)
    (fun k => (hZB k).2)⟩

def ClosedChainOrientedRowsSource.zeroDomainExit {K : ℕ}
    {T : ClosedStaticThresholds (earlyDataShared K)} {R : ClosedStaticRegister (earlyDataShared K) T}
    {W : CompactCarrier.{0}} {g : SmoothRiemannianMetric W.model W.Carrier}
    {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ} (S : ClosedChainOrientedRowsSource K R M δ εr Λz)
    (hεr : εr < 1 / 2) : ZeroDomainExit S :=
  (S.nonempty_zeroDomainExit hεr).some

end DifferentialGeometry.Geometry.Collapse
