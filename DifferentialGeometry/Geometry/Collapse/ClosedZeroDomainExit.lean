module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyZeroSublevelSelectedSmoothCore
public import DifferentialGeometry.Geometry.Collapse.ClosedStageExports
public import DifferentialGeometry.Geometry.Fibration.ZeroDomainDecomposition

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
    {M : ClosedModel W g} {δ εr Λz : ℝ} (S : ClosedChainOrientedRowsSource K R M δ εr Λz)
    (k : S.ZeroCentreIndex) (z : M.X) : S.zero k z =
      ((S.chain.toStageChainWithPlanes.E z (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
        (S.chain.toStageChainWithPlanes.E z (.inr (.inr (.inr (.inl k))))).snd - 2 / 5 := by
  unfold ClosedChainOrientedRowsSource.zero StageChainWithPlanes.E
  rfl

theorem zeroLink_of_exits74 {X : Type} [TopologicalSpace X] {W : CompactCarrier.{0}}
    (ψ : X ≃ W.Carrier) (Zr : ZeroDomains W) {ι : Type} (dom inner outer : ι → Set X) (uv : ι → X → ℝ)
    (σ : Fin Zr.count ≃ ι) (F : ι → X → ℝ) (N : ι → Set X)
    (hrange : ∀ i, range (Zr.piece i).map = ψ '' dom (σ i))
    (hbd : ∀ i, pieceBoundary (Zr.piece i) = ψ '' frontier (dom (σ i)))
    (hin : ∀ i, ψ '' inner (σ i) ⊆ interior (ψ '' dom (σ i)))
    (hout : ∀ i, ψ '' dom (σ i) ⊆ ψ '' outer (σ i))
    (hratio : ∀ i x, Zr.ratio i x = F (σ i) (ψ.symm x))
    (hnear : ∀ i, (Zr.near i : Set W.Carrier) = ψ '' N (σ i))
    (hN : ∀ k, IsOpen (N k)) (hfn : ∀ k, frontier (dom k) ⊆ N k)
    (huv : ∀ k z, z ∈ N k → F k z = uv k z) :
    ZeroLink ψ Zr dom inner outer uv := by
  refine ⟨σ, fun i => ⟨hrange i, hbd i, ?_, ?_, ?_,
    F (σ i), N (σ i), hN (σ i), hfn (σ i), huv (σ i), hratio i⟩⟩
  · exact (hrange i).symm ▸ hin i
  · exact (hrange i).symm ▸ hout i
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := (show x ∈ ψ '' N (σ i) from hnear i ▸ hx)
    exact (hratio i (ψ z)).trans (huv (σ i) (ψ.symm (ψ z))
      ((ψ.symm_apply_apply z).symm ▸ hz))

def ClosedChainOrientedRowsSource.zeroDomainExit_of_exits {K : ℕ}
    {T : ClosedStaticThresholds (earlyDataShared K)} {R : ClosedStaticRegister (earlyDataShared K) T}
    {W : CompactCarrier.{0}} {g : SmoothRiemannianMetric W.model W.Carrier}
    {M : ClosedModel W g} {δ εr Λz : ℝ} (S : ClosedChainOrientedRowsSource K R M δ εr Λz)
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
  refine zeroLink_of_exits74 M.ψ.toEquiv _ S.zeroDomain S.zeroInnerBall S.zeroOuterBall S.zero
    (by exact finEquivOfFintype _) F N ?_ ?_ ?_ ?_ ?_ ?_ hN ?_ hFeq
  · exact fun i => zeroDomainsOfExits_range M.ψ M.boundary_empty Q Ψ _ N F hΨ hdisj hN hFs
      hreg hle hfr hzn i
  · intro i
    refine (zeroDomainsOfExits (ι := S.ZeroCentreIndex) M.ψ M.boundary_empty Q Ψ S.zeroDomain N F
      hΨ hdisj hN hFs hreg hle hfr hzn).boundary_eq i |>.trans ?_
    exact (preimage_symm M.ψ (F (finEquivOfFintype _ i)) {0}).trans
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
    {M : ClosedModel W g} {δ εr Λz : ℝ} (S : ClosedChainOrientedRowsSource K R M δ εr Λz)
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
  exact ⟨S.zeroDomainExit_of_exits Q Ψ N F hΨ hdisj hN hFs hreg hle hfr hzn
    (fun k z hz => (hFeq k z hz).trans (S.zero_eq_ratio k z).symm)
    (fun k => (hZB k).1)
    (fun k => (hZB k).2)⟩

def ClosedChainOrientedRowsSource.zeroDomainExit {K : ℕ}
    {T : ClosedStaticThresholds (earlyDataShared K)} {R : ClosedStaticRegister (earlyDataShared K) T}
    {W : CompactCarrier.{0}} {g : SmoothRiemannianMetric W.model W.Carrier}
    {M : ClosedModel W g} {δ εr Λz : ℝ} (S : ClosedChainOrientedRowsSource K R M δ εr Λz)
    (hεr : εr < 1 / 2) : ZeroDomainExit S :=
  (S.nonempty_zeroDomainExit hεr).some

end DifferentialGeometry.Geometry.Collapse
