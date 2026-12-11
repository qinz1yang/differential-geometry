module

public import DifferentialGeometry.Geometry.Metric.Convergence.ComparisonGluing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.ComparisonOnWindows
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.AncientConvergenceSubsequence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ScalarPositive
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Locality
public import DifferentialGeometry.Topology.Sequences.DiagonalSubsequence
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.Nonnegative
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.AncientExtension.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ParabolicNoncollapseLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.ParabolicOfSpatialAncient

public section
public section

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem BackwardExtension.parabolicallyKappaNoncollapsedBelowScale
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit X}
    {J : Analysis.TimeInterval.RealTimeInterval} (B : BackwardExtension L J) {rho : ℝ} (hrho : 0 < rho) :
    ParabolicallyKappaNoncollapsedBelowScale B.solution J (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.modelNoncollapseFactor * kappa / 250)
      rho := by
  have hsigma : 0 < sigma := pos_of_mul_pos_right (X.noncollapse 0).1 (Real.sqrt_nonneg _)
  exact B.convergence.parabolicallyKappaNoncollapsedBelowScale
    (fun t ht => ⟨(B.complete t ht).complete⟩) (L.strictMono.comp B.strictMono)
    ((Real.tendsto_sqrt_atTop.comp X.scale_tendsto).atTop_mul_const hsigma) X.noncollapse hrho

theorem BackwardExtension.isAncientKappaSolution
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit X}
    (B : BackwardExtension L DifferentialGeometry.Geometry.Neck.ancientTimeInterval) (hkappa : 0 < kappa) :
    IsAncientKappaSolution kappa B.pointed := by
  have : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 L.space.M :=
    IsManifold.of_le (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := L.space.M) (n := ∞) (by decide)
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  have hop : ∀ t ≤ 0, ∀ x : L.space.M,
      metricAlgebraicCurvatureTensorAt (B.solution.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone := by
    intro t ht x
    apply (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff_sectional
      (B.solution.metric t) x (by simp [ThreeSpace])).mpr
    intro v w
    have hvec : (fun i => ![v, w, w, v] i) = vec4 (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) v w w v := by
      funext i
      fin_cases i <;> simp [vec4]
    simpa only [zero_mul, metricRm04StandardAt_apply, hvec] using
      B.nonnegative t ht x (mem_univ x) v w
  have hcomplete : ∀ t ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular,
      RiemannianMetricComplete (B.solution.metric t) :=
    fun t ht => ⟨(B.complete t (show t ≤ 0 from le_of_lt ht)).complete⟩
  have hcurv : ∀ c d : ℝ, Icc c d ⊆ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular →
      ∃ C : ℝ, ∀ t ∈ Icc c d, ∀ x : L.space.M,
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (B.solution.metric t) x 4
          (B.solution.rm04 t x) ≤ C := by
    intro c d hsub
    by_cases hcd : c ≤ d
    · exact B.compact_time_bound c d hcd (fun t ht => show t ≤ 0 from le_of_lt (hsub ht))
    · exact ⟨0, fun t ht => ((not_le.mp hcd).not_ge (ht.1.trans ht.2)).elim⟩
  obtain ⟨Q, hQ⟩ := L.scalar_bound
  have hscalar : PointedFlowScalarBounded B.pointed Q := by
    intro t ht x
    refine ⟨metricScalarAt_nonnegative_of_curvatureOperator_nonnegative
      (B.solution.metric t) x (hop t ht x), ?_⟩
    have h := hamilton_ancient_scalar_le_terminal B.solution B.isSolution hcomplete hcurv
      (fun s hs => hop s (le_of_lt hs)) ht (show (0 : ℝ) ≤ 0 from le_rfl) Subset.rfl x
    exact h.trans (by
      change metricScalarAt (B.solution.metric 0) x ≤ Q
      rw [B.terminal]
      exact hQ x)
  have hnonneg : ∀ t ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier,
      PointedFlowNonnegativeCurvatureOperator B.pointed t := by
    intro t ht x n c v w
    have h := (mem_algebraicCurvatureOperatorNonnegativeCone.mp (hop t ht x)) n c v w
    with_unfolding_all exact h
  have hnc : PointedFlowNoncollapsedAllScales B.pointed kappa := by
    have h := Noncollapsing.pointedFlowNoncollapsedAllScales_of_parabolic_of_curvatureOperator_nonnegative
      B.pointed (kappa := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.modelNoncollapseFactor * kappa / 250) (by simp [ThreeSpace]) rfl rfl
      (fun t ht => B.complete t ht) hnonneg ⟨Q, hscalar⟩
      (fun rho hrho => B.parabolicallyKappaNoncollapsedBelowScale hrho)
    have hk : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.modelNoncollapseFactor * kappa / 250 / 30 ^ 3 = kappa := by
      unfold DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.modelNoncollapseFactor
      ring
    rwa [hk] at h
  apply isAncientKappaSolution_of_limit B.pointed hkappa rfl rfl L.connected
    (fun t ht => B.complete t ht) hnonneg hscalar hnc
  change metricScalarAt (B.solution.metric 0) L.space.basepoint = 1
  rw [B.terminal]
  exact L.scalar_one

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
end

set_option autoImplicit false
noncomputable section
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_isHalfLineExtension_of_compatible_slabs
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit X}
    {J : Analysis.TimeInterval.RealTimeInterval} (B : BackwardExtension L J)
    (D : ℕ → Analysis.TimeInterval.RealTimeInterval) (F : ∀ n, BackwardExtension L (D n))
    (htimes : ∀ n, (D n).carrier ⊆ Set.Iic 0)
    (hcover : ∀ a b : ℝ, a ≤ b → b ≤ 0 → ∃ n, Set.Icc a b ⊆ (D n).carrier)
    (hcompat : ∀ n m t, t ∈ (D n).carrier → t ∈ (D m).carrier →
      (F n).solution.metric t = (F m).solution.metric t)
    (hJ : J.carrier ⊆ Set.Iic 0)
    (hagree : ∀ n t, t ∈ J.carrier → t ∈ (D n).carrier →
      (F n).solution.metric t = B.solution.metric t)
    (diagonal : ℕ → ℕ) (hdiag : StrictMono diagonal)
    (hfactor : ∀ n, ∃ k : ℕ, ∃ r : ℕ → ℕ, StrictMono r ∧
      ∀ i, B.subseq (diagonal (k + i)) = (F n).subseq (r i)) :
    ∃ g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M,
      IsHalfLineExtension B g ∧
      ∀ n, Set.EqOn g (F n).solution.metric (D n).carrier := by
  classical
  have hc : ∀ t : ℝ, t ≤ 0 → ∃ n, t ∈ (D n).carrier := by
    intro t ht
    obtain ⟨n, hn⟩ := hcover t t le_rfl ht
    exact ⟨n, hn ⟨le_rfl, le_rfl⟩⟩
  let g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M := fun t =>
    if ht : t ≤ 0 then (F (hc t ht).choose).solution.metric t else L.space.metric
  have hgn : ∀ n, Set.EqOn g (F n).solution.metric (D n).carrier := by
    intro n t ht
    have ht0 : t ≤ 0 := htimes n ht
    dsimp [g]
    rw [dite_eq_left ht0]
    exact hcompat _ n t (hc t ht0).choose_spec ht
  have hg0 : g 0 = L.space.metric := by
    obtain ⟨n, hn⟩ := hc 0 le_rfl
    exact (hgn n hn).trans (F n).terminal
  refine ⟨g, ?_, hgn⟩
  apply isHalfLineExtension_of_eventually_metricComparisonOn B hdiag hg0
  · intro t ht
    obtain ⟨n, hn⟩ := hc t (hJ ht)
    exact (hgn n hn).trans (hagree n t ht hn)
  · intro K hK a b hab hb order tolerance htol
    obtain ⟨n, hn⟩ := hcover a b hab hb
    obtain ⟨k, r, hr, hfactor⟩ := hfactor n
    have htail : ∀ᶠ i in Filter.atTop,
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn g
          (fun s => (X.term (L.subseq (B.subseq (diagonal (k + i))))).S.metric s)
          (L.maps.partialDiffeomorph (B.subseq (diagonal (k + i))))
          K (Set.Icc a b) order tolerance) := by
      filter_upwards [hr.tendsto_atTop.eventually
        ((F n).convergence K hK a b hab hn order tolerance htol)] with i hi
      rw [hfactor i]
      obtain ⟨C⟩ := hi.2.2
      exact DifferentialGeometry.Geometry.Neck.MetricComparisonOn.congr_reference C (fun t ht => hgn n (hn ht))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp htail
    refine Filter.eventually_atTop.mpr ⟨k + N, fun i hi => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ i by omega)
    exact hN j (by omega)

theorem exists_isHalfLineExtension_of_nested_compatible_slabs
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit X}
    {J : Analysis.TimeInterval.RealTimeInterval} (B : BackwardExtension L J)
    (D : ℕ → Analysis.TimeInterval.RealTimeInterval) (F : ∀ n, BackwardExtension L (D n))
    (htimes : ∀ n, (D n).carrier ⊆ Set.Iic 0)
    (hcover : ∀ a b : ℝ, a ≤ b → b ≤ 0 → ∃ n, Set.Icc a b ⊆ (D n).carrier)
    (hcompat : ∀ n m t, t ∈ (D n).carrier → t ∈ (D m).carrier →
      (F n).solution.metric t = (F m).solution.metric t)
    (hJ : J.carrier ⊆ Set.Iic 0)
    (hagree : ∀ n t, t ∈ J.carrier → t ∈ (D n).carrier →
      (F n).solution.metric t = B.solution.metric t)
    (q : ℕ → ℕ → ℕ) (hq : ∀ n, StrictMono (q n))
    (hsubseq : ∀ n, (F n).subseq = B.subseq ∘ q n)
    (hnest : ∀ n, Set.range (q (n + 1)) ⊆ Set.range (q n)) :
    ∃ g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M,
      IsHalfLineExtension B g ∧
      ∀ n, Set.EqOn g (F n).solution.metric (D n).carrier := by
  obtain ⟨diagonal, hd, hr⟩ := Topology.Sequences.exists_strictMono_diagonal_of_nested_ranges q hq hnest
  apply exists_isHalfLineExtension_of_compatible_slabs B D F htimes hcover hcompat
    hJ hagree diagonal hd
  intro n
  obtain ⟨r, hr, heq⟩ := hr n
  refine ⟨n, r, hr, fun i => ?_⟩
  rw [heq i, hsubseq n]
  rfl

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_ancientExtension_of_cofinal_backwardExtensions
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit X}
    {J : Analysis.TimeInterval.RealTimeInterval} (B₀ : BackwardExtension L J) (hkappa : 0 < kappa)
    (hJ : J.carrier ⊆ Iic 0)
    (a : ℕ → ℝ) (ha : ∀ n, a n < 0)
    (B : ∀ n, BackwardExtension L (Analysis.TimeInterval.RealTimeInterval.closed (a n) 0 (ha n).le))
    (hcofinal : Tendsto a atTop atBot)
    (hcompatible : ∀ n m t, t ∈ Icc (a n) 0 → t ∈ Icc (a m) 0 →
      (B n).solution.metric t = (B m).solution.metric t)
    (hagree : ∀ n t, t ∈ J.carrier → t ∈ Icc (a n) 0 →
      (B n).solution.metric t = B₀.solution.metric t)
    (q : ℕ → ℕ → ℕ) (hq : ∀ n, StrictMono (q n))
    (hsubseq : ∀ n, (B n).subseq = B₀.subseq ∘ q n)
    (hnest : ∀ n, range (q (n + 1)) ⊆ range (q n)) :
    Nonempty (AncientExtension B₀) := by
  have hcover : ∀ c d : ℝ, c ≤ d → d ≤ 0 → ∃ n, Icc c d ⊆ Icc (a n) 0 := by
    intro c d _ hd
    obtain ⟨n, hn⟩ := (hcofinal.eventually_le_atBot c).exists
    exact ⟨n, Icc_subset_Icc hn hd⟩
  obtain ⟨g, hlim, hgn⟩ := exists_isHalfLineExtension_of_nested_compatible_slabs
    B₀ (fun n => Analysis.TimeInterval.RealTimeInterval.closed (a n) 0 (ha n).le) B
    (fun _ => Icc_subset_Iic_self) hcover hcompatible hJ hagree q hq hsubseq hnest
  let S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := L.space.M) := { metric := g }
  have hsol : IsSolutionOn S DifferentialGeometry.Geometry.Neck.ancientTimeInterval := by
    apply isSolutionOn_of_local_time_restrictions S
    intro t ht
    obtain ⟨n, hn⟩ := (hcofinal.eventually_lt_atBot t).exists
    refine ⟨Ioi (a n), isOpen_Ioi, hn,
      Analysis.TimeInterval.RealTimeInterval.closed (a n) 0 (ha n).le, ?_, ?_, ?_⟩
    · exact fun r hr => ⟨hr.2.le, hr.1⟩
    · exact fun r hr => ⟨hr.2, hr.1⟩
    · exact (B n).isSolution.congr_metric (fun r hr => (hgn n hr).symm)
  obtain ⟨hg0, hB₀, diagonal, hdiagonal, hconv⟩ := hlim
  have hcomplete : ∀ t ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier,
      MetricComplete { L.space with metric := g t } := by
    intro t ht
    obtain ⟨n, hn⟩ := hcover t t le_rfl ht
    rw [hgn n (hn ⟨le_rfl, le_rfl⟩)]
    exact (B n).complete t (hn ⟨le_rfl, le_rfl⟩)
  have hnonnegative : ∀ t ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier, SecLower (g t) 0 univ := by
    intro t ht
    obtain ⟨n, hn⟩ := hcover t t le_rfl ht
    rw [hgn n (hn ⟨le_rfl, le_rfl⟩)]
    exact (B n).nonnegative t (hn ⟨le_rfl, le_rfl⟩)
  have hbound : ∀ c d : ℝ, c ≤ d → Icc c d ⊆ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier →
      ∃ C : ℝ, ∀ t ∈ Icc c d, ∀ x : L.space.M, Noncollapsing.FlowMetricBall.rmNormSq S t x ≤ C := by
    intro c d hcd hsub
    obtain ⟨n, hn⟩ := hcover c d hcd (hsub (right_mem_Icc.mpr hcd))
    obtain ⟨C, hC⟩ := (B n).compact_time_bound c d hcd hn
    refine ⟨C, ?_⟩
    intro t ht x
    change DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (g t) x 4 (metricRm04At (g t) x) ≤ C
    rw [hgn n (hn ht)]
    exact hC t ht x
  let E : BackwardExtension L DifferentialGeometry.Geometry.Neck.ancientTimeInterval :=
    { solution := S
      isSolution := hsol
      terminal := hg0
      subseq := B₀.subseq ∘ diagonal
      strictMono := B₀.strictMono.comp hdiagonal
      convergence := hconv
      complete := hcomplete
      nonnegative := hnonnegative
      compact_time_bound := hbound }
  have hanc := E.isAncientKappaSolution hkappa
  obtain ⟨C, _hscalar, hRm⟩ := KappaSolutions.ancientKappa_rmNormSqBounded
    E.pointed (by simp [ThreeSpace]) hanc
  refine ⟨{ extension := E
            agrees := hB₀
            diagonal := diagonal
            strictMono := hdiagonal
            maps_agree := rfl
            ancient := hanc
            normalized := ?_
            global_rm := ⟨(Real.sqrt 3 * C) ^ 2, hRm⟩ }⟩
  change metricScalarAt (g 0) L.space.basepoint = 1
  rw [hg0]
  exact L.scalar_one

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
