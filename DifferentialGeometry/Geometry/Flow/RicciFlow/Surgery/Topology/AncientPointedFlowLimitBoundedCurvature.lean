module

public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.Nonnegative
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialScalarBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialNeckWitnessConversion
public import DifferentialGeometry.Geometry.Neck.ScalarBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.AncientPointedFlowLimitCurvature
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Analysis.ODE.Comparison
public import DifferentialGeometry.Analysis.Pinching.Admissible

public section

set_option autoImplicit false

noncomputable section
open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Neck

universe u

theorem exists_scalar_bound_of_ancient_curvatureOperator_nonnegative_of_slice_bounds
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M] {G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M}
    (hS : IsSolutionOn ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)) ancientTimeInterval)
    (hcomplete : ∀ t ≤ 0, RiemannianMetricComplete (G t))
    (hcone : ∀ t ≤ 0, ∀ x : M,
      metricAlgebraicCurvatureTensorAt (G t) x ∈ algebraicCurvatureOperatorNonnegativeCone)
    (hCs : ∀ t ≤ 0, ∃ C : ℝ, ∀ x : M, metricScalarAt (G t) x ≤ C) {q Ctime : ℝ}
    (hderiv : ∀ t < 0, ∀ x : M, q < metricScalarAt (G t) x →
      |derivWithin (fun v => metricScalarAt (G v) x) (Iic t) t| ≤
        Ctime * metricScalarAt (G t) x ^ 2) :
    ∃ C : ℝ, ∀ t ≤ 0, ∀ x : M, metricScalarAt (G t) x ≤ C := by
  let _ : NeZero (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) := ⟨by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]⟩
  have hdim : Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 := by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  let S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) := { metric := G }
  have hdiff : ∀ t < 0, ∀ x : M,
      DifferentiableAt ℝ (fun v => metricScalarAt (G v) x) t := by
    intro t ht x
    have h := hS.scalarTime (K := Iio 0) (t := t) ht (fun s hs => by
      rw [ancientTimeInterval_carrier]
      exact mem_Iic.mpr hs.le) x
    exact h.differentiableAt (Iio_mem_nhds ht)
  have hder : ∀ t < 0, ∀ x : M, q < metricScalarAt (G t) x →
      |deriv (fun v => metricScalarAt (G v) x) t| ≤ max Ctime 0 * metricScalarAt (G t) x ^ 2 := by
    intro t ht x hq
    have h := hderiv t ht x hq
    rw [(hdiff t ht x).derivWithin (uniqueDiffWithinAt_Iic t)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hwin : ∀ c d : ℝ, Icc c d ⊆ Iio 0 →
      ∃ C : ℝ, ∀ t ∈ Icc c d, ∀ x : M, metricScalarAt (G t) x ≤ C := by
    intro c d hcd
    refine isCompact_Icc.induction_on
      (p := fun T => ∃ C : ℝ, ∀ t ∈ T, ∀ x : M, metricScalarAt (G t) x ≤ C)
      ⟨0, fun t ht => ht.elim⟩ (fun T T' hTT' ⟨C, hC⟩ => ⟨C, fun t ht => hC t (hTT' ht)⟩)
      (fun T T' ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨max C C', fun t ht x => ht.elim
        (fun h => (hC t h x).trans (le_max_left _ _))
        (fun h => (hC' t h x).trans (le_max_right _ _))⟩) ?_
    intro s hs
    have hs0 : s < 0 := hcd hs
    obtain ⟨Cs, hCs'⟩ := hCs s hs0.le
    set B := max (max Cs q) 1 with hBdef
    set K := max Ctime 0 with hKdef
    have hB : 0 < B := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hK : 0 ≤ K := le_max_right _ _
    set δ := 1 / (2 * (K + 1) * B) with hδdef
    have hδ : 0 < δ := by positivity
    refine ⟨Icc c d ∩ Ioo (s - δ) (s + δ),
      inter_mem_nhdsWithin _ (Ioo_mem_nhds (by linarith) (by linarith)), 2 * B, ?_⟩
    rintro t ⟨htcd, htδ⟩ x
    have hKδ : ∀ w : ℝ, 0 ≤ w → w ≤ δ → K * w ≤ 1 / (2 * B) := by
      intro w hw0 hw
      have h1 : K * w ≤ (K + 1) * δ :=
        mul_le_mul (by linarith) hw hw0 (by linarith)
      have h2 : (K + 1) * δ = 1 / (2 * B) := by
        rw [hδdef]
        field_simp
      linarith
    have hderB : ∀ v < 0, B < metricScalarAt (G v) x →
        |deriv (fun v => metricScalarAt (G v) x) v| ≤ K * metricScalarAt (G v) x ^ 2 := by
      intro v hv hBv
      exact hder v hv x (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hBv)
    have hsB : metricScalarAt (G s) x ≤ B := (hCs' x).trans ((le_max_left _ _).trans
      (le_max_left _ _))
    rcases le_total t s with hts | hst
    · exact DifferentialGeometry.Analysis.ODE.le_two_mul_of_abs_deriv_le_mul_sq_of_right_le (u := fun v => metricScalarAt (G v) x)
        hB hK (fun v hv => hdiff v (lt_of_le_of_lt hv.2 hs0) x)
        (fun v hv hBv => hderB v (lt_of_le_of_lt hv.2 hs0) hBv) hsB
        (hKδ _ (by linarith) (by linarith [htδ.1])) t ⟨le_rfl, hts⟩
    · have ht0 : t < 0 := hcd htcd
      exact DifferentialGeometry.Analysis.ODE.le_two_mul_of_abs_deriv_le_mul_sq_of_left_le (u := fun v => metricScalarAt (G v) x)
        hB hK (fun v hv => hdiff v (lt_of_le_of_lt hv.2 ht0) x)
        (fun v hv hBv => hderB v (lt_of_le_of_lt hv.2 ht0) hBv) hsB
        (hKδ _ (by linarith) (by linarith [htδ.2])) t ⟨hst, le_rfl⟩
  have hcompleteR : ∀ t ∈ ancientTimeInterval.regular, RiemannianMetricComplete (S.metric t) :=
    fun t ht => hcomplete t (le_of_lt ht)
  have hRR : ∀ t ∈ ancientTimeInterval.regular, ∀ x : M,
      metricAlgebraicCurvatureTensorAt (S.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone := fun t ht => hcone t (le_of_lt ht)
  have hcurv : ∀ c d : ℝ, Icc c d ⊆ ancientTimeInterval.regular →
      ∃ C : ℝ, ∀ t ∈ Icc c d, ∀ x : M,
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (S.metric t) x 4 (S.rm04 t x) ≤ C := by
    intro c d hcd
    obtain ⟨C, hC⟩ := hwin c d hcd
    refine ⟨100 ^ 2 * C ^ 2, fun t ht x => ?_⟩
    have htneg : t < 0 := hcd ht
    have hbound := normSq_metricRm04_le_scalar_sq_of_curvatureOperator_nonnegative
      (G t) x hdim (hcone t htneg.le x)
    have h0 := metricScalarAt_nonnegative_of_curvatureOperator_nonnegative (G t) x
      (hcone t htneg.le x)
    change DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (G t) x 4 (metricRm04 (G t) x) ≤ 100 ^ 2 * C ^ 2
    exact hbound.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (hC t ht x) 2)
      (by norm_num))
  obtain ⟨C₀, hC₀⟩ := hCs 0 le_rfl
  refine ⟨C₀, fun t ht x => ?_⟩
  have hH := hamilton_ancient_scalar_le_terminal S hS hcompleteR hcurv hRR (b := 0) ht
    (by rw [ancientTimeInterval_carrier]; exact mem_Iic.mpr le_rfl)
    (by rw [ancientTimeInterval_regular]) x
  exact hH.trans (hC₀ x)

theorem exists_scalar_bound_of_ancient_curvatureOperator_nonnegative_of_spatialCanonicalWitness :
    ∃ eps₀ : ℝ, 0 < eps₀ ∧ ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
      [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
      {G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M},
      IsSolutionOn ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)) ancientTimeInterval →
      (∀ t ≤ 0, RiemannianMetricComplete (G t)) →
      (∀ t ≤ 0, ∀ x : M,
        metricAlgebraicCurvatureTensorAt (G t) x ∈ algebraicCurvatureOperatorNonnegativeCone) →
      ∀ {eps C1 C2 q Ctime : ℝ}, eps ≤ eps₀ →
      (∀ t ≤ 0, ∀ x : M, q < metricScalarAt (G t) x →
        ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (G t) eps C1 C2 x, W.capTubeHasNeckChart eps) →
      (∀ t < 0, ∀ x : M, q < metricScalarAt (G t) x →
        |derivWithin (fun v => metricScalarAt (G v) x) (Iic t) t| ≤
          Ctime * metricScalarAt (G t) x ^ 2) →
      ∃ C : ℝ, ∀ t ≤ 0, ∀ x : M, metricScalarAt (G t) x ≤ C := by
  obtain ⟨eps₀, heps₀, hslice⟩ :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.exists_scalar_bound_of_curvatureOperator_nonnegative_of_spatialCanonicalWitness.{u}
  refine ⟨eps₀, heps₀, ?_⟩
  intro M _ _ _ _ _ _ G hS hcomplete hcone eps C1 C2 q Ctime heps hW hderiv
  exact exists_scalar_bound_of_ancient_curvatureOperator_nonnegative_of_slice_bounds hS
    hcomplete hcone (fun t ht => hslice (G t) (hcomplete t ht) (hcone t ht) heps (hW t ht)) hderiv

section PointedLimit

open TopologicalSpace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

theorem exists_scalar_bound_of_ancient_pointed_flow_limit :
    ∃ eps₀ : ℝ, 0 < eps₀ ∧ ∀ {X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel}
      {P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {W : ∀ (_ : ℕ) (n : ℕ), Opens (X.obj n).M}
      {h : ∀ k n, ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (W k n)} {f : ℕ → ℕ}, StrictMono f →
      MetricComplete P → ConnectedSpace P.M → ∀ {V : ℕ → Opens P.M},
      (∀ k, (V k : Set P.M) = riemannianBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2)) →
      ∀ {N : ℕ → ℕ} {φ : ∀ k j, N k ≤ j → V k → W k (f j)}
        {hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (φ k j hj)}
        {G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M}, G 0 = P.metric →
      IsSolutionOn ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M)) ancientTimeInterval →
      ∀ {ψ : ℕ → ℕ}, StrictMono ψ →
      (∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
        ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i, ∀ t ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p
            (localPullMetric (h k (f (ψ i)) t) (φ k (ψ i) hi) (hφ k (ψ i) hi))
            ((G t).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η) →
      ∀ {Q : ℕ → ℝ}, Tendsto Q atTop atTop → ∀ {Phi : ℝ → ℝ}, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
      (∀ k : ℕ, ∀ᶠ n in atTop, ∀ t ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0, ∀ x : W k n,
        curvatureOperatorLowerBoundAt (h k n t) x (metricAlgebraicCurvatureTensorAt (h k n t) x)
          (DifferentialGeometry.Analysis.rescalePinchingFunction (Q n) Phi (metricScalarAt (h k n t) x))) →
      ∀ {eps C1 C2 q Ctime : ℝ}, eps ≤ eps₀ →
      (∀ t ≤ 0, ∀ x : P.M, q < metricScalarAt (G t) x →
        ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (G t) eps C1 C2 x, W.capTubeHasNeckChart eps) →
      (∀ t < 0, ∀ x : P.M, q < metricScalarAt (G t) x →
        |derivWithin (fun v => metricScalarAt (G v) x) (Iic t) t| ≤
          Ctime * metricScalarAt (G t) x ^ 2) →
      ∃ C : ℝ, ∀ t ≤ 0, ∀ x : P.M, metricScalarAt (G t) x ≤ C := by
  obtain ⟨eps₀, heps₀, hmain⟩ :=
    exists_scalar_bound_of_ancient_curvatureOperator_nonnegative_of_spatialCanonicalWitness.{u}
  refine ⟨eps₀, heps₀, ?_⟩
  intro X P W h f hf hPc hconn V hV N φ hφ G hG0 hGsol ψ hψ hconv Q hQ Phi hPhi hpinch
    eps C1 C2 q Ctime heps hW hderiv
  obtain ⟨hcone, hcomplete⟩ := ancient_pointed_flow_limit_curvatureOperator_nonnegative_and_complete
    hf hPc hconn hV hG0 hGsol hψ hconv hQ hPhi hpinch
  exact hmain hGsol hcomplete hcone heps hW hderiv

end PointedLimit

end DifferentialGeometry.RicciFlow.Surgery.Topology

end
