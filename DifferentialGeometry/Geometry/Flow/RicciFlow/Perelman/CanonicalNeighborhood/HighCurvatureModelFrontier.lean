module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BlowupLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.CurvatureBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalClassificationNormalization

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

section HighCurvatureModelFrontier

open DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Manifold.Background DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.DifferentialGeometry.Manifold ContDiff ENNReal

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval}

def MaximalPointSlabCompactness {T : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (o : TangentOrientationSection M) : Prop :=
  ∃ kappa : ℝ, 0 < kappa ∧ ∀ theta : ℝ, 0 < theta →
    ∀ (x : ℕ → M) (t : ℕ → ℝ) (htpos : ∀ i, 0 < t i)
      (htmem0 : ∀ i, t i ∈ Set.Ico (0 : ℝ) T)
      (hpos : ∀ i, 0 < S.scalar (t i) (x i)),
      (∀ i, theta ≤ t i) →
      Filter.Tendsto (fun i => S.scalar (t i) (x i)) Filter.atTop Filter.atTop →
      ∃ (L : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ancientTimeInterval) (phi : ℕ → ℕ)
        (F : Convergence.PointedRiemannianConvergenceMaps (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
          ((highCurvatureFlowSequence hT S hS x t htmem0 htpos hpos).atTime 0)
          (L.atTime (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0) phi),
        StrictMono phi ∧ IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa L ∧
        PointedFlowScalarAtBase (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) L 1 ∧
        (∀ t' : ℝ, t' ≤ 0 →
          ∃ Ft : Convergence.PointedRiemannianConvergenceMaps (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
            ((highCurvatureFlowSequence hT S hS x t htmem0 htpos hpos).atTime t')
            (L.atTime (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) t') phi,
            ∀ K : Set L.M, IsCompact K → Convergence.metricSourceConvergesOn (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) Ft
              (CanonicalMetricCompactness.canonicalSourceData (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) Ft) K 2) ∧
        (∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A →
          ∀ order : ℕ, ∀ eta : ℝ, 0 < eta → ∀ᶠ i in Filter.atTop,
            K ⊆ (F.partialDiffeomorph i).source ∧
            Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun s => L.S.metric s)
              (fun s =>
                ((highCurvatureFlowSequence hT S hS x t htmem0 htpos hpos).term
                  (phi i)).S.metric s)
              (F.partialDiffeomorph i) K (Set.Icc (-A) 0) order eta)) ∧
        (∀ r : ℝ, 0 < r → ∀ᶠ i in Filter.atTop,
          riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
              (rescaledMetric S (t (phi i)) (S.scalar (t (phi i)) (x (phi i)))
                (hpos (phi i)) 0) (x (phi i)) r ⊆
            (fun a => F.partialDiffeomorph i a) '' (F.partialDiffeomorph i).source) ∧
        (∃ ori : TangentOrientationSection L.M, ∀ i y,
          y ∈ (F.partialDiffeomorph i).source →
          ∃ hf : Function.Bijective (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F.partialDiffeomorph i) y),
            PreservesTangentOrientationAt ori o (F.partialDiffeomorph i) y hf)

theorem maximal_point_singularity_model_of_maximalPointSlabCompactness
    {T : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (o : TangentOrientationSection M)
    (h : MaximalPointSlabCompactness.{u} hT S hS o) :
    ∃ kappa : ℝ, 0 < kappa ∧ ∀ theta : ℝ, 0 < theta →
      ∀ (x : ℕ → M) (t : ℕ → ℝ), (∀ i, t i ∈ Set.Ico theta T) →
        (∀ i s, s ∈ Set.Icc 0 (t i) → ∀ y, S.scalar s y ≤ S.scalar (t i) (x i)) →
        Filter.Tendsto (fun i => S.scalar (t i) (x i)) Filter.atTop Filter.atTop →
        ∃ L : BlowupLimit S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT) o kappa x t, PointedFlowScalarBounded L.model 1 := by
  obtain ⟨kappa, hkpos, hmain⟩ := h
  obtain ⟨kappa', hkpos', hmain'⟩ :=
    maximal_point_singularity_model_of_slab_compactness hT S hS o ⟨kappa, hkpos, hmain⟩
  refine ⟨kappa', hkpos', fun theta htheta x t htmem hmax hscalar => ?_⟩
  have hev : ∀ᶠ i in Filter.atTop, 0 < S.scalar (t i) (x i) :=
    hscalar.eventually (Filter.eventually_gt_atTop (0 : ℝ))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  have hposN : ∀ i : ℕ, 0 < S.scalar (t (i + N)) (x (i + N)) :=
    fun i => hN (i + N) (Nat.le_add_left N i)
  have hscalarN : Filter.Tendsto (fun i => S.scalar (t (i + N)) (x (i + N)))
      Filter.atTop Filter.atTop := hscalar.comp (Filter.tendsto_add_atTop_nat N)
  obtain ⟨L', hL'⟩ := hmain' theta htheta (fun i => x (i + N)) (fun i => t (i + N))
    (fun i => htmem (i + N)) (fun i => hmax (i + N)) hposN hscalarN
  exact ⟨{ model := L'.model
           ancient := L'.ancient
           normalized := L'.normalized
           orientation := L'.orientation
           subseq := fun i => L'.subseq i + N
           strictMono := fun _ _ hab => Nat.add_lt_add_right (L'.strictMono hab) N
           scale_pos := fun i => L'.scale_pos i
           map := L'.map
           exhaustion := L'.exhaustion
           base_mem := L'.base_mem
           base_eq := L'.base_eq
           oriented := L'.oriented
           capture := L'.capture
           convergence := L'.convergence }, hL'⟩

theorem arbitrary_high_curvature_blowup_of_maximalPointSlabCompactness
    [CompactSpace M] {T : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (o : TangentOrientationSection M)
    (h : MaximalPointSlabCompactness.{u} hT S hS o) :
    ∃ kappa : ℝ, 0 < kappa ∧ ∀ (x : ℕ → M) (t : ℕ → ℝ),
      (∀ i, t i ∈ Set.Ico 0 T) →
      Filter.Tendsto (fun i => S.scalar (t i) (x i)) Filter.atTop Filter.atTop →
        Nonempty (BlowupLimit S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT) o kappa x t) := by
  obtain ⟨kappa, hkpos, hmain⟩ := h
  refine ⟨kappa, hkpos, fun x t htmem hscalar => ?_⟩
  have hdim : Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 := by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  have hT2 : 0 < T / 2 := by linarith
  have hsub : Set.Icc 0 (T / 2) ⊆ (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT).carrier := by
    intro s hs
    exact ⟨hs.1, lt_of_le_of_lt hs.2 (by linarith)⟩
  obtain ⟨C, _hCnn, hC⟩ :=
    exists_curvature_bound_on_carrier_interval_of_isSolutionOn (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) S hS hsub
  let Msc : ℝ := (3 : ℝ) ^ 2 * Real.sqrt C
  have hbound : ∀ s ∈ Set.Icc 0 (T / 2), ∀ y : M, S.scalar s y ≤ Msc := by
    intro s hs y
    have h1 := scalar_abs_le_rm (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) (S.metric s) y
    have h2 : normSq0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric s) y 4
        (metricRm04At (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric s) y) ≤ C := by
      have h := hC s hs y
      simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric] using h
    have h3 : Module.finrank ℝ (TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y) = Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := rfl
    rw [h3, hdim] at h1
    refine le_trans (le_abs_self _) (le_trans h1 ?_)
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2) (by positivity)
  have hevbig : ∀ᶠ i in Filter.atTop, Msc < S.scalar (t i) (x i) :=
    hscalar.eventually (Filter.eventually_gt_atTop Msc)
  have hevtbig : ∀ᶠ i in Filter.atTop, T / 2 < t i := by
    filter_upwards [hevbig] with i hi
    by_contra hcon
    have hle : t i ≤ T / 2 := not_lt.mp hcon
    have hb := hbound (t i) ⟨(htmem i).1, hle⟩ (x i)
    linarith
  have hevpos : ∀ᶠ i in Filter.atTop, 0 < S.scalar (t i) (x i) :=
    hscalar.eventually (Filter.eventually_gt_atTop (0 : ℝ))
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1 hevtbig
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.1 hevpos
  set N : ℕ := max N1 N2 with hNdef
  have hN1le : N1 ≤ N := le_max_left N1 N2
  have hN2le : N2 ≤ N := le_max_right N1 N2
  have htposN : ∀ i : ℕ, 0 < t (i + N) :=
    fun i => hT2.trans (hN1 (i + N) (le_trans hN1le (Nat.le_add_left N i)))
  have hposN : ∀ i : ℕ, 0 < S.scalar (t (i + N)) (x (i + N)) :=
    fun i => hN2 (i + N) (le_trans hN2le (Nat.le_add_left N i))
  have hscalarN : Filter.Tendsto (fun i => S.scalar (t (i + N)) (x (i + N)))
      Filter.atTop Filter.atTop := hscalar.comp (Filter.tendsto_add_atTop_nat N)
  obtain ⟨L, phi, F, hphi, hanc, hnorm, _hconvT, hcmp, hcap, ori, hor⟩ :=
    hmain (T / 2) hT2 (fun i => x (i + N)) (fun i => t (i + N)) htposN
      (fun i => htmem (i + N)) hposN
      (fun i => (hN1 (i + N) (le_trans hN1le (Nat.le_add_left N i))).le) hscalarN
  let L' : BlowupLimit S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT) o kappa (fun i => x (i + N)) (fun i => t (i + N)) :=
    blowupLimitOfSlabCompactness hT hT2 S hS o (fun i => x (i + N)) (fun i => t (i + N))
      htposN (fun i => htmem (i + N))
      (fun i => (hN1 (i + N) (le_trans hN1le (Nat.le_add_left N i))).le) hscalarN hposN
      L hanc hnorm ori phi hphi F hcmp hcap hor
  exact ⟨{ model := L'.model
           ancient := L'.ancient
           normalized := L'.normalized
           orientation := L'.orientation
           subseq := fun i => L'.subseq i + N
           strictMono := fun _ _ hab => Nat.add_lt_add_right (L'.strictMono hab) N
           scale_pos := fun i => L'.scale_pos i
           map := L'.map
           exhaustion := L'.exhaustion
           base_mem := L'.base_mem
           base_eq := L'.base_eq
           oriented := L'.oriented
           capture := L'.capture
           convergence := L'.convergence }⟩

theorem buffered_canonical_pullback_of_windowedCanonicalPullback
    (h : windowedCanonicalPullback.{u}) :
    ∃ epsCan : ℝ, 0 < epsCan ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsCan →
      ∃ C1 C2 : ℝ, 1 ≤ C1 ∧ 1 ≤ C2 ∧ ∀ kappa : ℝ, 0 < kappa →
        ∃ delta : ℝ, 0 < delta ∧ delta < 1 ∧
          ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
            [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
            (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)),
            IsSolutionOn S D → ∀ (o : TangentOrientationSection M) (x : M) (t : ℝ),
            Set.Ioo (t - (delta * S.scalar t x)⁻¹) t ⊆ D.regular →
            OrientedWitness S D o delta kappa x t → Nonempty (CanonicalWitness S D eps C1 C2 x t) :=
  buffered_canonical_pullback_of_classification.{u}
    (kappaUniformCanonicalClassification_of_windowedCanonicalPullback.{u} h)

omit [T2Space M] [SigmaCompactSpace M] in
theorem isEmpty_windowedModelWitness_of_one_le {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)) (x : M) (t : ℝ) {eps kappa : ℝ} (h : 1 ≤ eps) :
    IsEmpty (WindowedModelWitness eps kappa S D x t) :=
  ⟨fun W => absurd W.eps_lt_one (not_lt.mpr h)⟩

omit [T2Space M] [SigmaCompactSpace M] in
theorem isEmpty_orientedWitness_of_one_le {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)) (o : TangentOrientationSection M) (x : M) (t : ℝ)
    {eps kappa : ℝ} (h : 1 ≤ eps) :
    IsEmpty (OrientedWitness S D o eps kappa x t) :=
  ⟨fun hw => by
    obtain ⟨W, _, _⟩ := hw
    exact absurd W.eps_lt_one (not_lt.mpr h)⟩

theorem isEmpty_canonicalWitness_of_one_le {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)) (x : M) (t : ℝ) {eps C1 C2 : ℝ} (h : 1 ≤ eps) :
    IsEmpty (CanonicalWitness S D eps C1 C2 x t) :=
  ⟨fun W => absurd W.eps_lt_one (not_lt.mpr h)⟩

theorem isEmpty_canonicalWitness_of_nonpos {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)) (x : M) (t : ℝ) {eps C1 C2 : ℝ} (h : eps ≤ 0) :
    IsEmpty (CanonicalWitness S D eps C1 C2 x t) :=
  ⟨fun W => absurd W.eps_pos (not_lt.mpr h)⟩

theorem not_pointedFlowScalarBounded_of_scalarAtBase_lt
    {P : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ancientTimeInterval} {r c : ℝ}
    (hbase : PointedFlowScalarAtBase (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P r) (hc : c < r) :
    ¬ PointedFlowScalarBounded (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P c := by
  intro h
  have h0 : (0 : ℝ) ∈ ancientTimeInterval.carrier := by simp
  have hle : P.S.scalar 0 P.basepoint ≤ c := (h 0 h0 P.basepoint).2
  have heq : P.S.scalar 0 P.basepoint = r := hbase
  linarith

end HighCurvatureModelFrontier

section HighCurvatureBlowupFrontierReduction

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Manifold.Background DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Topology.ProjectiveSpace (SphereAntipodalQuotient)
open scoped _root_.DifferentialGeometry.Manifold ContDiff ENNReal

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

theorem highCurvatureFlowSequence_scalar_at_base {T : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Set.Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i)) (i : ℕ) :
    PointedFlowScalarAtBase (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
      ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term i) 1 := by
  dsimp only [PointedFlowScalarAtBase, highCurvatureFlowSequence_basepoint]
  change (parabolicSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) S (t i) (S.scalar (t i) (x i)) (hpos i)
    ).scalar 0 (x i) = 1
  have hsol : (parabolicSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) S (t i) (S.scalar (t i) (x i)) (hpos i)
      ).scalar 0 (x i) =
      (S.scalar (t i) (x i))⁻¹ * S.scalar (parabolicTime (t i) (S.scalar (t i) (x i)) 0)
        (x i) :=
    congrFun (congrFun (parabolicSolution_scalar (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) S (t i)
      (S.scalar (t i) (x i)) (hpos i)) 0) (x i)
  rw [hsol]
  rw [show parabolicTime (t i) (S.scalar (t i) (x i)) 0 = t i from by
    dsimp only [parabolicTime]
    ring]
  exact inv_mul_cancel₀ (hpos i).ne'

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.metricScalar_base_eq_one_of_canonical_metricConvergence
    {X : PointedRiemannianSeq.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)}
    {L : PointedRiemannianManifold.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)}
    {phi : ℕ → ℕ}
    (F : Convergence.PointedRiemannianConvergenceMaps (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) X L phi)
    (hconv : ∀ K : Set L.M, IsCompact K → Convergence.metricSourceConvergesOn (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) F
      (CanonicalMetricCompactness.canonicalSourceData (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) F) K 2)
    (hbase : ∀ k, metricScalarAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.obj (phi k)).metric
      (X.obj (phi k)).basepoint = 1) :
    metricScalarAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) L.metric L.basepoint = 1 := by
  have hlim :=
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.pointedScalar_tendsto_of_canonical_metric_convergence
      (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (Phi := F) hconv L.basepoint
  have hev : (fun k => metricScalarAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.obj (phi k)).metric
      (F.map k L.basepoint)) = fun _ : ℕ => (1 : ℝ) := by
    funext k
    have hmap : F.map k L.basepoint = (X.obj (phi k)).basepoint := F.basepoint_map k
    rw [hmap]
    exact hbase k
  rw [hev] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

theorem pointedFlowScalarAtBase_of_metricConvergence_at_zero {T : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Set.Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i))
    (L : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval) (phi : ℕ → ℕ)
    (F : Convergence.PointedRiemannianConvergenceMaps (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
      ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).atTime 0)
      (L.atTime (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0) phi)
    (hconv : ∀ K : Set (L.atTime (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0).M, IsCompact K →
      Convergence.metricSourceConvergesOn (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) F
        (CanonicalMetricCompactness.canonicalSourceData (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) F) K 2) :
    PointedFlowScalarAtBase (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) L 1 := by
  have hbase : ∀ k, metricScalarAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
      (((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).atTime 0).obj (phi k)).metric
      (((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).atTime 0).obj (phi k)).basepoint
        = 1 := by
    intro k
    change PointedFlowScalarAtBase (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
      ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term (phi k)) 1
    exact highCurvatureFlowSequence_scalar_at_base hT S hS x t htmem htpos hpos (phi k)
  have h := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.metricScalar_base_eq_one_of_canonical_metricConvergence F hconv hbase
  change PointedFlowScalarAtBase (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) L 1
  exact h

def MaximalPointSlabCompactnessWithoutBaseNormalization {T : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (o : TangentOrientationSection M) : Prop :=
  ∃ kappa : ℝ, 0 < kappa ∧ ∀ theta : ℝ, 0 < theta →
    ∀ (x : ℕ → M) (t : ℕ → ℝ) (htpos : ∀ i, 0 < t i)
      (htmem0 : ∀ i, t i ∈ Set.Ico (0 : ℝ) T)
      (hpos : ∀ i, 0 < S.scalar (t i) (x i)),
      (∀ i, theta ≤ t i) →
      Filter.Tendsto (fun i => S.scalar (t i) (x i)) Filter.atTop Filter.atTop →
      ∃ (L : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval) (phi : ℕ → ℕ)
        (F : Convergence.PointedRiemannianConvergenceMaps (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
          ((highCurvatureFlowSequence hT S hS x t htmem0 htpos hpos).atTime 0)
          (L.atTime (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0) phi),
        StrictMono phi ∧ IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa L ∧
        (∀ t' : ℝ, t' ≤ 0 →
          ∃ Ft : Convergence.PointedRiemannianConvergenceMaps (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
            ((highCurvatureFlowSequence hT S hS x t htmem0 htpos hpos).atTime t')
            (L.atTime (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) t') phi,
            ∀ K : Set L.M, IsCompact K → Convergence.metricSourceConvergesOn (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) Ft
              (CanonicalMetricCompactness.canonicalSourceData (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) Ft) K 2) ∧
        (∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A →
          ∀ order : ℕ, ∀ eta : ℝ, 0 < eta → ∀ᶠ i in Filter.atTop,
            K ⊆ (F.partialDiffeomorph i).source ∧
            Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun s => L.S.metric s)
              (fun s =>
                ((highCurvatureFlowSequence hT S hS x t htmem0 htpos hpos).term
                  (phi i)).S.metric s)
              (F.partialDiffeomorph i) K (Set.Icc (-A) 0) order eta)) ∧
        (∀ r : ℝ, 0 < r → ∀ᶠ i in Filter.atTop,
          riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
              (rescaledMetric S (t (phi i)) (S.scalar (t (phi i)) (x (phi i)))
                (hpos (phi i)) 0) (x (phi i)) r ⊆
            (fun a => F.partialDiffeomorph i a) '' (F.partialDiffeomorph i).source) ∧
        (∃ ori : TangentOrientationSection L.M, ∀ i y,
          y ∈ (F.partialDiffeomorph i).source →
          ∃ hf : Function.Bijective (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F.partialDiffeomorph i) y),
            PreservesTangentOrientationAt ori o (F.partialDiffeomorph i) y hf)

theorem maximalPointSlabCompactness_of_withoutBaseNormalization {T : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (o : TangentOrientationSection M)
    (h : MaximalPointSlabCompactnessWithoutBaseNormalization.{u} hT S hS o) :
    MaximalPointSlabCompactness.{u} hT S hS o := by
  obtain ⟨kappa, hkpos, hmain⟩ := h
  refine ⟨kappa, hkpos, fun theta htheta x t htpos htmem0 hpos htlower hscalar => ?_⟩
  obtain ⟨L, phi, F, hphi, hanc, hconvT, hcmp, hcap, ori, hor⟩ :=
    hmain theta htheta x t htpos htmem0 hpos htlower hscalar
  obtain ⟨F0, hF0⟩ := hconvT 0 le_rfl
  exact ⟨L, phi, F, hphi, hanc,
    pointedFlowScalarAtBase_of_metricConvergence_at_zero hT S hS x t htmem0 htpos hpos L phi F0 hF0,
    hconvT, hcmp, hcap, ori, hor⟩

end HighCurvatureBlowupFrontierReduction

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Manifold.Background
open scoped _root_.DifferentialGeometry.Manifold ContDiff ENNReal

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

def BlowupLimitSelection {T : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (o : TangentOrientationSection M) (kappa : ℝ) : Prop :=
  ∀ theta : ℝ, 0 < theta →
    ∀ (x : ℕ → M) (t : ℕ → ℝ) (htpos : ∀ i, 0 < t i)
      (htmem0 : ∀ i, t i ∈ Set.Ico (0 : ℝ) T)
      (hpos : ∀ i, 0 < S.scalar (t i) (x i)),
      (∀ i, theta ≤ t i) →
      Filter.Tendsto (fun i => S.scalar (t i) (x i)) Filter.atTop Filter.atTop →
      ∃ (L : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval) (phi : ℕ → ℕ)
        (F : Convergence.PointedRiemannianConvergenceMaps (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
          ((highCurvatureFlowSequence hT S hS x t htmem0 htpos hpos).atTime 0)
          (L.atTime (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0) phi),
        StrictMono phi ∧
        (letI : TopologicalSpace L.M := L.topology; ConnectedSpace L.M) ∧
        (∀ t' ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier,
          MetricComplete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (L.atTime (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) t')) ∧
        (∀ t' ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier,
          PointedFlowNonnegativeCurvatureOperator (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) L t') ∧
        (∃ C : ℝ, PointedFlowScalarBounded (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) L C) ∧
        PointedFlowNoncollapsedAllScales (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) L kappa ∧
        (∀ t' : ℝ, t' ≤ 0 →
          ∃ Ft : Convergence.PointedRiemannianConvergenceMaps (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
            ((highCurvatureFlowSequence hT S hS x t htmem0 htpos hpos).atTime t')
            (L.atTime (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) t') phi,
            ∀ K : Set L.M, IsCompact K → Convergence.metricSourceConvergesOn (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) Ft
              (CanonicalMetricCompactness.canonicalSourceData (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) Ft) K 2) ∧
        (∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A →
          ∀ order : ℕ, ∀ eta : ℝ, 0 < eta → ∀ᶠ i in Filter.atTop,
            K ⊆ (F.partialDiffeomorph i).source ∧
            Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun s => L.S.metric s)
              (fun s =>
                ((highCurvatureFlowSequence hT S hS x t htmem0 htpos hpos).term
                  (phi i)).S.metric s)
              (F.partialDiffeomorph i) K (Set.Icc (-A) 0) order eta)) ∧
        (∀ r : ℝ, 0 < r → ∀ᶠ i in Filter.atTop,
          riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
              (rescaledMetric S (t (phi i)) (S.scalar (t (phi i)) (x (phi i)))
                (hpos (phi i)) 0) (x (phi i)) r ⊆
            (fun a => F.partialDiffeomorph i a) '' (F.partialDiffeomorph i).source) ∧
        (∃ ori : TangentOrientationSection L.M, ∀ i y,
          y ∈ (F.partialDiffeomorph i).source →
          ∃ hf : Function.Bijective (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F.partialDiffeomorph i) y),
            PreservesTangentOrientationAt ori o (F.partialDiffeomorph i) y hf)

theorem pointedFlowScalarAtBase_one_of_canonicalMetricSourceConverges {T : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Set.Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i))
    {L : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval} {phi : ℕ → ℕ}
    {F : Convergence.PointedRiemannianConvergenceMaps (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
      ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).atTime 0)
      (L.atTime (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0) phi}
    (hconv : ∀ K : Set L.M, IsCompact K → Convergence.metricSourceConvergesOn (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) F
      (CanonicalMetricCompactness.canonicalSourceData (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) F) K 2) :
    PointedFlowScalarAtBase (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) L 1 := by
  have hlim :=
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.pointedScalar_tendsto_of_canonical_metric_convergence
      (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
      (X := (highCurvatureFlowSequence hT S hS x t htmem htpos hpos).atTime 0)
      (L := L.atTime (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0) (subseq := phi) (Phi := F) hconv L.basepoint
  have hconst : ∀ k : ℕ, metricScalarAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
      (((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).atTime 0).obj
        (phi k)).metric (F.map k L.basepoint) = 1 := by
    intro k
    have hmap : F.map k L.basepoint =
        (((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).atTime 0).obj
          (phi k)).basepoint := by
      simpa only [Convergence.PointedRiemannianConvergenceMaps.map, DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.atTime]
        using F.basepoint_map k
    rw [hmap]
    exact DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.highCurvatureFlowSequence_scalar_at_base hT S hS x t htmem htpos hpos (phi k)
  rw [funext hconst] at hlim
  have hone : metricScalarAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (L.atTime (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0).metric L.basepoint = 1 :=
    (tendsto_nhds_unique tendsto_const_nhds hlim).symm
  change L.S.scalar 0 L.basepoint = 1
  simpa only [DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.atTime, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar] using hone

theorem maximalPointSlabCompactness_of_blowupLimitSelection {T : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (o : TangentOrientationSection M) {kappa : ℝ} (hkappa : 0 < kappa)
    (h : BlowupLimitSelection hT S hS o kappa) :
    MaximalPointSlabCompactness hT S hS o := by
  refine ⟨kappa, hkappa, fun theta htheta x t htpos htmem0 hpos htlower hdiverge => ?_⟩
  obtain ⟨L, phi, F, hphi, hconn, hcomplete, hnonneg, hscalar, hnoncoll, hconvT, hcmp,
    hcap, ori, hori⟩ := h theta htheta x t htpos htmem0 hpos htlower hdiverge
  obtain ⟨Ft, hFt⟩ := hconvT 0 le_rfl
  have hbase : PointedFlowScalarAtBase (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) L 1 :=
    pointedFlowScalarAtBase_one_of_canonicalMetricSourceConverges hT S hS x t htmem0 htpos
      hpos hFt
  have hzero : (0 : ℝ) ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier := by
    rw [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier]
    exact Set.mem_Iic.mpr le_rfl
  refine ⟨L, phi, F, hphi, ?_, hbase, hconvT, hcmp, hcap, ori, hori⟩
  exact { kappa_pos := hkappa
          carrier_eq := rfl
          regular_eq := rfl
          connected := hconn
          complete := hcomplete
          nonnegativeCurvatureOperator := hnonneg
          globalScalarBound := hscalar
          noncollapsed := hnoncoll
          notFlat := pointedFlowNotFlat_of_scalar_ne_zero (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) L hzero L.basepoint (by
            have h1 : L.S.scalar 0 L.basepoint = 1 := hbase
            rw [h1]
            norm_num) }

theorem exists_blowupLimitSelection_of_maximalPointSlabCompactness {T : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (o : TangentOrientationSection M)
    (h : MaximalPointSlabCompactness hT S hS o) :
    ∃ kappa : ℝ, 0 < kappa ∧ BlowupLimitSelection hT S hS o kappa := by
  obtain ⟨kappa', hkpos', hmain⟩ := h
  exact ⟨kappa', hkpos', fun theta htheta x t htpos htmem0 hpos htlower hdiverge => by
    obtain ⟨L, phi, F, hphi, hanc, hbase, hconvT, hcmp, hcap, ori, hori⟩ :=
      hmain theta htheta x t htpos htmem0 hpos htlower hdiverge
    exact ⟨L, phi, F, hphi, hanc.connected, hanc.complete, hanc.nonnegativeCurvatureOperator,
      hanc.globalScalarBound, hanc.noncollapsed, hconvT, hcmp, hcap, ori, hori⟩⟩

theorem maximalPointSlabCompactness_iff_exists_blowupLimitSelection {T : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (o : TangentOrientationSection M) :
    MaximalPointSlabCompactness hT S hS o ↔
      ∃ kappa : ℝ, 0 < kappa ∧ BlowupLimitSelection hT S hS o kappa := by
  constructor
  · intro h
    exact exists_blowupLimitSelection_of_maximalPointSlabCompactness hT S hS o h
  · rintro ⟨kappa, hkappa, h⟩
    exact maximalPointSlabCompactness_of_blowupLimitSelection hT S hS o hkappa h

theorem maximal_point_singularity_model_of_blowupLimitSelection
    {T : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (o : TangentOrientationSection M) {kappa : ℝ} (hkappa : 0 < kappa)
    (h : BlowupLimitSelection hT S hS o kappa) :
    ∃ kappa : ℝ, 0 < kappa ∧ ∀ theta : ℝ, 0 < theta →
      ∀ (x : ℕ → M) (t : ℕ → ℝ), (∀ i, t i ∈ Set.Ico theta T) →
        (∀ i s, s ∈ Set.Icc 0 (t i) → ∀ y, S.scalar s y ≤ S.scalar (t i) (x i)) →
        Filter.Tendsto (fun i => S.scalar (t i) (x i)) Filter.atTop Filter.atTop →
        ∃ L : BlowupLimit S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT) o kappa x t, PointedFlowScalarBounded L.model 1 :=
  maximal_point_singularity_model_of_maximalPointSlabCompactness hT S hS o
    (maximalPointSlabCompactness_of_blowupLimitSelection hT S hS o hkappa h)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
end
