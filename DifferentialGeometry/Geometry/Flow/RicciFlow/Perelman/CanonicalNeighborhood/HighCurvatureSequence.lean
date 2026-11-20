module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BlowupConvergence
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.ReferenceChange

@[expose] public section

section HighCurvatureSequence

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval}

noncomputable def highCurvatureInterval {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (x : ℕ → M) (t : ℕ → ℝ) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i)) (i : ℕ) : RealTimeInterval :=
  RealTimeInterval.closed (-(t i * S.scalar (t i) (x i))) 0
    (by
      have h1 : 0 < t i * S.scalar (t i) (x i) := mul_pos (htpos i) (hpos i)
      linarith)

omit [T2Space M] [SigmaCompactSpace M] in
@[simp] theorem highCurvatureInterval_carrier {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (x : ℕ → M) (t : ℕ → ℝ) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i)) (i : ℕ) :
    (highCurvatureInterval hT S x t htpos hpos i).carrier =
      Set.Icc (-(t i * S.scalar (t i) (x i))) 0 :=
  rfl

omit [T2Space M] [SigmaCompactSpace M] in
@[simp] theorem highCurvatureInterval_regular {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (x : ℕ → M) (t : ℕ → ℝ) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i)) (i : ℕ) :
    (highCurvatureInterval hT S x t htpos hpos i).regular =
      Set.Ioo (-(t i * S.scalar (t i) (x i))) 0 :=
  rfl

omit [T2Space M] [SigmaCompactSpace M] in
theorem highCurvatureInterval_carrier_subset {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (x : ℕ → M) (t : ℕ → ℝ) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i))
    (htmem : ∀ i, t i ∈ Set.Ico (0 : ℝ) T) (i : ℕ) :
    (highCurvatureInterval hT S x t htpos hpos i).carrier ⊆
      (parabolicInterval (RealTimeInterval.closedOpen 0 T hT) (t i)
        (S.scalar (t i) (x i)) (htmem i)).carrier := by
  intro s hs
  have hQ : 0 < S.scalar (t i) (x i) := hpos i
  have htT : t i < T := (htmem i).2
  have hlow : 0 ≤ t i + s / S.scalar (t i) (x i) := by
    have h1 : -(t i * S.scalar (t i) (x i)) ≤ s := hs.1
    have h2 : -t i ≤ s / S.scalar (t i) (x i) := by
      rw [le_div_iff₀ hQ]
      nlinarith [h1]
    linarith
  have hhigh : t i + s / S.scalar (t i) (x i) < T := by
    have h1 : s ≤ 0 := hs.2
    have h2 : s / S.scalar (t i) (x i) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h1 hQ.le
    linarith
  simpa only [parabolicInterval_carrier, parabolicTime, Set.mem_ofPred_eq,
    Set.mem_Ico] using ⟨hlow, hhigh⟩

omit [T2Space M] [SigmaCompactSpace M] in
theorem highCurvatureInterval_regular_subset {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (x : ℕ → M) (t : ℕ → ℝ) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i))
    (htmem : ∀ i, t i ∈ Set.Ico (0 : ℝ) T) (i : ℕ) :
    (highCurvatureInterval hT S x t htpos hpos i).regular ⊆
      (parabolicInterval (RealTimeInterval.closedOpen 0 T hT) (t i)
        (S.scalar (t i) (x i)) (htmem i)).regular := by
  intro s hs
  have hQ : 0 < S.scalar (t i) (x i) := hpos i
  have htT : t i < T := (htmem i).2
  have hlow : 0 < t i + s / S.scalar (t i) (x i) := by
    have h1 : -(t i * S.scalar (t i) (x i)) < s := hs.1
    have h2 : -t i < s / S.scalar (t i) (x i) := by
      rw [lt_div_iff₀ hQ]
      nlinarith [h1]
    linarith
  have hhigh : t i + s / S.scalar (t i) (x i) < T := by
    have h1 : s < 0 := hs.2
    have h2 : s / S.scalar (t i) (x i) < 0 := div_neg_of_neg_of_pos h1 hQ
    linarith
  simpa only [parabolicInterval_regular, parabolicTime, Set.mem_ofPred_eq,
    Set.mem_Ioo] using ⟨hlow, hhigh⟩

noncomputable def highCurvatureFlowSequence {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (hS : IsSolutionOn S) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Set.Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i)) : FlowSequence.{u} where
  interval i := highCurvatureInterval hT S x t htpos hpos i
  term i :=
    { M := M
      basepoint := x i
      S := (parabolicSolution (I := Topology.Manifold.ThreeSpaceModel) (M := M) S (t i)
        (S.scalar (t i) (x i)) (hpos i) (htmem i)).timeRestrict
          (highCurvatureInterval hT S x t htpos hpos i)
      isSolution := isSolutionOn_timeRestrict (I := Topology.Manifold.ThreeSpaceModel) (M := M)
        (parabolicSolution_isSolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) S hS (t i)
          (S.scalar (t i) (x i)) (hpos i) (htmem i))
        (highCurvatureInterval_carrier_subset hT S x t htpos hpos htmem i)
        (highCurvatureInterval_regular_subset hT S x t htpos hpos htmem i) }

@[simp] theorem highCurvatureFlowSequence_interval {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (hS : IsSolutionOn S) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Set.Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i)) (i : ℕ) :
    (highCurvatureFlowSequence hT S hS x t htmem htpos hpos).interval i =
      highCurvatureInterval hT S x t htpos hpos i :=
  rfl

@[simp] theorem highCurvatureFlowSequence_basepoint {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (hS : IsSolutionOn S) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Set.Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i)) (i : ℕ) :
    ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term i).basepoint =
      x i :=
  rfl

@[simp] theorem highCurvatureFlowSequence_metric {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (hS : IsSolutionOn S) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Set.Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i)) (i : ℕ) :
    ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term i).S.base.metric =
      rescaledMetric (I := Topology.Manifold.ThreeSpaceModel) S (t i) (S.scalar (t i) (x i)) (hpos i) :=
  rfl

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
end HighCurvatureSequence

section HighCurvatureLimitConvergence

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

theorem highCurvatureFlowSequence_ancient_limit_pointed_convergence
    {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (hS : IsSolutionOn S) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i))
    (P : MetricCompactLimit
      ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).atTime 0))
    (N : ℕ → ℕ)
    (F : ∀ n, ℕ → ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel (metricSourceOpenSubset P.maps n))
    (hsource : ∀ n i, (metricSourceOpenSubset P.maps n : Set P.limit.M) ⊆
      (P.maps.partialDiffeomorph (i + N n)).source)
    (hmetric : ∀ n i s (y : metricSourceOpenSubset P.maps n) (v w : TangentSpace Topology.Manifold.ThreeSpaceModel y),
      (F n i s).inner y v w =
        (((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term
          (P.subseq (i + N n))).S.base.metric s).inner
          (P.maps.partialDiffeomorph (i + N n) y)
          (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N n)) y v)
          (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N n)) y w))
    (rho : ℕ → ℕ) (hrho : StrictMono rho)
    (G : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel P.limit.M)
    (hconv : ∀ n, ∀ K : Set (metricSourceOpenSubset P.maps n), IsCompact K →
      ∀ p : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∃ j : ℕ, ∀ i ≥ j,
        ∀ s ∈ Icc (-((n + 1 : ℕ) : ℝ)) 0,
          metricDerivNormSupOn K p (F n (rho i - N n) s)
            ((G s).restrictOpen (metricSourceOpenSubset P.maps n))
            (P.limit.metric.restrictOpen (metricSourceOpenSubset P.maps n)) < epsilon) :
    ∀ s ≤ 0,
      let Q : PointedRiemannianManifold Topology.Manifold.ThreeSpaceModel := { P.limit with metric := G s }
      ∃ Psi : PointedRiemannianConvergenceMaps
          ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).atTime s) Q (P.subseq ∘ rho),
        (∀ i, Psi.partialDiffeomorph i = P.maps.partialDiffeomorph (rho i)) ∧
        ∃ C : MetricConvergenceData Psi,
          ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Psi i := by
  intro s hs
  let U := metricSourceOpenSubset P.maps
  let Q : PointedRiemannianManifold Topology.Manifold.ThreeSpaceModel := { P.limit with metric := G s }
  let X := highCurvatureFlowSequence hT S hS x t htmem htpos hpos
  let Psi : PointedRiemannianConvergenceMaps (X.atTime s) Q (P.subseq ∘ rho) := {
    partialDiffeomorph := fun i => P.maps.partialDiffeomorph (rho i)
    source_exhausts := P.maps.source_exhausts.comp_subseq hrho
    base_mem := fun i => P.maps.base_mem (rho i)
    basepoint_map := fun i => P.maps.basepoint_map (rho i) }
  refine ⟨Psi, fun _ => rfl, ?_⟩
  apply exists_canonicalMetricConvergenceData_of_local_pullback Psi
  intro K hK
  obtain ⟨nk, hnk⟩ := P.maps.source_exhausts.subset K hK
  obtain ⟨nt, hnt⟩ := exists_nat_ge (-s)
  let n := max nk nt
  have hKn : K ⊆ U n := hnk n (le_max_left _ _)
  have hsn : s ∈ Icc (-((n + 1 : ℕ) : ℝ)) 0 := by
    have hntn : (nt : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    rw [Nat.cast_add, Nat.cast_one]
    exact ⟨by linarith, hs⟩
  let A : ℕ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel (U n) := fun i => F n (rho i - N n) s
  have hc : MetricCInfConvergenceOnCompacts A ((G s).restrictOpen (U n))
      (P.limit.metric.restrictOpen (U n)) := by
    intro L hL p epsilon hepsilon
    obtain ⟨j, hj⟩ := hconv n L hL p epsilon hepsilon
    exact ⟨j, fun i hi => hj i hi s hsn⟩
  refine ⟨U n, hKn, A, hc.change_reference ((G s).restrictOpen (U n)), ?_⟩
  filter_upwards [eventually_ge_atTop (N n)] with i hi
  have heq : rho i - N n + N n = rho i := Nat.sub_add_cancel (hi.trans (hrho.id_le i))
  constructor
  · have h := hsource n (rho i - N n)
    rw [heq] at h
    exact h
  · intro y v w
    have h := hmetric n (rho i - N n) s y v w
    rw [heq] at h
    exact h

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
end HighCurvatureLimitConvergence
