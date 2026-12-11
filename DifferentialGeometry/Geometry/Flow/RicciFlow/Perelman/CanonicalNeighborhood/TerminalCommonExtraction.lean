module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Solution.CountableTerminalConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.AncientGluing
public import DifferentialGeometry.Geometry.Metric.Convergence.Restriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BlowupConvergence

public section


set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open Set Filter
open DifferentialGeometry.Geometry.Metric.Convergence DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

theorem exists_common_metric_subsequence_on_terminal_maps_of_terminal_convergence
    (X : Compactness.Foundations.FlowSequence.{u})
    (P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricCompactLimit (X.atTime 0))
    (U : ℕ → TopologicalSpace.Opens P.limit.M)
    (D : ℕ → Analysis.TimeInterval.RealTimeInterval)
    (S : ∀ n : ℕ, ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U n))
    (hS : ∀ n i, IsSolutionOn (S n i) (D n))
    (R : ∀ n : ℕ, SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (U n))
    (a b : ℕ → ℝ) (hab : ∀ n, a n < b n)
    (hslab : ∀ n, Set.Icc (a n) (b n) ⊆ (D n).carrier)
    (hreg : ∀ n, Set.Ico (a n) (b n) ⊆ (D n).regular)
    (hterminal : ∀ n, MetricCInfConvergenceOnCompacts
      (fun i => (S n i).metric (b n)) (R n) (R n))
    (hcurv : ∀ n, ∀ K : Set (U n), IsCompact K → ∀ q : ℕ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
        ∀ t ∈ Set.Icc (a n) (b n), ∀ x ∈ K,
          CurvatureOperator.Derivatives.curvDerivNorm q ((S n i).metric t) x ≤ C)
    (N : ℕ → ℕ)
    (hsource : ∀ n i, (U n : Set P.limit.M) ⊆
      (P.maps.partialDiffeomorph (i + N n)).source)
    (hmetric : ∀ n j t (x : U n) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
      t ∈ Icc (a n) (b n) →
      (x : P.limit.M) ∈
        (P.maps.partialDiffeomorph (j + N n)).source →
      ((S n j).metric t).inner x v w =
        ((X.term (P.subseq (j + N n))).S.metric t).inner
          (P.maps.partialDiffeomorph (j + N n) x)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (j + N n)) x v)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (j + N n)) x w)) :
    ∃ rho : ℕ → ℕ, StrictMono rho ∧
      ∃ g : ∀ n : ℕ, ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (U n),
        (∀ n, g n (b n) = R n) ∧
        (∀ n, ∀ K : Set (U n), IsCompact K → ∀ p : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
          ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Set.Icc (a n) (b n),
            metricDerivNormSupOn K p ((S n (rho i - N n)).metric t)
              (g n t) (R n) < epsilon) ∧
        (∀ n m : ℕ, ∀ W : TopologicalSpace.Opens P.limit.M,
          (hWn : W ≤ U n) → (hWm : W ≤ U m) →
          ∀ t, t ∈ Set.Icc (a n) (b n) → t ∈ Set.Icc (a m) (b m) →
            (g n t).restrictOpenOfSubset hWn =
              (g m t).restrictOpenOfSubset hWm) := by
  let _ (n : ℕ) : SigmaCompactSpace (U n) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (U n).isOpen)
  obtain ⟨rho, hrho, hG⟩ :=
    exists_common_metric_subsequence_on_open_sets_of_terminal_convergence
      (U := U) (D := D) (S := S) (hS := hS) (R := R)
      (a := a) (b := b) (hab := hab) (hslab := hslab) (hreg := hreg)
      (hterminal := hterminal) (hcurv := hcurv) (N := N)
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice hG
  have hg0 := fun n => (hg n).1
  have hconv := fun n => (hg n).2
  refine ⟨rho, hrho, g, hg0, hconv, ?_⟩
  intro n m W hWn hWm t htn htm
  let _ : SigmaCompactSpace (U n) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (U n).isOpen)
  let _ : SigmaCompactSpace (U m) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (U m).isOpen)
  have hconvN : MetricCInfConvergenceOnCompacts
      (fun i => (S n (rho i - N n)).metric t) (g n t) (R n) := by
    intro K hK p epsilon hepsilon
    obtain ⟨j, hj⟩ := hconv n K hK p epsilon hepsilon
    exact ⟨j, fun i hi => hj i hi t htn⟩
  have hconvM : MetricCInfConvergenceOnCompacts
      (fun i => (S m (rho i - N m)).metric t) (g m t) (R m) := by
    intro K hK p epsilon hepsilon
    obtain ⟨j, hj⟩ := hconv m K hK p epsilon hepsilon
    exact ⟨j, fun i hi => hj i hi t htm⟩
  have heq : (fun i =>
      ((S n (rho i - N n)).metric t).restrictOpenOfSubset hWn) =ᶠ[atTop]
      (fun i => ((S m (rho i - N m)).metric t).restrictOpenOfSubset hWm) := by
    filter_upwards [eventually_ge_atTop (N n), eventually_ge_atTop (N m)] with i hin him
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    simp only [SmoothRiemannianMetric.restrictSubset_inner]
    have hn := hmetric n (rho i - N n) t (TopologicalSpace.Opens.inclusion hWn x) v w htn
      (hsource n (rho i - N n)
        (TopologicalSpace.Opens.inclusion hWn x).property)
    have hm := hmetric m (rho i - N m) t (TopologicalSpace.Opens.inclusion hWm x) v w htm
      (hsource m (rho i - N m)
        (TopologicalSpace.Opens.inclusion hWm x).property)
    rw [Nat.sub_add_cancel (hin.trans (hrho.id_le i))] at hn
    rw [Nat.sub_add_cancel (him.trans (hrho.id_le i))] at hm
    exact hn.trans hm.symm
  exact metricCInf_unique_restrictOpenOfSubset_of_eventuallyEq
    hWn hWm hconvN hconvM heq

theorem exists_common_solution_subsequence_on_terminal_maps_of_terminal_convergence
    (X : Compactness.Foundations.FlowSequence.{u})
    (P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricCompactLimit (X.atTime 0))
    (U : ℕ → TopologicalSpace.Opens P.limit.M)
    (hpU : ∀ n, P.limit.basepoint ∈ U n)
    (D : ℕ → Analysis.TimeInterval.RealTimeInterval)
    (S : ∀ n : ℕ, ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U n))
    (hS : ∀ n i, IsSolutionOn (S n i) (D n))
    (R : ∀ n : ℕ, SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (U n))
    (a b : ℕ → ℝ) (hab : ∀ n, a n < b n)
    (hslab : ∀ n, Set.Icc (a n) (b n) ⊆ (D n).carrier)
    (hreg : ∀ n, Set.Ico (a n) (b n) ⊆ (D n).regular)
    (hterminal : ∀ n, MetricCInfConvergenceOnCompacts
      (fun i => (S n i).metric (b n)) (R n) (R n))
    (hcurv : ∀ n, ∀ K : Set (U n), IsCompact K → ∀ q : ℕ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
        ∀ t ∈ Set.Icc (a n) (b n), ∀ x ∈ K,
          CurvatureOperator.Derivatives.curvDerivNorm q ((S n i).metric t) x ≤ C)
    (N : ℕ → ℕ)
    (hsource : ∀ n i, (U n : Set P.limit.M) ⊆
      (P.maps.partialDiffeomorph (i + N n)).source)
    (hmetric : ∀ n j t (x : U n) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
      t ∈ Icc (a n) (b n) →
      (x : P.limit.M) ∈
        (P.maps.partialDiffeomorph (j + N n)).source →
      ((S n j).metric t).inner x v w =
        ((X.term (P.subseq (j + N n))).S.metric t).inner
          (P.maps.partialDiffeomorph (j + N n) x)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (j + N n)) x v)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (j + N n)) x w)) :
    ∃ rho : ℕ → ℕ, StrictMono rho ∧
      ∃ g : ∀ n : ℕ, ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (U n),
        (∀ n, g n (b n) = R n) ∧
        (∀ n, IsSolutionOn ({ metric := g n } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U n)) (Analysis.TimeInterval.RealTimeInterval.closed (a n) (b n) (hab n).le)) ∧
        (∀ n, ∀ K : Set (U n), IsCompact K → ∀ p : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
          ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Set.Icc (a n) (b n),
            metricDerivNormSupOn K p ((S n (rho i - N n)).metric t)
              (g n t) (R n) < epsilon) ∧
        (∀ n m : ℕ, ∀ W : TopologicalSpace.Opens P.limit.M,
          (hWn : W ≤ U n) → (hWm : W ≤ U m) →
          ∀ t, t ∈ Set.Icc (a n) (b n) → t ∈ Set.Icc (a m) (b m) →
            (g n t).restrictOpenOfSubset hWn =
              (g m t).restrictOpenOfSubset hWm) := by
  let _ (n : ℕ) : SigmaCompactSpace (U n) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (U n).isOpen)
  let _ : T2Space (TangentBundle DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.limit.M) := P.limit.t2TangentBundle
  obtain ⟨rho, hrho, g, hg0, hconv, hoverlap⟩ :=
    exists_common_metric_subsequence_on_terminal_maps_of_terminal_convergence
      X P U D S hS R a b hab hslab hreg hterminal hcurv N hsource hmetric
  refine ⟨rho, hrho, g, hg0, ?_, hconv, hoverlap⟩
  intro n
  let Q : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) := {
    M := U n
    topology := inferInstance
    charted := inferInstance
    smooth := inferInstance
    sigmaCompact := inferInstance
    t2 := inferInstance
    t2TangentBundle := inferInstance
    basepoint := ⟨P.limit.basepoint, hpU n⟩
    metric := R n }
  exact DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.isSolutionOn_of_fixed_domain_metric_convergence Q
    (fun i => S n (rho i - N n)) (fun i => hS n (rho i - N n))
    (hab n) (hslab n) (Ioo_subset_Ico_self.trans (hreg n))
    id strictMono_id (g n) (hconv n) (by
      intro K hK p
      exact Eventually.of_forall fun i => by
        obtain ⟨L, _hL, hb⟩ := exists_metric_time_lipschitz_constant_on_compact_of_solution
          (S n (rho i - N n)) (hS n (rho i - N n)) (hab n)
          (hslab n) (hreg n) Q.metric hK p
        exact ⟨L, fun s hs t ht q hq x hx => hb q hq s hs t ht x hx⟩)

theorem exists_ancient_solution_subsequence_on_terminal_maps_of_terminal_convergence
    (X : Compactness.Foundations.FlowSequence.{u}) (P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricCompactLimit (X.atTime 0))
    (U : ℕ → TopologicalSpace.Opens P.limit.M) (hU : Monotone U)
    (hcover : ∀ x : P.limit.M, ∃ n, x ∈ U n)
    (hpU : ∀ n, P.limit.basepoint ∈ U n)
    (D : ℕ → Analysis.TimeInterval.RealTimeInterval)
    (S : ∀ n : ℕ, ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U n))
    (hS : ∀ n i, IsSolutionOn (S n i) (D n))
    (hslab : ∀ n, Icc (-((n + 1 : ℕ) : ℝ)) 0 ⊆ (D n).carrier)
    (hreg : ∀ n, Ico (-((n + 1 : ℕ) : ℝ)) 0 ⊆ (D n).regular)
    (hterminal : ∀ n, MetricCInfConvergenceOnCompacts
      (fun i => (S n i).metric 0)
      (P.limit.metric.restrictOpen (U n)) (P.limit.metric.restrictOpen (U n)))
    (hcurv : ∀ n, ∀ K : Set (U n), IsCompact K → ∀ q : ℕ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
        ∀ t ∈ Icc (-((n + 1 : ℕ) : ℝ)) 0, ∀ x ∈ K,
          CurvatureOperator.Derivatives.curvDerivNorm q ((S n i).metric t) x ≤ C)
    (N : ℕ → ℕ)
    (hsource : ∀ n i, (U n : Set P.limit.M) ⊆
      (P.maps.partialDiffeomorph (i + N n)).source)
    (hmetric : ∀ n j t (x : U n) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
      t ∈ Icc (-((n + 1 : ℕ) : ℝ)) 0 →
      (x : P.limit.M) ∈ (P.maps.partialDiffeomorph (j + N n)).source →
      ((S n j).metric t).inner x v w =
        ((X.term (P.subseq (j + N n))).S.metric t).inner
          (P.maps.partialDiffeomorph (j + N n) x)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (j + N n)) x v)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (j + N n)) x w)) :
    ∃ rho : ℕ → ℕ, StrictMono rho ∧ ∃ G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.limit.M,
      G 0 = P.limit.metric ∧
      IsSolutionOn ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.limit.M)) (Analysis.TimeInterval.RealTimeInterval.infiniteClosed 0 0 le_rfl) ∧
      ∀ n, ∀ K : Set (U n), IsCompact K → ∀ p : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
        ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc (-((n + 1 : ℕ) : ℝ)) 0,
          metricDerivNormSupOn K p ((S n (rho i - N n)).metric t)
            ((G t).restrictOpen (U n)) (P.limit.metric.restrictOpen (U n)) < epsilon := by
  obtain ⟨rho, hrho, g, hg0, hgsol, hconv, hoverlap⟩ :=
    exists_common_solution_subsequence_on_terminal_maps_of_terminal_convergence X P U hpU
      D S hS (fun n => P.limit.metric.restrictOpen (U n))
      (fun n => -((n + 1 : ℕ) : ℝ)) (fun _ => 0)
      (fun n => neg_neg_of_pos (Nat.cast_pos.mpr (Nat.succ_pos n)))
      hslab hreg hterminal hcurv N hsource hmetric
  obtain ⟨G, hGsol, hG⟩ := exists_ancient_solution_of_compatible_open_cover
    U hU hcover g hgsol (fun n m t hn hm =>
      hoverlap n m (U n ⊓ U m) inf_le_left inf_le_right t hn hm)
  refine ⟨rho, hrho, G, ?_, hGsol, ?_⟩
  · apply SmoothRiemannianMetric.ext_inner
    intro x v w
    obtain ⟨n, hxn⟩ := hcover x
    have heq := (hG n 0 ⟨neg_nonpos.mpr (Nat.cast_nonneg _), le_rfl⟩).trans (hg0 n)
    exact congrArg (fun h : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (U n) => h.inner ⟨x, hxn⟩ v w) heq
  · intro n K hK p epsilon hepsilon
    obtain ⟨j, hj⟩ := hconv n K hK p epsilon hepsilon
    refine ⟨j, fun i hi t ht => ?_⟩
    rw [hG n t ht]
    exact hj i hi t ht

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
