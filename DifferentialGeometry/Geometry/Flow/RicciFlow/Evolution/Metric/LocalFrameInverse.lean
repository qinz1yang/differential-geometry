module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.InverseSmooth
public import DifferentialGeometry.Analysis.Normed.FiniteSum

@[expose] public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric

open scoped _root_.Manifold ContDiff BigOperators _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]

section Components

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
variable {n : WithTop ℕ∞} {u : Set M}

noncomputable def localFrameInv
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (frame : Idx → (x : M) → TangentSpace I x)
    (hframe : IsLocalFrameOn I E n frame u) :
    Real → DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx :=
  by
    classical
    exact fun t x i j =>
      if hx : x ∈ u then
        basisInvMetric (I := I) (M := M) (S.metric t) x
          (hframe.toBasisAt hx) i j
      else 0

omit [Fintype Idx] [DecidableEq Idx] in
omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] in
@[simp] theorem localFrameInv_of_mem
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (frame : Idx → (x : M) → TangentSpace I x)
    (hframe : IsLocalFrameOn I E n frame u)
    {x : M} (hx : x ∈ u) (t : Real) (i j : Idx) :
    localFrameInv (I := I) S frame hframe t x i j =
      basisInvMetric (I := I) (M := M) (S.metric t) x
        (hframe.toBasisAt hx) i j := by
  simp [localFrameInv, hx]

omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] in
theorem localFrameInv_real
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (frame : Idx → (x : M) → TangentSpace I x)
    (hframe : IsLocalFrameOn I E n frame u) :
    InvMetricLocal (I := I) S (localFrameInv (I := I) S frame hframe) frame u := by
  intro t x hx i j
  have hreal :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.basisInvMetric_isInverse (I := I) (M := M) (g := S.metric t) (x := x)
      (basis := hframe.toBasisAt hx)
  simpa [metricCompInFrame, localFrameInv_of_mem (I := I) S frame hframe hx,
    hframe.toBasisAt_coe] using hreal i j

omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold I 1 M] in
private theorem frameGram_time
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (frame : Idx → (x : M) → TangentSpace I x)
    {K : Set Real} (x : M)
    (hmetric : ∀ i j : Idx, ContDiffOn Real ∞
      (fun t : Real => metricCompInFrame (I := I) S frame t x i j) K) :
    ContDiffOn Real ∞
      (fun t : Real => frameGramCLM (I := I) S frame (t, x)) K := by
  classical
  unfold frameGramCLM
  apply ContDiffOn.sum
  intro i _hi
  apply ContDiffOn.sum
  intro j _hj
  exact (hmetric i j).smul contDiffOn_const

omit [Fintype Idx] [DecidableEq Idx] in
omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] in
theorem localFrameInv_time
    [Finite Idx]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (frame : Idx → (x : M) → TangentSpace I x)
    (hframe : IsLocalFrameOn I E n frame u)
    {K : Set Real}
    (hmetric : ∀ x : M, x ∈ u → ∀ i j : Idx, ContDiffOn Real ∞
      (fun t : Real => metricCompInFrame (I := I) S frame t x i j) K)
    (x : M) (i j : Idx) :
    ContDiffOn Real ∞
      (fun t : Real => localFrameInv (I := I) S frame hframe t x i j) K := by
  classical
  let := Fintype.ofFinite Idx
  by_cases hx : x ∈ u
  · have hgram := frameGram_time (I := I) S frame x (hmetric x hx)
    have hinvSmooth : ContDiffOn Real ∞
        (fun t : Real => ContinuousLinearMap.inverse
          (frameGramCLM (I := I) S frame (t, x))) K := by
      intro t ht
      have hinv :=
        frameGramCLM_isInvertible_at (I := I) S
          (localFrameInv (I := I) S frame hframe) frame (t, x)
          (fun a b => (localFrameInv_real (I := I) S frame hframe t x hx a b).1)
          (fun a b => (localFrameInv_real (I := I) S frame hframe t x hx a b).2)
      have hinvAt : ContDiffAt Real ∞ ContinuousLinearMap.inverse
          (frameGramCLM (I := I) S frame (t, x)) :=
        hinv.contDiffAt_map_inverse
      simpa [Function.comp_def] using
        hinvAt.comp_contDiffWithinAt t (hgram t ht)
    have happ : ContDiffOn Real ∞
        (fun t : Real => ContinuousLinearMap.inverse
          (frameGramCLM (I := I) S frame (t, x)) (Pi.single j 1)) K :=
      hinvSmooth.clm_apply contDiffOn_const
    have hcoord : ContDiffOn Real ∞
        (fun t : Real => ContinuousLinearMap.inverse
          (frameGramCLM (I := I) S frame (t, x)) (Pi.single j 1) i) K :=
      (contDiffOn_const (c := LinearMap.toContinuousLinearMap
        (LinearMap.proj (R := Real) (φ := fun _ : Idx => Real) i))).clm_apply happ
    refine hcoord.congr ?_
    intro t _ht
    rw [frameGInvCLM_eq_inverse_at (I := I) S
      (localFrameInv (I := I) S frame hframe) frame (t, x)
      (fun a b => (localFrameInv_real (I := I) S frame hframe t x hx a b).1)
      (fun a b => (localFrameInv_real (I := I) S frame hframe t x hx a b).2)]
    simpa using
      (Finset.sum_mul_pi_single (Idx := Idx)
        (fun k => localFrameInv (I := I) S frame hframe t x i k) j).symm
  · simpa [localFrameInv, hx] using
      (contDiffOn_const (c := (0 : Real)) :
        ContDiffOn Real ∞ (fun _ : Real => (0 : Real)) K)

noncomputable def localFrameInvDt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval)
    (frame : Idx → (x : M) → TangentSpace I x)
    (hframe : IsLocalFrameOn I E n frame u) :
    Real → M → Idx → Idx → Real :=
  fun t x i j => derivWithin
    (fun s : Real => localFrameInv (I := I) S frame hframe s x i j)
    D.carrier t

omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] in
theorem localFrameTimeRegularity
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (frame : Idx → (x : M) → TangentSpace I x)
    (hframe : IsLocalFrameOn I E n frame u)
    (hmetric : ∀ x : M, x ∈ u → ∀ i j : Idx, ContDiffOn Real ∞
      (fun t : Real => metricCompInFrame (I := I) S frame t x i j) D.carrier)
    (hunique : ∀ t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D,
      UniqueDiffWithinAt Real D.carrier (t : Real)) :
    MetricFrameTimeRegularityInFrameOnLocal
      (I := I) S D (localFrameInv (I := I) S frame hframe)
      (localFrameInvDt (I := I) S D frame hframe) frame u where
  metricSmooth := hmetric
  nondegenerateGram := localFrameInv_real (I := I) S frame hframe
  inverseMetricDerivative := by
    intro t x _hx i j
    have hdiff :=
      (localFrameInv_time (I := I) S frame hframe hmetric x i j).differentiableOn
        (by simp) (t : Real) (D.regular_subset t.2)
    simpa [localFrameInvDt] using hdiff.hasDerivWithinAt
  uniqueTimeDerivatives := hunique

end Components

end DifferentialGeometry.RicciFlow
