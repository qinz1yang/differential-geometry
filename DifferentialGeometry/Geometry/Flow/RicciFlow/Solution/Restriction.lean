module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.LocalFrameInverse

@[expose] public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle Set
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

omit [SigmaCompactSpace M] in
theorem isSolutionOn_timeRestrict
    {D D' : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    (hS : IsSolutionOn (I := I) S D)
    (hcar : D'.carrier ⊆ D.carrier)
    (hreg : D'.regular ⊆ D.regular) :
    IsSolutionOn (I := I) S D' where
  smoothMetric := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x X Y
      simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family] using
        (hS.smoothMetric.coeff x X Y).mono hreg
    · intro x X Y
      simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family] using
        (hS.smoothMetric.coeff_cont x X Y).mono hcar
    · simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family] using
        DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.mono
          (I := I) (M := M) hS.smoothMetric.metricTensor_cont hcar
    · intro Idx _ frame u hframe i j
      simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family] using
        (hS.smoothMetric.frameCompSmooth frame hframe i j).mono
          (Set.prod_mono hreg Set.Subset.rfl)
  smoothConnection := by
    intro t
    let t' : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.FlowTime D :=
      ⟨(t : Real), hcar t.2⟩
    simpa [t', DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family,
      DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn.connectionAt] using
      hS.smoothConnection t'
  equation := by
    intro t x X Y
    let t' : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D :=
      ⟨(t : Real), hreg t.2⟩
    simpa [t', MetricVariationEquationOn, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family,
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt, DifferentialGeometry.Geometry.Metric.SolutionBasic.RicciAtFamily.toTensorField] using
      (hS.equation t' x X Y).mono hcar
  scalarCont := by
    simpa [] using
      hS.scalarCont.mono (Set.prod_mono hcar Set.Subset.rfl)
  scalarTime := by
    intro K t ht hK x
    simpa [] using
      hS.scalarTime ht (fun s hs => hcar (hK hs)) x
  ricciCont := by
    simpa [] using
      DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.mono
        (I := I) (M := M) hS.ricciCont hcar
  rm04Cont := by
    simpa [] using
      DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.mono
        (I := I) (M := M) hS.rm04Cont hcar
  ricciNormSpace := by
    intro t ht x
    change MDiffAt (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S t) x
    exact hS.ricciNormSpace t (hcar ht) x
  ricciNormGrad := by
    intro t ht x
    have h := hS.ricciNormGrad t (hcar ht) x
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)

omit [SigmaCompactSpace M] in
theorem isSolutionOn_tailRestrict
    {alpha t₀ omega : Real} {hαω : alpha < omega}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    (hS : IsSolutionOn (I := I) S (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen alpha omega hαω))
    (hαt₀ : alpha < t₀) (ht₀ω : t₀ < omega) :
    IsSolutionOn (I := I)
      S (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen t₀ omega ht₀ω) := by
  apply isSolutionOn_timeRestrict (I := I) hS
  · intro t ht
    exact ⟨le_of_lt (lt_of_lt_of_le hαt₀ ht.1), ht.2⟩
  · intro t ht
    exact ⟨lt_trans hαt₀ ht.1, ht.2⟩

omit [SigmaCompactSpace M] in
theorem tailFrameTimeRegularity
    [IsManifold I 1 M] {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {n : WithTop ℕ∞} {u : Set M}
    {alpha t₀ omega : Real} {hαω : alpha < omega}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    (hS : IsSolutionOn (I := I) S (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen alpha omega hαω))
    (hαt₀ : alpha < t₀) (ht₀ω : t₀ < omega)
    (frame : Idx → (x : M) → TangentSpace I x)
    (hframe : IsLocalFrameOn I E n frame u) :
    MetricFrameTimeRegularityInFrameOnLocal
      (I := I)
      S (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen t₀ omega ht₀ω)
      (localFrameInv (I := I)
        S
        frame hframe)
      (localFrameInvDt (I := I)
        S (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen t₀ omega ht₀ω)
        frame hframe)
      frame u := by
  apply localFrameTimeRegularity (I := I)
  · intro x _hx i j
    have hsmooth := hS.smoothMetric.coeff x (frame i x) (frame j x)
    have hsub :
        (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen t₀ omega ht₀ω).carrier
          ⊆
          (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen alpha omega
            hαω).regular := by
      intro t ht
      exact ⟨lt_of_lt_of_le hαt₀ ht.1, ht.2⟩
    simpa [metricCompInFrame, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family] using
      hsmooth.mono hsub
  · intro t
    exact (uniqueDiffOn_Ico t₀ omega).uniqueDiffWithinAt
      ((DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen t₀ omega
        ht₀ω).regular_subset t.2)

end DifferentialGeometry.RicciFlow
