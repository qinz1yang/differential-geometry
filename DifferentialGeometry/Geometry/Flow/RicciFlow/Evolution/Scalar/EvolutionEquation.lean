module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.RmTrace

public section

open DifferentialGeometry.RicciFlow

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

section TraceRoute

variable {Idx : Type*} [Fintype Idx]

omit [SigmaCompactSpace M] [T2Space M] in
theorem scalarTraceInFrame_hasDerivWithinAt
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    (h_inv : InverseMetricEvolutionEquationInFrame (I := I) S D gInv frame Set.univ)
    (h_ricci : RicciEvolutionEquationInFrame (I := I) S D Rm04 gInv frame roughLapRic)
    (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
    (x : M) :
    HasDerivWithinAt
      (fun s : Real => scalarTraceInFrame (I := I) S gInv frame s x)
      (scalarTraceDerivRHSInFrame (I := I) S Rm04 gInv frame roughLapRic
        (t : Real) x)
      D.carrier
      (t : Real) := by
  simpa [scalarTraceInFrame, scalarTraceDerivRHSInFrame, Finset.sum_apply] using
    (HasDerivWithinAt.fun_sum
      (u := (Finset.univ : Finset Idx))
      (A := fun i s =>
        ∑ j : Idx,
          gInv s x i j * ricciCompInFrame (I := I) S frame s x i j)
      (A' := fun i =>
        ∑ j : Idx,
          (inverseMetricEvolutionRHSInFrame (I := I) S gInv frame
                (t : Real) x i j *
              ricciCompInFrame (I := I) S frame (t : Real) x i j +
            gInv (t : Real) x i j *
              ricciEvolutionRHSInFrame
                (I := I) S Rm04 gInv frame roughLapRic (t : Real) x i j))
      (s := D.carrier) (x := (t : Real))
      (fun i _hi =>
        by
          simpa [Finset.sum_apply] using
            (HasDerivWithinAt.fun_sum
              (u := (Finset.univ : Finset Idx))
              (A := fun j s =>
                gInv s x i j * ricciCompInFrame (I := I) S frame s x i j)
              (A' := fun j =>
                (inverseMetricEvolutionRHSInFrame (I := I) S gInv frame
                      (t : Real) x i j *
                    ricciCompInFrame (I := I) S frame (t : Real) x i j +
                  gInv (t : Real) x i j *
                    ricciEvolutionRHSInFrame
                      (I := I) S Rm04 gInv frame roughLapRic (t : Real) x i j))
              (s := D.carrier) (x := (t : Real))
              (fun j _hj =>
                by
                  have hInv := h_inv t x (by simp) i j
                  have hRic := h_ricci t x i j
                  exact hInv.mul hRic))))

omit [SigmaCompactSpace M] in
theorem scalarEvolutionEquationOn_of_ricciEvolution
    [DecidableEq Idx]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    {u : Set M}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hcover : forall x : M, x ∈ u)
    (hTrace : forall (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
      (x : M),
      DifferentialGeometry.Geometry.Curvature.RicciRealizesRm04FirstTraceAt (I := I)
        (S.ricci (t : Real) x) (Rm04 (t : Real) x)
        (gInv (t : Real) x)
        (hframe.toBasisAt (hcover x)))
    (hOutput : forall (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
      (x : M),
      DifferentialGeometry.Geometry.Curvature.Rm04OutputSkewAt (I := I) (Rm04 (t : Real) x))
    (h_inv : InverseMetricEvolutionEquationInFrame (I := I) S D gInv frame Set.univ)
    (h_ricci : RicciEvolutionEquationInFrame (I := I) S D Rm04 gInv frame roughLapRic)
    (hinv : InvMetricLocal (I := I) S gInv frame u)
    (hRicSym : ∀ t x i j,
      ricciCompInFrame (I := I) S frame t x i j =
        ricciCompInFrame (I := I) S frame t x j i) :
    ScalarEvolutionEquationOn (D := D)
      (scalarTraceInFrame (I := I) S gInv frame)
      (scalarLaplacianTraceInFrame (M := M) gInv roughLapRic)
      (ricciNormSqInFrame (I := I) S gInv frame) := by
  intro t x
  have htrace :=
    scalarTraceInFrame_hasDerivWithinAt
      (I := I) S Rm04 gInv frame roughLapRic h_inv h_ricci t x
  have hRmTrace : ScalarRmRicciTraceInFrame (I := I) S D Rm04 gInv frame :=
    scalarRmRicciTraceInFrame_of_metricRm04_first_trace
      (I := I) S Rm04 gInv frame hframe hcover hTrace hOutput hinv hRicSym
  have hInvSym : forall s y i j, gInv s y i j = gInv s y j i := by
    intro s y i j
    have hy : y ∈ u := hcover y
    have hinvAt :=
      scalar_metricInverseInBasis_of_solution_frame
        (I := I) S gInv frame hframe hinv s hy
    simpa using
      MetricInverseInBasis.symmetric (I := I) (M := M) (S.metric s) y
        (hframe.toBasisAt hy) (fun i j : Idx => gInv s y i j) hinvAt i j
  exact htrace.congr_deriv
    (scalarTraceDerivRHSInFrame_eq_scalarEvolutionRHS
      (I := I) S Rm04 gInv frame roughLapRic
      (scalarLaplacianTraceInFrame (M := M) gInv roughLapRic)
      (scalarLaplacianTraceInFrame_realizes (M := M) gInv roughLapRic)
      hInvSym hRicSym hRmTrace t x)

omit [SigmaCompactSpace M] in
theorem scalarEvolutionEquationOn_of_ricciEvolution_regular
    [DecidableEq Idx]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    {u : Set M}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hcover : forall x : M, x ∈ u)
    (hTrace : forall (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
      (x : M),
      DifferentialGeometry.Geometry.Curvature.RicciRealizesRm04FirstTraceAt (I := I)
        (S.ricci (t : Real) x) (Rm04 (t : Real) x)
        (gInv (t : Real) x)
        (hframe.toBasisAt (hcover x)))
    (hOutput : forall (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
      (x : M),
      DifferentialGeometry.Geometry.Curvature.Rm04OutputSkewAt (I := I) (Rm04 (t : Real) x))
    (h_inv : InverseMetricEvolutionEquationInFrame (I := I) S D gInv frame Set.univ)
    (h_ricci : RicciEvolutionEquationInFrame (I := I) S D Rm04 gInv frame roughLapRic)
    (hinv : InvMetricLocal (I := I) S gInv frame u)
    (hRicSym : RicciSymmetricInFrameOnRegular (I := I) S D frame) :
    ScalarEvolutionEquationOn (D := D)
      (scalarTraceInFrame (I := I) S gInv frame)
      (scalarLaplacianTraceInFrame (M := M) gInv roughLapRic)
      (ricciNormSqInFrame (I := I) S gInv frame) := by
  intro t x
  have htrace :=
    scalarTraceInFrame_hasDerivWithinAt
      (I := I) S Rm04 gInv frame roughLapRic h_inv h_ricci t x
  have hRmTrace : ScalarRmRicciTraceInFrame (I := I) S D Rm04 gInv frame :=
    scalarRmRicciTraceInFrame_of_metricRm04_first_trace_regular
      (I := I) S Rm04 gInv frame hframe hcover hTrace hOutput hinv hRicSym
  have hInvSym : forall (τ : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime
    D) y i j,
      gInv (τ : Real) y i j = gInv (τ : Real) y j i := by
    intro τ y i j
    have hy : y ∈ u := hcover y
    have hinvAt :=
      scalar_metricInverseInBasis_of_solution_frame
        (I := I) S gInv frame hframe hinv (τ : Real) hy
    simpa using
      MetricInverseInBasis.symmetric (I := I) (M := M) (S.metric (τ : Real)) y
        (hframe.toBasisAt hy) (fun i j : Idx => gInv (τ : Real) y i j) hinvAt i j
  exact htrace.congr_deriv
    (scalarTraceDerivRHSInFrame_eq_scalarEvolutionRHS_regular
      (I := I) S Rm04 gInv frame roughLapRic
      (scalarLaplacianTraceInFrame (M := M) gInv roughLapRic)
      (scalarLaplacianTraceInFrame_realizes (M := M) gInv roughLapRic)
      hInvSym hRicSym hRmTrace t x)

omit [SigmaCompactSpace M] in
theorem scalarEvolutionEquationOn_of_ricciEvolution_lc
    [DecidableEq Idx]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    {u : Set M}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (Rm13 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor13Section (I := I) (M := M))
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hcover : forall x : M, x ∈ u)
    (hTrace : forall (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
      (x : M),
      DifferentialGeometry.Geometry.Curvature.RicciRealizesRm04FirstTraceAt (I := I)
        (S.ricci (t : Real) x) (Rm04 (t : Real) x)
        (gInv (t : Real) x)
        (hframe.toBasisAt (hcover x)))
    (hRm13 : forall t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D,
      DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
        (S.connection (t : Real)) (Rm13 (t : Real)))
    (hLower : forall (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
      (x : M),
      DifferentialGeometry.Geometry.Curvature.Rm04LowersRm13At (I := I)
        (S.metric (t : Real)) x
        (Rm13 (t : Real) x) (Rm04 (t : Real) x))
    (h_inv : InverseMetricEvolutionEquationInFrame (I := I) S D gInv frame Set.univ)
    (h_ricci : RicciEvolutionEquationInFrame (I := I) S D Rm04 gInv frame roughLapRic)
    (hinv : InvMetricLocal (I := I) S gInv frame u) :
    ScalarEvolutionEquationOn (D := D)
      (scalarTraceInFrame (I := I) S gInv frame)
      (scalarLaplacianTraceInFrame (M := M) gInv roughLapRic)
      (ricciNormSqInFrame (I := I) S gInv frame) := by
  have hOutput :=
    DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04_output_skew_regular (I := I) S Rm13 Rm04 hRm13 hLower
  have hPair :=
    DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04_pair_symm_regular (I := I) S Rm13 Rm04 hRm13 hLower
  have hInput :=
    DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04_input_skew_regular (I := I) S Rm13 Rm04 hRm13 hLower
  have hRicSym : RicciSymmetricInFrameOnRegular (I := I) S D frame :=
    ricciSymm_regular (I := I) S Rm04 gInv frame hframe hcover hinv
      hTrace hPair hOutput hInput
  exact scalarEvolutionEquationOn_of_ricciEvolution_regular
    (I := I) S Rm04 gInv frame roughLapRic hframe hcover hTrace hOutput
    h_inv h_ricci hinv hRicSym

end TraceRoute

end DifferentialGeometry.RicciFlow
