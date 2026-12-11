module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.ConjugateHeat.Equation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Potential.Evolution
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.IntrinsicDerivation
public import DifferentialGeometry.Geometry.Metric.Variation.GradientNorm
public import DifferentialGeometry.Analysis.Integration.Measure.Family.VolumeVariation
public import DifferentialGeometry.Geometry.Curvature.Sections.Trace
public import DifferentialGeometry.Geometry.Metric.Volume.ChartTraceFrame

public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.RicciFlow.Entropy

noncomputable section

open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

open DifferentialGeometry.Analysis.Integration.Measure.Family
open DifferentialGeometry.Geometry.Metric.Volume
open scoped _root_.Manifold ContDiff BigOperators

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E]
variable {H : Type uH} [TopologicalSpace H]

section Normed

variable [NormedSpace Real E] [FiniteDimensional Real E]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

omit [SigmaCompactSpace M] in
theorem revGram_smooth
    {D : Analysis.TimeInterval.RealTimeInterval}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    (hS : IsSolutionOn (I := I) S D) (T : Real) {U : Set Real}
    (hU : Set.MapsTo (fun r : Real => T - r) U D.regular)
    (x₀ : M) (i j : Fin (Module.finrank Real E)) :
    ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun p : Real × M =>
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I)
          ((reverseFamily (I := I) (M := M) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) T).metric p.1)
          x₀ p.2 i j)
      (U ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) := by
  let e := trivializationAt E (TangentSpace I) x₀
  change ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
    (fun p : Real × M =>
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I)
        ((reverseFamily (I := I) (M := M) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) T).metric p.1)
        x₀ p.2 i j) (U ×ˢ e.baseSet)
  have hframe :
      IsLocalFrameOn I E ∞ (e.localFrame (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E)) e.baseSet :=
    e.isLocalFrameOn_localFrame_baseSet I ∞ (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E)
  have hrev : ContMDiff (𝓘(Real, Real).prod I) (𝓘(Real, Real).prod I) ∞
      (fun p : Real × M => (T - p.1, p.2)) :=
    (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
  have hmap : Set.MapsTo (fun p : Real × M => (T - p.1, p.2))
      (U ×ˢ e.baseSet) (D.regular ×ˢ e.baseSet) := by
    intro p hp
    exact ⟨hU hp.1, hp.2⟩
  have hcomp : ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      ((fun q : Real × M =>
        (S.metric q.1).inner q.2
          (e.localFrame (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i q.2)
          (e.localFrame (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j q.2)) ∘
        fun p : Real × M => (T - p.1, p.2)) (U ×ˢ e.baseSet) :=
    (hS.smoothMetric.frameCompSmooth
      (e.localFrame (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E)) hframe i j).comp hrev.contMDiffOn hmap
  refine hcomp.congr ?_
  intro p hp
  have hx : p.2 ∈ e.baseSet := hp.2
  simp only [Function.comp_apply, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply, reverse_metric]
  rw [e.localFrame_apply_of_mem_baseSet (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) hx,
    e.localFrame_apply_of_mem_baseSet (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) hx]
  have hbasis (k : Fin (Module.finrank Real E)) :
      e.basisAt (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) hx k = DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ k p.2 := by
    unfold Bundle.Trivialization.basisAt DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber
    rw [Module.Basis.map_apply]
    exact congrFun (e.symm_continuousLinearEquivAt_eq hx) ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)
  rw [hbasis i, hbasis j]
  have hmetric : (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S).metric (T - p.1) =
      S.metric (T - p.1) := by
    rfl
  rw [hmetric]

end Normed

section TraceVariation

variable [NormedSpace Real E] [FiniteDimensional Real E]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

omit [SigmaCompactSpace M] in
theorem revTrace_eq
    {D : Analysis.TimeInterval.RealTimeInterval}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    (hS : IsSolutionOn (I := I) S D) (T s : Real)
    (hs : T - s ∈ D.regular) (x : M) :
    traceTimeDerivMetricAt (I := I)
      (reverseFamily (I := I) (M := M) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) T) s x =
        (2 : Real) * S.scalar (T - s) x := by
  classical
  let G := reverseFamily (I := I) (M := M) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) T
  let Ric : DifferentialGeometry.Geometry.Metric.Family.RicciTensorField (I := I) (M := M) Real := fun r y X Y =>
    -S.ricciAt (T - r) y (vec2 (I := I) X Y)
  let scalar : Real → M → Real := fun r y => -S.scalar (T - r) y
  have hsub : HasDerivAt (fun r : Real => T - r) (-1) s := by
    have h := (hasDerivAt_const (x := s) (c := T)).sub (hasDerivAt_id (x := s))
    have hfun : (fun _ : Real => T) - id = fun r : Real => T - r := by
      funext r
      rfl
    rw [hfun] at h
    simpa only [zero_sub] using h
  have hEq : DifferentialGeometry.Geometry.Metric.Family.MetricVariationEquationDerivAt (I := I) G Ric s := by
    intro y X Y
    have hcomp := (metricDerivAt (I := I) S hS ⟨T - s, hs⟩ y X Y).comp s hsub
    have hfun : ((fun r : Real => (S.metric r).inner y X Y) ∘
        fun r : Real => T - r) = fun r : Real => (G.metric r).inner y X Y := by
      funext r
      rfl
    rw [hfun] at hcomp
    simpa [Ric] using hcomp
  have hScalar : scalarRealizesRicciTraceInFrame (I := I)
      (scalar s) (Ric s)
      (volumeTraceInvMetricComponents (I := I) (M := M) (G.metric s))
      (volumeTraceFrame (I := I) (M := M)) := by
    intro y
    have hy : y ∈ (trivializationAt E (TangentSpace I) y).baseSet :=
      mem_baseSet_trivializationAt E (TangentSpace I) y
    have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) (G.metric s) y
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily (I := I) y hy)
        (fun i j => chartInvGramMatrix (I := I) (G.metric s) y y i j) := by
      exact chartInvGram_inverse (I := I) (G.metric s) y hy
    have htrace := metricTracePair0SAt_eq_sum_basis
      (I := I) (G.metric s) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily (I := I) y hy)
      (fun i j => chartInvGramMatrix (I := I) (G.metric s) y y i j)
      hinv (S.ricciAt (T - s) y)
    change -S.scalar (T - s) y =
      ∑ i : Fin (Module.finrank Real E),
        ∑ j : Fin (Module.finrank Real E),
          ((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (G.metric s) y y)⁻¹) i j *
            (-S.ricciAt (T - s) y
              (vec2 (I := I) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) y i y)
                (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) y j y)))
    rw [S.scalar_apply]
    change -metricTracePair0SAt (I := I) (G.metric s)
      (S.ricciAt (T - s) y) = _
    rw [htrace]
    simp only [DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily_apply]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [chartInvGramMatrix]
    ring
  have htrace :=
    traceTimeDerivMetricAt_eq_neg_two_scalar (I := I) (M := M) G Ric scalar
      (fun X Y => (hEq x X Y).deriv)
      (DifferentialGeometry.Geometry.Curvature.scalar_eq_trace
        (I := I) (M := M) (scalar s) (Ric s)
        (volumeTraceInvMetricComponents (I := I) (M := M) (G.metric s))
        (volumeTraceFrame (I := I) (M := M)) hScalar x)
  change traceTimeDerivMetricAt (I := I) G s x = _
  rw [htrace]
  dsimp only [scalar]
  ring

end TraceVariation

section Normed

variable [NormedSpace Real E] [FiniteDimensional Real E]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

omit [SigmaCompactSpace M] in
theorem revScalar_time
    [I.Boundaryless]
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (T s : Real) (hs : T - s ∈ D.regular) (x : M) :
    HasDerivAt
      (fun r : Real => S.scalar (T - r) x)
      (-(Family.laplacianAt (I := I)
            (reverseFamily (I := I) (M := M) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) T) s
            (S.scalar (T - s)) x +
          2 * normSq0S (I := I)
            ((reverseFamily (I := I) (M := M)
              (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) T).metric s)
            x 2 (S.ricci (T - s) x))) s := by
  let G := DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S
  have hbase :=
    (scalarEvolution_of_isSolution (I := I) S hS G
      (fun _ => rfl) (fun _ => rfl) ⟨T - s, hs⟩ x).hasDerivAt
      (D.regular_mem_nhds hs)
  have hsub : HasDerivAt (fun r : Real => T - r) (-1) s := by
    have h := (hasDerivAt_const (x := s) (c := T)).sub (hasDerivAt_id (x := s))
    have hfun : (fun _ : Real => T) - id = fun r : Real => T - r := by
      funext r
      rfl
    rw [hfun] at h
    simpa only [zero_sub] using h
  have hcomp := hbase.comp s hsub
  have hderiv :
      (Family.laplacianAt (I := I) G (T - s) (S.scalar (T - s)) x +
          2 * normSq0S (I := I) (S.metric (T - s)) x 2
            (S.ricci (T - s) x)) * (-1) =
        -(Family.laplacianAt (I := I)
              (reverseFamily (I := I) (M := M) G T) s
              (S.scalar (T - s)) x +
            2 * normSq0S (I := I)
              ((reverseFamily (I := I) (M := M) G T).metric s)
              x 2 (S.ricci (T - s) x)) := by
    simp only [Family.laplacianAt, reverseFamily, G, DifferentialGeometry.Geometry.Metric.Family.flowG]
    ring
  have h := hcomp.congr_deriv hderiv
  have hfun : ((fun r : Real => S.scalar r x) ∘ fun r : Real => T - r) =
      fun r : Real => S.scalar (T - r) x := by
    funext r
    rfl
  rw [hfun] at h
  exact h

omit [SigmaCompactSpace M] in
theorem revGradSq_time
    [I.Boundaryless]
    {D Dr : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : Real)
    (V u : Real -> M -> Real) (n : Nat)
    (hu : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn Dr
      (reverseFamily (I := I) (M := M) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) T) V u)
    (hpos : ∀ t : Real, t ∈ Dr.regular ∩ Set.Ioi (0 : Real) ->
      ∀ y : M, 0 < u t y)
    {s : Real} (hs : s ∈ Dr.regular) (hspos : 0 < s)
    (hTs : T - s ∈ D.regular) (x : M) :
    HasDerivAt
      (fun r : Real =>
        ((reverseFamily (I := I) (M := M)
          (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) T).metric r).inner x
          (gradientFun (I := I)
            ((reverseFamily (I := I) (M := M)
              (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) T).metric r)
            (perelmanPotential n r (u r)) x)
          (gradientFun (I := I)
            ((reverseFamily (I := I) (M := M)
              (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) T).metric r)
            (perelmanPotential n r (u r)) x))
      ((-2 : Real) * S.ricciAt (T - s) x
          (vec2
            (gradientFun (I := I)
              ((reverseFamily (I := I) (M := M)
                (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) T).metric s)
              (perelmanPotential n s (u s)) x)
            (gradientFun (I := I)
              ((reverseFamily (I := I) (M := M)
                (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) T).metric s)
              (perelmanPotential n s (u s)) x)) +
        2 * ((reverseFamily (I := I) (M := M)
          (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) T).metric s).inner x
          (gradientFun (I := I)
            ((reverseFamily (I := I) (M := M)
              (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) T).metric s)
            (fun y : M =>
              Family.laplacianAt (I := I)
                  (reverseFamily (I := I) (M := M)
                    (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) T) s
                  (perelmanPotential n s (u s)) y -
                ((reverseFamily (I := I) (M := M)
                  (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) T).metric s).inner y
                  (gradientFun (I := I)
                    ((reverseFamily (I := I) (M := M)
                      (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) T).metric s)
                    (perelmanPotential n s (u s)) y)
                  (gradientFun (I := I)
                    ((reverseFamily (I := I) (M := M)
                      (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) T).metric s)
                    (perelmanPotential n s (u s)) y) -
                V s y - (n : Real) / (2 * s)) x)
          (gradientFun (I := I)
            ((reverseFamily (I := I) (M := M)
              (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) T).metric s)
            (perelmanPotential n s (u s)) x)) s := by
  let G := reverseFamily (I := I) (M := M) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) T
  let f : Real -> M -> Real := fun r => perelmanPotential n r (u r)
  let ft : M -> Real := fun y =>
    Family.laplacianAt (I := I) G s (f s) y -
      (G.metric s).inner y
        (gradientFun (I := I) (G.metric s) (f s) y)
        (gradientFun (I := I) (G.metric s) (f s) y) -
      V s y - (n : Real) / (2 * s)
  let Q : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x := -S.ricciAt (T - s) x
  have hsub : HasDerivAt (fun r : Real => T - r) (-1) s := by
    have h := (hasDerivAt_const (x := s) (c := T)).sub (hasDerivAt_id (x := s))
    have hfun : (fun _ : Real => T) - id = fun r : Real => T - r := by
      funext r
      rfl
    rw [hfun] at h
    simpa only [zero_sub] using h
  have hg (X Y : TangentSpace I x) :
      HasDerivAt
        (fun r : Real => (G.metric r).inner x X Y)
        ((-2 : Real) * Q (fun a : Fin 2 => if a = 0 then X else Y)) s := by
    have hcomp :=
      (metricDerivAt (I := I) S hS ⟨T - s, hTs⟩ x X Y).comp s hsub
    have hderiv :
        ((-2 : Real) * S.ricciAt (T - s) x (vec2 X Y)) * (-1) =
          (-2 : Real) * Q (fun a : Fin 2 => if a = 0 then X else Y) := by
      dsimp only [Q]
      rw [show (fun a : Fin 2 => if a = 0 then X else Y) = vec2 X Y by rfl]
      rw [neg_apply]
      ring
    have h := hcomp.congr_deriv hderiv
    have hfun : ((fun r : Real => (S.metric r).inner x X Y) ∘
        fun r : Real => T - r) = fun r : Real => (G.metric r).inner x X Y := by
      funext r
      rfl
    rw [hfun] at h
    exact h
  have hdf (X : TangentSpace I x) :
      HasDerivAt
        (fun r : Real => mvfderiv (I := I) (f r) x X)
        (mvfderiv (I := I) ft x X) s := by
    simpa only [G, f, ft] using
      potential_df_time (I := I) Dr G V u n hu hpos hs hspos x X
  have hmain := Geometry.hasDerivAt_normGradSq (I := I) G.metric f ft Q hg hdf
  have hderiv :
      2 * Q (fun a : Fin 2 =>
          if a = 0 then gradientFun (I := I) (G.metric s) (f s) x
          else gradientFun (I := I) (G.metric s) (f s) x) +
          2 * (G.metric s).inner x
            (gradientFun (I := I) (G.metric s) ft x)
            (gradientFun (I := I) (G.metric s) (f s) x) =
        (-2 : Real) * S.ricciAt (T - s) x
          (vec2
            (gradientFun (I := I) (G.metric s) (f s) x)
            (gradientFun (I := I) (G.metric s) (f s) x)) +
          2 * (G.metric s).inner x
            (gradientFun (I := I) (G.metric s) ft x)
            (gradientFun (I := I) (G.metric s) (f s) x) := by
    dsimp only [Q]
    rw [show
      (fun a : Fin 2 =>
        if a = 0 then gradientFun (I := I) (G.metric s) (f s) x
        else gradientFun (I := I) (G.metric s) (f s) x) =
      vec2
        (gradientFun (I := I) (G.metric s) (f s) x)
        (gradientFun (I := I) (G.metric s) (f s) x) by rfl]
    rw [neg_apply]
    ring
  simpa only [G, f, ft] using hmain.congr_deriv hderiv

end Normed

end

end DifferentialGeometry.RicciFlow.Entropy
