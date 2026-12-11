module

public import DifferentialGeometry.Geometry.Metric.Family.Curvature
public import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita
public import DifferentialGeometry.Geometry.Metric.Family.Defs
public import DifferentialGeometry.Geometry.Metric.Completeness
public import DifferentialGeometry.Geometry.Operator.Family.Basic
public import DifferentialGeometry.Geometry.Metric.SolutionBasic
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

@[expose] public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]

variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

def MetricVariationEquationOn
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) : Prop :=
  DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyVariationEquationOn (I := I) (S.family D)
    (DifferentialGeometry.Geometry.Metric.SolutionBasic.RicciAtFamily.toTensorField (I := I) S.ricciAt)

structure IsSolutionOn
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) : Prop where
  smoothMetric : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D
    (S.family D).metric
  smoothConnection : DifferentialGeometry.Geometry.Connection.ConnectionFamilySmoothOn (I := I)
    (M := M) (S.family D)
  equation : MetricVariationEquationOn (I := I) S D
  scalarCont : ContinuousOn (fun q : Real × M => S.scalar q.1 q.2)
    (D.carrier ×ˢ (Set.univ : Set M))
  scalarTime :
    ∀ {K : Set Real} {t : Real}, t ∈ K -> K ⊆ D.carrier -> ∀ x : M,
      DifferentiableWithinAt Real (fun s : Real => S.scalar s x) K t
  ricciCont :
    DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := I) (M := M) 2
      D.carrier
      (fun t x => S.ricci t x)
  rm04Cont :
    DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := I) (M := M) 4
      D.carrier
      (fun t x => S.rm04 t x)
  ricciNormSpace :
    ∀ t : Real, t ∈ D.carrier -> ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S t) x
  ricciNormGrad :
    ∀ t : Real, t ∈ D.carrier -> ∀ x : M,
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (S.metric t)
          (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S t) y) x

namespace SolutionFamily
omit [SigmaCompactSpace M] [T2Space M] in
theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.leviCivita
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) :
    DifferentialGeometry.Geometry.Connection.IsLeviCivitaFamilyOn (I := I) (S.family D) := by
  intro t
  exact ⟨S.metricCompatible t,
    DifferentialGeometry.Geometry.Connection.leviCivitaConnection_isTorsionFree
      (I := I) (S.metric (t : Real))⟩

end SolutionFamily
structure ScalarContinuousOn
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) : Prop where
  scalar_continuousOn : ContinuousOn (fun q : Real × M => S.scalar q.1 q.2)
    (D.carrier ×ˢ (Set.univ : Set M))

namespace ScalarContinuousOn

omit [SigmaCompactSpace M] [T2Space M] in
theorem continuous_subtype
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    (hreg : ScalarContinuousOn (I := I) (M := M) S D) :
    Continuous (fun q : {t : Real // t ∈ D.carrier} × M =>
      S.scalar q.1.1 q.2) := by
  have hmap : Continuous (fun q : {t : Real // t ∈ D.carrier} × M =>
      ((q.1.1 : Real), q.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hmem :
      ∀ q : {t : Real // t ∈ D.carrier} × M,
        ((q.1.1 : Real), q.2) ∈ D.carrier ×ˢ (Set.univ : Set M) := by
    intro q
    exact ⟨q.1.2, trivial⟩
  have hcomp := hreg.scalar_continuousOn.comp_continuous hmap hmem
  simpa [Function.comp_def] using hcomp

end ScalarContinuousOn

structure CanonicalScalarRegularOn
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) : Prop where
  scalar_continuousOn : ContinuousOn (fun q : Real × M => S.scalar q.1 q.2)
    (D.carrier ×ˢ (Set.univ : Set M))
  scalar_time_within :
    ∀ {K : Set Real} {t : Real}, t ∈ K -> K ⊆ D.carrier -> ∀ x : M,
      DifferentiableWithinAt Real (fun s : Real => S.scalar s x) K t
  scalar_space :
    ∀ t : Real, t ∈ D.carrier -> ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (S.scalar t) x
  scalar_grad :
    ∀ t : Real, t ∈ D.carrier -> ∀ x : M,
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (S.metric t)
          (S.scalar t) y) x
  scalar_mul_grad :
    ∀ t : Real, t ∈ D.carrier -> ∀ x : M,
      MDiffAt (T% ((S.scalar t) • fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (S.metric t)
          (S.scalar t) y)) x
  scalar_sq_space :
    ∀ t : Real, t ∈ D.carrier -> ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M => S.scalar t y ^ 2) x
  scalar_sq_grad :
    ∀ t : Real, t ∈ D.carrier -> ∀ x : M,
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (S.metric t)
          (fun z : M => S.scalar t z ^ 2) y) x
  scalar_sq_div_space :
    ∀ t : Real, t ∈ D.carrier -> ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M => S.scalar t y ^ 2 / 3) x
  scalar_sq_div_grad :
    ∀ t : Real, t ∈ D.carrier -> ∀ x : M,
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (S.metric t)
          (fun z : M => S.scalar t z ^ 2 / 3) y) x
  scalar_grad_sub_const :
    ∀ t : Real, t ∈ D.carrier -> ∀ c : Real, ∀ x : M,
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (S.metric t)
          (fun z : M => S.scalar t z - c) y) x
  scalar_grad_const_mul_sub_const :
    ∀ t : Real, t ∈ D.carrier -> ∀ a c : Real, ∀ x : M,
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (S.metric t)
          (fun z : M => a * (S.scalar t z - c)) y) x

namespace CanonicalScalarRegularOn

omit [SigmaCompactSpace M] [T2Space M] in
theorem toScalarContinuousOn
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    (hreg : CanonicalScalarRegularOn (I := I) (M := M) S D) :
    ScalarContinuousOn (I := I) (M := M) S D where
  scalar_continuousOn := hreg.scalar_continuousOn

end CanonicalScalarRegularOn

structure CanonicalRicciRegularOn
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) : Prop where
  ricci_cont :
    DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := I) (M := M) 2
      D.carrier
      (fun t x => S.ricci t x)
  riemann_tensor_family_continuousOnSet :
    DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := I) (M := M) 4
      D.carrier
      (fun t x => S.rm04 t x)
  ricci_norm_space :
    ∀ t : Real, t ∈ D.carrier -> ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S t) x
  ricci_norm_grad :
    ∀ t : Real, t ∈ D.carrier -> ∀ x : M,
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (S.metric t)
          (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S t) y) x

namespace CanonicalRicciRegularOn

end CanonicalRicciRegularOn

namespace SolutionFamily
omit [SigmaCompactSpace M] [T2Space M] in
theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar_continuousOn
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hreg : ScalarContinuousOn (I := I) (M := M) S D)
    (T : Real)
    (hT : Set.Icc 0 T ⊆ D.carrier) :
    ContinuousOn (fun p : Real × M => S.scalar p.1 p.2)
      ((Set.Icc 0 T).prod (Set.univ : Set M)) := by
  exact hreg.scalar_continuousOn.mono (Set.prod_mono hT (Set.Subset.rfl))

end SolutionFamily
omit [SigmaCompactSpace M] in
theorem isSolutionOn_timeShift
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    (hS : IsSolutionOn (I := I) S D) (τ : Real) :
    IsSolutionOn (I := I) (S.timeShift τ) (D.timeShift τ) where
  smoothMetric := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x X Y
      have hOld := hS.smoothMetric.coeff x X Y
      have haff : ContDiff Real ∞ (fun s : Real => s + τ) :=
        contDiff_id.add contDiff_const
      have hmaps :
          Set.MapsTo (fun s : Real => s + τ) (D.timeShift τ).regular D.regular := by
        intro s hs
        exact hs
      have hcomp :
          ContDiffOn Real ∞
            (fun s : Real => (S.metric (s + τ)).inner x X Y)
            (D.timeShift τ).regular := by
        simpa [Function.comp_def] using hOld.comp haff.contDiffOn hmaps
      simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.timeShift] using hcomp
    · intro x X Y
      have hOld := hS.smoothMetric.coeff_cont x X Y
      have htime : Continuous (fun s : Real => s + τ) :=
        (continuous_id.add continuous_const)
      have hmaps :
          Set.MapsTo (fun s : Real => s + τ) (D.timeShift τ).carrier D.carrier := by
        intro s hs
        exact hs
      have hcomp :
          ContinuousOn
            (fun s : Real => (S.metric (s + τ)).inner x X Y)
            (D.timeShift τ).carrier := by
        simpa [Function.comp_def] using hOld.comp htime.continuousOn hmaps
      simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.timeShift] using hcomp
    · have hmaps :
          Set.MapsTo (fun s : Real => s + τ) (D.timeShift τ).carrier D.carrier := by
        intro s hs
        exact hs
      have htime : Continuous (fun s : Real => s + τ) :=
        (continuous_id.add continuous_const)
      have hcont :=
        DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.comp_time (I := I)
          (M := M)
          hS.smoothMetric.metricTensor_cont htime hmaps
      simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.timeShift]
        using hcont
    · intro Idx _ frame u hframe i j
      have hOld :
          ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
            (fun p : Real × M =>
              (S.metric p.1).inner p.2 (frame i p.2) (frame j p.2))
            (D.regular ×ˢ u) :=
        hS.smoothMetric.frameCompSmooth frame hframe i j
      have hmapSmooth :
          ContMDiff (𝓘(Real, Real).prod I) (𝓘(Real, Real).prod I) ∞
            (fun p : Real × M => (p.1 + τ, p.2)) := by
        exact (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd
      have hmaps :
          Set.MapsTo (fun p : Real × M => (p.1 + τ, p.2))
            ((D.timeShift τ).regular ×ˢ u) (D.regular ×ˢ u) := by
        intro p hp
        exact ⟨hp.1, hp.2⟩
      have hcomp :
          ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
            (fun p : Real × M =>
              (S.metric (p.1 + τ)).inner p.2
                (frame i p.2) (frame j p.2))
            ((D.timeShift τ).regular ×ˢ u) := by
        simpa [Function.comp_def] using hOld.comp hmapSmooth.contMDiffOn hmaps
      simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.timeShift]
        using hcomp
  smoothConnection := by
    intro t
    let t' : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.FlowTime D :=
      ⟨(t : Real) + τ, t.2⟩
    have hOld := hS.smoothConnection t'
    simpa [t', DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.timeShift,
      DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn.connectionAt,
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection] using hOld
  equation := by
    intro t x X Y
    let t' : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D :=
      ⟨(t : Real) + τ, t.2⟩
    have hOld := hS.equation t' x X Y
    have hshift :
        HasDerivWithinAt (fun s : Real => s + τ) 1
          (D.timeShift τ).carrier (t : Real) := by
      simpa using
        ((hasDerivWithinAt_id (t : Real) (D.timeShift τ).carrier).add_const τ)
    have hmaps :
        Set.MapsTo (fun s : Real => s + τ) (D.timeShift τ).carrier D.carrier := by
      intro s hs
      exact hs
    have hcomp := hOld.scomp (x := (t : Real)) hshift hmaps
    have hcomp' : HasDerivWithinAt
        (fun s : Real => ((S.timeShift τ).metric s).inner x X Y)
        ((1 : Real) • ((-2 : Real) * S.ricciAt (t' : Real) x
          (DifferentialGeometry.Geometry.Curvature.vec2 X Y)))
        (D.timeShift τ).carrier (t : Real) :=
      hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl) rfl
    exact hcomp'.congr_deriv (by
      simp only [one_smul]
      rfl)
  scalarCont := by
    have hmap : Continuous (fun q : Real × M => (q.1 + τ, q.2)) :=
      (continuous_fst.add continuous_const).prodMk continuous_snd
    have hmapOn : ContinuousOn (fun q : Real × M => (q.1 + τ, q.2))
        ((D.timeShift τ).carrier ×ˢ (Set.univ : Set M)) :=
      hmap.continuousOn
    have hmaps : Set.MapsTo (fun q : Real × M => (q.1 + τ, q.2))
        ((D.timeShift τ).carrier ×ˢ (Set.univ : Set M))
        (D.carrier ×ˢ (Set.univ : Set M)) := by
      intro q hq
      exact ⟨hq.1, trivial⟩
    have hcomp := hS.scalarCont.comp hmapOn hmaps
    simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.timeShift, Function.comp_def] using hcomp
  scalarTime := by
    intro K t ht hK x
    let shift : Real -> Real := fun s => s + τ
    have ht' : shift t ∈ shift '' K := ⟨t, ht, rfl⟩
    have hK' : shift '' K ⊆ D.carrier := by
      intro r hr
      rcases hr with ⟨s, hs, rfl⟩
      exact hK hs
    have hOld := hS.scalarTime (K := shift '' K) (t := shift t) ht' hK' x
    have hshift : DifferentiableWithinAt Real shift K t := by
      simpa [shift] using
        ((differentiableWithinAt_fun_id (𝕜 := Real) (s := K) (x := t)).add_const τ)
    have hmaps : Set.MapsTo shift K (shift '' K) := by
      intro s hs
      exact ⟨s, hs, rfl⟩
    have hcomp := hOld.comp t hshift hmaps
    simpa [shift, Function.comp_def] using hcomp
  ricciCont := by
    have hmaps :
        Set.MapsTo (fun s : Real => s + τ) (D.timeShift τ).carrier D.carrier := by
      intro s hs
      exact hs
    have htime : Continuous (fun s : Real => s + τ) :=
      continuous_id.add continuous_const
    have hcont :=
      DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.comp_time (I := I)
        (M := M)
        hS.ricciCont htime hmaps
    refine DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.congr
      hcont ?_
    intro s _ x
    rfl
  rm04Cont := by
    have hmaps :
        Set.MapsTo (fun s : Real => s + τ) (D.timeShift τ).carrier D.carrier := by
      intro s hs
      exact hs
    have htime : Continuous (fun s : Real => s + τ) :=
      continuous_id.add continuous_const
    have hcont :=
      DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.comp_time (I := I)
        (M := M)
        hS.rm04Cont htime hmaps
    refine DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.congr
      hcont ?_
    intro s _ x
    rfl
  ricciNormSpace := by
    intro t ht x
    have h := hS.ricciNormSpace (t + τ) ht x
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  ricciNormGrad := by
    intro t ht x
    have h := hS.ricciNormGrad (t + τ) ht x
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)

omit [SigmaCompactSpace M] in
theorem isMetricEvolutionOn_of_isSolutionOn
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    (hS : IsSolutionOn (I := I) S D) :
    DifferentialGeometry.Geometry.Metric.Family.IsMetricEvolutionOn (I := I)
      (S.toMetricEvolutionData D) := by
  exact
    { smoothMetric := hS.smoothMetric
      smoothConnection := hS.smoothConnection
      leviCivita := DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.leviCivita (I := I) S
      equation := hS.equation }

structure CompleteBoundedCurvatureSolutionOn
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval} where
  solution : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)
  isSolution : IsSolutionOn (I := I) solution D
  complete : ∀ t : Real, t ∈ D.carrier →
    DifferentialGeometry.RiemannianMetricComplete (I := I) (solution.metric t)
  curvatureBound : ∀ t : Real, t ∈ D.carrier → ∃ C : Real, 0 ≤ C ∧
    ∀ x : M,
      normSq0S (I := I) (solution.metric t) x 4
        (metricRm04At (I := I) (M := M) (solution.metric t) x) ≤ C

namespace CompleteBoundedCurvatureSolutionOn

theorem isMetricEvolutionOn
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : CompleteBoundedCurvatureSolutionOn (I := I) (M := M) (D := D)) :
    DifferentialGeometry.Geometry.Metric.Family.IsMetricEvolutionOn (I := I)
      (S.solution.toMetricEvolutionData D) :=
  isMetricEvolutionOn_of_isSolutionOn S.isSolution

end CompleteBoundedCurvatureSolutionOn

omit [SigmaCompactSpace M] in
theorem metric_derivWithin_eq_neg_two_ricci
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
    (x : M) (X Y : TangentSpace I x) :
    HasDerivWithinAt
      (fun s : Real => (S.metric s).inner x X Y)
      ((-2 : Real) * S.ricciAt (t : Real) x (DifferentialGeometry.Geometry.Curvature.vec2 X Y))
      D.carrier
      (t : Real) := by
  simpa [MetricVariationEquationOn, DifferentialGeometry.Geometry.Metric.SolutionBasic.RicciAtFamily.toTensorField] using
    hS.equation t x X Y

omit [SigmaCompactSpace M] in
theorem metricDerivAt
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
    (x : M) (X Y : TangentSpace I x) :
    HasDerivAt
      (fun s : Real => (S.metric s).inner x X Y)
      ((-2 : Real) * S.ricciAt (t : Real) x (DifferentialGeometry.Geometry.Curvature.vec2 X Y))
      (t : Real) :=
  (metric_derivWithin_eq_neg_two_ricci
    (I := I) S hS t x X Y).hasDerivAt (D.regular_mem_nhds t.2)

end DifferentialGeometry.RicciFlow

section

open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Connection
open Bundle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry
namespace RicciFlow

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
variable [BoundarylessManifold I M]
variable [IsManifold I 1 M]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem isSolutionOn_of_reg
    {D : Analysis.TimeInterval.RealTimeInterval}
    (g : Real -> SmoothRiemannianMetric I M)
    (hsmooth : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D
      ({ metric := g } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)).metric)
    (hpde : ∀ t ∈ D.regular, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun s : Real => (g s).inner x v w)
        ((-2 : Real) * ricciTensor (I := I) (g t) x v w) t)
    (hscalarCont : ContinuousOn
      (fun q : Real × M => metricScalarAt (I := I) (g q.1) q.2)
      (D.carrier ×ˢ (Set.univ : Set M)))
    (hscalarTime : ∀ t ∈ D.carrier, ∀ x : M,
      DifferentiableWithinAt Real (fun s : Real => metricScalarAt (I := I) (g s) x)
        D.carrier t)
    (hricciCont : DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 D.carrier
      (fun t x => metricRicciAt (I := I) (g t) x))
    (hrm04Cont : DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := I) (M := M) 4 D.carrier
      (fun t x => metricRm04At (I := I) (g t) x)) :
    IsSolutionOn (I := I)
      ({ metric := g } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) D := by
  refine
    { smoothMetric := hsmooth
      smoothConnection := ?_
      equation := ?_
      scalarCont := ?_
      scalarTime := ?_
      ricciCont := ?_
      rm04Cont := ?_
      ricciNormSpace := ?_
      ricciNormGrad := ?_ }
  · intro t
    simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection,
      DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn.connectionAt]
      using leviCivitaConnection_contMDiffCovariantDerivative (I := I)
        (g (t : Real))
  · intro t x X Y
    have h : HasDerivWithinAt (fun s : Real => (g s).inner x X Y)
        ((-2 : Real) * ricciTensor (I := I) (g (t : Real)) x X Y)
        D.carrier (t : Real) :=
      (hpde (t : Real) t.2 x X Y).hasDerivWithinAt
    simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt, metricRicciAt_apply_eq_ricciTensor] using h
  · exact hscalarCont.congr (fun q _ => rfl)
  · intro K t htK hKsub x
    exact (hscalarTime t (hKsub htK) x).mono hKsub
  · refine DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.congr hricciCont (fun t _ x => ?_)
    simp only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt]
  · refine DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.congr hrm04Cont (fun t _ x => ?_)
    simp only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04_apply]
  · intro t ht x
    have h := (contMDiff_normSq_twoTensor (I := I) (M := M)
      (g (t : Real)) (metricRicci (I := I) (M := M) (g (t : Real)))).mdifferentiableAt
      (by simp) (x := x)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards with y
    simp only [DifferentialGeometry.Geometry.Metric.Family.ricciNorm,
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt, metricRicci_apply]
  · intro t ht x
    have hsm : ContMDiff I 𝓘(Real, Real) ∞
        (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I)
          ({ metric := g } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
          (t : Real)) := by
      refine (contMDiff_normSq_twoTensor (I := I) (M := M)
        (g (t : Real)) (metricRicci (I := I) (M := M) (g (t : Real)))).congr ?_
      intro y
      simp only [DifferentialGeometry.Geometry.Metric.Family.ricciNorm,
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt, metricRicci_apply]
    exact gradientFun_mdiffAt (I := I) (g (t : Real)) hsm x

end RicciFlow

end DifferentialGeometry

end
