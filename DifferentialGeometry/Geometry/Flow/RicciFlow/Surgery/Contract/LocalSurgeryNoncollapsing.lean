module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RoundCanonicalWitness.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.NoncollapseLocalization

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.Surgery

open DifferentialGeometry.RicciFlow.Perelman

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [T2Space M] [SigmaCompactSpace M]
variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}

theorem kappaNoncollapsedBelowScale_mono (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) {kappa rho r : Real}
    (hr : 0 < r) (hrle : r ≤ rho) (h : Noncollapsing.KappaNoncollapsedBelowScale S D kappa rho) :
    Noncollapsing.KappaNoncollapsedBelowScale S D kappa r :=
  ⟨hr, fun t B hrB hB => h.2 t B (le_trans hrB hrle) hB⟩

theorem spatiallyKappaNoncollapsedBelowScale_mono (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {kappa rho r : Real} (hr : 0 < r) (hrle : r ≤ rho)
    (h : SpatiallyKappaNoncollapsedBelowScale S D kappa rho) :
    SpatiallyKappaNoncollapsedBelowScale S D kappa r :=
  ⟨hr, fun t B hB => h.2 t B (le_trans hB hrle)⟩

def RetainedRegionAgreement (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (W : Real → Set M) : Prop :=
  (∀ s : Real, IsOpen (W s)) ∧
    ∀ (s : Real) (x : M), x ∈ W s → ∀ v w : TangentSpace I x,
      (S'.metric s).inner x v w = (S.metric s).inner x v w

omit [FiniteDimensional Real E] [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M] in
theorem surgeryRegionAgreesOnParabolicBalls_of_retainedRegion
    (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) {rho : Real} {W : Real → Set M}
    (hW : RetainedRegionAgreement S S' W)
    (hball : ∀ (t : D.FlowTime) (B' : Noncollapsing.FlowMetricBall S' t), B'.radius ≤ rho →
      ∀ s ∈ Set.Icc ((t : Real) - B'.radius ^ 2) (t : Real), B'.setAt s ⊆ W s) :
    surgeryRegionAgreesOnParabolicBalls S S' D rho :=
  fun t B' hr s hs => ⟨W s, hW.1 s, hball t B' hr s hs, fun x hx => hW.2 s x hx⟩

omit [FiniteDimensional Real E] [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M] in
theorem surgeryRegionAgreesOnParabolicBalls_of_isSurgeryNoncollapsingStep
    {S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)} {rho r : Real} (hrle : r ≤ rho)
    (h : isSurgeryNoncollapsingStep S S' D rho) :
    metricDomination S S' D r ∧ surgeryRegionAgreesOnParabolicBalls S S' D r :=
  ⟨fun t rad hrad hradr => h.1 t rad hrad (le_trans hradr hrle),
    fun t B' hB => h.2 t B' (le_trans hB hrle)⟩

theorem kappaNoncollapsedBelowScale_of_local_surgery
    (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (kappa rho r : Real)
    (hr : 0 < r) (hrle : r ≤ rho)
    (h : Noncollapsing.KappaNoncollapsedBelowScale S D kappa rho)
    (hdom : metricDomination S S' D r)
    (hagr : surgeryRegionAgreesOnParabolicBalls S S' D r) :
    Noncollapsing.KappaNoncollapsedBelowScale S' D kappa r :=
  kappaNoncollapsedBelowScale_of_isSurgeryNoncollapsingStep S S' kappa r
    (kappaNoncollapsedBelowScale_mono S hr hrle h) ⟨hdom, hagr⟩

theorem spatiallyKappaNoncollapsedBelowScale_of_local_surgery
    (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (kappa rho r : Real)
    (hr : 0 < r) (hrle : r ≤ rho)
    (h : SpatiallyKappaNoncollapsedBelowScale S D kappa rho)
    (hdom : metricDomination S S' D r)
    (hagr : surgeryRegionAgreesOnParabolicBalls S S' D r) :
    SpatiallyKappaNoncollapsedBelowScale S' D kappa r :=
  spatiallyKappaNoncollapsedBelowScale_of_isSurgeryNoncollapsingStep S S' kappa r
    (spatiallyKappaNoncollapsedBelowScale_mono S hr hrle h) ⟨hdom, hagr⟩

omit [FiniteDimensional Real E] [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M] in
theorem isSurgeryNoncollapsingStep_self_local (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (r : Real) :
    metricDomination S S D r ∧ surgeryRegionAgreesOnParabolicBalls S S D r :=
  ⟨metricDomination_self S r, surgeryRegionAgreesOnParabolicBalls_self S r⟩

end DifferentialGeometry.RicciFlow.Surgery

namespace DifferentialGeometry.RicciFlow.Surgery

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman

theorem roundSphereThreeSolution_local_surgery_witness
    (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) (r : Real) :
    metricDomination (roundSphereThreeSolution) (roundSphereThreeSolution) D r ∧
      surgeryRegionAgreesOnParabolicBalls (roundSphereThreeSolution) (roundSphereThreeSolution)
        D r :=
  isSurgeryNoncollapsingStep_self_local (roundSphereThreeSolution) r

theorem roundSphereThreeSolution_local_noncollapsing
    (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) {kappa rho r : Real}
    (hr : 0 < r) (hrle : r ≤ rho)
    (h : Noncollapsing.KappaNoncollapsedBelowScale (roundSphereThreeSolution) D kappa rho) :
    Noncollapsing.KappaNoncollapsedBelowScale (roundSphereThreeSolution) D kappa r :=
  kappaNoncollapsedBelowScale_mono (roundSphereThreeSolution) hr hrle h

end DifferentialGeometry.RicciFlow.Surgery
