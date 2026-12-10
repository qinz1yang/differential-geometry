module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.CenterOfMass.NormalCoordinates.ChartEquation
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.DiagonalInverse.Branch

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.CenterMap.Construction


open _root_.Bundle _root_.Manifold Set TopologicalSpace
open scoped ContDiff _root_.Manifold NNReal _root_.Topology

open DifferentialGeometry.Geometry.Comparison

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

def HasChartCenterOfMassSolution
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : CheegerGromov.Pointed.MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (p : Y.M) (c : NormalCoordinates.NormalChartAt (I := I) Y p)
    {q : NNReal} {delta : Real}
    {ι : Type} [Fintype ι]
    (mu : ι → Real) (points : ι → Y.M)
    (join : Y.M → Y.M → Real → Y.M) (x : Y.M) (rad : Real)
    (hcm :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : IsManifold I 1 Y.M := IsManifold.of_le
        (I := I) (M := Y.M) (n := ∞) (by decide)
      letI : SigmaCompactSpace Y.M := Y.sigmaCompact
      letI : T2Space Y.M := Y.t2
      letI : ConnectedSpace Y.M := hconn
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      letI : TopologicalSpace.MetrizableSpace Y.M :=
        Manifold.metrizableSpace I Y.M
      letI : T3Space Y.M := inferInstance
      letI : RiemannianBundle
          (fun y : Y.M ↦ TangentSpace I y) := Y.riemBundle (I := I)
      letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
        Y.riemInner (I := I)
      letI : IsContinuousRiemannianBundle E
          (fun y : Y.M ↦ TangentSpace I y) := Y.riemBundle_cont (I := I)
      letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
      letI : CompleteSpace Y.M :=
        CheegerGromov.Pointed.MetricComplete.complete (I := I) Y hcomplete
      letI : MetricSpace Y.M :=
        HopfRinow.riemMetricSpace (I := I) (M := Y.M)
      CenterOfMass.CenterOfMassConditions (I := I) Y.metric mu points join x rad) : Prop :=
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  letI : SigmaCompactSpace Y.M := Y.sigmaCompact
  letI : T2Space Y.M := Y.t2
  letI : ConnectedSpace Y.M := hconn
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  letI : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  letI : T3Space Y.M := inferInstance
  letI : RiemannianBundle
      (fun y : Y.M ↦ TangentSpace I y) := Y.riemBundle (I := I)
  letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  letI : IsContinuousRiemannianBundle E
      (fun y : Y.M ↦ TangentSpace I y) := Y.riemBundle_cont (I := I)
  letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
  letI : CompleteSpace Y.M :=
    CheegerGromov.Pointed.MetricComplete.complete (I := I) Y hcomplete
  letI : MetricSpace Y.M :=
    HopfRinow.riemMetricSpace (I := I) (M := Y.M)
  ∃ (hq : 0 < q)
      (e : OpenPartialHomeomorph (E × E) (E × E))
      (he : NormalCoordinates.Phase.IsNormalDiag (I := I) Y hcomplete p q delta e (c := c)),
    NormalCoordinates.Phase.NormalDiagFence (I := I) Y p q e (c := c) ∧
      let B := NormalCoordinates.Phase.IsNormalDiag.toBranch (I := I) Y hcomplete p hq he
      let y := CenterOfMass.centerOfMass (I := I) Y.metric mu points join x rad hcm
      let z := c.inv y
      let xi : ι → E := fun i ↦ c.inv (points i)
      y ∈ c.restrictBall.target ∧
        CenterOfMass.NormalCoordinates.HasCenterOfMassChartSolution (I := I) Y.metric (NormalCoordinates.Phase.normal_enorm (I := I) Y)
          p c B z (mu, xi)


end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.CenterMap.Construction
