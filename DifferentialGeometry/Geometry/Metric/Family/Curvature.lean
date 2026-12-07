module

public import DifferentialGeometry.Geometry.Curvature.Algebraic.TensorMetric
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.Reconstruction.RicciControlsRiemann
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.Reconstruction.RiemannFromRicci
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.ReactionPreservation
public import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.ContractedBianchi
public import DifferentialGeometry.Geometry.Metric.Family.Defs
public import DifferentialGeometry.Geometry.Metric.Completeness
public import DifferentialGeometry.Geometry.Operator.Family.Basic
public import DifferentialGeometry.Geometry.Metric.SolutionBasic
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.Contraction
public import DifferentialGeometry.Geometry.Operator.Laplacian.TensorInner
public import DifferentialGeometry.Analysis.Calculus.Derivative.Curve
public import DifferentialGeometry.Geometry.Metric.Defs
public import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.ScalarSupConvergence

@[expose] public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]

namespace RicciAtFamily

def toTensorField (Ric : RicciAtFamily (I := I) (M := M)) :
    DifferentialGeometry.RicciFlow.RicciTensorField (I := I) (M := M) Real :=
  fun t x X Y => Ric t x (DifferentialGeometry.Geometry.Curvature.vec2 X Y)

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] [IsManifold I ∞ M] in
@[simp] theorem toTensorField_apply
    (Ric : RicciAtFamily (I := I) (M := M))
    (t : Real) (x : M) (X Y : TangentSpace I x) :
    toTensorField (I := I) Ric t x X Y =
      Ric t x (DifferentialGeometry.Geometry.Curvature.vec2 X Y) := by
  rfl

end RicciAtFamily

namespace RicciSectionFamily

def toTensorField (Ric : RicciSectionFamily (I := I) (M := M)) :
    DifferentialGeometry.RicciFlow.RicciTensorField (I := I) (M := M) Real :=
  fun t x X Y => Ric t x (DifferentialGeometry.Geometry.Curvature.vec2 X Y)

omit [IsManifold I 1 M] in
@[simp] theorem toTensorField_apply
    (Ric : RicciSectionFamily (I := I) (M := M))
    (t : Real) (x : M) (X Y : TangentSpace I x) :
    toTensorField (I := I) Ric t x X Y =
      Ric t x (DifferentialGeometry.Geometry.Curvature.vec2 X Y) := by
  rfl

end RicciSectionFamily

variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

namespace SolutionFamily

def timeShift
    (G : SolutionFamily (I := I) (M := M)) (τ : Real) :
    SolutionFamily (I := I) (M := M) where
  metric := fun s => G.metric (s + τ)

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] [CompleteSpace E] [SigmaCompactSpace M]
    [T2Space M] in
@[simp] theorem timeShift_metric
    (G : SolutionFamily (I := I) (M := M)) (τ s : Real) :
    (G.timeShift τ).metric s = G.metric (s + τ) := by
  rfl

noncomputable def rm13At
    (G : SolutionFamily (I := I) (M := M)) :
    Real -> (x : M) -> DifferentialGeometry.Geometry.Curvature.Tensor13At (I := I) (M := M) x :=
  fun t x => metricRm13At (I := I) (M := M) (G.metric t) x

noncomputable def rm04At
    (G : SolutionFamily (I := I) (M := M)) :
    Real -> (x : M) -> DifferentialGeometry.Geometry.Curvature.Tensor04At (I := I) (M := M) x :=
  fun t x => metricRm04At (I := I) (M := M) (G.metric t) x

noncomputable def rm13
    (G : SolutionFamily (I := I) (M := M)) :
    Real -> DifferentialGeometry.Geometry.Curvature.Tensor13Section (I := I) (M := M) :=
  fun t => metricRm13 (I := I) (M := M) (G.metric t)

omit [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem scalar_apply
    (G : SolutionFamily (I := I) (M := M))
    (t : Real) (x : M) :
    G.scalar t x =
      DifferentialGeometry.Geometry.Operator.metricTracePair0SAt (I := I) (G.metric t)
        (G.ricciAt t x) := by
  simp [scalar, metricScalarAt, DifferentialGeometry.Geometry.Curvature.metricScalarAt, ricciAt,
    metricRicciAt]

def MetricCompatibleOn
    (G : SolutionFamily (I := I) (M := M))
    (D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval) : Prop :=
  forall t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.FlowTime D,
    DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I)
      (G.connection (t : Real)) (G.metric (t : Real))

end SolutionFamily

structure SolutionOn (D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval) where
  base : SolutionFamily (I := I) (M := M)

namespace SolutionOn

def timeShift {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (τ : Real) :
    SolutionOn (I := I) (M := M) (D.timeShift τ) where
  base := S.base.timeShift τ

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] [CompleteSpace E] [SigmaCompactSpace M]
    [T2Space M] in
@[simp] theorem timeShift_base {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (τ : Real) :
    (S.timeShift τ).base = S.base.timeShift τ := by
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] [CompleteSpace E] [SigmaCompactSpace M]
    [T2Space M] in
theorem timeShift_base_metric
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (τ s : Real) :
    (S.timeShift τ).base.metric s = S.base.metric (s + τ) := by
  rfl

omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] in
theorem metricCompatible {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) :
    S.base.MetricCompatibleOn D := by
  intro t
  exact DifferentialGeometry.Geometry.Connection.leviCivitaConnection_isMetricCompatible
    (I := I) (S.base.metric (t : Real))


def family {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) :
    DifferentialGeometry.Geometry.Curvature.MetricConnectionFamilyOn (I := I) (M := M) D where
  metric := S.base.metric
  connection := S.base.connection
  metricCompatible := S.metricCompatible


omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] in
theorem exists_orthonormal_basis_at
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x₀ : M) :
    ∃ (n : ℕ) (frame : Fin n → (x : M) → TangentSpace I x)
      (basis : Module.Basis (Fin n) Real (TangentSpace I x₀)),
      (∀ i : Fin n, frame i x₀ = basis i) ∧
      (∀ i j : Fin n,
        (S.family.metric t).inner x₀ (basis i) (basis j) =
          if i = j then (1 : Real) else 0) := by
  classical
  set g := S.family.metric t with hg_def
  let cd : InnerProductSpace.Core Real (TangentSpace I x₀) := g.toRiemannianMetric.toCore x₀
  have hc : ContinuousAt (fun v : TangentSpace I x₀ => cd.inner v v) 0 :=
    g.toRiemannianMetric.continuousAt x₀
  have hbnd : Bornology.IsVonNBounded Real {v : TangentSpace I x₀ |
      RCLike.re (cd.inner v v) < 1} :=
    g.toRiemannianMetric.isVonNBounded x₀
  let nag : NormedAddCommGroup (TangentSpace I x₀) :=
    cd.toNormedAddCommGroupOfTopology hc hbnd
  let ips : InnerProductSpace Real (TangentSpace I x₀) :=
    InnerProductSpace.ofCoreOfTopology cd hc hbnd
  set n : ℕ := Module.finrank Real (TangentSpace I x₀) with hn_def
  set e : OrthonormalBasis (Fin n) Real (TangentSpace I x₀) :=
    stdOrthonormalBasis Real (TangentSpace I x₀) with he_def
  have hinner_eq : ∀ u v : TangentSpace I x₀, (inner Real u v : Real) = g.inner x₀ u v :=
    fun u v => rfl
  refine ⟨n, fun i _x => e i, e.toBasis, ?_, ?_⟩
  · intro i; rw [OrthonormalBasis.coe_toBasis]
  · intro i j
    have horth : Orthonormal Real (fun i : Fin n => e i) := e.orthonormal
    have hite := (orthonormal_iff_ite (𝕜 := Real) (E := TangentSpace I x₀)).mp horth i j
    change (g.inner x₀) (e i) (e j) = if i = j then (1 : Real) else 0
    rw [← hinner_eq (e i) (e j)]
    simpa using hite

def ricci {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) :
    RicciSectionFamily (I := I) (M := M) :=
  S.base.ricci

def ricciAt {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) :
    RicciAtFamily (I := I) (M := M) :=
  S.base.ricciAt

def scalar {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) :
    Real -> M -> Real :=
  S.base.scalar

omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] in
@[simp] theorem family_metric {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) :
    S.family.metric = S.base.metric := by
  rfl

omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] in
@[simp] theorem family_connection {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) :
    S.family.connection = S.base.connection := by
  rfl

omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] in
theorem connection_contMDiffLocally
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) :
    CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (S.family.connection t) (∞ : WithTop ℕ∞) := by
  simpa [SolutionFamily.connection, SolutionOn.family_connection, metricCov] using
    metricCov_smooth (I := I) (M := M) (S.base.metric t)

omit [SigmaCompactSpace M] [T2Space M] in
theorem contMDiffCovariantDerivativeLocally_one
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) :
    CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (S.family.connection t) (1 : WithTop ℕ∞) := by
  simpa [SolutionFamily.connection, SolutionOn.family_connection, metricCov] using
    DifferentialGeometry.Geometry.Connection.leviCivitaConnection_contMDiffCovariantDerivativeLocally_one
      (I := I) (M := M) (S.base.metric t)

omit [SigmaCompactSpace M] [T2Space M] in
theorem isLeviCivita_regular
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) :
    DifferentialGeometry.Geometry.Connection.IsLeviCivita (I := I)
      (S.family.connection (t : Real)) (S.family.metric (t : Real)) := by
  constructor
  · simpa [SolutionFamily.connection, SolutionOn.family_metric] using
      S.metricCompatible (DifferentialGeometry.Geometry.Curvature.RealTimeInterval.regularToFlow t)
  · simpa [SolutionFamily.connection, SolutionOn.family_metric] using
      DifferentialGeometry.Geometry.Connection.leviCivitaConnection_isTorsionFree
        (I := I) (S.base.metric (t : Real))

omit [SigmaCompactSpace M] in
theorem rm04_output_skew_regular
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm13 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor13Section (I := I) (M := M))
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (hRm13 : forall t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D,
      DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
        (S.family.connection (t : Real)) (Rm13 (t : Real)))
    (hLower : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (x : M),
      DifferentialGeometry.Geometry.Curvature.Rm04LowersRm13At (I := I)
        (S.family.metric (t : Real)) x
        (Rm13 (t : Real) x) (Rm04 (t : Real) x)) :
    forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M),
      DifferentialGeometry.Geometry.Curvature.Rm04OutputSkewAt (I := I) (Rm04 (t : Real) x) := by
  intro t x
  exact DifferentialGeometry.Geometry.Connection.riemannTensorOutputSkew_of_metricCompatible
    (I := I) (S.family.metric (t : Real)) (S.family.connection (t : Real))
    (contMDiffCovariantDerivativeLocally_one (I := I) S (t : Real))
    (DifferentialGeometry.Geometry.Connection.metricCompatible_of_isLeviCivita
      (I := I) (isLeviCivita_regular (I := I) S t))
    (Rm04 (t : Real))
    (rm04RealizesLower (I := I) (S.family.metric (t : Real))
      (S.family.connection (t : Real)) (Rm13 (t : Real)) (Rm04 (t : Real))
      (hRm13 t) (hLower t))

omit [SigmaCompactSpace M] in
theorem rm04_pair_symm_regular
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm13 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor13Section (I := I) (M := M))
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (hRm13 : forall t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D,
      DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
        (S.family.connection (t : Real)) (Rm13 (t : Real)))
    (hLower : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (x : M),
      DifferentialGeometry.Geometry.Curvature.Rm04LowersRm13At (I := I)
        (S.family.metric (t : Real)) x
        (Rm13 (t : Real) x) (Rm04 (t : Real) x)) :
    forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M),
      forall W X Y Z : TangentSpace I x,
        Rm04 (t : Real) x (DifferentialGeometry.Geometry.Curvature.vec4 W X Y Z) =
          Rm04 (t : Real) x (DifferentialGeometry.Geometry.Curvature.vec4 Y Z W X) := by
  intro t x
  exact DifferentialGeometry.Geometry.Connection.riemannTensorPairSymmetry_of_leviCivita
    (I := I) (S.family.metric (t : Real)) (S.family.connection (t : Real))
    (SolutionOn.contMDiffCovariantDerivativeLocally_one (I := I) S (t : Real))
    (SolutionOn.isLeviCivita_regular (I := I) S t) (Rm04 (t : Real))
    (rm04RealizesLower (I := I) (S.family.metric (t : Real))
      (S.family.connection (t : Real)) (Rm13 (t : Real)) (Rm04 (t : Real))
      (hRm13 t) (hLower t))

omit [SigmaCompactSpace M] [CompleteSpace E] in
theorem rm04_input_skew_regular
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm13 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor13Section (I := I) (M := M))
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (hRm13 : forall t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D,
      DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
        (S.family.connection (t : Real)) (Rm13 (t : Real)))
    (hLower : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (x : M),
      DifferentialGeometry.Geometry.Curvature.Rm04LowersRm13At (I := I)
        (S.family.metric (t : Real)) x
        (Rm13 (t : Real) x) (Rm04 (t : Real) x)) :
    forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M),
      forall X Y Z W : TangentSpace I x,
        Rm04 (t : Real) x (DifferentialGeometry.Geometry.Curvature.vec4 Y X Z W) =
          -Rm04 (t : Real) x (DifferentialGeometry.Geometry.Curvature.vec4 X Y Z W) := by
  intro t x
  exact DifferentialGeometry.Geometry.Connection.rm04InputSkew_ofRealizes
    (I := I) (S.family.metric (t : Real)) (S.family.connection (t : Real))
    (Rm04 (t : Real))
    (rm04RealizesLower (I := I) (S.family.metric (t : Real))
      (S.family.connection (t : Real)) (Rm13 (t : Real)) (Rm04 (t : Real))
      (hRm13 t) (hLower t))

omit [SigmaCompactSpace M] in
@[simp] theorem ricci_eq {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) :
    S.ricci = S.base.ricci := by
  rfl

omit [SigmaCompactSpace M] in
theorem rm13RealizesConnection
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (s : Real) :
    DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
      (S.family.connection s) (S.base.rm13 s) := by
  have h := (metricCurvatureSections (I := I) (M := M) (S.base.metric s)).rm13Realizes
  change DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
    (metricCov (I := I) (M := M) (S.base.metric s))
    (metricRm13 (I := I) (M := M) (S.base.metric s)) at h
  change DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
    (metricCov (I := I) (M := M) (S.base.metric s))
    (metricRm13 (I := I) (M := M) (S.base.metric s))
  exact h

omit [SigmaCompactSpace M] in
theorem ricciTensorRealizesRm13Trace
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (s : Real) :
    DifferentialGeometry.Geometry.Curvature.ricciTensorRealizesRm13Trace (I := I)
      (S.ricci s) (S.base.rm13 s) := by
  have h := (metricCurvatureSections (I := I) (M := M) (S.base.metric s)).ricciRealizes
  change DifferentialGeometry.Geometry.Curvature.ricciTensorRealizesRm13Trace (I := I)
    (metricRicci (I := I) (M := M) (S.base.metric s))
    (metricRm13 (I := I) (M := M) (S.base.metric s)) at h
  simpa only [SolutionOn.ricci_eq, SolutionFamily.ricci, SolutionFamily.rm13] using h

omit [SigmaCompactSpace M] in
theorem rm04LowersRm13At
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x : M) :
    DifferentialGeometry.Geometry.Curvature.Rm04LowersRm13At (I := I)
      (S.base.metric t) x (S.base.rm13 t x) (S.base.rm04 t x) := by
  have h :=
    rm04LowersRm13At_of_realizes
      (I := I) (S.base.metric t)
      (metricCov (I := I) (M := M) (S.base.metric t))
      (metricRm13 (I := I) (M := M) (S.base.metric t))
      (metricRm04 (I := I) (M := M) (S.base.metric t))
      (metricCurvatureSections (I := I) (M := M) (S.base.metric t)).rm13Realizes
      (metricCurvatureSections (I := I) (M := M) (S.base.metric t)).rm04Realizes
      x
  simpa [SolutionFamily.rm13, SolutionFamily.rm04] using h

omit [SigmaCompactSpace M] in
theorem rm04_first_bianchi_regular
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm13 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor13Section (I := I) (M := M))
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (hRm13 : forall t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D,
      DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
        (S.family.connection (t : Real)) (Rm13 (t : Real)))
    (hLower : forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (x : M),
      DifferentialGeometry.Geometry.Curvature.Rm04LowersRm13At (I := I)
        (S.family.metric (t : Real)) x
        (Rm13 (t : Real) x) (Rm04 (t : Real) x)) :
    forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M),
      DifferentialGeometry.Geometry.Curvature.FirstBianchiAt (I := I) (Rm04 (t : Real) x) := by
  intro t x
  exact DifferentialGeometry.Geometry.Connection.firstBianchiAt_of_torsionFree_realizes
    (I := I) (S.family.metric (t : Real)) (S.family.connection (t : Real))
    (SolutionOn.contMDiffCovariantDerivativeLocally_one (I := I) S (t : Real))
    (DifferentialGeometry.Geometry.Connection.torsionFree_of_isLeviCivita
      (I := I) (SolutionOn.isLeviCivita_regular (I := I) S t))
    (Rm04 (t : Real))
    (DifferentialGeometry.Geometry.Curvature.rm04RealizesLower (I := I)
      (S.family.metric (t : Real)) (S.family.connection (t : Real))
      (Rm13 (t : Real)) (Rm04 (t : Real)) (hRm13 t) (hLower t))

omit [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem ricciAt_eq {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) :
    S.ricciAt = S.base.ricciAt := by
  rfl

omit [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem scalar_eq {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) :
    S.scalar = S.base.scalar := by
  rfl

omit [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem scalar_eq_metricTrace
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : Real) (x : M) :
    S.scalar t x =
      DifferentialGeometry.Geometry.Operator.metricTracePair0SAt (I := I) (S.family.metric t)
        (S.ricciAt t x) := by
  simp [scalar, SolutionFamily.scalar_apply]

omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] in
@[simp] theorem timeShift_family_metric
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (τ s : Real) :
    (S.timeShift τ).family.metric s = S.family.metric (s + τ) := by
  rfl

omit [SigmaCompactSpace M] in
@[simp] theorem timeShift_ricci {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (τ s : Real) :
    (S.timeShift τ).ricci s = S.ricci (s + τ) := by
  rfl

omit [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem timeShift_ricciAt {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (τ s : Real) :
    (S.timeShift τ).ricciAt s = S.ricciAt (s + τ) := by
  rfl

omit [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem timeShift_scalar {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (τ s : Real) :
    (S.timeShift τ).scalar s = S.scalar (s + τ) := by
  rfl

omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] in
theorem timeShift_initial_metric {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (τ : Real) :
    (S.timeShift τ).family.metric ((D.timeShift τ).initial) =
      S.family.metric D.initial := by
  rw [timeShift_family_metric]
  change S.family.metric (D.initial - τ + τ) = S.family.metric D.initial
  rw [sub_add_cancel]

omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] in
theorem timeShift_self_initial_metric
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) :
    (S.timeShift D.initial).family.metric 0 = S.family.metric D.initial := by
  simp

def toMetricEvolutionData {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) :
    DifferentialGeometry.RicciFlow.MetricEvolutionDataOn (I := I) (M := M) D where
  family := S.family
  drivingTensor := RicciAtFamily.toTensorField (I := I) S.ricciAt

omit [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem toMetricEvolutionData_family
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) :
    S.toMetricEvolutionData.family = S.family := by
  rfl


omit [CompleteSpace E] [IsManifold I 1 M] [SigmaCompactSpace M] in
theorem scalar_var_deriv
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (T tau : Real)
    (f : Real → Real → M)
    (hf : MDifferentiableAt 𝓘(Real, Real) I (fun u : Real => f u tau) 0) :
    HasDerivAt (fun u : Real =>
        @DifferentialGeometry.RicciFlow.SolutionOn.scalar E _ _ _ H _ I M _ _ _ (IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide))
          (FiniteDimensional.completeSpace Real E) D S (T - tau) (f u tau))
      ((S.base.metric (T - tau)).inner (f 0 tau)
        (gradientFun (I := I) (S.base.metric (T - tau))
          (@DifferentialGeometry.RicciFlow.SolutionOn.scalar E _ _ _ H _ I M _ _ _ (IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide))
            (FiniteDimensional.completeSpace Real E) D S (T - tau)) (f 0 tau))
        (DifferentialGeometry.RicciFlow.Perelman.lVelocity (I := I) (fun u : Real => f u tau) 0)) 0 := by
  have hRsm : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
      (S.scalar (T - tau)) := by
    change ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
      (fun x : M => metricScalarAt (I := I) (M := M)
        (S.base.metric (T - tau)) x)
    exact metricScalar_smooth (I := I) (M := M)
      (completeSpaceE := FiniteDimensional.completeSpace Real E) (S.base.metric (T - tau))
  have hR : MDifferentiableAt I 𝓘(Real, Real)
      (S.scalar (T - tau)) (f 0 tau) :=
    hRsm.contMDiffAt.mdifferentiableAt (by simp)
  have hraw :=
    DifferentialGeometry.Analysis.Calculus.hasDerivAt_comp_mfderiv_along
      I (S.scalar (T - tau)) (fun u : Real => f u tau) 0 hR hf
  apply hraw.congr_deriv
  convert (inner_gradientFun (I := I) (S.base.metric (T - tau))
    (S.scalar (T - tau)) (f 0 tau)
    (DifferentialGeometry.RicciFlow.Perelman.lVelocity (I := I) (fun u : Real => f u tau) 0)).symm using 1 ; rfl

end SolutionOn

def ricciNorm
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) :
    Real -> M -> Real :=
  fun t x => normSq0S (I := I) (S.family.metric t) x 2 (S.ricci t x)

def ricciGradSq
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) :
    Real -> M -> Real :=
  fun t x =>
    normSq0S (I := I) (S.family.metric t) x 3
      (totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 (S.family.connection t) (S.ricci t) x)

def flowG
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) :
    DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real where
  metric := S.base.metric
  connection := S.base.connection
  metricCompatible := by
    intro t
    simpa [SolutionFamily.connection] using
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection_isMetricCompatible
        (I := I) (S.base.metric t))

def ricciNormLap
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) :
    Real -> M -> Real :=
  fun t x =>
    DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) (flowG (I := I) S) t
      (ricciNorm (I := I) S t) x

def ricciTensorProduct {x : M}
    (Ric : DifferentialGeometry.Geometry.Curvature.Tensor02At (I := I) (M := M) x) :
    DifferentialGeometry.Geometry.Curvature.Tensor04At (I := I) (M := M) x :=
  (Tensor0SBundle.tensor0SSpaceFiberContinuousLinearEquiv
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x).symm
    ((Bundle.continuousMultilinearMap.productFun
        (𝕜 := Real) (B := M) (F := E) (E := TangentSpace I)
        (s := 2) (q := 2) (x := x)
        (Tensor0SBundle.tensor0SSpaceFiberContinuousLinearEquiv
          (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x Ric)
        (Tensor0SBundle.tensor0SSpaceFiberContinuousLinearEquiv
          (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x Ric)).domDomCongr
      (Equiv.swap (1 : Fin 4) (2 : Fin 4)))

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
@[simp]
theorem ricciTensorProduct_apply {x : M}
    (Ric : DifferentialGeometry.Geometry.Curvature.Tensor02At (I := I) (M := M) x)
    (v : Fin 4 -> TangentSpace I x) :
    ricciTensorProduct (I := I) Ric v =
      Ric (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (v 0) (v 2)) *
        Ric (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (v 1) (v 3)) := by
  rw [show ricciTensorProduct (I := I) Ric = tensor02Product (I := I) Ric Ric from rfl]
  exact tensor02Product_apply (I := I) Ric Ric v

def ricciReact
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Real -> M -> Real :=
  fun t x =>
    -inner0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x)
      (ricciTensorProduct (I := I) (S.ricciAt t x))


omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] in
theorem solution_isMetricCompatible
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) :
    DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I)
      (S.family.connection t) (S.base.metric t) := by
  simpa [SolutionFamily.connection, SolutionOn.family_connection, metricCov] using
    DifferentialGeometry.Geometry.Connection.leviCivitaConnection_isMetricCompatible
      (I := I) (S.base.metric t)

end DifferentialGeometry.RicciFlow

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator
open scoped _root_.Manifold ContDiff BigOperators

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
theorem laplacianAt_inner0S_eq_inner_roughLap_flowG_of_flat
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {s : ℕ} {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {t : Real} {x : M}
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (nablaA : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1))
    (nabla2A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 2))
    (B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (nablaB : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1))
    (nabla2B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 2))
    (hA : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s (S.base.connection t) A nablaA)
    (h2A : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 1) (S.base.connection t) nablaA nabla2A)
    (hB : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s (S.base.connection t) B nablaB)
    (h2B : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 1) (S.base.connection t) nablaB nabla2B)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) (S.base.metric t) x basis gInv)
    (hBflat1 : nablaB x = 0)
    (hBflat2 : metricTrace0S2TensorInBasis (I := I) basis gInv (nabla2B x) = 0) :
    laplacianAt (I := I) (flowG (I := I) S) t
        (fun y : M => inner0S (I := I) (S.base.metric t) y s (A y) (B y)) x =
      inner0S (I := I) (S.base.metric t) x s
        (metricTrace0S2TensorInBasis (I := I) basis gInv (nabla2A x)) (B x) := by
  classical
  have hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally
      ((flowG (I := I) S).connection t) (∞ : WithTop ℕ∞) := by
    simpa [flowG, SolutionFamily.connection] using
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection_contMDiffCovariantDerivativeLocally
        (I := I) (S.base.metric t))
  simpa [flowG] using
    laplacianAt_inner0S_eq_inner_roughLap_of_flat (I := I)
      (G := flowG (I := I) S) (t := t) (x := x)
      A nablaA nabla2A B nablaB nabla2B
      (by simpa [flowG] using hA) (by simpa [flowG] using h2A)
      (by simpa [flowG] using hB) (by simpa [flowG] using h2B)
      hcov basis gInv (by simpa [flowG] using hinv)
      hBflat1 (by simpa [flowG] using hBflat2)

end

end DifferentialGeometry.RicciFlow

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open scoped _root_.Manifold ContDiff BigOperators

noncomputable section

section Realization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M] [T2Space M]

theorem SolutionOn.canonical_curvature_norm_sq_bounded_of_realization
    {alpha omega : Real} {hAlphaOmega : alpha < omega}
    {S : SolutionOn (I := I) (M := M)
      (RealTimeInterval.closedOpen alpha omega hAlphaOmega)}
    (Rm04 : Real -> Tensor04Section (I := I) (M := M))
    (hRm : ∀ t ∈ Set.Ico alpha omega,
      rm04RealizesConnection (I := I) (S.base.metric t)
        (metricCov (I := I) (M := M) (S.base.metric t)) (Rm04 t))
    (hbound : exists K : Real, forall t : Real, forall x : M,
      alpha <= t -> t < omega ->
        normSq0S (I := I) (S.base.metric t) x 4 (Rm04 t x) <= K) :
    exists K : Real, forall t : Real, forall x : M,
      alpha <= t -> t < omega ->
        normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) <= K := by
  obtain ⟨K, hK⟩ := hbound
  refine ⟨K, fun t x htAlpha htOmega => ?_⟩
  have hcan :
      rm04RealizesConnection (I := I) (S.base.metric t)
        (metricCov (I := I) (M := M) (S.base.metric t)) (S.base.rm04 t) := by
    change rm04RealizesConnection (I := I) (S.base.metric t)
      (leviCivitaConnection (I := I) (S.base.metric t))
      (metricRm04 (I := I) (M := M) (S.base.metric t))
    rw [show metricRm04 (I := I) (M := M) (S.base.metric t) =
      (metricCurvatureSections (I := I) (M := M) (S.base.metric t)).rm04 by rfl]
    exact (metricCurvatureSections (I := I) (M := M) (S.base.metric t)).rm04Realizes
  have heq := eq_of_realizes (I := I) (S.base.metric t)
    (metricCov (I := I) (M := M) (S.base.metric t)) hcan
    (hRm t ⟨htAlpha, htOmega⟩) x
  rw [heq]
  exact hK t x htAlpha htOmega

end Realization

section OrthonormalTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E] [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [BoundarylessManifold I M]

theorem SolutionOn.sum_ricciAt_orthonormal_eq_scalar
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (t : Real) (x : M)
    (B : Fin (Module.finrank Real E) → TangentSpace I x)
    (hB : ∀ i j, (S.base.metric t).inner x (B i) (B j) = if i = j then 1 else 0) :
    ∑ i, S.ricciAt t x (vec2 (B i) (B i)) = S.scalar t x := by
  calc ∑ i, S.ricciAt t x (vec2 (B i) (B i)) =
        ∑ i, ricciTensor (I := I) (S.base.metric t) x (B i) (B i) :=
          Finset.sum_congr rfl fun i _ => metricRicciAt_apply_eq_ricciTensor (I := I)
            (S.base.metric t) x (B i) (B i)
    _ = scalarCurv (I := I) (S.base.metric t) x :=
      (scalarCurv_eq_orthonormal_trace (I := I) (S.base.metric t) x B hB).symm
    _ = metricScalarAt (I := I) (S.base.metric t) x :=
      (metricScalar_eq_scal (I := I) (S.base.metric t) x).symm

end OrthonormalTrace

end

end DifferentialGeometry.RicciFlow

namespace DifferentialGeometry.Geometry.Curvature

open Set Filter _root_.Manifold DifferentialGeometry

open scoped _root_.Manifold ContDiff _root_.Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

theorem hasDerivWithinAt_metric_inner_right_of_continuousOn_of_hasDerivAt_Ioo
    {a b : ℝ} (hab : a < b) (g : ℝ → SmoothRiemannianMetric I M)
    (hg : ∀ (x : M) (v w : TangentSpace I x),
      ContinuousOn (fun t => (g t).inner x v w) (Ico a b))
    (hRic : ∀ (x : M) (v w : TangentSpace I x),
      ContinuousOn (fun t => ricciTensor (g t) x v w) (Ico a b))
    (hRF : ∀ t ∈ Ioo a b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun s => (g s).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (x : M) (v w : TangentSpace I x) :
    HasDerivWithinAt (fun t => (g t).inner x v w)
      (-2 * ricciTensor (g a) x v w) (Ici a) a := by
  have ha : a ∈ Ico a b := ⟨le_rfl, hab⟩
  have hlim := ((hRic x v w) a ha).mono Ioo_subset_Ico_self
  change Tendsto (fun t => ricciTensor (g t) x v w)
    (𝓝[Ioo a b] a) (𝓝 (ricciTensor (g a) x v w)) at hlim
  rw [nhdsWithin_Ioo_eq_nhdsGT hab] at hlim
  apply hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun t ht => (hRF t ht x v w).differentiableAt.differentiableWithinAt)
    (((hg x v w) a ha).mono Ioo_subset_Ico_self) (Ioo_mem_nhdsGT hab)
  apply (tendsto_const_nhds.mul hlim).congr'
  filter_upwards [Ioo_mem_nhdsGT hab] with t ht
  exact (hRF t ht x v w).deriv.symm

end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff BigOperators

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]

namespace SolutionOn

omit [Module.Finite ℝ E] in
theorem ricciAt_symm
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [T2Space M]
    (S : SolutionOn (I := I) (M := M) D)
    (t : Real) (x : M) :
    DifferentialGeometry.Geometry.Curvature.RicciSymAt (I := I) (S.ricciAt t x) := by
  classical
  let basis : Module.Basis (DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E)
      Real (TangentSpace I x) :=
    DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtToBasis (I := I) x
  let gInv :
      DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E ->
        DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E -> Real := fun k l =>
    DifferentialGeometry.Tensor.Coordinates.inverseMetricFlatModelInChartComponent
      (I := I) (S.base.metric t) x k l (extChartAt I x x)
  have hinv :
      MetricInverseInBasis (I := I) (S.base.metric t) x basis gInv := by
    simpa [basis, gInv] using
      Tensor.Coordinates.inverseMetricFlatModelInChart_metricInverseInBasis_center
        (I := I) (S.base.metric t) x
  exact DifferentialGeometry.Geometry.Curvature.ricciSym_of_basis
    (I := I) basis (S.ricciAt t x)
    (fun i j => by
      simpa [SolutionOn.ricciAt, SolutionFamily.ricciAt, basis, gInv] using
        DifferentialGeometry.Geometry.Curvature.metricRicciSymm (I := I) (M := M) (S.base.metric t)
          basis gInv hinv i j)

omit [Module.Finite ℝ E] in
theorem riemannFromRicci3DTraceDataAt
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [T2Space M]
    (S : SolutionOn (I := I) (M := M) D)
    {t : Real} {x : M}
    {basis : Module.Basis (Fin 3) Real (TangentSpace I x)}
    (horth : DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt
      (I := I) (S.base.metric t) x basis) :
    DifferentialGeometry.Geometry.Curvature.RiemannFromRicci3DTraceDataAt
      (I := I) (S.base.metric t) (-(S.ricciAt t x))
      (-(S.scalar t x)) (S.base.rm04 t x) basis := by
  have hcov :
      CovariantDerivative.ContMDiffCovariantDerivativeLocally
        (I := I) (E := E) (M := M)
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I)
          (S.base.metric t)) (1 : WithTop ℕ∞) :=
    DifferentialGeometry.Geometry.Connection.leviCivitaConnection_contMDiffCovariantDerivativeLocally_one
      (I := I) (M := M) (S.base.metric t)
  have hRm13 :
      DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I)
        (S.base.metric t)) (S.base.rm13 t) := by
    change DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I)
        (S.base.metric t)) (metricRm13 (I := I) (M := M) (S.base.metric t))
    rw [show metricRm13 (I := I) (M := M) (S.base.metric t) =
        (metricCurvatureSections (I := I) (M := M) (S.base.metric t)).rm13 by rfl]
    exact (metricCurvatureSections (I := I) (M := M) (S.base.metric t)).rm13Realizes
  have hRm04 :
      DifferentialGeometry.Geometry.Curvature.rm04RealizesConnection (I := I) (S.base.metric t)
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I)
          (S.base.metric t)) (S.base.rm04 t) := by
    change DifferentialGeometry.Geometry.Curvature.rm04RealizesConnection (I := I)
      (S.base.metric t)
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I)
        (S.base.metric t)) (metricRm04 (I := I) (M := M) (S.base.metric t))
    rw [show metricRm04 (I := I) (M := M) (S.base.metric t) =
        (metricCurvatureSections (I := I) (M := M) (S.base.metric t)).rm04 by rfl]
    exact (metricCurvatureSections (I := I) (M := M) (S.base.metric t)).rm04Realizes
  have hRic13 :
      S.ricciAt t x =
        DifferentialGeometry.Geometry.Curvature.ricciFromRm13At (I := I) (M := M)
          (S.base.rm13 t x) := by
    change metricRicciAt (I := I) (M := M) (S.base.metric t) x =
      DifferentialGeometry.Geometry.Curvature.ricciFromRm13At (I := I) (M := M)
        (metricRm13 (I := I) (M := M) (S.base.metric t) x)
    rw [metricRm13_apply]
    exact metricRicciAt_eq_trace (I := I) (M := M) (S.base.metric t) x
  have hLowerAt :
      DifferentialGeometry.Geometry.Curvature.Rm04LowersRm13At (I := I) (S.base.metric t) x
        (S.base.rm13 t x) (S.base.rm04 t x) :=
    DifferentialGeometry.Geometry.Curvature.rm04LowersRm13At_of_realizes
      (I := I) (g := S.base.metric t)
      (cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I)
        (S.base.metric t))
      (Rm13 := S.base.rm13 t) (Rm04 := S.base.rm04 t)
      hRm13 hRm04 x
  have hcurv :
      DifferentialGeometry.Geometry.Curvature.AlgebraicCurvatureSymmetries3
        (DifferentialGeometry.Geometry.Curvature.standardRmCompAt (I := I) basis
          (S.base.rm04 t x)) :=
    DifferentialGeometry.Geometry.Curvature.algebraicCurvatureSymmetries3_standardRmCompAt_of_leviCivita_realizes
      (I := I) (g := S.base.metric t)
      (Rm04 := S.base.rm04 t) (hRm04 := hRm04) basis
  have hRicFirst :
      DifferentialGeometry.Geometry.Curvature.RicciRealizesRm04FirstTraceAt (I := I)
        (S.ricciAt t x)
        (S.base.rm04 t x) DifferentialGeometry.Geometry.Curvature.delta3 basis :=
    ricciRealizesRm04FirstTraceAt_delta3 (I := I) (S.base.metric t) horth
      (S.ricciAt t x) (S.base.rm13 t x) (S.base.rm04 t x)
      hRic13 hLowerAt
  have hScalarTrace :
      DifferentialGeometry.Geometry.Curvature.ScalarRealizesRicciTraceAt (I := I) (S.scalar t x)
        (S.ricciAt t x) DifferentialGeometry.Geometry.Curvature.delta3 basis := by
    have htr := scalarRealizesRicciTraceAt_delta3 (I := I) (S.base.metric t)
      (S.ricciAt t x) horth
    simpa [SolutionOn.scalar_eq_metricTrace] using htr
  exact DifferentialGeometry.Geometry.Curvature.traceDataOfFirst (I := I) (M := M) horth
    hcurv hRicFirst hScalarTrace

end SolutionOn

namespace SolutionOn

theorem ricciAt_le_half_scalar_of_curvatureOperatorNonnegative
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [T2Space M]
    (S : SolutionOn (I := I) (M := M) D)
    {t : Real} {x : M}
    (hdim : Module.finrank Real (TangentSpace I x) = 3)
    (hcone : DifferentialGeometry.Geometry.Curvature.metricAlgebraicCurvatureTensorAt
        (I := I) (M := M) (S.base.metric t) x ∈
      DifferentialGeometry.Geometry.Curvature.algebraicCurvatureOperatorNonnegativeCone) :
    ∀ v : TangentSpace I x,
      S.ricciAt t x (vec2 (I := I) v v) ≤
        (S.scalar t x / 2) * (S.base.metric t).inner x v v := by
  have hsymm : DifferentialGeometry.Geometry.Curvature.RicciSymAt (I := I) (S.ricciAt t x) :=
    ricciAt_symm (I := I) S t x
  have htrace : ∀ basis : Module.Basis (Fin 3) Real (TangentSpace I x),
      OrthonormalBasisAt (I := I) (S.base.metric t) x basis →
        RiemannFromRicci3DTraceDataAt (I := I) (S.base.metric t) (-(S.ricciAt t x))
          (-(S.scalar t x))
          (DifferentialGeometry.Geometry.Curvature.metricAlgebraicCurvatureTensorAt
            (I := I) (M := M) (S.base.metric t) x :
              DifferentialGeometry.Geometry.Curvature.Tensor04At (I := I) (M := M) x) basis := by
    intro basis horth
    have htd := riemannFromRicci3DTraceDataAt (I := I) (M := M) S
      (t := t) (x := x) (basis := basis) horth
    have hrm : S.base.rm04 t x =
        DifferentialGeometry.Geometry.Curvature.metricRm04At (I := I) (M := M)
          (S.base.metric t) x := by
      rfl
    rw [hrm] at htd
    simpa using htd
  intro v
  exact (DifferentialGeometry.Geometry.Curvature.algebraicCurvatureOperatorNonnegative_iff_ricci_upper_bound3
    (I := I) (M := M) (g := S.base.metric t) (Ric := S.ricciAt t x) (scalar := S.scalar t x)
    (A := DifferentialGeometry.Geometry.Curvature.metricAlgebraicCurvatureTensorAt
      (I := I) (M := M) (S.base.metric t) x)
    (hdim := hdim) (hsymm := hsymm) (htrace := htrace)).mp hcone v

theorem curvatureOperatorNonnegative_of_ricciAt_le_half_scalar
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [T2Space M]
    (S : SolutionOn (I := I) (M := M) D)
    {t : Real} {x : M}
    (hdim : Module.finrank Real (TangentSpace I x) = 3)
    (hUpper : ∀ v : TangentSpace I x,
      S.ricciAt t x (vec2 (I := I) v v) ≤
        (S.scalar t x / 2) * (S.base.metric t).inner x v v) :
    DifferentialGeometry.Geometry.Curvature.metricAlgebraicCurvatureTensorAt
        (I := I) (M := M) (S.base.metric t) x ∈
      DifferentialGeometry.Geometry.Curvature.algebraicCurvatureOperatorNonnegativeCone := by
  have hsymm : DifferentialGeometry.Geometry.Curvature.RicciSymAt (I := I) (S.ricciAt t x) :=
    ricciAt_symm (I := I) S t x
  have htrace : ∀ basis : Module.Basis (Fin 3) Real (TangentSpace I x),
      OrthonormalBasisAt (I := I) (S.base.metric t) x basis →
        RiemannFromRicci3DTraceDataAt (I := I) (S.base.metric t) (-(S.ricciAt t x))
          (-(S.scalar t x))
          (DifferentialGeometry.Geometry.Curvature.metricAlgebraicCurvatureTensorAt
            (I := I) (M := M) (S.base.metric t) x :
              DifferentialGeometry.Geometry.Curvature.Tensor04At (I := I) (M := M) x) basis := by
    intro basis horth
    have htd := riemannFromRicci3DTraceDataAt (I := I) (M := M) S
      (t := t) (x := x) (basis := basis) horth
    have hrm : S.base.rm04 t x =
        DifferentialGeometry.Geometry.Curvature.metricRm04At (I := I) (M := M)
          (S.base.metric t) x := by
      rfl
    rw [hrm] at htd
    simpa using htd
  exact (DifferentialGeometry.Geometry.Curvature.algebraicCurvatureOperatorNonnegative_iff_ricci_upper_bound3
    (I := I) (M := M) (g := S.base.metric t) (Ric := S.ricciAt t x) (scalar := S.scalar t x)
    (A := DifferentialGeometry.Geometry.Curvature.metricAlgebraicCurvatureTensorAt
      (I := I) (M := M) (S.base.metric t) x)
    (hdim := hdim) (hsymm := hsymm) (htrace := htrace)).mpr hUpper

theorem curvatureOperatorNonnegative_of_ricciAt_le_half_scalar_all
    [T2Space M] {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hdim : ∀ x : M, Module.finrank ℝ (TangentSpace I x) = 3)
    (hUpper : ∀ (t : ℝ) (x : M) (v : TangentSpace I x),
      S.ricciAt t x (vec2 (I := I) v v) ≤
        (S.scalar t x / 2) * (S.base.metric t).inner x v v) :
    ∀ (t : ℝ) (x : M),
      DifferentialGeometry.Geometry.Curvature.metricAlgebraicCurvatureTensorAt
        (I := I) (M := M) (S.base.metric t) x ∈
          DifferentialGeometry.Geometry.Curvature.algebraicCurvatureOperatorNonnegativeCone :=
  fun t x =>
    curvatureOperatorNonnegative_of_ricciAt_le_half_scalar (I := I) S (hdim x)
      (t := t) (x := x) (fun v => hUpper t x v)

end SolutionOn

section SolutionScalar

open Filter

variable [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
variable {D : RealTimeInterval}
  {S₀ : SolutionOn (I := I) (M := M) D} {S : ℕ → SolutionOn (I := I) (M := M) D}

theorem SolutionOn.tendsto_scalar_of_metricDerivNormSupOn
    (R : SmoothRiemannianMetric I M)
    (hconv : ∀ K : Set M, IsCompact K → ∀ p : ℕ, ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop,
      ∀ τ ∈ D.carrier, DifferentialGeometry.CheegerGromovCompactness.metricDerivNormSupOn K p ((S n).base.metric τ) (S₀.base.metric τ) R < e)
    {t : ℝ} (ht : t ∈ D.carrier) {x' : ℕ → M} {x : M} (hx' : Tendsto x' atTop (nhds x)) :
    Tendsto (fun n => (S n).scalar t (x' n)) atTop (nhds (S₀.scalar t x)) :=
  tendsto_metricScalarAt_of_metricDerivNormSupOn
    (fun K hK e he => (hconv K hK 2 e he).mono fun _ hn => hn t ht) hx'

end SolutionScalar

end

end DifferentialGeometry.RicciFlow
