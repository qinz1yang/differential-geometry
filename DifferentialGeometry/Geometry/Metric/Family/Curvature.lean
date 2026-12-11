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

namespace DifferentialGeometry.Geometry.Metric.Family

open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]

namespace RicciAtFamily

def _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.RicciAtFamily.toTensorField (Ric : SolutionBasic.RicciAtFamily (I := I) (M := M)) :
    DifferentialGeometry.Geometry.Metric.Family.RicciTensorField (I := I) (M := M) Real :=
  fun t x X Y => Ric t x (DifferentialGeometry.Geometry.Curvature.vec2 X Y)

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] [IsManifold I ∞ M] in
@[simp] theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.RicciAtFamily.toTensorField_apply
    (Ric : SolutionBasic.RicciAtFamily (I := I) (M := M))
    (t : Real) (x : M) (X Y : TangentSpace I x) :
    SolutionBasic.RicciAtFamily.toTensorField (I := I) Ric t x X Y =
      Ric t x (DifferentialGeometry.Geometry.Curvature.vec2 X Y) := by
  rfl

end RicciAtFamily

namespace RicciSectionFamily

def _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.RicciSectionFamily.toTensorField (Ric : SolutionBasic.RicciSectionFamily (I := I) (M := M)) :
    DifferentialGeometry.Geometry.Metric.Family.RicciTensorField (I := I) (M := M) Real :=
  fun t x X Y => Ric t x (DifferentialGeometry.Geometry.Curvature.vec2 X Y)

omit [IsManifold I 1 M] in
@[simp] theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.RicciSectionFamily.toTensorField_apply
    (Ric : SolutionBasic.RicciSectionFamily (I := I) (M := M))
    (t : Real) (x : M) (X Y : TangentSpace I x) :
    SolutionBasic.RicciSectionFamily.toTensorField (I := I) Ric t x X Y =
      Ric t x (DifferentialGeometry.Geometry.Curvature.vec2 X Y) := by
  rfl

end RicciSectionFamily

variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

namespace SolutionFamily

def _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.timeShift
    (G : SolutionBasic.SolutionFamily (I := I) (M := M)) (τ : Real) :
    SolutionBasic.SolutionFamily (I := I) (M := M) where
  metric := fun s => G.metric (s + τ)

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] [CompleteSpace E] [SigmaCompactSpace M]
    [T2Space M] in
@[simp] theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.timeShift_metric
    (G : SolutionBasic.SolutionFamily (I := I) (M := M)) (τ s : Real) :
    (G.timeShift τ).metric s = G.metric (s + τ) := by
  rfl

noncomputable def _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm13At
    (G : SolutionBasic.SolutionFamily (I := I) (M := M)) :
    Real -> (x : M) -> DifferentialGeometry.Geometry.Curvature.Tensor13At (I := I) (M := M) x :=
  fun t x => metricRm13At (I := I) (M := M) (G.metric t) x

noncomputable def _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04At
    (G : SolutionBasic.SolutionFamily (I := I) (M := M)) :
    Real -> (x : M) -> DifferentialGeometry.Geometry.Curvature.Tensor04At (I := I) (M := M) x :=
  fun t x => metricRm04At (I := I) (M := M) (G.metric t) x

noncomputable def _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm13
    (G : SolutionBasic.SolutionFamily (I := I) (M := M)) :
    Real -> DifferentialGeometry.Geometry.Curvature.Tensor13Section (I := I) (M := M) :=
  fun t => metricRm13 (I := I) (M := M) (G.metric t)

omit [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar_apply
    (G : SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : Real) (x : M) :
    G.scalar t x =
      DifferentialGeometry.Geometry.Operator.metricTracePair0SAt (I := I) (G.metric t)
        (G.ricciAt t x) := by
  simp [SolutionBasic.SolutionFamily.scalar, metricScalarAt, DifferentialGeometry.Geometry.Curvature.metricScalarAt, SolutionBasic.SolutionFamily.ricciAt,
    metricRicciAt]

def _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.MetricCompatibleOn
    (G : SolutionBasic.SolutionFamily (I := I) (M := M))
    (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) : Prop :=
  forall t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.FlowTime D,
    DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I)
      (G.connection (t : Real)) (G.metric (t : Real))

end SolutionFamily

namespace SolutionFamily
omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] in
theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.metricCompatible {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : SolutionBasic.SolutionFamily (I := I) (M := M)) :
    S.MetricCompatibleOn D := by
  intro t
  exact DifferentialGeometry.Geometry.Connection.leviCivitaConnection_isMetricCompatible
    (I := I) (S.metric (t : Real))

abbrev _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family
    (S : SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) :
    DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D where
  metric := S.metric
  connection := S.connection
  metricCompatible := S.metricCompatible

omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] [IsManifold I 1 M] in
theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.exists_orthonormal_basis_at
    (S : SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (x₀ : M) :
    ∃ (n : ℕ) (frame : Fin n → (x : M) → TangentSpace I x)
      (basis : Module.Basis (Fin n) Real (TangentSpace I x₀)),
      (∀ i : Fin n, frame i x₀ = basis i) ∧
      (∀ i j : Fin n,
        (S.metric t).inner x₀ (basis i) (basis j) =
          if i = j then (1 : Real) else 0) := by
  classical
  set g := S.metric t with hg_def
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

omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] in
@[simp] theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : SolutionBasic.SolutionFamily (I := I) (M := M)) :
    (S.family D).metric = S.metric := by
  rfl

omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] in
@[simp] theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_connection {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : SolutionBasic.SolutionFamily (I := I) (M := M)) :
    (S.family D).connection = S.connection := by
  rfl

omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] in
theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection_contMDiffLocally
    (S : SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) :
    CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (S.connection t) (∞ : WithTop ℕ∞) := by
  simpa [SolutionBasic.SolutionFamily.connection, SolutionBasic.SolutionFamily.family_connection, metricCov] using
    metricCov_smooth (I := I) (M := M) (S.metric t)

omit [SigmaCompactSpace M] [T2Space M] in
theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.contMDiffCovariantDerivativeLocally_one
    (S : SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) :
    CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (S.connection t) (1 : WithTop ℕ∞) := by
  simpa [SolutionBasic.SolutionFamily.connection, SolutionBasic.SolutionFamily.family_connection, metricCov] using
    DifferentialGeometry.Geometry.Connection.leviCivitaConnection_contMDiffCovariantDerivativeLocally_one
      (I := I) (M := M) (S.metric t)

omit [SigmaCompactSpace M] [T2Space M] in
theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.isLeviCivita_regular
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) :
    DifferentialGeometry.Geometry.Connection.IsLeviCivita (I := I)
      (S.connection (t : Real)) (S.metric (t : Real)) := by
  constructor
  · simpa [SolutionBasic.SolutionFamily.connection, SolutionBasic.SolutionFamily.family_metric] using
      S.metricCompatible (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.regularToFlow t)
  · simpa [SolutionBasic.SolutionFamily.connection, SolutionBasic.SolutionFamily.family_metric] using
      DifferentialGeometry.Geometry.Connection.leviCivitaConnection_isTorsionFree
        (I := I) (S.metric (t : Real))

omit [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04_output_skew_regular
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : SolutionBasic.SolutionFamily (I := I) (M := M))
    (Rm13 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor13Section (I := I) (M := M))
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (hRm13 : forall t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D,
      DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
        (S.connection (t : Real)) (Rm13 (t : Real)))
    (hLower : forall (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
      (x : M),
      DifferentialGeometry.Geometry.Curvature.Rm04LowersRm13At (I := I)
        (S.metric (t : Real)) x
        (Rm13 (t : Real) x) (Rm04 (t : Real) x)) :
    forall (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M),
      DifferentialGeometry.Geometry.Curvature.Rm04OutputSkewAt (I := I) (Rm04 (t : Real) x) := by
  intro t x
  exact DifferentialGeometry.Geometry.Connection.riemannTensorOutputSkew_of_metricCompatible
    (I := I) (S.metric (t : Real)) (S.connection (t : Real))
    (SolutionBasic.SolutionFamily.contMDiffCovariantDerivativeLocally_one (I := I) S (t : Real))
    (DifferentialGeometry.Geometry.Connection.metricCompatible_of_isLeviCivita
      (I := I) (SolutionBasic.SolutionFamily.isLeviCivita_regular (I := I) S t))
    (Rm04 (t : Real))
    (rm04RealizesLower (I := I) (S.metric (t : Real))
      (S.connection (t : Real)) (Rm13 (t : Real)) (Rm04 (t : Real))
      (hRm13 t) (hLower t))

omit [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04_pair_symm_regular
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : SolutionBasic.SolutionFamily (I := I) (M := M))
    (Rm13 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor13Section (I := I) (M := M))
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (hRm13 : forall t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D,
      DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
        (S.connection (t : Real)) (Rm13 (t : Real)))
    (hLower : forall (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
      (x : M),
      DifferentialGeometry.Geometry.Curvature.Rm04LowersRm13At (I := I)
        (S.metric (t : Real)) x
        (Rm13 (t : Real) x) (Rm04 (t : Real) x)) :
    forall (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M),
      forall W X Y Z : TangentSpace I x,
        Rm04 (t : Real) x (DifferentialGeometry.Geometry.Curvature.vec4 W X Y Z) =
          Rm04 (t : Real) x (DifferentialGeometry.Geometry.Curvature.vec4 Y Z W X) := by
  intro t x
  exact DifferentialGeometry.Geometry.Connection.riemannTensorPairSymmetry_of_leviCivita
    (I := I) (S.metric (t : Real)) (S.connection (t : Real))
    (SolutionBasic.SolutionFamily.contMDiffCovariantDerivativeLocally_one (I := I) S (t : Real))
    (SolutionBasic.SolutionFamily.isLeviCivita_regular (I := I) S t) (Rm04 (t : Real))
    (rm04RealizesLower (I := I) (S.metric (t : Real))
      (S.connection (t : Real)) (Rm13 (t : Real)) (Rm04 (t : Real))
      (hRm13 t) (hLower t))

omit [SigmaCompactSpace M] [CompleteSpace E] in
theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04_input_skew_regular
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : SolutionBasic.SolutionFamily (I := I) (M := M))
    (Rm13 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor13Section (I := I) (M := M))
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (hRm13 : forall t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D,
      DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
        (S.connection (t : Real)) (Rm13 (t : Real)))
    (hLower : forall (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
      (x : M),
      DifferentialGeometry.Geometry.Curvature.Rm04LowersRm13At (I := I)
        (S.metric (t : Real)) x
        (Rm13 (t : Real) x) (Rm04 (t : Real) x)) :
    forall (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M),
      forall X Y Z W : TangentSpace I x,
        Rm04 (t : Real) x (DifferentialGeometry.Geometry.Curvature.vec4 Y X Z W) =
          -Rm04 (t : Real) x (DifferentialGeometry.Geometry.Curvature.vec4 X Y Z W) := by
  intro t x
  exact DifferentialGeometry.Geometry.Connection.rm04InputSkew_ofRealizes
    (I := I) (S.metric (t : Real)) (S.connection (t : Real))
    (Rm04 (t : Real))
    (rm04RealizesLower (I := I) (S.metric (t : Real))
      (S.connection (t : Real)) (Rm13 (t : Real)) (Rm04 (t : Real))
      (hRm13 t) (hLower t))

omit [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm13RealizesConnection
    (S : SolutionBasic.SolutionFamily (I := I) (M := M)) (s : Real) :
    DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
      (S.connection s) (S.rm13 s) := by
  have h := (metricCurvatureSections (I := I) (M := M) (S.metric s)).rm13Realizes
  change DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
    (metricCov (I := I) (M := M) (S.metric s))
    (metricRm13 (I := I) (M := M) (S.metric s)) at h
  change DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
    (metricCov (I := I) (M := M) (S.metric s))
    (metricRm13 (I := I) (M := M) (S.metric s))
  exact h

omit [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciTensorRealizesRm13Trace
    (S : SolutionBasic.SolutionFamily (I := I) (M := M)) (s : Real) :
    DifferentialGeometry.Geometry.Curvature.ricciTensorRealizesRm13Trace (I := I)
      (S.ricci s) (S.rm13 s) := by
  have h := (metricCurvatureSections (I := I) (M := M) (S.metric s)).ricciRealizes
  change DifferentialGeometry.Geometry.Curvature.ricciTensorRealizesRm13Trace (I := I)
    (metricRicci (I := I) (M := M) (S.metric s))
    (metricRm13 (I := I) (M := M) (S.metric s)) at h
  simpa only [SolutionBasic.SolutionFamily.ricci, SolutionBasic.SolutionFamily.rm13] using h

omit [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04LowersRm13At
    (S : SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (x : M) :
    DifferentialGeometry.Geometry.Curvature.Rm04LowersRm13At (I := I)
      (S.metric t) x (S.rm13 t x) (S.rm04 t x) := by
  have h :=
    rm04LowersRm13At_of_realizes
      (I := I) (S.metric t)
      (metricCov (I := I) (M := M) (S.metric t))
      (metricRm13 (I := I) (M := M) (S.metric t))
      (metricRm04 (I := I) (M := M) (S.metric t))
      (metricCurvatureSections (I := I) (M := M) (S.metric t)).rm13Realizes
      (metricCurvatureSections (I := I) (M := M) (S.metric t)).rm04Realizes
      x
  simpa [SolutionBasic.SolutionFamily.rm13, SolutionBasic.SolutionFamily.rm04] using h

omit [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04_first_bianchi_regular
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : SolutionBasic.SolutionFamily (I := I) (M := M))
    (Rm13 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor13Section (I := I) (M := M))
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (hRm13 : forall t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D,
      DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
        (S.connection (t : Real)) (Rm13 (t : Real)))
    (hLower : forall (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
      (x : M),
      DifferentialGeometry.Geometry.Curvature.Rm04LowersRm13At (I := I)
        (S.metric (t : Real)) x
        (Rm13 (t : Real) x) (Rm04 (t : Real) x)) :
    forall (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M),
      DifferentialGeometry.Geometry.Curvature.FirstBianchiAt (I := I) (Rm04 (t : Real) x) := by
  intro t x
  exact DifferentialGeometry.Geometry.Connection.firstBianchiAt_of_torsionFree_realizes
    (I := I) (S.metric (t : Real)) (S.connection (t : Real))
    (SolutionBasic.SolutionFamily.contMDiffCovariantDerivativeLocally_one (I := I) S (t : Real))
    (DifferentialGeometry.Geometry.Connection.torsionFree_of_isLeviCivita
      (I := I) (SolutionBasic.SolutionFamily.isLeviCivita_regular (I := I) S t))
    (Rm04 (t : Real))
    (DifferentialGeometry.Geometry.Curvature.rm04RealizesLower (I := I)
      (S.metric (t : Real)) (S.connection (t : Real))
      (Rm13 (t : Real)) (Rm04 (t : Real)) (hRm13 t) (hLower t))

omit [SigmaCompactSpace M] in
@[simp] theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.timeShift_ricci
    (S : SolutionBasic.SolutionFamily (I := I) (M := M)) (τ s : Real) :
    (S.timeShift τ).ricci s = S.ricci (s + τ) := by
  rfl

omit [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.timeShift_ricciAt
    (S : SolutionBasic.SolutionFamily (I := I) (M := M)) (τ s : Real) :
    (S.timeShift τ).ricciAt s = S.ricciAt (s + τ) := by
  rfl

omit [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.timeShift_scalar
    (S : SolutionBasic.SolutionFamily (I := I) (M := M)) (τ s : Real) :
    (S.timeShift τ).scalar s = S.scalar (s + τ) := by
  rfl

omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold I 1 M] in
theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.timeShift_initial_metric {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : SolutionBasic.SolutionFamily (I := I) (M := M)) (τ : Real) :
    (S.timeShift τ).metric ((D.timeShift τ).initial) =
      S.metric D.initial := by
  rw [SolutionBasic.SolutionFamily.timeShift_metric]
  change S.metric (D.initial - τ + τ) = S.metric D.initial
  rw [sub_add_cancel]

omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold I 1 M] in
theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.timeShift_self_initial_metric
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : SolutionBasic.SolutionFamily (I := I) (M := M)) :
    (S.timeShift D.initial).metric 0 = S.metric D.initial := by
  simp

def _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.toMetricEvolutionData
    (S : SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) :
    DifferentialGeometry.Geometry.Metric.Family.MetricEvolutionDataOn (I := I) (M := M) D where
  family := (S.family D)
  drivingTensor := SolutionBasic.RicciAtFamily.toTensorField (I := I) S.ricciAt

omit [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.toMetricEvolutionData_family
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : SolutionBasic.SolutionFamily (I := I) (M := M)) :
    (S.toMetricEvolutionData D).family = (S.family D) := by
  rfl

omit [CompleteSpace E] [IsManifold I 1 M] [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar_var_deriv
    (S : SolutionBasic.SolutionFamily (I := I) (M := M)) (T tau : Real)
    (f : Real → Real → M)
    (hf : MDifferentiableAt 𝓘(Real, Real) I (fun u : Real => f u tau) 0) :
    HasDerivAt (fun u : Real =>
        @DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar E _ _ _ H _ I M _ _ _ (IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide))
          (FiniteDimensional.completeSpace Real E) S (T - tau) (f u tau))
      ((S.metric (T - tau)).inner (f 0 tau)
        (gradientFun (I := I) (S.metric (T - tau))
          (@DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar E _ _ _ H _ I M _ _ _ (IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide))
            (FiniteDimensional.completeSpace Real E) S (T - tau)) (f 0 tau))
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun u : Real => f u tau) 0)) 0 := by
  have hRsm : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
      (S.scalar (T - tau)) := by
    change ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
      (fun x : M => metricScalarAt (I := I) (M := M)
        (S.metric (T - tau)) x)
    exact metricScalar_smooth (I := I) (M := M)
      (completeSpaceE := FiniteDimensional.completeSpace Real E) (S.metric (T - tau))
  have hR : MDifferentiableAt I 𝓘(Real, Real)
      (S.scalar (T - tau)) (f 0 tau) :=
    hRsm.contMDiffAt.mdifferentiableAt (by simp)
  have hraw :=
    DifferentialGeometry.Analysis.Calculus.hasDerivAt_comp_mfderiv_along
      I (S.scalar (T - tau)) (fun u : Real => f u tau) 0 hR hf
  apply hraw.congr_deriv
  convert (inner_gradientFun (I := I) (S.metric (T - tau))
    (S.scalar (T - tau)) (f 0 tau)
    (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun u : Real => f u tau) 0)).symm using 1 ; rfl

end SolutionFamily
def ricciNorm
    (S : SolutionBasic.SolutionFamily (I := I) (M := M)) :
    Real -> M -> Real :=
  fun t x => normSq0S (I := I) (S.metric t) x 2 (S.ricci t x)

def ricciGradSq
    (S : SolutionBasic.SolutionFamily (I := I) (M := M)) :
    Real -> M -> Real :=
  fun t x =>
    normSq0S (I := I) (S.metric t) x 3
      (Connection.TensorNabla.Iterated.totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 (S.connection t) (S.ricci t) x)

def flowG
    (S : SolutionBasic.SolutionFamily (I := I) (M := M)) :
    DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real where
  metric := S.metric
  connection := S.connection
  metricCompatible := by
    intro t
    simpa [SolutionBasic.SolutionFamily.connection] using
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection_isMetricCompatible
        (I := I) (S.metric t))

def ricciNormLap
    (S : SolutionBasic.SolutionFamily (I := I) (M := M)) :
    Real -> M -> Real :=
  fun t x =>
    DifferentialGeometry.Geometry.Operator.Family.laplacianAt (I := I) (flowG (I := I) S) t
      (ricciNorm (I := I) S t) x

def ricciTensorProduct {x : M}
    (Ric : DifferentialGeometry.Geometry.Curvature.Tensor02At (I := I) (M := M) x) :
    DifferentialGeometry.Geometry.Curvature.Tensor04At (I := I) (M := M) x :=
  (TensorField.tensor0SSpaceFiberContinuousLinearEquiv
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x).symm
    ((Bundle.continuousMultilinearMap.productFun
        (𝕜 := Real) (B := M) (F := E) (E := TangentSpace I)
        (s := 2) (q := 2) (x := x)
        (TensorField.tensor0SSpaceFiberContinuousLinearEquiv
          (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x Ric)
        (TensorField.tensor0SSpaceFiberContinuousLinearEquiv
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
  rw [show ricciTensorProduct (I := I) Ric = TensorInner.Tensor0S.Coordinates.tensor02Product (I := I) Ric Ric from rfl]
  exact TensorInner.Tensor0S.Coordinates.tensor02Product_apply (I := I) Ric Ric v

def ricciReact
    (S : SolutionBasic.SolutionFamily (I := I) (M := M)) : Real -> M -> Real :=
  fun t x =>
    -inner0S (I := I) (S.metric t) x 4 (S.rm04 t x)
      (ricciTensorProduct (I := I) (S.ricciAt t x))

omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] in
theorem solution_isMetricCompatible
    (S : SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) :
    DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I)
      (S.connection t) (S.metric t) := by
  simpa [SolutionBasic.SolutionFamily.connection, SolutionBasic.SolutionFamily.family_connection, metricCov] using
    DifferentialGeometry.Geometry.Connection.leviCivitaConnection_isMetricCompatible
      (I := I) (S.metric t)

end DifferentialGeometry.Geometry.Metric.Family

namespace DifferentialGeometry.Geometry.Metric.Family

open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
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
    (S : SolutionBasic.SolutionFamily (I := I) (M := M))
    {s : ℕ} {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {t : Real} {x : M}
    (A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (nablaA : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1))
    (nabla2A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 2))
    (B : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (nablaB : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1))
    (nabla2B : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 2))
    (hA : Connection.TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s (S.connection t) A nablaA)
    (h2A : Connection.TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 1) (S.connection t) nablaA nabla2A)
    (hB : Connection.TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s (S.connection t) B nablaB)
    (h2B : Connection.TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 1) (S.connection t) nablaB nabla2B)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) (S.metric t) x basis gInv)
    (hBflat1 : nablaB x = 0)
    (hBflat2 : metricTrace0S2TensorInBasis (I := I) basis gInv (nabla2B x) = 0) :
    Family.laplacianAt (I := I) (flowG (I := I) S) t
        (fun y : M => inner0S (I := I) (S.metric t) y s (A y) (B y)) x =
      inner0S (I := I) (S.metric t) x s
        (metricTrace0S2TensorInBasis (I := I) basis gInv (nabla2A x)) (B x) := by
  classical
  have hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally
      ((flowG (I := I) S).connection t) (∞ : WithTop ℕ∞) := by
    simpa [flowG, SolutionBasic.SolutionFamily.connection] using
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection_contMDiffCovariantDerivativeLocally
        (I := I) (S.metric t))
  simpa [flowG] using
    laplacianAt_inner0S_eq_inner_roughLap_of_flat (I := I)
      (G := flowG (I := I) S) (t := t) (x := x)
      A nablaA nabla2A B nablaB nabla2B
      (by simpa [flowG] using hA) (by simpa [flowG] using h2A)
      (by simpa [flowG] using hB) (by simpa [flowG] using h2B)
      hcov basis gInv (by simpa [flowG] using hinv)
      hBflat1 (by simpa [flowG] using hBflat2)

end

end DifferentialGeometry.Geometry.Metric.Family

namespace DifferentialGeometry.Geometry.Metric.Family

open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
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

theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.canonical_curvature_norm_sq_bounded_of_realization
    {alpha omega : Real}
    {S : SolutionBasic.SolutionFamily (I := I) (M := M)}
    (Rm04 : Real -> Tensor04Section (I := I) (M := M))
    (hRm : ∀ t ∈ Set.Ico alpha omega,
      rm04RealizesConnection (I := I) (S.metric t)
        (metricCov (I := I) (M := M) (S.metric t)) (Rm04 t))
    (hbound : exists K : Real, forall t : Real, forall x : M,
      alpha <= t -> t < omega ->
        normSq0S (I := I) (S.metric t) x 4 (Rm04 t x) <= K) :
    exists K : Real, forall t : Real, forall x : M,
      alpha <= t -> t < omega ->
        normSq0S (I := I) (S.metric t) x 4 (S.rm04 t x) <= K := by
  obtain ⟨K, hK⟩ := hbound
  refine ⟨K, fun t x htAlpha htOmega => ?_⟩
  have hcan :
      rm04RealizesConnection (I := I) (S.metric t)
        (metricCov (I := I) (M := M) (S.metric t)) (S.rm04 t) := by
    change rm04RealizesConnection (I := I) (S.metric t)
      (leviCivitaConnection (I := I) (S.metric t))
      (metricRm04 (I := I) (M := M) (S.metric t))
    rw [show metricRm04 (I := I) (M := M) (S.metric t) =
      (metricCurvatureSections (I := I) (M := M) (S.metric t)).rm04 by rfl]
    exact (metricCurvatureSections (I := I) (M := M) (S.metric t)).rm04Realizes
  have heq := eq_of_realizes (I := I) (S.metric t)
    (metricCov (I := I) (M := M) (S.metric t)) hcan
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

theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.sum_ricciAt_orthonormal_eq_scalar
    (S : SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (x : M)
    (B : Fin (Module.finrank Real E) → TangentSpace I x)
    (hB : ∀ i j, (S.metric t).inner x (B i) (B j) = if i = j then 1 else 0) :
    ∑ i, S.ricciAt t x (vec2 (B i) (B i)) = S.scalar t x := by
  calc ∑ i, S.ricciAt t x (vec2 (B i) (B i)) =
        ∑ i, ricciTensor (I := I) (S.metric t) x (B i) (B i) :=
          Finset.sum_congr rfl fun i _ => metricRicciAt_apply_eq_ricciTensor (I := I)
            (S.metric t) x (B i) (B i)
    _ = scalarCurv (I := I) (S.metric t) x :=
      (scalarCurv_eq_orthonormal_trace (I := I) (S.metric t) x B hB).symm
    _ = metricScalarAt (I := I) (S.metric t) x :=
      (metricScalar_eq_scal (I := I) (S.metric t) x).symm

end OrthonormalTrace

end

end DifferentialGeometry.Geometry.Metric.Family

namespace DifferentialGeometry.Geometry.Metric.Family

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

end DifferentialGeometry.Geometry.Metric.Family

namespace DifferentialGeometry.Geometry.Metric.Family

open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold ContDiff BigOperators

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]

namespace SolutionFamily
omit [Module.Finite ℝ E] in
theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt_symm
    [FiniteDimensional Real E]
    [T2Space M]
    (S : SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : Real) (x : M) :
    DifferentialGeometry.Geometry.Curvature.RicciSymAt (I := I) (S.ricciAt t x) := by
  classical
  let basis : Module.Basis (DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E)
      Real (TangentSpace I x) :=
    DifferentialGeometry.Geometry.Coordinates.coordinateFrameAtToBasis (I := I) x
  let gInv :
      DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E ->
        DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E -> Real := fun k l =>
    DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.inverseMetricFlatModelInChartComponent
      (I := I) (S.metric t) x k l (extChartAt I x x)
  have hinv :
      TensorInner.Cotangent.MetricInverseInBasis (I := I) (S.metric t) x basis gInv := by
    simpa [basis, gInv] using
      Coordinates.MetricCompatibility.inverseMetricFlatModelInChart_metricInverseInBasis_center
        (I := I) (S.metric t) x
  exact DifferentialGeometry.Geometry.Curvature.ricciSym_of_basis
    (I := I) basis (S.ricciAt t x)
    (fun i j => by
      simpa [SolutionBasic.SolutionFamily.ricciAt, basis, gInv] using
        DifferentialGeometry.Geometry.Curvature.metricRicciSymm (I := I) (M := M) (S.metric t)
          basis gInv hinv i j)

omit [Module.Finite ℝ E] in
theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.riemannFromRicci3DTraceDataAt
    [FiniteDimensional Real E]
    [T2Space M]
    (S : SolutionBasic.SolutionFamily (I := I) (M := M))
    {t : Real} {x : M}
    {basis : Module.Basis (Fin 3) Real (TangentSpace I x)}
    (horth : DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt
      (I := I) (S.metric t) x basis) :
    DifferentialGeometry.Geometry.Curvature.RiemannFromRicci3DTraceDataAt
      (I := I) (S.metric t) (-(S.ricciAt t x))
      (-(S.scalar t x)) (S.rm04 t x) basis := by
  have hcov :
      CovariantDerivative.ContMDiffCovariantDerivativeLocally
        (I := I) (E := E) (M := M)
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I)
          (S.metric t)) (1 : WithTop ℕ∞) :=
    DifferentialGeometry.Geometry.Connection.leviCivitaConnection_contMDiffCovariantDerivativeLocally_one
      (I := I) (M := M) (S.metric t)
  have hRm13 :
      DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I)
        (S.metric t)) (S.rm13 t) := by
    change DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I)
        (S.metric t)) (metricRm13 (I := I) (M := M) (S.metric t))
    rw [show metricRm13 (I := I) (M := M) (S.metric t) =
        (metricCurvatureSections (I := I) (M := M) (S.metric t)).rm13 by rfl]
    exact (metricCurvatureSections (I := I) (M := M) (S.metric t)).rm13Realizes
  have hRm04 :
      DifferentialGeometry.Geometry.Curvature.rm04RealizesConnection (I := I) (S.metric t)
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I)
          (S.metric t)) (S.rm04 t) := by
    change DifferentialGeometry.Geometry.Curvature.rm04RealizesConnection (I := I)
      (S.metric t)
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I)
        (S.metric t)) (metricRm04 (I := I) (M := M) (S.metric t))
    rw [show metricRm04 (I := I) (M := M) (S.metric t) =
        (metricCurvatureSections (I := I) (M := M) (S.metric t)).rm04 by rfl]
    exact (metricCurvatureSections (I := I) (M := M) (S.metric t)).rm04Realizes
  have hRic13 :
      S.ricciAt t x =
        DifferentialGeometry.Geometry.Curvature.ricciFromRm13At (I := I) (M := M)
          (S.rm13 t x) := by
    change metricRicciAt (I := I) (M := M) (S.metric t) x =
      DifferentialGeometry.Geometry.Curvature.ricciFromRm13At (I := I) (M := M)
        (metricRm13 (I := I) (M := M) (S.metric t) x)
    rw [metricRm13_apply]
    exact metricRicciAt_eq_trace (I := I) (M := M) (S.metric t) x
  have hLowerAt :
      DifferentialGeometry.Geometry.Curvature.Rm04LowersRm13At (I := I) (S.metric t) x
        (S.rm13 t x) (S.rm04 t x) :=
    DifferentialGeometry.Geometry.Curvature.rm04LowersRm13At_of_realizes
      (I := I) (g := S.metric t)
      (cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I)
        (S.metric t))
      (Rm13 := S.rm13 t) (Rm04 := S.rm04 t)
      hRm13 hRm04 x
  have hcurv :
      DifferentialGeometry.Geometry.Curvature.AlgebraicCurvatureSymmetries3
        (DifferentialGeometry.Geometry.Curvature.standardRmCompAt (I := I) basis
          (S.rm04 t x)) :=
    DifferentialGeometry.Geometry.Curvature.algebraicCurvatureSymmetries3_standardRmCompAt_of_leviCivita_realizes
      (I := I) (g := S.metric t)
      (Rm04 := S.rm04 t) (hRm04 := hRm04) basis
  have hRicFirst :
      DifferentialGeometry.Geometry.Curvature.RicciRealizesRm04FirstTraceAt (I := I)
        (S.ricciAt t x)
        (S.rm04 t x) DifferentialGeometry.Geometry.Curvature.delta3 basis :=
    ricciRealizesRm04FirstTraceAt_delta3 (I := I) (S.metric t) horth
      (S.ricciAt t x) (S.rm13 t x) (S.rm04 t x)
      hRic13 hLowerAt
  have hScalarTrace :
      DifferentialGeometry.Geometry.Curvature.ScalarRealizesRicciTraceAt (I := I) (S.scalar t x)
        (S.ricciAt t x) DifferentialGeometry.Geometry.Curvature.delta3 basis := by
    have htr := scalarRealizesRicciTraceAt_delta3 (I := I) (S.metric t)
      (S.ricciAt t x) horth
    simpa [SolutionBasic.SolutionFamily.scalar_apply] using htr
  exact DifferentialGeometry.Geometry.Curvature.traceDataOfFirst (I := I) (M := M) horth
    hcurv hRicFirst hScalarTrace

end SolutionFamily
namespace SolutionFamily
theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt_le_half_scalar_of_curvatureOperatorNonnegative
    [T2Space M]
    (S : SolutionBasic.SolutionFamily (I := I) (M := M))
    {t : Real} {x : M}
    (hdim : Module.finrank Real (TangentSpace I x) = 3)
    (hcone : DifferentialGeometry.Geometry.Curvature.metricAlgebraicCurvatureTensorAt
        (I := I) (M := M) (S.metric t) x ∈
      DifferentialGeometry.Geometry.Curvature.algebraicCurvatureOperatorNonnegativeCone) :
    ∀ v : TangentSpace I x,
      S.ricciAt t x (vec2 (I := I) v v) ≤
        (S.scalar t x / 2) * (S.metric t).inner x v v := by
  have hsymm : DifferentialGeometry.Geometry.Curvature.RicciSymAt (I := I) (S.ricciAt t x) :=
    SolutionBasic.SolutionFamily.ricciAt_symm (I := I) S t x
  have htrace : ∀ basis : Module.Basis (Fin 3) Real (TangentSpace I x),
      OrthonormalBasisAt (I := I) (S.metric t) x basis →
        RiemannFromRicci3DTraceDataAt (I := I) (S.metric t) (-(S.ricciAt t x))
          (-(S.scalar t x))
          (DifferentialGeometry.Geometry.Curvature.metricAlgebraicCurvatureTensorAt
            (I := I) (M := M) (S.metric t) x :
              DifferentialGeometry.Geometry.Curvature.Tensor04At (I := I) (M := M) x) basis := by
    intro basis horth
    have htd := SolutionBasic.SolutionFamily.riemannFromRicci3DTraceDataAt (I := I) (M := M) S
      (t := t) (x := x) (basis := basis) horth
    have hrm : S.rm04 t x =
        DifferentialGeometry.Geometry.Curvature.metricRm04At (I := I) (M := M)
          (S.metric t) x := by
      rfl
    rw [hrm] at htd
    simpa using htd
  intro v
  exact (DifferentialGeometry.Geometry.Curvature.algebraicCurvatureOperatorNonnegative_iff_ricci_upper_bound3
    (I := I) (M := M) (g := S.metric t) (Ric := S.ricciAt t x) (scalar := S.scalar t x)
    (A := DifferentialGeometry.Geometry.Curvature.metricAlgebraicCurvatureTensorAt
      (I := I) (M := M) (S.metric t) x)
    (hdim := hdim) (hsymm := hsymm) (htrace := htrace)).mp hcone v

theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.curvatureOperatorNonnegative_of_ricciAt_le_half_scalar
    [T2Space M]
    (S : SolutionBasic.SolutionFamily (I := I) (M := M))
    {t : Real} {x : M}
    (hdim : Module.finrank Real (TangentSpace I x) = 3)
    (hUpper : ∀ v : TangentSpace I x,
      S.ricciAt t x (vec2 (I := I) v v) ≤
        (S.scalar t x / 2) * (S.metric t).inner x v v) :
    DifferentialGeometry.Geometry.Curvature.metricAlgebraicCurvatureTensorAt
        (I := I) (M := M) (S.metric t) x ∈
      DifferentialGeometry.Geometry.Curvature.algebraicCurvatureOperatorNonnegativeCone := by
  have hsymm : DifferentialGeometry.Geometry.Curvature.RicciSymAt (I := I) (S.ricciAt t x) :=
    SolutionBasic.SolutionFamily.ricciAt_symm (I := I) S t x
  have htrace : ∀ basis : Module.Basis (Fin 3) Real (TangentSpace I x),
      OrthonormalBasisAt (I := I) (S.metric t) x basis →
        RiemannFromRicci3DTraceDataAt (I := I) (S.metric t) (-(S.ricciAt t x))
          (-(S.scalar t x))
          (DifferentialGeometry.Geometry.Curvature.metricAlgebraicCurvatureTensorAt
            (I := I) (M := M) (S.metric t) x :
              DifferentialGeometry.Geometry.Curvature.Tensor04At (I := I) (M := M) x) basis := by
    intro basis horth
    have htd := SolutionBasic.SolutionFamily.riemannFromRicci3DTraceDataAt (I := I) (M := M) S
      (t := t) (x := x) (basis := basis) horth
    have hrm : S.rm04 t x =
        DifferentialGeometry.Geometry.Curvature.metricRm04At (I := I) (M := M)
          (S.metric t) x := by
      rfl
    rw [hrm] at htd
    simpa using htd
  exact (DifferentialGeometry.Geometry.Curvature.algebraicCurvatureOperatorNonnegative_iff_ricci_upper_bound3
    (I := I) (M := M) (g := S.metric t) (Ric := S.ricciAt t x) (scalar := S.scalar t x)
    (A := DifferentialGeometry.Geometry.Curvature.metricAlgebraicCurvatureTensorAt
      (I := I) (M := M) (S.metric t) x)
    (hdim := hdim) (hsymm := hsymm) (htrace := htrace)).mpr hUpper

theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.curvatureOperatorNonnegative_of_ricciAt_le_half_scalar_all
    [T2Space M]
    (S : SolutionBasic.SolutionFamily (I := I) (M := M))
    (hdim : ∀ x : M, Module.finrank ℝ (TangentSpace I x) = 3)
    (hUpper : ∀ (t : ℝ) (x : M) (v : TangentSpace I x),
      S.ricciAt t x (vec2 (I := I) v v) ≤
        (S.scalar t x / 2) * (S.metric t).inner x v v) :
    ∀ (t : ℝ) (x : M),
      DifferentialGeometry.Geometry.Curvature.metricAlgebraicCurvatureTensorAt
        (I := I) (M := M) (S.metric t) x ∈
          DifferentialGeometry.Geometry.Curvature.algebraicCurvatureOperatorNonnegativeCone :=
  fun t x =>
    SolutionBasic.SolutionFamily.curvatureOperatorNonnegative_of_ricciAt_le_half_scalar (I := I) S (hdim x)
      (t := t) (x := x) (fun v => hUpper t x v)

end SolutionFamily
section SolutionScalar

open Filter

variable [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}
  {S₀ : SolutionBasic.SolutionFamily (I := I) (M := M)} {S : ℕ → SolutionBasic.SolutionFamily (I := I) (M := M)}

theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.tendsto_scalar_of_metricDerivNormSupOn
    (R : SmoothRiemannianMetric I M)
    (hconv : ∀ K : Set M, IsCompact K → ∀ p : ℕ, ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop,
      ∀ τ ∈ D.carrier, DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p ((S n).metric τ) (S₀.metric τ) R < e)
    {t : ℝ} (ht : t ∈ D.carrier) {x' : ℕ → M} {x : M} (hx' : Tendsto x' atTop (nhds x)) :
    Tendsto (fun n => (S n).scalar t (x' n)) atTop (nhds (S₀.scalar t x)) :=
  Convergence.Curvature.tendsto_metricScalarAt_of_metricDerivNormSupOn
    (fun K hK e he => (hconv K hK 2 e he).mono fun _ hn => hn t ht) hx'

end SolutionScalar

end

end DifferentialGeometry.Geometry.Metric.Family
