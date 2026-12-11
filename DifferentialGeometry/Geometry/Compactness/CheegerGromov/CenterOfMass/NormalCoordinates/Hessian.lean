module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.CenterOfMass.NormalCoordinates.ChartEquation
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.DiagonalInverse.BranchScale
public import DifferentialGeometry.Analysis.Calculus.Inverse.WeightedInverseVelocity
public import DifferentialGeometry.Geometry.Comparison.Hessian.HalfSquaredDistance
import all DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.Bounds

@[expose] public section

open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov
namespace CenterOfMass.NormalCoordinates

open _root_.Bundle _root_.Manifold Set TopologicalSpace
open scoped BigOperators ContDiff _root_.Manifold NNReal _root_.Topology
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Exponential.Variation.Smoothness
open DifferentialGeometry.Geometry.Comparison.NormalCoordinates


attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

private local instance : NormedAddCommGroup (E →L[Real] Real) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace Real (E →L[Real] Real) :=
  ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E →L[Real] E →L[Real] Real) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace Real (E →L[Real] E →L[Real] Real) :=
  ContinuousLinearMap.toNormedSpace

noncomputable def normalPhaseRead
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M)
    (z : E × E) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    E := by
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  exact (trivializationAt E (TangentSpace I) x
    (NormalCoordinates.DiagonalInverse.normalTanHome (I := I) Y x z)).2

noncomputable def normalReadCLM
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M)
    (u : E) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    E →L[Real] E := by
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  exact (trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real
    (expMapDiffeo (I := I) Y.metric x u) |>.comp
      (mfderiv 𝓘(Real, E) I
        (fun v : E ↦ expMapDiffeo (I := I) Y.metric x v) u)

omit [NeZero (Module.finrank ℝ E)] in
theorem normalPhaseRead_eq
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M)
    {u v : E} (hu : u ∈ NormalCoordinates.Metric.normalBall (I := I) Y x) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    expMapDiffeo (I := I) Y.metric x u ∈
      (trivializationAt E (TangentSpace I) x).baseSet →
    normalPhaseRead (I := I) Y x (u, v) = normalReadCLM (I := I) Y x u v := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  intro hbase
  rw [normalPhaseRead, NormalCoordinates.DiagonalInverse.normalTanHome_apply (I := I) Y x (u, v) hu]
  unfold normalReadCLM NormalCoordinates.Phase.normalTangent
  with_unfolding_all
    change (trivializationAt E (TangentSpace I) x
        ⟨expMapDiffeo (I := I) Y.metric x u,
          mfderiv 𝓘(Real, E) I
            (fun w : E ↦ expMapDiffeo (I := I) Y.metric x w) u v⟩).2 =
      (trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real
        (expMapDiffeo (I := I) Y.metric x u)
          (mfderiv 𝓘(Real, E) I
            (fun w : E ↦ expMapDiffeo (I := I) Y.metric x w) u v)
  rw [show ⇑((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real
      (expMapDiffeo (I := I) Y.metric x u)) =
        ⇑((trivializationAt E (TangentSpace I) x).linearMapAt Real
          (expMapDiffeo (I := I) Y.metric x u)) from rfl,
    (trivializationAt E (TangentSpace I) x).coe_linearMapAt_of_mem hbase]

noncomputable def normalReadCLE
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M)
    {u : E} (hu : u ∈ NormalCoordinates.Metric.normalBall (I := I) Y x) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    expMapDiffeo (I := I) Y.metric x u ∈
      (trivializationAt E (TangentSpace I) x).baseSet →
    E ≃L[Real] E := by
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  intro hbase
  exact ((PartialDiffeomorph.isLocalDiffeomorphAt
      (I := 𝓘(Real, E)) (J := I) (n := ∞)
      (NormalCoordinates.Metric.normalExpPD (I := I) Y x) (by
        with_unfolding_all
          exact hu)).mfderivToContinuousLinearEquiv
        (by simp)).trans
    ((trivializationAt E (TangentSpace I) x).continuousLinearEquivAt
      Real (expMapDiffeo (I := I) Y.metric x u) hbase)

omit [NeZero (Module.finrank ℝ E)] in
theorem normalReadCLE_coe
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M)
    {u : E} (hu : u ∈ NormalCoordinates.Metric.normalBall (I := I) Y x) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    ∀ hbase : expMapDiffeo (I := I) Y.metric x u ∈
        (trivializationAt E (TangentSpace I) x).baseSet,
    (normalReadCLE (I := I) Y x hu hbase : E →L[Real] E) =
      normalReadCLM (I := I) Y x u := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  intro hbase
  let hloc : IsLocalDiffeomorphAt 𝓘(Real, E) I ∞
      (NormalCoordinates.Metric.normalExpPD (I := I) Y x) u :=
    PartialDiffeomorph.isLocalDiffeomorphAt
      (I := 𝓘(Real, E)) (J := I) (n := ∞)
      (NormalCoordinates.Metric.normalExpPD (I := I) Y x) (by
        with_unfolding_all
          exact hu)
  unfold normalReadCLE normalReadCLM
  ext v
  change
    ((trivializationAt E (TangentSpace I) x).continuousLinearEquivAt
        Real (expMapDiffeo (I := I) Y.metric x u) hbase
      ((hloc.mfderivToContinuousLinearEquiv (by simp)) v)) =
      (trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real
        (expMapDiffeo (I := I) Y.metric x u)
          (mfderiv 𝓘(Real, E) I
            (fun w : E ↦ expMapDiffeo (I := I) Y.metric x w) u v)
  rw [Bundle.Trivialization.coe_continuousLinearEquivAt_eq _ hbase]
  apply congrArg ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt
    Real (expMapDiffeo (I := I) Y.metric x u))
  exact congrArg (fun A : E →L[Real] TangentSpace I
      (expMapDiffeo (I := I) Y.metric x u) => A v)
    (hloc.mfderivToContinuousLinearEquiv_coe (by simp))

omit [NeZero (Module.finrank ℝ E)] in
theorem normalPhaseRead_cd
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M)
    {u v : E} (hu : u ∈ NormalCoordinates.Metric.normalBall (I := I) Y x) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    expMapDiffeo (I := I) Y.metric x u ∈
      (trivializationAt E (TangentSpace I) x).baseSet →
    ContDiffAt Real ∞ (normalPhaseRead (I := I) Y x) (u, v) := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  intro hbase
  have hzSource : (u, v) ∈ (NormalCoordinates.DiagonalInverse.normalTanHome (I := I) Y x).source := by
    rw [NormalCoordinates.DiagonalInverse.normalTanHome_source]
    exact hu
  have htan : ContMDiffAt 𝓘(Real, E × E) I.tangent ∞
      (NormalCoordinates.DiagonalInverse.normalTanHome (I := I) Y x) (u, v) :=
    ((NormalCoordinates.DiagonalInverse.normalTanHome_contMDiffOn (I := I) Y x) (u, v) hzSource).contMDiffAt
      ((NormalCoordinates.DiagonalInverse.normalTanHome (I := I) Y x).open_source.mem_nhds hzSource)
  have hzTriv : NormalCoordinates.DiagonalInverse.normalTanHome (I := I) Y x (u, v) ∈
      (trivializationAt E (TangentSpace I) x).source := by
    apply (trivializationAt E (TangentSpace I) x).mem_source.mpr
    rw [NormalCoordinates.DiagonalInverse.normalTanHome_apply (I := I) Y x (u, v) hu]
    exact hbase
  have hread :=
    (((trivializationAt E (TangentSpace I) x).contMDiffAt_iff hzTriv).mp htan).2
  exact contMDiffAt_iff_contDiffAt.mp hread

omit [NeZero (Module.finrank ℝ E)] in
theorem normalReadCLM_cd
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M)
    {u : E} (hu : u ∈ NormalCoordinates.Metric.normalBall (I := I) Y x) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    expMapDiffeo (I := I) Y.metric x u ∈
      (trivializationAt E (TangentSpace I) x).baseSet →
    ContDiffAt Real ∞ (normalReadCLM (I := I) Y x) u := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  intro hbase
  rw [← contMDiffAt_iff_contDiffAt]
  apply contMDiffAt_clm_of_pointwise (IB := 𝓘(Real, E)) (X := E)
  intro v
  have hpair : ContDiffAt Real ∞ (fun a : E => (a, v)) u := by
    fun_prop
  have hphase : ContMDiffAt 𝓘(Real, E) 𝓘(Real, E) ∞
      (fun a : E => normalPhaseRead (I := I) Y x (a, v)) u :=
    ((normalPhaseRead_cd (I := I) Y x (u := u) (v := v) hu hbase).comp u
      hpair).contMDiffAt
  refine hphase.congr_of_eventuallyEq ?_
  have huSource : u ∈ (NormalCoordinates.Metric.normalExpPD (I := I) Y x).source := by
    with_unfolding_all
      exact hu
  have hExp : ContinuousAt
      (fun a : E => expMapDiffeo (I := I) Y.metric x a) u := by
    exact (((NormalCoordinates.Metric.normalExpPD (I := I) Y x).contMDiffOn_toFun u huSource).contMDiffAt
      ((NormalCoordinates.Metric.normalExpPD (I := I) Y x).open_source.mem_nhds huSource)).continuousAt
  have hnormal : (↑(NormalCoordinates.Metric.normalBall (I := I) Y x) : Set E) ∈ nhds u :=
    (NormalCoordinates.Metric.normalBall (I := I) Y x).isOpen.mem_nhds hu
  have hbaseNhd :
      (fun a : E => expMapDiffeo (I := I) Y.metric x a) ⁻¹'
          (trivializationAt E (TangentSpace I) x).baseSet ∈ nhds u :=
    hExp.preimage_mem_nhds
      ((trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds hbase)
  filter_upwards [hnormal, hbaseNhd] with a ha hb
  exact (normalPhaseRead_eq (I := I) Y x (u := a) (v := v) ha hb).symm

noncomputable def invVelocitySum {ι : Type*} [Fintype ι]
    (e : OpenPartialHomeomorph (E × E) (E × E))
    (mu : ι → Real) (xi : ι → E) (z : E) : E :=
  ∑ i, mu i • (e.symm (z, xi i)).2

omit [FiniteDimensional Real E] [CompleteSpace E]
    [NeZero (Module.finrank Real E)] in
theorem invVelocitySum_congr_ne {ι : Type*} [Fintype ι]
    (e : OpenPartialHomeomorph (E × E) (E × E))
    (mu : ι → Real) (xi xi' : ι → E) (z : E)
    (hxi : ∀ i, mu i ≠ 0 → xi i = xi' i) :
    invVelocitySum e mu xi z = invVelocitySum e mu xi' z := by
  classical
  apply Finset.sum_congr rfl
  intro i _hi
  by_cases hi : mu i = 0
  · simp only [hi, zero_smul]
  · rw [hxi i hi]

omit [FiniteDimensional Real E] [CompleteSpace E]
    [NeZero (Module.finrank Real E)] in
theorem invVelocitySum_congr_br {ι : Type*} [Fintype ι]
    (e e' : OpenPartialHomeomorph (E × E) (E × E))
    (mu : ι → Real) (xi : ι → E) (z : E) (heq : e ≈ e')
    (htgt : ∀ i, mu i ≠ 0 → (z, xi i) ∈ e.target) :
    invVelocitySum e mu xi z = invVelocitySum e' mu xi z := by
  classical
  apply Finset.sum_congr rfl
  intro i _hi
  by_cases hmu : mu i = 0
  · simp only [hmu, zero_smul]
  · rw [heq.symm_eqOn_target (htgt i hmu)]

omit [FiniteDimensional Real E] [CompleteSpace E]
    [NeZero (Module.finrank Real E)] in
theorem invVelocitySum_fderiv {ι : Type*} [Fintype ι]
    (e : OpenPartialHomeomorph (E × E) (E × E))
    (mu : ι → Real) (xi : ι → E) {z : E}
    (hinv : ContDiffOn Real ∞ (e.symm : E × E → E × E) e.target)
    (htgt : ∀ i, (z, xi i) ∈ e.target) :
    HasFDerivAt (invVelocitySum e mu xi)
      (∑ i, mu i • fderiv Real (fun u : E => (e.symm (u, xi i)).2) z) z := by
  classical
  have hvel : ∀ i, DifferentiableAt Real
      (fun u : E => (e.symm (u, xi i)).2) z := by
    intro i
    have hInvAt : ContDiffAt Real ∞ (e.symm : E × E → E × E) (z, xi i) :=
      (hinv (z, xi i) (htgt i)).contDiffAt
        (e.open_target.mem_nhds (htgt i))
    have hpair : DifferentiableAt Real (fun u : E => (u, xi i)) z := by
      fun_prop
    exact ((hInvAt.differentiableAt (by simp)).comp z hpair).snd
  with_unfolding_all
    exact HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (hvel i).hasFDerivAt.const_smul (mu i)

omit [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] in
theorem invVelocitySum_inv {ι : Type*} [Fintype ι]
    (e : OpenPartialHomeomorph (E × E) (E × E))
    (mu : ι → Real) (xi : ι → E) {z : E} {eta : NNReal}
    (hinv : ContDiffOn Real ∞ (e.symm : E × E → E × E) e.target)
    (htgt : ∀ i, (z, xi i) ∈ e.target)
    (happrox : ApproximatesLinearOn (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E)) e.target eta)
    (hmu : ∀ i, 0 ≤ mu i) (hsum : ∑ i, mu i = 1) (heta : eta < 1) :
    ∃ L : E ≃L[Real] E,
      HasFDerivAt (invVelocitySum e mu xi) (L : E →L[Real] E) z := by
  obtain ⟨L, hL⟩ :=
    DifferentialGeometry.Analysis.weightedSum_invVelocity_hasInvertibleFDerivAt
      e mu xi hinv htgt happrox hmu hsum heta
  refine ⟨L, ?_⟩
  change HasFDerivAt (fun u : E => ∑ i, mu i • (e.symm (u, xi i)).2)
    (L : E →L[Real] E) z
  exact hL

omit [NeZero (Module.finrank ℝ E)] in
theorem normalComp_inv {ι : Type*} [Fintype ι]
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M)
    (e : OpenPartialHomeomorph (E × E) (E × E))
    (mu : ι → Real) (xi : ι → E) {z : E} {eta : NNReal}
    (hu : z ∈ NormalCoordinates.Metric.normalBall (I := I) Y x)
    (hinv : ContDiffOn Real ∞ (e.symm : E × E → E × E) e.target)
    (htgt : ∀ i, (z, xi i) ∈ e.target)
    (happrox : ApproximatesLinearOn (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E)) e.target eta)
    (hmu : ∀ i, 0 ≤ mu i) (hsum : ∑ i, mu i = 1) (heta : eta < 1)
    (hzero : invVelocitySum e mu xi z = 0) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    expMapDiffeo (I := I) Y.metric x z ∈
      (trivializationAt E (TangentSpace I) x).baseSet →
    ∃ L : E ≃L[Real] E,
      HasFDerivAt
        (fun u : E => normalReadCLM (I := I) Y x u (invVelocitySum e mu xi u))
        (L : E →L[Real] E) z := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  intro hbase
  obtain ⟨LS, hLS⟩ := invVelocitySum_inv e mu xi hinv htgt happrox hmu hsum heta
  have hK : HasFDerivAt (normalReadCLM (I := I) Y x)
      (fderiv Real (normalReadCLM (I := I) Y x) z) z :=
    ((normalReadCLM_cd (I := I) Y x hu hbase).differentiableAt
      (by simp)).hasFDerivAt
  have happ : HasFDerivAt
      (fun u : E => normalReadCLM (I := I) Y x u (invVelocitySum e mu xi u))
      ((normalReadCLM (I := I) Y x z).comp (LS : E →L[Real] E)) z := by
    simpa only [hzero, map_zero, add_zero] using hK.clm_apply hLS
  let KR : E ≃L[Real] E := normalReadCLE (I := I) Y x hu hbase
  let L : E ≃L[Real] E := LS.trans KR
  have hL : (L : E →L[Real] E) =
      (normalReadCLM (I := I) Y x z).comp (LS : E →L[Real] E) := by
    ext v
    change normalReadCLE (I := I) Y x hu hbase (LS v) =
      normalReadCLM (I := I) Y x z (LS v)
    exact congrArg (fun A : E →L[Real] E => A (LS v))
      (normalReadCLE_coe (I := I) Y x hu hbase)
  refine ⟨L, ?_⟩
  rw [hL]
  exact happ

namespace IsNormalDiag

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.IsNormalDiag.diagonalInverseCoordinates_normalPair_eq
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : CheegerGromov.Pointed.MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {q : NNReal} {delta : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q) (he : NormalCoordinates.Phase.IsNormalDiag (I := I) Y hcomplete x q delta e)
    (hf : NormalCoordinates.Phase.NormalDiagFence (I := I) Y x q e) {w : E × E} (hw : w ∈ e.target) :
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
    letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
      (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := CheegerGromov.Pointed.MetricComplete.complete (I := I) Y hcomplete
    (NormalCoordinates.Phase.IsNormalDiag.toBranch (I := I) Y hcomplete x hq he).diagonalInverseCoordinates
        (NormalCoordinates.Phase.normalPair (I := I) Y x w) =
      normalReadCLM (I := I) Y x w.1 (e.symm w).2 := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
    (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := CheegerGromov.Pointed.MetricComplete.complete (I := I) Y hcomplete
  have heData := he
  change e.source = Metric.ball (0 : E × E) q ∧
    e 0 = 0 ∧
    ContDiffOn Real ∞ (e : E × E → E × E) e.source ∧
    Metric.closedBall (0 : E × E) delta ⊆ e.target ∧
    ContDiffOn Real ∞ e.symm e.target ∧
    ∀ z ∈ Metric.closedBall (0 : E × E) q,
      NormalCoordinates.Phase.normalPair (I := I) Y x (e z) =
        diagExp (I := I) Y.metric (NormalCoordinates.Phase.normal_enorm (I := I) Y)
          (NormalCoordinates.Phase.normalTangent (I := I) Y x z) at heData
  have hzBall : e.symm w ∈ Metric.ball (0 : E × E) q := by
    rw [← heData.1]
    exact e.map_target hw
  have hfence := hf
  change ∀ z ∈ Metric.closedBall (0 : E × E) q,
    z.1 ∈ NormalCoordinates.Metric.normalBall (I := I) Y x ∧
    (e z).1 ∈ NormalCoordinates.Metric.normalBall (I := I) Y x ∧
    (e z).2 ∈ NormalCoordinates.Metric.normalBall (I := I) Y x at hfence
  have hzNormal : (e.symm w).1 ∈ NormalCoordinates.Metric.normalBall (I := I) Y x :=
    (hfence (e.symm w) (Metric.ball_subset_closedBall hzBall)).1
  have hzNormLt : ‖(e.symm w).1‖ <
      Exponential.GaussLemma.expMapC2Radius (I := I) Y.metric x := by
    have hzNormal' := hzNormal
    change (e.symm w).1 ∈
      Metric.ball (0 : E) (Exponential.GaussLemma.expMapC2Radius (I := I) Y.metric x) at hzNormal'
    rwa [Metric.mem_ball, dist_zero_right] at hzNormal'
  have hzExpSource : (e.symm w).1 ∈
      (expMapDiffeo (I := I) Y.metric x).source :=
    Exponential.GaussLemma.mem_expMapDiffeo_source_of_norm_lt_radius (I := I) Y.metric x hzNormLt
  have hbase : expMapDiffeo (I := I) Y.metric x (e.symm w).1 ∈
      (trivializationAt E (TangentSpace I) x).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact NormalCoordinates.exp_target_sub_chart (I := I) Y.metric x
      ((expMapDiffeo (I := I) Y.metric x).map_source hzExpSource)
  have htransport := NormalCoordinates.Phase.IsNormalDiag.branch_coordinate_transport (I := I) Y hcomplete hconn x hq he hf
  unfold Exponential.DiagonalExponential.DiagonalInverseBranch.diagonalInverseCoordinates
  rw [htransport.2.2 w hw,
    ← NormalCoordinates.DiagonalInverse.normalTanHome_apply (I := I) Y x (e.symm w) hzNormal]
  change normalPhaseRead (I := I) Y x (e.symm w) = _
  rw [normalPhaseRead_eq (I := I) Y x hzNormal hbase,
    NormalCoordinates.Phase.IsNormalDiag.symm_fst_eq (I := I) Y hcomplete hconn x he hf hw]

omit [CompleteSpace E] in
theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.IsNormalDiag.chartCenterOfMassEquation_factor
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : CheegerGromov.Pointed.MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {c : NormalCoordinates.NormalChartAt (I := I) Y x}
    {q : NNReal} {delta : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : NormalCoordinates.Phase.IsNormalDiag (I := I) Y hcomplete x q delta e (c := c))
    (hf : NormalCoordinates.Phase.NormalDiagFence (I := I) Y x q e (c := c))
    {ι : Type} [Fintype ι] (z : E) (mu : ι → Real) (xi : ι → E)
    (htgt : ∀ i, (z, xi i) ∈ e.target) :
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
    letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
      (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := CheegerGromov.Pointed.MetricComplete.complete (I := I) Y hcomplete
    chartCenterOfMassEquation (I := I) Y.metric (NormalCoordinates.Phase.normal_enorm (I := I) Y) x c
        (NormalCoordinates.Phase.IsNormalDiag.toBranch (I := I) Y hcomplete x hq he)
        z (mu, xi) =
      invVelocitySum e mu xi z := by
  classical
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
    (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := CheegerGromov.Pointed.MetricComplete.complete (I := I) Y hcomplete
  unfold chartCenterOfMassEquation invVelocitySum
  apply Finset.sum_congr rfl
  intro i _hi
  congr 1
  change
    (NormalCoordinates.Phase.IsNormalDiag.toBranch (I := I) Y hcomplete x hq he).chartDiagonalInverseCoordinates c
        (NormalCoordinates.Phase.normalPair (I := I) Y x (z, xi i) (c := c)) =
      (e.symm (z, xi i)).2
  exact NormalCoordinates.Phase.IsNormalDiag.chartDiagonalInverseCoordinates_normalPair (I := I) Y hcomplete hconn x
    hq he hf (htgt i)

omit [CompleteSpace E] in
theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.IsNormalDiag.chartCenterOfMassEquation_zero_iff
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : CheegerGromov.Pointed.MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {c : NormalCoordinates.NormalChartAt (I := I) Y x}
    {q : NNReal} {delta : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : NormalCoordinates.Phase.IsNormalDiag (I := I) Y hcomplete x q delta e (c := c))
    (hf : NormalCoordinates.Phase.NormalDiagFence (I := I) Y x q e (c := c))
    {ι : Type} [Fintype ι] (z : E) (mu : ι → Real) (xi : ι → E)
    (htgt : ∀ i, (z, xi i) ∈ e.target) :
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
    letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
      (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := CheegerGromov.Pointed.MetricComplete.complete (I := I) Y hcomplete
    (chartCenterOfMassEquation (I := I) Y.metric (NormalCoordinates.Phase.normal_enorm (I := I) Y) x c
        (NormalCoordinates.Phase.IsNormalDiag.toBranch (I := I) Y hcomplete x hq he)
        z (mu, xi) = 0 ↔
      invVelocitySum e mu xi z = 0) := by
  rw [NormalCoordinates.Phase.IsNormalDiag.chartCenterOfMassEquation_factor (I := I) Y hcomplete hconn x
    hq he hf z mu xi htgt]

omit [CompleteSpace E] in
theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.IsNormalDiag.HasCenterOfMassChartSolution.target_mem
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : CheegerGromov.Pointed.MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {c : NormalCoordinates.NormalChartAt (I := I) Y x}
    {q : NNReal} {delta : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : NormalCoordinates.Phase.IsNormalDiag (I := I) Y hcomplete x q delta e (c := c))
    {ι : Type} [Fintype ι] (z : E) (mu : ι → Real) (xi : ι → E) :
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
    letI : RiemannianBundle (fun y : Y.M ↦ TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun y : Y.M ↦ TangentSpace I y) :=
      Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := CheegerGromov.Pointed.MetricComplete.complete (I := I) Y hcomplete
    HasCenterOfMassChartSolution (I := I) Y.metric (NormalCoordinates.Phase.normal_enorm (I := I) Y) x c
        (NormalCoordinates.Phase.IsNormalDiag.toBranch (I := I) Y hcomplete x hq he)
        z (mu, xi) →
      ∀ i, (z, xi i) ∈ e.target := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M ↦ TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : Y.M ↦ TangentSpace I y) :=
    Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := CheegerGromov.Pointed.MetricComplete.complete (I := I) Y hcomplete
  intro hsol
  rcases hsol with ⟨hzBall, hxiBall, hdom, _hzero, _hstrict⟩
  have hzTarget : c.hom z ∈ c.restrictBall.target := by
    have hmap := c.restrictBall.map_source hzBall
    change c.hom z ∈ c.restrictBall.target at hmap
    exact hmap
  have hxiTarget (i : ι) : c.hom (xi i) ∈ c.restrictBall.target := by
    have hmap := c.restrictBall.map_source (hxiBall i)
    change c.hom (xi i) ∈ c.restrictBall.target at hmap
    exact hmap
  intro i
  have hout := NormalCoordinates.Phase.IsNormalDiag.target_of_inv_dom (I := I) Y hcomplete hconn x
    hq he hzTarget (hxiTarget i) (hdom i).1
  have hzDecode : c.inv (c.hom z) = z :=
    c.hom.left_inv (c.ball_subset hzBall)
  have hxiDecode : c.inv (c.hom (xi i)) = xi i :=
    c.hom.left_inv (c.ball_subset (hxiBall i))
  rwa [hzDecode, hxiDecode] at hout

omit [CompleteSpace E] in
theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.IsNormalDiag.HasCenterOfMassChartSolution.invVelocity_zero
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : CheegerGromov.Pointed.MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {c : NormalCoordinates.NormalChartAt (I := I) Y x}
    {q : NNReal} {delta : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : NormalCoordinates.Phase.IsNormalDiag (I := I) Y hcomplete x q delta e (c := c))
    (hf : NormalCoordinates.Phase.NormalDiagFence (I := I) Y x q e (c := c))
    {ι : Type} [Fintype ι] (z : E) (mu : ι → Real) (xi : ι → E) :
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
    letI : RiemannianBundle (fun y : Y.M ↦ TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun y : Y.M ↦ TangentSpace I y) :=
      Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := CheegerGromov.Pointed.MetricComplete.complete (I := I) Y hcomplete
    HasCenterOfMassChartSolution (I := I) Y.metric (NormalCoordinates.Phase.normal_enorm (I := I) Y) x c
        (NormalCoordinates.Phase.IsNormalDiag.toBranch (I := I) Y hcomplete x hq he)
        z (mu, xi) →
      invVelocitySum e mu xi z = 0 := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M ↦ TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : Y.M ↦ TangentSpace I y) :=
    Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := CheegerGromov.Pointed.MetricComplete.complete (I := I) Y hcomplete
  intro hsol
  have htgt := NormalCoordinates.Phase.IsNormalDiag.HasCenterOfMassChartSolution.target_mem (I := I) Y hcomplete hconn x
    hq he z mu xi hsol
  exact (NormalCoordinates.Phase.IsNormalDiag.chartCenterOfMassEquation_zero_iff (I := I) Y hcomplete hconn x
    hq he hf z mu xi htgt).mp hsol.2.2.2.1

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.IsNormalDiag.chartCenterOfMassEquation_has_invertible_derivative
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : CheegerGromov.Pointed.MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {c : NormalCoordinates.NormalChartAt (I := I) Y x}
    {q : NNReal} {delta : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : NormalCoordinates.Phase.IsNormalDiag (I := I) Y hcomplete x q delta e (c := c))
    (hf : NormalCoordinates.Phase.NormalDiagFence (I := I) Y x q e (c := c))
    {eta : NNReal}
    (happrox : ApproximatesLinearOn (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E)) e.target eta)
    (heta : eta < 1)
    {ι : Type} [Fintype ι] (z : E) (mu : ι → Real) (xi : ι → E)
    (htgt : ∀ i, (z, xi i) ∈ e.target)
    (hmu : ∀ i, 0 ≤ mu i) (hsum : ∑ i, mu i = 1) :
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
    letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
      (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := CheegerGromov.Pointed.MetricComplete.complete (I := I) Y hcomplete
    ∃ L : E ≃L[Real] E,
      HasFDerivAt
        (fun u : E =>
          chartCenterOfMassEquation (I := I) Y.metric (NormalCoordinates.Phase.normal_enorm (I := I) Y) x c
            (NormalCoordinates.Phase.IsNormalDiag.toBranch (I := I) Y hcomplete x hq he)
            u (mu, xi))
        (L : E →L[Real] E) z := by
  classical
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
    (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := CheegerGromov.Pointed.MetricComplete.complete (I := I) Y hcomplete
  have heData := he
  change e.source = Metric.ball (0 : E × E) q ∧
    e 0 = 0 ∧
    ContDiffOn Real ∞ (e : E × E → E × E) e.source ∧
    Metric.closedBall (0 : E × E) delta ⊆ e.target ∧
    ContDiffOn Real ∞ e.symm e.target ∧
    ∀ a ∈ Metric.closedBall (0 : E × E) q,
      NormalCoordinates.Phase.normalPair (I := I) Y x (e a) (c := c) =
        diagExp (I := I) Y.metric (NormalCoordinates.Phase.normal_enorm (I := I) Y)
          (NormalCoordinates.Phase.normalTangent (I := I) Y x a (c := c)) at heData
  have hinv : ContDiffOn Real ∞ (e.symm : E × E → E × E) e.target :=
    heData.2.2.2.2.1
  obtain ⟨L, hL⟩ :=
    invVelocitySum_inv e mu xi hinv htgt happrox hmu hsum heta
  have htgtNhd : ∀ i, ∀ᶠ u in nhds z, (u, xi i) ∈ e.target := by
    intro i
    have hpair : ContinuousAt (fun u : E => (u, xi i)) z := by fun_prop
    exact hpair.preimage_mem_nhds (e.open_target.mem_nhds (htgt i))
  have heq :
      (fun u : E =>
        chartCenterOfMassEquation (I := I) Y.metric (NormalCoordinates.Phase.normal_enorm (I := I) Y) x c
          (NormalCoordinates.Phase.IsNormalDiag.toBranch (I := I) Y hcomplete x hq he)
          u (mu, xi)) =ᶠ[nhds z]
      invVelocitySum e mu xi := by
    filter_upwards [Filter.eventually_all.mpr htgtNhd] with u hu
    exact NormalCoordinates.Phase.IsNormalDiag.chartCenterOfMassEquation_factor (I := I) Y hcomplete hconn x
      hq he hf u mu xi hu
  exact ⟨L, hL.congr_of_eventuallyEq heq⟩

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.IsNormalDiag.chartCenterOfMassEquation_has_strict_solution
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : CheegerGromov.Pointed.MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {c : NormalCoordinates.NormalChartAt (I := I) Y x}
    {q : NNReal} {delta : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : NormalCoordinates.Phase.IsNormalDiag (I := I) Y hcomplete x q delta e (c := c))
    (hf : NormalCoordinates.Phase.NormalDiagFence (I := I) Y x q e (c := c))
    {eta : NNReal}
    (happrox : ApproximatesLinearOn (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E)) e.target eta)
    (heta : eta < 1)
    {ι : Type} [Fintype ι] (z : E) (mu : ι → Real) (xi : ι → E)
    (htgt : ∀ i, (z, xi i) ∈ e.target)
    (hmu : ∀ i, 0 ≤ mu i) (hsum : ∑ i, mu i = 1)
    (hdata :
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
      letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
        Y.riemBundle (I := I)
      letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
        Y.riemInner (I := I)
      letI : IsContinuousRiemannianBundle E
        (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
      letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
      letI : CompleteSpace Y.M := CheegerGromov.Pointed.MetricComplete.complete (I := I) Y hcomplete
      let B := NormalCoordinates.Phase.IsNormalDiag.toBranch (I := I) Y hcomplete x hq he
      z ∈ Metric.ball (0 : E) c.radius ∧
        (∀ i, xi i ∈ Metric.ball (0 : E) c.radius) ∧
        (∀ i, (c.hom z, c.hom (xi i)) ∈ B.chartCoordinateDomain c) ∧
        chartCenterOfMassEquation (I := I) Y.metric (NormalCoordinates.Phase.normal_enorm (I := I) Y) x c
          B z (mu, xi) = 0) :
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
    letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
      (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := CheegerGromov.Pointed.MetricComplete.complete (I := I) Y hcomplete
    let B := NormalCoordinates.Phase.IsNormalDiag.toBranch (I := I) Y hcomplete x hq he
    ∃ L : E ≃L[Real] E,
      HasFDerivAt
          (fun u : E =>
            chartCenterOfMassEquation (I := I) Y.metric (NormalCoordinates.Phase.normal_enorm (I := I) Y)
              x c B u (mu, xi))
          (L : E →L[Real] E) z ∧
        ∃ (f : ((ι → Real) × (ι → E)) → E)
            (Df : ((ι → Real) × (ι → E)) →L[Real] E),
          f (mu, xi) = z ∧ HasStrictFDerivAt f Df (mu, xi) ∧
            (∀ᶠ params in nhds (mu, xi),
              chartCenterOfMassEquation (I := I) Y.metric (NormalCoordinates.Phase.normal_enorm (I := I) Y)
                x c B (f params) params = 0) ∧
            (∀ᶠ zp in nhds (z, (mu, xi)),
              chartCenterOfMassEquation (I := I) Y.metric (NormalCoordinates.Phase.normal_enorm (I := I) Y)
                  x c B zp.1 zp.2 = 0 →
                zp.1 = f zp.2) := by
  classical
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := CheegerGromov.Pointed.MetricComplete.complete (I := I) Y hcomplete
  let B := NormalCoordinates.Phase.IsNormalDiag.toBranch (I := I) Y hcomplete x hq he
  rcases hdata with ⟨hz, hxi, hdom, hzero⟩
  obtain ⟨L, hL⟩ := NormalCoordinates.Phase.IsNormalDiag.chartCenterOfMassEquation_has_invertible_derivative (I := I) Y hcomplete hconn x hq he hf
    happrox heta z mu xi htgt hmu hsum
  refine ⟨L, hL, ?_⟩
  exact chartCenterOfMassEquation_implicitFunction_hasStrictFDerivAt (I := I) Y.metric (NormalCoordinates.Phase.normal_enorm (I := I) Y)
    x c B z (mu, xi) hz hxi hdom ⟨L, hL⟩ hzero

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.IsNormalDiag.chartCenterOfMassEquation_has_contDiff_solution
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : CheegerGromov.Pointed.MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {c : NormalCoordinates.NormalChartAt (I := I) Y x}
    {q : NNReal} {delta : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : NormalCoordinates.Phase.IsNormalDiag (I := I) Y hcomplete x q delta e (c := c))
    (hf : NormalCoordinates.Phase.NormalDiagFence (I := I) Y x q e (c := c))
    {eta : NNReal}
    (happrox : ApproximatesLinearOn (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E)) e.target eta)
    (heta : eta < 1)
    {ι : Type} [Fintype ι] (z : E) (mu : ι → Real) (xi : ι → E)
    (n : Nat) (hn : 1 ≤ n)
    (htgt : ∀ i, (z, xi i) ∈ e.target)
    (hmu : ∀ i, 0 ≤ mu i) (hsum : ∑ i, mu i = 1)
    (hdata :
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
      letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
        Y.riemBundle (I := I)
      letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
        Y.riemInner (I := I)
      letI : IsContinuousRiemannianBundle E
        (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
      letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
      letI : CompleteSpace Y.M := CheegerGromov.Pointed.MetricComplete.complete (I := I) Y hcomplete
      let B := NormalCoordinates.Phase.IsNormalDiag.toBranch (I := I) Y hcomplete x hq he
      z ∈ Metric.ball (0 : E) c.radius ∧
        (∀ i, xi i ∈ Metric.ball (0 : E) c.radius) ∧
        (∀ i, (c.hom z, c.hom (xi i)) ∈ B.chartCoordinateDomain c) ∧
        chartCenterOfMassEquation (I := I) Y.metric (NormalCoordinates.Phase.normal_enorm (I := I) Y) x c
          B z (mu, xi) = 0) :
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
    letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
      (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := CheegerGromov.Pointed.MetricComplete.complete (I := I) Y hcomplete
    let B := NormalCoordinates.Phase.IsNormalDiag.toBranch (I := I) Y hcomplete x hq he
    ∃ f : ((ι → Real) × (ι → E)) → E,
      f (mu, xi) = z ∧ ContDiffAt Real (n : ℕ∞) f (mu, xi) ∧
        (∀ᶠ params in nhds (mu, xi),
          chartCenterOfMassEquation (I := I) Y.metric (NormalCoordinates.Phase.normal_enorm (I := I) Y)
            x c B (f params) params = 0) ∧
        (∀ᶠ zp in nhds (z, (mu, xi)),
          chartCenterOfMassEquation (I := I) Y.metric (NormalCoordinates.Phase.normal_enorm (I := I) Y)
              x c B zp.1 zp.2 = 0 →
            zp.1 = f zp.2) := by
  classical
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := CheegerGromov.Pointed.MetricComplete.complete (I := I) Y hcomplete
  let B := NormalCoordinates.Phase.IsNormalDiag.toBranch (I := I) Y hcomplete x hq he
  rcases hdata with ⟨hz, hxi, hdom, hzero⟩
  obtain ⟨L, hL⟩ := NormalCoordinates.Phase.IsNormalDiag.chartCenterOfMassEquation_has_invertible_derivative (I := I) Y hcomplete hconn x hq he hf
    happrox heta z mu xi htgt hmu hsum
  exact chartCenterOfMassEquation_implicitFunction_contDiffAt (I := I) Y.metric (NormalCoordinates.Phase.normal_enorm (I := I) Y)
    x c B z (mu, xi) n hn hz hxi hdom ⟨L, hL⟩ hzero
theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.IsNormalDiag.normalChartCenterOfMassEquationWithBranch_factor
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : CheegerGromov.Pointed.MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {q : NNReal} {delta : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q) (he : NormalCoordinates.Phase.IsNormalDiag (I := I) Y hcomplete x q delta e)
    (hf : NormalCoordinates.Phase.NormalDiagFence (I := I) Y x q e)
    {ι : Type} [Fintype ι] (z : E) (mu : ι → Real) (xi : ι → E)
    (htgt : ∀ i, (z, xi i) ∈ e.target) :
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
    letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
      (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := CheegerGromov.Pointed.MetricComplete.complete (I := I) Y hcomplete
    normalChartCenterOfMassEquationWithBranch (I := I) Y.metric (NormalCoordinates.Phase.normal_enorm (I := I) Y) x
        (NormalCoordinates.Phase.IsNormalDiag.toBranch (I := I) Y hcomplete x hq he) z (mu, xi) =
      normalReadCLM (I := I) Y x z (invVelocitySum e mu xi z) := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
    (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := CheegerGromov.Pointed.MetricComplete.complete (I := I) Y hcomplete
  unfold normalChartCenterOfMassEquationWithBranch invVelocitySum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul]
  congr 1
  change (NormalCoordinates.Phase.IsNormalDiag.toBranch (I := I) Y hcomplete x hq he).diagonalInverseCoordinates
      (NormalCoordinates.Phase.normalPair (I := I) Y x (z, xi i)) =
    normalReadCLM (I := I) Y x z (e.symm (z, xi i)).2
  exact NormalCoordinates.Phase.IsNormalDiag.diagonalInverseCoordinates_normalPair_eq (I := I) Y hcomplete hconn x hq he hf (htgt i)

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.IsNormalDiag.normalChartCenterOfMass_zero_iff
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : CheegerGromov.Pointed.MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {q : NNReal} {delta : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q) (he : NormalCoordinates.Phase.IsNormalDiag (I := I) Y hcomplete x q delta e)
    (hf : NormalCoordinates.Phase.NormalDiagFence (I := I) Y x q e)
    {ι : Type} [Fintype ι] (z : E) (mu : ι → Real) (xi : ι → E)
    (htgt : ∀ i, (z, xi i) ∈ e.target)
    (hz : z ∈ NormalCoordinates.Metric.normalBall (I := I) Y x) :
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
    letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
      (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := CheegerGromov.Pointed.MetricComplete.complete (I := I) Y hcomplete
    (normalChartCenterOfMassEquationWithBranch (I := I) Y.metric (NormalCoordinates.Phase.normal_enorm (I := I) Y) x
        (NormalCoordinates.Phase.IsNormalDiag.toBranch (I := I) Y hcomplete x hq he) z (mu, xi) = 0 ↔
      invVelocitySum e mu xi z = 0) := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
    (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := CheegerGromov.Pointed.MetricComplete.complete (I := I) Y hcomplete
  have hzNormLt : ‖z‖ < Exponential.GaussLemma.expMapC2Radius (I := I) Y.metric x := by
    have hz' := hz
    change z ∈ Metric.ball (0 : E)
      (Exponential.GaussLemma.expMapC2Radius (I := I) Y.metric x) at hz'
    rwa [Metric.mem_ball, dist_zero_right] at hz'
  have hzSource : z ∈ (expMapDiffeo (I := I) Y.metric x).source :=
    Exponential.GaussLemma.mem_expMapDiffeo_source_of_norm_lt_radius (I := I) Y.metric x hzNormLt
  have hbase : expMapDiffeo (I := I) Y.metric x z ∈
      (trivializationAt E (TangentSpace I) x).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact NormalCoordinates.exp_target_sub_chart (I := I) Y.metric x
      ((expMapDiffeo (I := I) Y.metric x).map_source hzSource)
  rw [NormalCoordinates.Phase.IsNormalDiag.normalChartCenterOfMassEquationWithBranch_factor (I := I) Y hcomplete hconn x hq he hf z mu xi htgt,
    ← normalReadCLE_coe (I := I) Y x hz hbase]
  exact (normalReadCLE (I := I) Y x hz hbase).map_eq_zero_iff

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.IsNormalDiag.chartCenterOfMassEquation_solution_of_inverse_velocity_sum
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : CheegerGromov.Pointed.MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {q : NNReal} {delta : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : NormalCoordinates.Phase.IsNormalDiag (I := I) Y hcomplete x q delta e
      (c := NormalCoordinates.c2RadiusNormalBallChart (I := I) Y x))
    (hf : NormalCoordinates.Phase.NormalDiagFence (I := I) Y x q e
      (c := NormalCoordinates.c2RadiusNormalBallChart (I := I) Y x))
    {eta : NNReal}
    (happrox : ApproximatesLinearOn (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E)) e.target eta)
    (heta : eta < 1)
    {ι : Type} [Fintype ι] (z : E) (mu : ι → Real) (xi : ι → E)
    (htgt : ∀ i, (z, xi i) ∈ e.target)
    (hmu : ∀ i, 0 ≤ mu i) (hsum : ∑ i, mu i = 1)
    (hz : z ∈ NormalCoordinates.Metric.normalBall (I := I) Y x)
    (hvel : invVelocitySum e mu xi z = 0) :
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
    letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
      (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := CheegerGromov.Pointed.MetricComplete.complete (I := I) Y hcomplete
    let c := NormalCoordinates.c2RadiusNormalBallChart (I := I) Y x
    let B := NormalCoordinates.Phase.IsNormalDiag.toBranch (I := I) Y hcomplete x hq he
    ∃ L : E ≃L[Real] E,
      HasFDerivAt
          (fun u : E =>
            chartCenterOfMassEquation (I := I) Y.metric (NormalCoordinates.Phase.normal_enorm (I := I) Y)
              x c B u (mu, xi))
          (L : E →L[Real] E) z ∧
        ∃ (f : ((ι → Real) × (ι → E)) → E)
            (Df : ((ι → Real) × (ι → E)) →L[Real] E),
          f (mu, xi) = z ∧ HasStrictFDerivAt f Df (mu, xi) ∧
            (∀ᶠ params in nhds (mu, xi),
              chartCenterOfMassEquation (I := I) Y.metric (NormalCoordinates.Phase.normal_enorm (I := I) Y)
                x c B (f params) params = 0) ∧
            (∀ᶠ zp in nhds (z, (mu, xi)),
              chartCenterOfMassEquation (I := I) Y.metric (NormalCoordinates.Phase.normal_enorm (I := I) Y)
                  x c B zp.1 zp.2 = 0 →
                zp.1 = f zp.2) := by
  classical
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M ↦ TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : Y.M ↦ TangentSpace I y) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := CheegerGromov.Pointed.MetricComplete.complete (I := I) Y hcomplete
  let c := NormalCoordinates.c2RadiusNormalBallChart (I := I) Y x
  let B := NormalCoordinates.Phase.IsNormalDiag.toBranch (I := I) Y hcomplete x hq he
  have hzBall : z ∈ Metric.ball (0 : E) c.radius := by
    with_unfolding_all
      exact hz
  have hxiBall (i : ι) : xi i ∈ Metric.ball (0 : E) c.radius :=
    (NormalCoordinates.Phase.IsNormalDiag.target_mem_ball (I := I) Y hcomplete hconn x
      he hf (htgt i)).2
  have hzTarget : c.hom z ∈ c.restrictBall.target := by
    have hmap := c.restrictBall.map_source hzBall
    simpa only [Exponential.NormalBall.NormalBallChart.restrict_ball_apply] using hmap
  have hdom (i : ι) :
      (c.hom z, c.hom (xi i)) ∈ B.chartCoordinateDomain c := by
    have hpair :
        NormalCoordinates.Phase.normalPair (I := I) Y x (z, xi i) (c := c) ∈ B.dom := by
      rw [← (NormalCoordinates.Phase.IsNormalDiag.branch_coordinate_transport (I := I) Y hcomplete hconn
        x hq he hf).2.1]
      refine ⟨(z, xi i), htgt i, ?_⟩
      exact c.pairHome_apply (z, xi i)
    refine ⟨?_, hzTarget⟩
    simpa only [NormalCoordinates.Phase.normalPair, Exponential.NormalBall.NormalBallChart.pair] using hpair
  have hzeroC :
      chartCenterOfMassEquation (I := I) Y.metric (NormalCoordinates.Phase.normal_enorm (I := I) Y)
        x c B z (mu, xi) = 0 :=
    (NormalCoordinates.Phase.IsNormalDiag.chartCenterOfMassEquation_zero_iff (I := I) Y hcomplete hconn x
      hq he hf z mu xi htgt).mpr hvel
  exact NormalCoordinates.Phase.IsNormalDiag.chartCenterOfMassEquation_has_strict_solution (I := I) Y hcomplete hconn x
    hq he hf happrox heta z mu xi htgt hmu hsum
      ⟨hzBall, hxiBall, hdom, hzeroC⟩

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.IsNormalDiag.normalChartCenterOfMassEquationWithBranch_has_invertible_derivative
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : CheegerGromov.Pointed.MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {q : NNReal} {delta : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q) (he : NormalCoordinates.Phase.IsNormalDiag (I := I) Y hcomplete x q delta e)
    (hf : NormalCoordinates.Phase.NormalDiagFence (I := I) Y x q e)
    {eta : NNReal}
    (happrox : ApproximatesLinearOn (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E)) e.target eta)
    (heta : eta < 1)
    {ι : Type} [Fintype ι] (z : E) (mu : ι → Real) (xi : ι → E)
    (htgt : ∀ i, (z, xi i) ∈ e.target)
    (hmu : ∀ i, 0 ≤ mu i) (hsum : ∑ i, mu i = 1) :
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
    letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
      (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := CheegerGromov.Pointed.MetricComplete.complete (I := I) Y hcomplete
    normalChartCenterOfMassEquationWithBranch (I := I) Y.metric (NormalCoordinates.Phase.normal_enorm (I := I) Y) x
        (NormalCoordinates.Phase.IsNormalDiag.toBranch (I := I) Y hcomplete x hq he) z (mu, xi) = 0 →
      ∃ L : E ≃L[Real] E,
      HasFDerivAt
        (fun u : E => normalChartCenterOfMassEquationWithBranch (I := I) Y.metric
          (NormalCoordinates.Phase.normal_enorm (I := I) Y) x
          (NormalCoordinates.Phase.IsNormalDiag.toBranch (I := I) Y hcomplete x hq he) u (mu, xi))
        (L : E →L[Real] E) z := by
  classical
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
    (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := CheegerGromov.Pointed.MetricComplete.complete (I := I) Y hcomplete
  intro hzero
  have heData := he
  change e.source = Metric.ball (0 : E × E) q ∧
    e 0 = 0 ∧
    ContDiffOn Real ∞ (e : E × E → E × E) e.source ∧
    Metric.closedBall (0 : E × E) delta ⊆ e.target ∧
    ContDiffOn Real ∞ e.symm e.target ∧
    ∀ a ∈ Metric.closedBall (0 : E × E) q,
      NormalCoordinates.Phase.normalPair (I := I) Y x (e a) =
        diagExp (I := I) Y.metric (NormalCoordinates.Phase.normal_enorm (I := I) Y)
          (NormalCoordinates.Phase.normalTangent (I := I) Y x a) at heData
  have hinv : ContDiffOn Real ∞ (e.symm : E × E → E × E) e.target :=
    heData.2.2.2.2.1
  have huniv : (Finset.univ : Finset ι).Nonempty := by
    by_contra hne
    have hempty : (Finset.univ : Finset ι) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hempty] at hsum
    simp at hsum
  obtain ⟨i0, hi0⟩ := huniv
  have hzBall : e.symm (z, xi i0) ∈ Metric.ball (0 : E × E) q := by
    rw [← heData.1]
    exact e.map_target (htgt i0)
  have hfence := hf
  change ∀ a ∈ Metric.closedBall (0 : E × E) q,
    a.1 ∈ NormalCoordinates.Metric.normalBall (I := I) Y x ∧
    (e a).1 ∈ NormalCoordinates.Metric.normalBall (I := I) Y x ∧
    (e a).2 ∈ NormalCoordinates.Metric.normalBall (I := I) Y x at hfence
  have hzNormal : z ∈ NormalCoordinates.Metric.normalBall (I := I) Y x := by
    have hz := (hfence (e.symm (z, xi i0))
      (Metric.ball_subset_closedBall hzBall)).2.1
    simpa only [e.right_inv (htgt i0)] using hz
  have hzNormLt : ‖z‖ < Exponential.GaussLemma.expMapC2Radius (I := I) Y.metric x := by
    have hzNormal' := hzNormal
    change z ∈ Metric.ball (0 : E)
      (Exponential.GaussLemma.expMapC2Radius (I := I) Y.metric x) at hzNormal'
    rwa [Metric.mem_ball, dist_zero_right] at hzNormal'
  have hzExpSource : z ∈ (expMapDiffeo (I := I) Y.metric x).source :=
    Exponential.GaussLemma.mem_expMapDiffeo_source_of_norm_lt_radius (I := I) Y.metric x hzNormLt
  have hbase : expMapDiffeo (I := I) Y.metric x z ∈
      (trivializationAt E (TangentSpace I) x).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact NormalCoordinates.exp_target_sub_chart (I := I) Y.metric x
      ((expMapDiffeo (I := I) Y.metric x).map_source hzExpSource)
  have hfactor := NormalCoordinates.Phase.IsNormalDiag.normalChartCenterOfMassEquationWithBranch_factor (I := I) Y hcomplete hconn x
    hq he hf z mu xi htgt
  have hreadZero : normalReadCLM (I := I) Y x z (invVelocitySum e mu xi z) = 0 := by
    rw [← hfactor]
    exact hzero
  have hvelZero : invVelocitySum e mu xi z = 0 := by
    apply (normalReadCLE (I := I) Y x hzNormal hbase).injective
    have hcoe := normalReadCLE_coe (I := I) Y x hzNormal hbase
    rw [show normalReadCLE (I := I) Y x hzNormal hbase (invVelocitySum e mu xi z) =
        normalReadCLM (I := I) Y x z (invVelocitySum e mu xi z) from
      congrArg (fun A : E →L[Real] E => A (invVelocitySum e mu xi z)) hcoe,
      show normalReadCLE (I := I) Y x hzNormal hbase 0 =
        normalReadCLM (I := I) Y x z 0 from
      congrArg (fun A : E →L[Real] E => A 0) hcoe,
      hreadZero, map_zero]
  obtain ⟨L, hL⟩ := normalComp_inv (I := I) Y x e mu xi hzNormal hinv
    htgt happrox hmu hsum heta hvelZero hbase
  have htgtNhd : ∀ i, ∀ᶠ u in nhds z, (u, xi i) ∈ e.target := by
    intro i
    have hpair : ContinuousAt (fun u : E => (u, xi i)) z := by fun_prop
    exact hpair.preimage_mem_nhds (e.open_target.mem_nhds (htgt i))
  have heq :
      (fun u : E => normalChartCenterOfMassEquationWithBranch (I := I) Y.metric
        (NormalCoordinates.Phase.normal_enorm (I := I) Y) x
        (NormalCoordinates.Phase.IsNormalDiag.toBranch (I := I) Y hcomplete x hq he) u (mu, xi)) =ᶠ[nhds z]
      (fun u : E => normalReadCLM (I := I) Y x u (invVelocitySum e mu xi u)) := by
    filter_upwards [Filter.eventually_all.mpr htgtNhd] with u hu
    exact NormalCoordinates.Phase.IsNormalDiag.normalChartCenterOfMassEquationWithBranch_factor (I := I) Y hcomplete hconn x
      hq he hf u mu xi hu
  exact ⟨L, hL.congr_of_eventuallyEq heq⟩

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.IsNormalDiag.normalChartCenterOfMassEquationWithBranch_has_strict_solution
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : CheegerGromov.Pointed.MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {q : NNReal} {delta : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q) (he : NormalCoordinates.Phase.IsNormalDiag (I := I) Y hcomplete x q delta e)
    (hf : NormalCoordinates.Phase.NormalDiagFence (I := I) Y x q e)
    {eta : NNReal}
    (happrox : ApproximatesLinearOn (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E)) e.target eta)
    (heta : eta < 1)
    {ι : Type} [Fintype ι] (z : E) (mu : ι → Real) (xi : ι → E)
    (htgt : ∀ i, (z, xi i) ∈ e.target)
    (hmu : ∀ i, 0 ≤ mu i) (hsum : ∑ i, mu i = 1)
    (hzero :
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
      letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
        Y.riemBundle (I := I)
      letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
        Y.riemInner (I := I)
      letI : IsContinuousRiemannianBundle E
        (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
      letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
      letI : CompleteSpace Y.M := CheegerGromov.Pointed.MetricComplete.complete (I := I) Y hcomplete
      normalChartCenterOfMassEquationWithBranch (I := I) Y.metric (NormalCoordinates.Phase.normal_enorm (I := I) Y) x
        (NormalCoordinates.Phase.IsNormalDiag.toBranch (I := I) Y hcomplete x hq he) z (mu, xi) = 0) :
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
    letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
      (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := CheegerGromov.Pointed.MetricComplete.complete (I := I) Y hcomplete
    let B := NormalCoordinates.Phase.IsNormalDiag.toBranch (I := I) Y hcomplete x hq he
    ∃ L : E ≃L[Real] E,
      HasFDerivAt
          (fun u : E => normalChartCenterOfMassEquationWithBranch (I := I) Y.metric
            (NormalCoordinates.Phase.normal_enorm (I := I) Y) x B u (mu, xi))
          (L : E →L[Real] E) z ∧
        ∃ (f : ((ι → Real) × (ι → E)) → E)
            (Df : ((ι → Real) × (ι → E)) →L[Real] E),
          f (mu, xi) = z ∧ HasStrictFDerivAt f Df (mu, xi) ∧
            (∀ᶠ params in nhds (mu, xi),
              normalChartCenterOfMassEquationWithBranch (I := I) Y.metric (NormalCoordinates.Phase.normal_enorm (I := I) Y)
                x B (f params) params = 0) ∧
            (∀ᶠ zp in nhds (z, (mu, xi)),
              normalChartCenterOfMassEquationWithBranch (I := I) Y.metric (NormalCoordinates.Phase.normal_enorm (I := I) Y)
                  x B zp.1 zp.2 = 0 →
                zp.1 = f zp.2) := by
  classical
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
    (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := CheegerGromov.Pointed.MetricComplete.complete (I := I) Y hcomplete
  let B := NormalCoordinates.Phase.IsNormalDiag.toBranch (I := I) Y hcomplete x hq he
  obtain ⟨L, hL⟩ := NormalCoordinates.Phase.IsNormalDiag.normalChartCenterOfMassEquationWithBranch_has_invertible_derivative (I := I) Y hcomplete hconn x hq he hf
    happrox heta z mu xi htgt hmu hsum hzero
  refine ⟨L, hL, ?_⟩
  have heData := he
  change e.source = Metric.ball (0 : E × E) q ∧
    e 0 = 0 ∧
    ContDiffOn Real ∞ (e : E × E → E × E) e.source ∧
    Metric.closedBall (0 : E × E) delta ⊆ e.target ∧
    ContDiffOn Real ∞ e.symm e.target ∧
    ∀ a ∈ Metric.closedBall (0 : E × E) q,
      NormalCoordinates.Phase.normalPair (I := I) Y x (e a) =
        diagExp (I := I) Y.metric (NormalCoordinates.Phase.normal_enorm (I := I) Y)
          (NormalCoordinates.Phase.normalTangent (I := I) Y x a) at heData
  have hfence := hf
  change ∀ a ∈ Metric.closedBall (0 : E × E) q,
    a.1 ∈ NormalCoordinates.Metric.normalBall (I := I) Y x ∧
    (e a).1 ∈ NormalCoordinates.Metric.normalBall (I := I) Y x ∧
    (e a).2 ∈ NormalCoordinates.Metric.normalBall (I := I) Y x at hfence
  have hnormal (i : ι) : z ∈ NormalCoordinates.Metric.normalBall (I := I) Y x ∧
      xi i ∈ NormalCoordinates.Metric.normalBall (I := I) Y x := by
    have hpre : e.symm (z, xi i) ∈ Metric.ball (0 : E × E) q := by
      rw [← heData.1]
      exact e.map_target (htgt i)
    have hout := (hfence (e.symm (z, xi i))
      (Metric.ball_subset_closedBall hpre)).2
    simpa only [e.right_inv (htgt i)] using hout
  have hcoordTarget {v : E} (hv : v ∈ NormalCoordinates.Metric.normalBall (I := I) Y x) :
      v ∈ (NormalCoordinates.normalChartAt (I := I) Y.metric x).target := by
    change v ∈ Metric.ball (0 : E) (Exponential.GaussLemma.expMapC2Radius (I := I) Y.metric x) at hv
    rw [NormalCoordinates.normalChartAt_target_eq]
    exact Exponential.GaussLemma.mem_expMapDiffeo_source_of_norm_lt_radius (I := I) Y.metric x
      (by rwa [Metric.mem_ball, dist_zero_right] at hv)
  have huniv : (Finset.univ : Finset ι).Nonempty := by
    by_contra hne
    have hempty : (Finset.univ : Finset ι) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hempty] at hsum
    simp at hsum
  obtain ⟨i0, _hi0⟩ := huniv
  have hchz : ContMDiffAt 𝓘(Real, E) I 1
      (fun u : E =>
        (NormalCoordinates.normalChartAt (I := I) Y.metric x).symm u) z := by
    have hzTarget := hcoordTarget (hnormal i0).1
    exact (NormalCoordinates.normalChartAt_symm_contMDiffOn
      (I := I) Y.metric x z hzTarget).contMDiffAt
        ((NormalCoordinates.normalChartAt (I := I) Y.metric x).open_target.mem_nhds
          hzTarget)
  have hchxi (i : ι) : ContMDiffAt 𝓘(Real, E) I 1
      (fun u : E =>
        (NormalCoordinates.normalChartAt (I := I) Y.metric x).symm u) (xi i) := by
    have hiTarget := hcoordTarget (hnormal i).2
    exact (NormalCoordinates.normalChartAt_symm_contMDiffOn
      (I := I) Y.metric x (xi i) hiTarget).contMDiffAt
        ((NormalCoordinates.normalChartAt (I := I) Y.metric x).open_target.mem_nhds
          hiTarget)
  have htransport := NormalCoordinates.Phase.IsNormalDiag.branch_coordinate_transport (I := I) Y hcomplete hconn x hq he hf
  have hread (i : ι) :
      ContMDiffAt (I.prod I) 𝓘(Real, E) 1
        (fun yq : Y.M × Y.M => B.diagonalInverseCoordinates yq)
        ((NormalCoordinates.normalChartAt (I := I) Y.metric x).symm z,
          (NormalCoordinates.normalChartAt (I := I) Y.metric x).symm (xi i)) := by
    have hdom :
        ((NormalCoordinates.normalChartAt (I := I) Y.metric x).symm z,
          (NormalCoordinates.normalChartAt (I := I) Y.metric x).symm (xi i)) ∈ B.dom := by
      rw [← htransport.2.1]
      refine ⟨(z, xi i), htgt i, ?_⟩
      rfl
    have hzTarget := hcoordTarget (hnormal i).1
    have hbase :
        (NormalCoordinates.normalChartAt (I := I) Y.metric x).symm z ∈
          (trivializationAt E (TangentSpace I) x).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact NormalCoordinates.exp_target_sub_chart (I := I) Y.metric x
        ((expMapDiffeo (I := I) Y.metric x).map_source (by
          simpa only [NormalCoordinates.normalChartAt_target_eq] using hzTarget))
    have hmem :
        ((NormalCoordinates.normalChartAt (I := I) Y.metric x).symm z,
          (NormalCoordinates.normalChartAt (I := I) Y.metric x).symm (xi i)) ∈
            B.coordinateDomain := ⟨hdom, hbase⟩
    have hdata := B.diagonalInverseCoordinates_properties
    exact ((hdata.2.2.1 _ hmem).contMDiffAt (hdata.1.mem_nhds hmem)).of_le
      (by simp)
  exact normalChartCenterOfMassEquationWithBranch_implicitFunction_hasStrictFDerivAt (I := I) Y.metric (NormalCoordinates.Phase.normal_enorm (I := I) Y) x B
    z (mu, xi) hchz hchxi hread ⟨L, hL⟩ hzero

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.IsNormalDiag.normalChartCenterOfMassEquationWithBranch_has_contDiff_solution
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : CheegerGromov.Pointed.MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {q : NNReal} {delta : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q) (he : NormalCoordinates.Phase.IsNormalDiag (I := I) Y hcomplete x q delta e)
    (hf : NormalCoordinates.Phase.NormalDiagFence (I := I) Y x q e)
    {eta : NNReal}
    (happrox : ApproximatesLinearOn (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E)) e.target eta)
    (heta : eta < 1)
    {ι : Type} [Fintype ι] (z : E) (mu : ι → Real) (xi : ι → E)
    (htgt : ∀ i, (z, xi i) ∈ e.target)
    (hmu : ∀ i, 0 ≤ mu i) (hsum : ∑ i, mu i = 1)
    (n : Nat) (hn : 1 ≤ n)
    (hzero :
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
      letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
        Y.riemBundle (I := I)
      letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
        Y.riemInner (I := I)
      letI : IsContinuousRiemannianBundle E
        (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
      letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
      letI : CompleteSpace Y.M := CheegerGromov.Pointed.MetricComplete.complete (I := I) Y hcomplete
      normalChartCenterOfMassEquationWithBranch (I := I) Y.metric (NormalCoordinates.Phase.normal_enorm (I := I) Y) x
        (NormalCoordinates.Phase.IsNormalDiag.toBranch (I := I) Y hcomplete x hq he) z (mu, xi) = 0) :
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
    letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
      (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := CheegerGromov.Pointed.MetricComplete.complete (I := I) Y hcomplete
    let B := NormalCoordinates.Phase.IsNormalDiag.toBranch (I := I) Y hcomplete x hq he
    ∃ f : ((ι → Real) × (ι → E)) → E,
      f (mu, xi) = z ∧ ContDiffAt Real (n : ℕ∞) f (mu, xi) ∧
        (∀ᶠ params in nhds (mu, xi),
          normalChartCenterOfMassEquationWithBranch (I := I) Y.metric (NormalCoordinates.Phase.normal_enorm (I := I) Y)
            x B (f params) params = 0) ∧
        (∀ᶠ zp in nhds (z, (mu, xi)),
          normalChartCenterOfMassEquationWithBranch (I := I) Y.metric (NormalCoordinates.Phase.normal_enorm (I := I) Y)
              x B zp.1 zp.2 = 0 →
            zp.1 = f zp.2) := by
  classical
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := CheegerGromov.Pointed.MetricComplete.complete (I := I) Y hcomplete
  let B := NormalCoordinates.Phase.IsNormalDiag.toBranch (I := I) Y hcomplete x hq he
  obtain ⟨L, hL, _hstrict⟩ := NormalCoordinates.Phase.IsNormalDiag.normalChartCenterOfMassEquationWithBranch_has_strict_solution (I := I) Y hcomplete hconn x
    hq he hf happrox heta z mu xi htgt hmu hsum hzero
  have heData := he
  change e.source = Metric.ball (0 : E × E) q ∧
    e 0 = 0 ∧
    ContDiffOn Real ∞ (e : E × E → E × E) e.source ∧
    Metric.closedBall (0 : E × E) delta ⊆ e.target ∧
    ContDiffOn Real ∞ e.symm e.target ∧
    ∀ a ∈ Metric.closedBall (0 : E × E) q,
      NormalCoordinates.Phase.normalPair (I := I) Y x (e a) =
        diagExp (I := I) Y.metric (NormalCoordinates.Phase.normal_enorm (I := I) Y)
          (NormalCoordinates.Phase.normalTangent (I := I) Y x a) at heData
  have hfence := hf
  change ∀ a ∈ Metric.closedBall (0 : E × E) q,
    a.1 ∈ NormalCoordinates.Metric.normalBall (I := I) Y x ∧
    (e a).1 ∈ NormalCoordinates.Metric.normalBall (I := I) Y x ∧
    (e a).2 ∈ NormalCoordinates.Metric.normalBall (I := I) Y x at hfence
  have hnormal (i : ι) : z ∈ NormalCoordinates.Metric.normalBall (I := I) Y x ∧
      xi i ∈ NormalCoordinates.Metric.normalBall (I := I) Y x := by
    have hpre : e.symm (z, xi i) ∈ Metric.ball (0 : E × E) q := by
      rw [← heData.1]
      exact e.map_target (htgt i)
    have hout := (hfence (e.symm (z, xi i))
      (Metric.ball_subset_closedBall hpre)).2
    simpa only [e.right_inv (htgt i)] using hout
  have hcoordTarget {v : E} (hv : v ∈ NormalCoordinates.Metric.normalBall (I := I) Y x) :
      v ∈ (NormalCoordinates.normalChartAt (I := I) Y.metric x).target := by
    change v ∈ Metric.ball (0 : E) (Exponential.GaussLemma.expMapC2Radius (I := I) Y.metric x) at hv
    rw [NormalCoordinates.normalChartAt_target_eq]
    exact Exponential.GaussLemma.mem_expMapDiffeo_source_of_norm_lt_radius (I := I) Y.metric x
      (by rwa [Metric.mem_ball, dist_zero_right] at hv)
  have huniv : (Finset.univ : Finset ι).Nonempty := by
    by_contra hne
    have hempty : (Finset.univ : Finset ι) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hempty] at hsum
    simp at hsum
  obtain ⟨i0, _hi0⟩ := huniv
  have hchz : ContMDiffAt 𝓘(Real, E) I (n : ℕ∞)
      (fun u : E =>
        (NormalCoordinates.normalChartAt (I := I) Y.metric x).symm u) z := by
    change ContMDiffAt 𝓘(Real, E) I (n : ℕ∞)
      (fun u : E => expMapDiffeo (I := I) Y.metric x u) z
    exact ((NormalCoordinates.Metric.exp_map_diffeo_cont_mdiff_on_exp_ball (I := I) Y x).contMDiffAt
      (Metric.isOpen_ball.mem_nhds (hnormal i0).1)).of_le
        (WithTop.coe_le_coe.mpr le_top)
  have hchxi (i : ι) : ContMDiffAt 𝓘(Real, E) I (n : ℕ∞)
      (fun u : E =>
        (NormalCoordinates.normalChartAt (I := I) Y.metric x).symm u) (xi i) := by
    change ContMDiffAt 𝓘(Real, E) I (n : ℕ∞)
      (fun u : E => expMapDiffeo (I := I) Y.metric x u) (xi i)
    exact ((NormalCoordinates.Metric.exp_map_diffeo_cont_mdiff_on_exp_ball (I := I) Y x).contMDiffAt
      (Metric.isOpen_ball.mem_nhds (hnormal i).2)).of_le
        (WithTop.coe_le_coe.mpr le_top)
  have htransport := NormalCoordinates.Phase.IsNormalDiag.branch_coordinate_transport (I := I) Y hcomplete hconn x hq he hf
  have hread (i : ι) :
      ContMDiffAt (I.prod I) 𝓘(Real, E) (n : ℕ∞)
        (fun yq : Y.M × Y.M => B.diagonalInverseCoordinates yq)
        ((NormalCoordinates.normalChartAt (I := I) Y.metric x).symm z,
          (NormalCoordinates.normalChartAt (I := I) Y.metric x).symm (xi i)) := by
    have hdom :
        ((NormalCoordinates.normalChartAt (I := I) Y.metric x).symm z,
          (NormalCoordinates.normalChartAt (I := I) Y.metric x).symm (xi i)) ∈ B.dom := by
      rw [← htransport.2.1]
      refine ⟨(z, xi i), htgt i, ?_⟩
      rfl
    have hbase :
        (NormalCoordinates.normalChartAt (I := I) Y.metric x).symm z ∈
          (trivializationAt E (TangentSpace I) x).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact NormalCoordinates.exp_target_sub_chart (I := I) Y.metric x
        ((expMapDiffeo (I := I) Y.metric x).map_source
          (hcoordTarget (hnormal i).1))
    have hmem :
        ((NormalCoordinates.normalChartAt (I := I) Y.metric x).symm z,
          (NormalCoordinates.normalChartAt (I := I) Y.metric x).symm (xi i)) ∈
            B.coordinateDomain := ⟨hdom, hbase⟩
    have hdata := B.diagonalInverseCoordinates_properties
    exact ((hdata.2.2.1 _ hmem).contMDiffAt (hdata.1.mem_nhds hmem)).of_le
      (WithTop.coe_le_coe.mpr le_top)
  exact normalChartCenterOfMassEquationWithBranch_implicitFunction_contDiffAt (I := I) Y.metric (NormalCoordinates.Phase.normal_enorm (I := I) Y) x B
    z (mu, xi) n hn hchz hchxi hread ⟨L, hL⟩ hzero

end IsNormalDiag

namespace HasControlledNormalBranch

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.DiagonalInverse.HasControlledNormalBranch.hess_pos
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hb : NormalCoordinates.Metric.NormalCoordMetricBounds (I := I) X) (k : Nat)
    (hcomplete : CheegerGromov.Pointed.MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q : NNReal} {δ ρ : Real}
    (hfull : NormalCoordinates.DiagonalInverse.HasControlledNormalBranch (I := I) (X.obj k) hcomplete x q δ ρ)
    (hqAcc : 3 * hb.metricC 1 * (2 * (q : Real)) ^ 2 ≤
      (2 / 3 : Real) * (q : Real)) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle (I := I)
    letI : (z : (X.obj k).M) → InnerProductSpace Real (TangentSpace I z) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      CheegerGromov.Pointed.MetricComplete.complete (I := I) (X.obj k) hcomplete
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    Metric.ball (0 : E) ρ ⊆ NormalCoordinates.Metric.normalQuarter (I := I) (X.obj k) x →
      0 < ρ →
      2 * ρ < (q : Real) →
      ρ ≤ hb.radius k x →
      ρ / 2 ≤ Exponential.GaussLemma.metricCoerciveExpRadius (I := I) (X.obj k).metric x →
      ∀ {y pt : (X.obj k).M},
        max (riemannianEDist I x y) (riemannianEDist I x pt) <
            ENNReal.ofReal (ρ / 2) →
        ∀ {v : TangentSpace I y}, v ≠ 0 →
          0 < hessFun (I := I) (X.obj k).metric
            (CenterOfMass.halfSqDist pt) y v v := by
  classical
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle (I := I)
  let : (z : (X.obj k).M) → InnerProductSpace Real (TangentSpace I z) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    CheegerGromov.Pointed.MetricComplete.complete (I := I) (X.obj k) hcomplete
  let : MetricSpace (X.obj k).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
  intro hquarter hρ hρq hρmetric hρexp y pt hpairs v hv
  dsimp only [NormalCoordinates.DiagonalInverse.HasControlledNormalBranch] at hfull
  rcases hfull with
    ⟨hq, e, he, hf, _hclosed, _hδdom, _hhom, _hpair, _hinv,
      _hδinv, eta, heta, happrox⟩
  have hyLt : riemannianEDist I x y < ENNReal.ofReal (ρ / 2) :=
    (le_max_left _ _).trans_lt hpairs
  have hptLt : riemannianEDist I x pt < ENNReal.ofReal (ρ / 2) :=
    (le_max_right _ _).trans_lt hpairs
  have hyFin : riemannianEDist I x y ≠ ⊤ :=
    ne_of_lt (hyLt.trans ENNReal.ofReal_lt_top)
  have hptFin : riemannianEDist I x pt ≠ ⊤ :=
    ne_of_lt (hptLt.trans ENNReal.ofReal_lt_top)
  have hyReal : (riemannianEDist I x y).toReal < ρ / 2 :=
    (ENNReal.lt_ofReal_iff_toReal_lt hyFin).mp hyLt
  have hptReal : (riemannianEDist I x pt).toReal < ρ / 2 :=
    (ENNReal.lt_ofReal_iff_toReal_lt hptFin).mp hptLt
  have hyControl := hb.raw_chart_mem_norm_le k x y
    ⟨hyFin, hyReal.trans_le hρexp⟩
  have hptControl := hb.raw_chart_mem_norm_le k x pt
    ⟨hptFin, hptReal.trans_le hρexp⟩
  generalize hz : NormalCoordinates.normalChartAt
    (I := I) (X.obj k).metric x y = z
  generalize hxi : NormalCoordinates.normalChartAt
    (I := I) (X.obj k).metric x pt = xi
  have hzρ : ‖z‖ < ρ := by
    calc
      ‖z‖ ≤ 2 * (riemannianEDist I x y).toReal := by
        rw [← hz]
        exact hyControl.2
      _ < 2 * (ρ / 2) := mul_lt_mul_of_pos_left hyReal (by norm_num)
      _ = ρ := by ring
  have hzBall : z ∈ Metric.ball (0 : E) ρ := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hzρ
  have hzQ : z ∈ NormalCoordinates.Metric.normalQuarter (I := I) (X.obj k) x := hquarter hzBall
  have hzMetric : z ∈ Metric.ball (0 : E) (hb.radius k x) :=
    _root_.Metric.ball_subset_ball hρmetric hzBall
  have hdom := (NormalCoordinates.Phase.IsNormalDiag.inv_is_min (I := I) hb k hcomplete hconn x
    hq he hf hρ hρq hρmetric hρexp hpairs).choose_spec.1
  have hw : (z, xi) ∈ e.target := by
    rw [← hz, ← hxi]
    exact NormalCoordinates.Phase.IsNormalDiag.target_of_chart_dom (I := I) (X.obj k) hcomplete hconn x
      hq he hf hyControl.1 hptControl.1 hdom
  have hzSource : z ∈
      (expMapDiffeo (I := I) (X.obj k).metric x).source := by
    change z ∈ (NormalCoordinates.normalChartAt
      (I := I) (X.obj k).metric x).target
    rw [← hz]
    exact (NormalCoordinates.normalChartAt
      (I := I) (X.obj k).metric x).map_source hyControl.1
  have hyDecode : expMapDiffeo (I := I) (X.obj k).metric x z = y := by
    change (NormalCoordinates.normalChartAt
      (I := I) (X.obj k).metric x).symm z = y
    rw [← hz]
    exact NormalCoordinates.normalChartAt_left_inv
      (I := I) (X.obj k).metric x hyControl.1
  have hptDecode : expMapDiffeo (I := I) (X.obj k).metric x xi = pt := by
    change (NormalCoordinates.normalChartAt
      (I := I) (X.obj k).metric x).symm xi = pt
    rw [← hxi]
    exact NormalCoordinates.normalChartAt_left_inv
      (I := I) (X.obj k).metric x hptControl.1
  subst y pt
  let hloc : IsLocalDiffeomorphAt 𝓘(Real, E) I 1
      (expMapDiffeo (I := I) (X.obj k).metric x) z :=
    PartialDiffeomorph.isLocalDiffeomorphAt
      (I := 𝓘(Real, E)) (J := I) (n := 1)
      (expMapDiffeo (I := I) (X.obj k).metric x) hzSource
  let dExpEquiv : E ≃L[Real] TangentSpace I
      (expMapDiffeo (I := I) (X.obj k).metric x z) :=
    hloc.mfderivToContinuousLinearEquiv (by norm_num)
  let u : E := dExpEquiv.symm v
  have hu : u ≠ 0 := by
    intro hu0
    apply hv
    change dExpEquiv.symm v = 0 at hu0
    have hzero := congrArg dExpEquiv hu0
    simpa only [map_zero, dExpEquiv.apply_symm_apply] using hzero
  have hdExp : mfderiv 𝓘(Real, E) I
      (fun w : E ↦ expMapDiffeo (I := I) (X.obj k).metric x w) z u = v := by
    have hcoe := hloc.mfderivToContinuousLinearEquiv_coe (by norm_num)
    change (mfderiv 𝓘(Real, E) I
      (expMapDiffeo (I := I) (X.obj k).metric x) z) u = v
    rw [← hcoe, ContinuousLinearEquiv.coe_coe]
    change dExpEquiv (dExpEquiv.symm v) = v
    exact dExpEquiv.apply_symm_apply v
  have hmetric := hb.metric_equiv k x z hzMetric u
  have hnorm : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hgpos : 0 < NormalCoordinates.Metric.normalCoordMetric (I := I) (X.obj k) x z u u :=
    (mul_pos (by norm_num : (0 : Real) < 1 / 2) hnorm).trans_le hmetric.1
  have hhess := NormalCoordinates.Phase.IsNormalDiag.halfSqDist_hess_lower_bound_one_sixth (I := I) hb k hcomplete hconn x
    hq he hf happrox heta hqAcc hw hzQ hzMetric u hρ hρq hρmetric hρexp hpairs
  rw [hdExp] at hhess
  exact (mul_pos (by norm_num : (0 : Real) < 1 / 6) hgpos).trans_le hhess

end HasControlledNormalBranch

end CenterOfMass.NormalCoordinates
end DifferentialGeometry.Geometry.Compactness.CheegerGromov
