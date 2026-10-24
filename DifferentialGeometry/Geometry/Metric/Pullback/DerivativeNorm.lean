import DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.FiniteJetRestriction
import DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.SmoothCompatibility
import DifferentialGeometry.Geometry.Metric.Pullback.Local
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricContinuity
import DifferentialGeometry.Geometry.Metric.Quotient
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.EuclideanComponents

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
  DifferentialGeometry.Geometry.Connection DifferentialGeometry.CheegerGromovCompactness
open TopologicalSpace Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

def rawPullbackError (g : SmoothRiemannianMetric J N) (G : SmoothRiemannianMetric I M)
    (Fm : M → N) (y : M) : Tensor0SSpace 2 I y :=
  ((continuousMultilinearCurryFin1 ℝ (TangentSpace I y) ℝ).symm.toContinuousLinearMap.comp
    (localPullInner g Fm y - G.inner y)).uncurryLeft

theorem mfderiv_comp_val (Fm : M → N) (U : Opens M) (hF : ContMDiffOn I J ∞ Fm U) (x : U)
    (v : TangentSpace I x) :
    mfderiv I J (fun z : U => Fm z) x v = mfderiv I J Fm (x : M) v := by
  have hx : ContMDiffAt I J ∞ Fm (x : M) := hF.contMDiffAt (U.isOpen.mem_nhds x.property)
  have h1 : MDifferentiableAt I J Fm (x : M) := hx.mdifferentiableAt DifferentialGeometry.infty_ne_zero
  have h2 : MDifferentiableAt I I (Subtype.val : U → M) x :=
    (contMDiff_subtype_val (I := I) (U := U)).mdifferentiableAt DifferentialGeometry.infty_ne_zero
  have := mfderiv_comp (I := I) (I' := I) (I'' := J) x h1 h2
  change mfderiv I J (Fm ∘ (Subtype.val : U → M)) x v = _
  rw [this]
  simp only [ContinuousLinearMap.comp_apply]
  rw [DifferentialGeometry.mfderiv_subtype_val_apply (I := I) U x v]

theorem contMDiff_restrict (Fm : M → N) (U : Opens M) (hF : ContMDiffOn I J ∞ Fm U) :
    ContMDiff I J ∞ (fun z : U => Fm z) := by
  intro x
  exact (hF.contMDiffAt (U.isOpen.mem_nhds x.property)).comp x
    (contMDiff_subtype_val (I := I) (U := U) x)

section
variable {Eip : Type*} [NormedAddCommGroup Eip] [InnerProductSpace ℝ Eip]
  [FiniteDimensional ℝ Eip]

theorem _root_.DifferentialGeometry.CheegerGromovCompactness.metricDerivNorm_pullbackMetric_le
    (V : Opens Eip) [T2Space V]
    (G g : SmoothRiemannianMetric 𝓘(ℝ, Eip) V)
    (Q B : Eip → Eip →L[ℝ] Eip →L[ℝ] ℝ) (a : ℕ) (z : V) {bnd : ℝ}
    (hbnd : 0 ≤ bnd)
    (hQ : ∀ w : V, G.inner w = Q (w : Eip))
    (hB : ∀ w : V, g.inner w = B (w : Eip))
    (hequiv : ∀ v : Eip,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ g.inner z v v ∧
        g.inner z v v ≤ 2 * ‖v‖ ^ 2)
    (hcomp : ∀ slots : Fin (2 + a) → Fin (Module.finrank ℝ Eip),
      |iterCovComp (I := 𝓘(ℝ, Eip)) (M := V)
        (fun i _ => (stdOrthonormalBasis ℝ Eip).toBasis i)
        (fun y => Tensor.Coordinates.christoffelSymbolInFrame
          (Geometry.Connection.leviCivitaConnectionOfMetric
            (I := 𝓘(ℝ, Eip)) g)
          (fun i (_ : V) => (stdOrthonormalBasis ℝ Eip).toBasis i)
          (constantBasis_isLocalFrameOn V (stdOrthonormalBasis ℝ Eip).toBasis) y)
        (fun y (slots : Fin 2 → Fin (Module.finrank ℝ Eip)) =>
          (Q (y : Eip) - B (y : Eip))
            ((stdOrthonormalBasis ℝ Eip).toBasis (slots 0))
            ((stdOrthonormalBasis ℝ Eip).toBasis (slots 1)))
        a z slots| ≤ bnd) :
    metricDerivNorm (I := 𝓘(ℝ, Eip)) a G g g z ≤
      Real.sqrt (2 ^ (2 + a)) *
        (Real.sqrt
          (Fintype.card
            (Fin (2 + a) → Fin (Module.finrank ℝ Eip)) : ℝ) * bnd) := by
  apply metricDerivNorm_le_of_iterCovComp_le V G g a z hbnd hequiv
  intro slots
  have hbase :
      frameComp0S (Tensor0SBundle.metricTensorField (I := 𝓘(ℝ, Eip)) G -
        Tensor0SBundle.metricTensorField (I := 𝓘(ℝ, Eip)) g)
        (fun i (_ : V) => (stdOrthonormalBasis ℝ Eip).toBasis i) =
      fun (y : V) (slots : Fin 2 → Fin (Module.finrank ℝ Eip)) =>
        (Q (y : Eip) - B (y : Eip))
          ((stdOrthonormalBasis ℝ Eip).toBasis (slots 0))
          ((stdOrthonormalBasis ℝ Eip).toBasis (slots 1)) := by
    funext y slots
    change G.inner y ((stdOrthonormalBasis ℝ Eip).toBasis (slots 0))
        ((stdOrthonormalBasis ℝ Eip).toBasis (slots 1)) -
        g.inner y ((stdOrthonormalBasis ℝ Eip).toBasis (slots 0))
          ((stdOrthonormalBasis ℝ Eip).toBasis (slots 1)) =
      (Q (y : Eip) - B (y : Eip))
        ((stdOrthonormalBasis ℝ Eip).toBasis (slots 0))
        ((stdOrthonormalBasis ℝ Eip).toBasis (slots 1))
    rw [hQ y, hB y]
    rfl
  rw [hbase]
  exact hcomp slots

theorem _root_.DifferentialGeometry.CheegerGromovCompactness.metricDerivNorm_inversePullbackMetric_le
    (V : Opens Eip) [T2Space V]
    (G g : SmoothRiemannianMetric 𝓘(ℝ, Eip) V)
    (Q B : Eip → Eip →L[ℝ] Eip →L[ℝ] ℝ) (a : ℕ) (z : V) {bnd : ℝ}
    (hbnd : 0 ≤ bnd)
    (hQ : ∀ w : V, G.inner w = Q (w : Eip))
    (hB : ∀ w : V, g.inner w = B (w : Eip))
    (hequiv : ∀ v : Eip,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ g.inner z v v ∧
        g.inner z v v ≤ 2 * ‖v‖ ^ 2)
    (hcomp : ∀ slots : Fin (2 + a) → Fin (Module.finrank ℝ Eip),
      |iterCovComp (I := 𝓘(ℝ, Eip)) (M := V)
        (fun i _ => (stdOrthonormalBasis ℝ Eip).toBasis i)
        (fun y => Tensor.Coordinates.christoffelSymbolInFrame
          (Geometry.Connection.leviCivitaConnectionOfMetric
            (I := 𝓘(ℝ, Eip)) g)
          (fun i (_ : V) => (stdOrthonormalBasis ℝ Eip).toBasis i)
          (constantBasis_isLocalFrameOn V (stdOrthonormalBasis ℝ Eip).toBasis) y)
        (fun y (slots : Fin 2 → Fin (Module.finrank ℝ Eip)) =>
          (Q (y : Eip) - B (y : Eip))
            ((stdOrthonormalBasis ℝ Eip).toBasis (slots 0))
            ((stdOrthonormalBasis ℝ Eip).toBasis (slots 1)))
        a z slots| ≤ bnd) :
    metricDerivNorm (I := 𝓘(ℝ, Eip)) a G g g z ≤
      Real.sqrt (2 ^ (2 + a)) *
        (Real.sqrt
          (Fintype.card
            (Fin (2 + a) → Fin (Module.finrank ℝ Eip)) : ℝ) * bnd) :=
  metricDerivNorm_pullbackMetric_le V G g Q B a z hbnd hQ hB hequiv hcomp

theorem _root_.DifferentialGeometry.CheegerGromovCompactness.metricDerivNorm_le_of_basis_component_le
    (V : TopologicalSpace.Opens Eip) [T2Space V]
    (G g : SmoothRiemannianMetric 𝓘(Real, Eip) V) (a : Nat) (z : V)
    (e : Module.Basis (Fin (Module.finrank Real Eip)) Real Eip)
    {B : Real} (hB : 0 ≤ B)
    (hlow : ∀ v : Eip,
      (1 / 2 : Real) * ‖v‖ * ‖v‖ ≤ g.inner z v v)
    (hcomp : ∀ slots : Fin (2 + a) → Fin (Module.finrank Real Eip),
      |iterCovComp (I := 𝓘(Real, Eip)) (M := V)
          (fun i _ ↦ e i)
          (fun y ↦ Tensor.Coordinates.christoffelSymbolInFrame
            (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric
              (I := 𝓘(Real, Eip)) g)
            (fun i (_ : V) ↦ e i)
            (constantBasis_isLocalFrameOn V e) y)
          (frameComp0S (I := 𝓘(Real, Eip))
            (Tensor0SBundle.metricTensorField (I := 𝓘(Real, Eip)) G -
              Tensor0SBundle.metricTensorField (I := 𝓘(Real, Eip)) g)
            (fun i (_ : V) ↦ e i))
          a z slots| ≤ B) :
    let coordSum :=
      ∑ i : Fin (Module.finrank Real Eip),
        ‖(e.coord i).toContinuousLinearMap‖
    let epsBasis := (1 / 2 : Real)⁻¹ * coordSum ^ 2 + 1
    metricDerivNorm (I := 𝓘(Real, Eip)) a G g g z ≤
      Real.sqrt
          (((1 + epsBasis) *
            (Fintype.card (Fin (Module.finrank Real Eip)) : Real)) ^ (2 + a)) *
        (Real.sqrt
          (Fintype.card
            (Fin (2 + a) → Fin (Module.finrank Real Eip)) : Real) * B) := by
  classical
  dsimp only
  let frame : Fin (Module.finrank Real Eip) →
      (y : V) → TangentSpace 𝓘(Real, Eip) y := fun i _ ↦ e i
  let hframe : IsLocalFrameOn 𝓘(Real, Eip) Eip (1 : WithTop ℕ∞)
      frame Set.univ := constantBasis_isLocalFrameOn V e
  obtain ⟨b, hbON⟩ :=
    DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis
      (I := 𝓘(Real, Eip)) g z
  have hbinv : Tensor0SBundle.MetricInverseInBasis
      (I := 𝓘(Real, Eip)) g z b
      (Tensor0SBundle.identityInvMetric
        (Idx := Fin (Module.finrank Real (TangentSpace 𝓘(Real, Eip) z)))) := by
    have h := DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal
      (I := 𝓘(Real, Eip)) g b hbON
    with_unfolding_all
      change Tensor0SBundle.MetricInverseInBasis
        (I := modelWithCornersSelf Real Eip) g z b
          (fun a k => if a = k then 1 else 0)
    exact h
  rw [metricDerivNorm_eq_iterCov (I := 𝓘(Real, Eip)) G g g a b hbinv]
  apply Tensor0SBundle.sqrt_normSq0S_le_of_component_bound_of_coercive
    (I := 𝓘(Real, Eip)) g z (2 + a) e
      (c := (1 / 2 : Real)) (B := B) (by norm_num) hlow _ hB
  intro slots
  with_unfolding_all
    change
      |iterCov (I := modelWithCornersSelf Real Eip) g 2
        (Tensor0SBundle.metricTensorField (I := modelWithCornersSelf Real Eip) G -
          Tensor0SBundle.metricTensorField (I := modelWithCornersSelf Real Eip) g)
        a z (fun q ↦ e (slots q))| ≤ B
  have ht := iterCovComp_eq_iterCov (I := 𝓘(Real, Eip)) g
    (Tensor0SBundle.metricTensorField (I := 𝓘(Real, Eip)) G -
      Tensor0SBundle.metricTensorField (I := 𝓘(Real, Eip)) g)
    frame hframe isOpen_univ a (Set.mem_univ z) slots
  have ht' :
      iterCovComp (I := 𝓘(Real, Eip)) frame
          (fun y ↦ Tensor.Coordinates.christoffelSymbolInFrame
            (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric
              (I := 𝓘(Real, Eip)) g) frame hframe y)
          (frameComp0S (I := 𝓘(Real, Eip))
            (Tensor0SBundle.metricTensorField (I := 𝓘(Real, Eip)) G -
              Tensor0SBundle.metricTensorField (I := 𝓘(Real, Eip)) g) frame)
          a z slots =
        iterCov (I := 𝓘(Real, Eip)) g 2
          (Tensor0SBundle.metricTensorField (I := 𝓘(Real, Eip)) G -
            Tensor0SBundle.metricTensorField (I := 𝓘(Real, Eip)) g)
          a z (fun q ↦ e (slots q)) := by
    have htuple : frameTuple (I := modelWithCornersSelf Real Eip) frame z slots =
        fun q ↦ e (slots q) := by
      funext q
      with_unfolding_all
        rfl
    rw [htuple] at ht
    exact ht
  calc
    |iterCov (I := 𝓘(Real, Eip)) g 2
        (Tensor0SBundle.metricTensorField (I := 𝓘(Real, Eip)) G -
          Tensor0SBundle.metricTensorField (I := 𝓘(Real, Eip)) g)
        a z (fun q ↦ e (slots q))| =
        |iterCovComp (I := 𝓘(Real, Eip)) frame
          (fun y ↦ Tensor.Coordinates.christoffelSymbolInFrame
            (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric
              (I := 𝓘(Real, Eip)) g) frame hframe y)
          (frameComp0S (I := 𝓘(Real, Eip))
            (Tensor0SBundle.metricTensorField (I := 𝓘(Real, Eip)) G -
              Tensor0SBundle.metricTensorField (I := 𝓘(Real, Eip)) g) frame)
          a z slots| := congrArg abs ht'.symm
    _ ≤ B := by simpa only [frame, hframe] using hcomp slots

end

omit [FiniteDimensional ℝ F'] in
theorem _root_.DifferentialGeometry.CheegerGromovCompactness.rawPullbackError_norm_eq_metricDerivNorm
    (g : SmoothRiemannianMetric J N) (G : SmoothRiemannianMetric I M) (Fm : M → N)
    (U : Opens M) (H : SmoothRiemannianMetric I U)
    (hH : ∀ (z : U) (v w : TangentSpace I z),
      H.inner z v w = localPullInner (I := I) (J := J) g Fm (z : M) v w)
    (k : ℕ) (x : U) :
    tensor0SFiberNorm G (x : M) (2 + k)
        (iteratedMetricCovariantDerivative G 2 (rawPullbackError g G Fm) k (x : M)) =
      metricDerivNorm k H (G.restrictOpen U) (G.restrictOpen U) x := by
  rw [metricDerivNorm_eq_iterated_inner_difference]
  rw [← tensor0SFiberNorm_iteratedMetricCovariantDerivative_restrictOpen G U
    (rawPullbackError g G Fm) k x]
  congr 3
  funext z
  have hz : H.inner z = localPullInner (I := I) (J := J) g Fm (z : M) := by
    ext v w
    exact hH z v w
  rw [hz]
  rfl

theorem rawNorm_eq_metricDerivNorm (g : SmoothRiemannianMetric J N)
    (G : SmoothRiemannianMetric I M) (Fm : M → N) (U : Opens M)
    (hF : ContMDiffOn I J ∞ Fm U)
    (hinj : ∀ y ∈ U, Function.Injective (mfderiv I J Fm y)) (k : ℕ) (x : U) :
    tensor0SFiberNorm G (x : M) (2 + k)
        (iteratedMetricCovariantDerivative G 2 (rawPullbackError g G Fm) k (x : M)) =
      metricDerivNorm k
        (g.pullbackOfImmersion (I := I) (fun z : U => Fm z) (contMDiff_restrict Fm U hF)
          (fun z => by
            intro v w hvw
            exact hinj z z.property
              ((mfderiv_comp_val Fm U hF z v).symm.trans
                (hvw.trans (mfderiv_comp_val Fm U hF z w)))))
        (G.restrictOpen U) (G.restrictOpen U) x := by
  let H : SmoothRiemannianMetric I U :=
    g.pullbackOfImmersion (I := I) (fun z : U => Fm z) (contMDiff_restrict Fm U hF)
      (fun z => by
        intro v w hvw
        exact hinj z z.property
          ((mfderiv_comp_val Fm U hF z v).symm.trans
            (hvw.trans (mfderiv_comp_val Fm U hF z w))))
  have hH : ∀ (z : U) (v w : TangentSpace I z),
      H.inner z v w = localPullInner (I := I) (J := J) g Fm (z : M) v w := by
    intro z v w
    change localPullInner (I := I) (J := J) g (fun z : U => Fm z) z v w =
      localPullInner (I := I) (J := J) g Fm (z : M) v w
    rw [localPullInner_apply, mfderiv_comp_val Fm U hF z v,
      mfderiv_comp_val Fm U hF z w]
    exact (localPullInner_apply (I := I) (J := J) g Fm (z : M) v w).symm
  simpa only [H] using
    CheegerGromovCompactness.rawPullbackError_norm_eq_metricDerivNorm
      g G Fm U H hH k x

theorem continuous_metricDerivNorm (g h G : SmoothRiemannianMetric I M) (k : ℕ) :
    Continuous (fun x : M => metricDerivNorm k g h G x) := by
  have hfun : (fun x : M => metricDerivNorm k g h G x) = fun x =>
      Real.sqrt (normSq0S G x (2 + k)
        (iterCov G 2 (metricTensorField g - metricTensorField h) k x)) := by
    funext x
    rw [metricDerivNorm_eq_iteratedMetricCovariantDerivative]
    unfold tensor0SFiberNorm
    have := iteratedMetricCovariantDerivative_eq_iterCov G 2
      (metricTensorField g - metricTensorField h) k x
    congr 2
  rw [hfun]
  exact Real.continuous_sqrt.comp (normSq0S_cont G _)

end DifferentialGeometry.RicciFlow.LongTime
