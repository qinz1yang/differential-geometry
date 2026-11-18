module

public import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Defs
public import DifferentialGeometry.Geometry.Comparison.HopfRinow.Component
public import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNormCompatibility
public import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
public import DifferentialGeometry.Geometry.Curvature.SectionalOrthonormalization
public import DifferentialGeometry.Geometry.Hyperbolic.Rigidity
public import DifferentialGeometry.Geometry.Metric.Completeness
public import DifferentialGeometry.Geometry.Metric.CompletenessPullback
public import DifferentialGeometry.Geometry.Metric.Volume.UniformBallVolume
public import DifferentialGeometry.Topology.Manifold.Background
public import DifferentialGeometry.Topology.Manifold.ConnectedComponent
public import DifferentialGeometry.Topology.Manifold.Orientation
public import DifferentialGeometry.Topology.Manifold.SmallDiffeomorph
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationCompatible
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationPullback
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Topology
open Set
open Manifold
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Hyperbolic
universe u

structure FiniteVolumeHyperbolicModel where
  Carrier : Type u
  [topology : TopologicalSpace Carrier]
  [charts : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Carrier]
  [smooth : IsManifold (𝓡 3) ∞ Carrier]
  [hausdorff : T2Space Carrier]
  [sigmaCompact : SigmaCompactSpace Carrier]
  [connected : ConnectedSpace Carrier]
  orientation : ManifoldOrientation (𝓡 3) Carrier 3
  metric : SmoothRiemannianMetric (𝓡 3) Carrier
  basepoint : Carrier
  curvature : hasConstantSectionalCurvature metric (-(1 / 4 : ℝ))
  complete : DifferentialGeometry.RiemannianMetricComplete metric
  finite_volume : Integral.Measure.riemannianVolumeMeasure (𝓡 3) Carrier metric univ < ⊤

attribute [instance] FiniteVolumeHyperbolicModel.topology FiniteVolumeHyperbolicModel.charts FiniteVolumeHyperbolicModel.smooth
  FiniteVolumeHyperbolicModel.hausdorff FiniteVolumeHyperbolicModel.sigmaCompact FiniteVolumeHyperbolicModel.connected

theorem FiniteVolumeHyperbolicModel.isCompact_closedBall
    (H : FiniteVolumeHyperbolicModel.{u}) (ρ : ℝ) :
    IsCompact {x : H.Carrier | riemannianEDistOf H.metric H.basepoint x ≤ ENNReal.ofReal ρ} := by
  have : LocallyCompactSpace H.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) H.Carrier
  let : TopologicalSpace.MetrizableSpace H.Carrier :=
    Manifold.metrizableSpace (𝓡 3) H.Carrier
  have hc := DifferentialGeometry.Geometry.RiemannianMetricComplete.isCompact_intrinsicClosedBall_connectedComponent
    H.metric H.complete.1 H.basepoint (connectedComponentPoint (I := 𝓡 3) H.basepoint) ρ
  have himg := hc.image continuous_subtype_val
  convert himg using 1
  ext x
  have hx : x ∈ (connectedComponentOpen (I := 𝓡 3) H.basepoint : Set H.Carrier) := by
    simp [connectedComponentOpen]
  simp only [Set.mem_ofPred_eq, mem_image]
  constructor
  · intro h
    exact ⟨⟨x, hx⟩, h, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact hy

theorem FiniteVolumeHyperbolicModel.exists_ball_of_isCompact
    {H : FiniteVolumeHyperbolicModel.{u}} {S : Set H.Carrier} (hS : IsCompact S) :
    ∃ R : ℝ, 0 < R ∧ S ⊆ riemannianBallOf H.metric H.basepoint R := by
  let B : ℕ → Set H.Carrier := fun n => riemannianBallOf H.metric H.basepoint (n : ℝ)
  have hcover : S ⊆ ⋃ n, B n := by
    intro x _
    have hfin : riemannianEDistOf H.metric H.basepoint x ≠ ⊤ :=
      riemannianEDistOf_ne_top H.metric H.basepoint x
    obtain ⟨n, hn⟩ := exists_nat_gt (riemannianEDistOf H.metric H.basepoint x).toReal
    refine mem_iUnion.mpr ⟨n, ?_⟩
    change riemannianEDistOf H.metric H.basepoint x < ENNReal.ofReal (n : ℝ)
    have hq : (0 : ℝ) < n := lt_of_le_of_lt ENNReal.toReal_nonneg hn
    rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff hq).mpr hn
  have hmono : Monotone B := fun m n h =>
    riemannianBallOf_mono _ _ (Nat.cast_le.mpr h)
  obtain ⟨n, hn⟩ := hS.elim_directed_cover B
    (fun n => Geometry.Metric.isOpen_riemannianBallOf H.metric H.basepoint (n : ℝ)) hcover hmono.directed_le
  refine ⟨(n : ℝ) + 1, by positivity, hn.trans ?_⟩
  exact riemannianBallOf_mono _ _ (by linarith)

theorem FiniteVolumeHyperbolicModel.exists_uniform_ball_volume
    (H : FiniteVolumeHyperbolicModel.{u}) (R : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ v : ℝ, 0 < v ∧ ∀ y ∈ riemannianBallOf H.metric H.basepoint R,
      ENNReal.ofReal v ≤ DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (𝓡 3)
        H.Carrier H.metric (riemannianBallOf H.metric y ρ) := by
  obtain ⟨v, hv, hvol⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_pos_le_ballVolume_of_isCompact H.metric
      (FiniteVolumeHyperbolicModel.isCompact_closedBall H R) hρ
  refine ⟨v, hv, fun y hy => hvol y ?_⟩
  change riemannianEDistOf H.metric H.basepoint y ≤ ENNReal.ofReal R
  exact le_of_lt hy

theorem FiniteVolumeHyperbolicModel.exists_orthonormal_pair
    (H : FiniteVolumeHyperbolicModel.{u}) (y : H.Carrier) :
    ∃ u v : TangentSpace (𝓡 3) y, H.metric.inner y u u = 1 ∧ H.metric.inner y v v = 1 ∧
      H.metric.inner y u v = 0 := by
  let v : TangentSpace (𝓡 3) y := EuclideanSpace.single 0 1
  let w : TangentSpace (𝓡 3) y := EuclideanSpace.single 1 1
  have hli : LinearIndependent ℝ ![v, w] := by
    have h := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.linearIndependent
    have hinj : Function.Injective (![0, 1] : Fin 2 → Fin 3) := by decide
    have h2 := h.comp (![0, 1] : Fin 2 → Fin 3) hinj
    have heq : (![v, w] : Fin 2 → TangentSpace (𝓡 3) y) =
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis ∘ (![0, 1] : Fin 2 → Fin 3) := by
      funext i
      fin_cases i
      · exact (EuclideanSpace.basisFun_apply (Fin 3) ℝ 0).symm
      · exact (EuclideanSpace.basisFun_apply (Fin 3) ℝ 1).symm
    rw [heq]
    exact h2
  obtain ⟨u, q, hu, hq, huq, -⟩ :=
    DifferentialGeometry.Geometry.exists_orthonormal_pair_sectional_quotient H.metric y v w hli
  exact ⟨u, q, hu, hq, huq⟩

theorem FiniteVolumeHyperbolicModel.exists_curvDerivNorm_bound_on_ball
    (H : FiniteVolumeHyperbolicModel.{u}) (ρ : ℝ) (j : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : H.Carrier, riemannianEDistOf H.metric H.basepoint z ≤ ENNReal.ofReal ρ →
      ∀ s ≤ j, curvDerivNorm s H.metric z ≤ A := by
  have hK := FiniteVolumeHyperbolicModel.isCompact_closedBall H ρ
  have hb : ∀ s : ℕ, ∃ C : ℝ, ∀ z ∈ {x : H.Carrier | riemannianEDistOf H.metric H.basepoint x ≤
      ENNReal.ofReal ρ}, ‖curvDerivNorm s H.metric z‖ ≤ C := fun s => by
    have hcont : Continuous (fun z => curvDerivNorm s H.metric z) := by
      have : (fun z => curvDerivNorm s H.metric z) = curvatureDerivativeNorm H.metric s :=
        funext fun z => (curvatureDerivativeNorm_eq_curvDerivNorm H.metric s z).symm
      rw [this]; exact continuous_curvatureDerivativeNorm H.metric s
    exact hK.exists_bound_of_continuousOn hcont.continuousOn
  choose C hC using hb
  refine ⟨∑ s ∈ Finset.range (j + 1), max (C s) 0, Finset.sum_nonneg fun _ _ => le_max_right _ _, ?_⟩
  intro z hz s hs
  have h1 : curvDerivNorm s H.metric z ≤ C s := (le_abs_self _).trans (by simpa using hC s z hz)
  exact h1.trans ((le_max_left _ _).trans
    (Finset.single_le_sum (f := fun s => max (C s) 0) (fun _ _ => le_max_right _ _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hs))))

section SmallModel

open DifferentialGeometry.RicciFlow.Surgery.Topology MeasureTheory

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_small_hyperbolic_model
    (L : PointedRiemannianManifold.{u, 0, 0} ThreeModel) [ConnectedSpace L.M]
    (O : ManifoldOrientation ThreeModel L.M 3)
    (hc : MetricComplete L) (hcurv : hasConstantSectionalCurvature L.metric (-(1 / 4 : ℝ)))
    (hvol : Integral.Measure.riemannianVolumeMeasure ThreeModel L.M L.metric univ < ⊤) :
    ∃ H : FiniteVolumeHyperbolicModel.{0}, ∃ e : H.Carrier ≃ₘ⟮ThreeModel, ThreeModel⟯ L.M,
      e H.basepoint = L.basepoint ∧ H.metric = Diffeomorph.pullbackMetricCross L.metric e := by
  obtain ⟨N, tN, cN, sN, ⟨e⟩⟩ := DifferentialGeometry.Manifold.exists_small_diffeomorph
    (I := ThreeModel) (M := L.M) (ContinuousLinearEquiv.refl ℝ ThreeSpace)
  let : TopologicalSpace N := tN
  let : ChartedSpace ThreeSpace N := cN
  let : IsManifold ThreeModel ∞ N := sN
  let : T2Space N := e.toHomeomorph.symm.t2Space
  let : SigmaCompactSpace N := e.toHomeomorph.isClosedEmbedding.sigmaCompactSpace
  let : ConnectedSpace N := e.toHomeomorph.connectedSpace_iff.mpr inferInstance
  let O' : Topology.Manifold.SmoothOrientation ThreeModel L.M :=
    Topology.Manifold.smoothOrientationOfManifoldOrientation ThreeModel (by
      simpa only [ThreeSpace, finrank_euclideanSpace_fin] using O)
  let oN := Topology.Manifold.pullbackSmoothOrientation ThreeModel ThreeModel e e.contMDiff
    (fun x => (e.mfderivToContinuousLinearEquiv (by simp) x).bijective) O'
  obtain ⟨ON, _⟩ := Topology.Manifold.exists_manifoldOrientation_eq_of_smoothOrientation ThreeModel oN
  have hgcomplete : DifferentialGeometry.RiemannianMetricComplete L.metric :=
    ⟨MetricComplete.complete L hc⟩
  let H : FiniteVolumeHyperbolicModel.{0} :=
    { Carrier := N
      topology := tN
      charts := cN
      smooth := sN
      hausdorff := inferInstance
      sigmaCompact := inferInstance
      connected := inferInstance
      orientation := by simpa only [ThreeSpace, finrank_euclideanSpace_fin] using ON
      metric := Diffeomorph.pullbackMetricCross L.metric e
      basepoint := e.symm L.basepoint
      curvature := by
        intro x v w hvw
        rw [DifferentialGeometry.Geometry.Riemannian.sectionalCurvature_pullbackMetricCross]
        refine hcurv _ _ _ ?_
        let A := e.mfderivToContinuousLinearEquiv (by simp) x
        have h := hvw.map' A.toLinearEquiv.toLinearMap (LinearMap.ker_eq_bot.mpr A.injective)
        convert h using 1
        ext i
        fin_cases i <;> rfl
      complete := Geometry.Metric.riemannianMetricComplete_pullbackMetricCross hgcomplete e
      finite_volume := by
        let : MeasurableSpace L.M := borel L.M
        let : BorelSpace L.M := ⟨rfl⟩
        let : MeasurableSpace N := borel N
        let : BorelSpace N := ⟨rfl⟩
        rw [Integral.Measure.riemannianVolumeMeasure_pullback_cross L.metric e,
          Measure.map_apply e.symm.continuous.measurable MeasurableSet.univ]
        exact hvol }
  exact ⟨H, e, e.apply_symm_apply _, rfl⟩

end SmallModel

end DifferentialGeometry.Geometry.Hyperbolic
