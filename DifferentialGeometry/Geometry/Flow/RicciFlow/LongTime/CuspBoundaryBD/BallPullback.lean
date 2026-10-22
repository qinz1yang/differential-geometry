import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspBoundaryBD.Transported
import DifferentialGeometry.Geometry.Metric.Pullback.Local
import DifferentialGeometry.Topology.Manifold.OpenEmbedding

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Hyperbolic TopologicalSpace Set
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}

def PersistentHyperbolicCores.ballOpen_BD (cores : PersistentHyperbolicCores F K)
    (i : Fin cores.count) (t : ℝ) : Opens (cores.model i).Carrier :=
  ⟨riemannianBallOf (cores.model i).metric (cores.model i).basepoint (cores.accuracy t)⁻¹,
    isOpen_riemannianBallOf _ _ _⟩

def PersistentHyperbolicCores.mapBall_BD (cores : PersistentHyperbolicCores F K)
    (i : Fin cores.count) (t : ℝ) (ht : cores.start ≤ t) :
    ↥(cores.ballOpen_BD i t) → (postStage F.observation t).Carrier :=
  fun x => cores.map i t ht x.1

theorem PersistentHyperbolicCores.contMDiff_mapBall_BD (cores : PersistentHyperbolicCores F K)
    (i : Fin cores.count) (t : ℝ) (ht : cores.start ≤ t) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (cores.mapBall_BD i t ht) :=
  (cores.smooth i t ht).comp_contMDiff contMDiff_subtype_val
    (fun x => cores.advertised_ball i t ht x.2)

theorem PersistentHyperbolicCores.mfderiv_mapBall_apply_BD (cores : PersistentHyperbolicCores F K)
    (i : Fin cores.count) (t : ℝ) (ht : cores.start ≤ t) (x : ↥(cores.ballOpen_BD i t))
    (y : TangentSpace (𝓡 3) x) :
    (mfderiv (𝓡 3) (𝓡 3) (cores.mapBall_BD i t ht) x) y =
      (mfderiv (𝓡 3) (𝓡 3) (cores.map i t ht) x.1) y := by
  have hdf : MDifferentiableAt (𝓡 3) (𝓡 3) (cores.map i t ht) x.1 :=
    ((cores.smooth i t ht).mdifferentiableOn (by simp)).mdifferentiableAt
      ((cores.domain i t).isOpen.mem_nhds (cores.advertised_ball i t ht x.2))
  have hval : MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : ↥(cores.ballOpen_BD i t) →
      (cores.model i).Carrier) x := (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓡 3) x hdf hval
  change (mfderiv (𝓡 3) (𝓡 3) (cores.map i t ht ∘ Subtype.val) x) y = _
  rw [hcomp]
  exact congrArg _ (mfderiv_subtype_val_apply _ x y)

theorem PersistentHyperbolicCores.isLocalDiffeomorph_mapBall_BD
    (cores : PersistentHyperbolicCores F K) (i : Fin cores.count) (t : ℝ)
    (ht : cores.start ≤ t) (hacc : cores.accuracy t < 1) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (cores.mapBall_BD i t ht) := by
  refine Manifold.isLocalDiffeomorph_of_injective_mfderiv _
    (cores.contMDiff_mapBall_BD i t ht) (fun x => ?_) rfl
  intro v w hvw
  by_contra hne
  have hv0 : v - w ≠ 0 := sub_ne_zero.mpr hne
  have hpos := cores.pullback_inner_pos_BD i t ht hacc x.2 (v - w) hv0
  have h0 : (mfderiv (𝓡 3) (𝓡 3) (cores.map i t ht) x.1) (v - w) = 0 := by
    rw [← cores.mfderiv_mapBall_apply_BD i t ht x, map_sub, hvw, sub_self]
    rfl
  rw [h0] at hpos
  simp at hpos

def PersistentHyperbolicCores.pulledMetric_BD (cores : PersistentHyperbolicCores F K)
    (i : Fin cores.count) (t : ℝ) (ht : cores.start ≤ t) (hacc : cores.accuracy t < 1) :
    SmoothRiemannianMetric (𝓡 3) ↥(cores.ballOpen_BD i t) :=
  scaleMetric t⁻¹ (inv_pos.mpr (cores.start_pos.trans_le ht))
    (localPullMetric (I := 𝓡 3) (J := 𝓡 3) (postMetric F.observation t)
      (cores.mapBall_BD i t ht) (cores.isLocalDiffeomorph_mapBall_BD i t ht hacc))

theorem PersistentHyperbolicCores.pulledMetric_inner_BD (cores : PersistentHyperbolicCores F K)
    (i : Fin cores.count) (t : ℝ) (ht : cores.start ≤ t) (hacc : cores.accuracy t < 1)
    (x : ↥(cores.ballOpen_BD i t)) (v w : TangentSpace (𝓡 3) x) :
    (cores.pulledMetric_BD i t ht hacc).inner x v w =
      t⁻¹ * (postMetric F.observation t).inner (cores.map i t ht x.1)
        (mfderiv (𝓡 3) (𝓡 3) (cores.map i t ht) x.1 v)
        (mfderiv (𝓡 3) (𝓡 3) (cores.map i t ht) x.1 w) := by
  change t⁻¹ * (localPullMetric (I := 𝓡 3) (J := 𝓡 3) (postMetric F.observation t)
    (cores.mapBall_BD i t ht) (cores.isLocalDiffeomorph_mapBall_BD i t ht hacc)).inner x v w = _
  rw [localPullMetric_inner, cores.mfderiv_mapBall_apply_BD, cores.mfderiv_mapBall_apply_BD]
  rfl

abbrev PersistentHyperbolicCores.refMetric_BD (cores : PersistentHyperbolicCores F K)
    (i : Fin cores.count) (t : ℝ) : SmoothRiemannianMetric (𝓡 3) ↥(cores.ballOpen_BD i t) :=
  (cores.model i).metric.restrictOpen (cores.ballOpen_BD i t)

theorem PersistentHyperbolicCores.pulledMetric_comparison_BD (cores : PersistentHyperbolicCores F K)
    (i : Fin cores.count) (t : ℝ) (ht : cores.start ≤ t) (hacc : cores.accuracy t < 1)
    (x : ↥(cores.ballOpen_BD i t)) (v : TangentSpace (𝓡 3) x) :
    (1 - cores.accuracy t) * (cores.refMetric_BD i t).inner x v v ≤
        (cores.pulledMetric_BD i t ht hacc).inner x v v ∧
      (cores.pulledMetric_BD i t ht hacc).inner x v v ≤
        (1 + cores.accuracy t) * (cores.refMetric_BD i t).inner x v v := by
  rw [cores.pulledMetric_inner_BD i t ht hacc x v v]
  exact cores.inner_comparison_of_metric_error_BD i t ht x.2 v

end DifferentialGeometry.RicciFlow.LongTime
