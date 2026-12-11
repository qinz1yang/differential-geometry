module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.DiffeomorphRows
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.ShrinkingCylinderSolution
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoffRemainingFields
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.ReferenceChange

public section

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed

universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

theorem exists_pointed_convergence_of_cylindrical_local_pullbacks
    {X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel} (P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    (e : DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder ≃ₘ⟮DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel, DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ P.M)
    {v : ℝ} (hv : v ≤ 0) (f : ℕ → ℕ)
    (eps : ℕ → ℝ) (heps : ∀ i, 0 < eps i) (hepslim : Tendsto eps atTop (𝓝 0))
    (hp : ∀ i, e.symm P.basepoint ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (eps i))
    (psi : ∀ i, DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (eps i) → (X.obj (f i)).M)
    (hpsi : ∀ i, IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (psi i))
    (hinj : ∀ i, Function.Injective (psi i))
    (hbase : ∀ i, psi i ⟨e.symm P.basepoint, hp i⟩ = (X.obj (f i)).basepoint)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    (Gm : ∀ n, ℕ → SmoothRiemannianMetric DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)))
    (hconv : ∀ n, DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts (Gm n)
      ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) v).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)))
      (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n))))
    (hmetric : ∀ n, ∀ᶠ i in atTop, ∃ hni : eps i ≤ δ n,
      ∀ (z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)) (a b : TangentSpace DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel z),
        (Gm n i).inner z a b = (X.obj (f i)).metric.inner
          (psi i (TopologicalSpace.Opens.inclusion (DifferentialGeometry.Geometry.Neck.neckBuffer_le_of_le (heps i) hni) z))
          (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
            (fun w : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n) => psi i (TopologicalSpace.Opens.inclusion
              (DifferentialGeometry.Geometry.Neck.neckBuffer_le_of_le (heps i) hni) w)) z a)
          (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
            (fun w : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n) => psi i (TopologicalSpace.Opens.inclusion
              (DifferentialGeometry.Geometry.Neck.neckBuffer_le_of_le (heps i) hni) w)) z b)) :
    let Pτ : PointedRiemannianManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel := { P with
      metric := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) v) e.symm}
    RiemannianMetricComplete Pτ.metric ∧
      (∀ y : Pτ.M, metricScalarAt Pτ.metric y = (1 - v)⁻¹) ∧
      (∀ y : Pτ.M, metricScalarAt Pτ.metric y ≤ 1) ∧
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross Pτ.metric e =
        (scaleMetric (2 * (1 - v)) (mul_pos (by norm_num) (by linarith))
          (Geometry.roundMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (n := 2))).prod (euclideanMetric (E := ℝ)) ∧
      ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ maps : Convergence.PointedRiemannianConvergenceMaps X Pτ (f ∘ k),
        (∀ i (z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (eps (k i))), maps.map i (e z) = psi (k i) z) ∧
        (∀ i, maps.source i ⊆ e.symm ⁻¹' DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (eps (k i))) ∧
        (∀ i, IsCompact (closure (maps.source i))) ∧ (∀ i, IsConnected (maps.source i)) ∧
        ∃ C : Convergence.MetricConvergenceData maps,
          ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData maps i := by
  intro Pτ
  let _ : PreconnectedSpace (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) := Subtype.preconnectedSpace
    (isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]))
      (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) 1)
  let _ : PreconnectedSpace P.M := e.surjective.denseRange.preconnectedSpace e.continuous
  have hv1 : v < 1 := hv.trans_lt zero_lt_one
  have hc : RiemannianMetricComplete Pτ.metric :=
    RiemannianMetricComplete.pullbackCross _ e.symm
      (DifferentialGeometry.RicciFlow.shrinkingCylinderMetric_complete (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) v)
  have hscalar (y : Pτ.M) : metricScalarAt Pτ.metric y = (1 - v)⁻¹ := by
    change metricScalarAt (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross _ e.symm) y = _
    rw [DifferentialGeometry.Geometry.Metric.Convergence.Naturality.metricScalar_cross,
      DifferentialGeometry.RicciFlow.shrinkingCylinderMetric_scalar hv1]
  have hbound (y : Pτ.M) : metricScalarAt Pτ.metric y ≤ 1 := by
    rw [hscalar]
    exact inv_le_one_of_one_le₀ (by linarith)
  have hproduct : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross Pτ.metric e =
      (scaleMetric (2 * (1 - v)) (mul_pos (by norm_num) (by linarith))
        (Geometry.roundMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (n := 2))).prod (euclideanMetric (E := ℝ)) := by
    change DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross _ e.symm) e = _
    rw [show DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
        (DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) v) e.symm) e =
        DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) v from
      DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_symm_eq_iff.mpr rfl]
    exact DifferentialGeometry.RicciFlow.shrinkingCylinderMetric_eq_prod hv1
  refine ⟨hc, hscalar, hbound, hproduct, ?_⟩
  have hexhaust_general {η : ℕ → ℝ} (hη : ∀ i, 0 < η i) (hηlim : Tendsto η atTop (𝓝 0))
      (K : Set DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder) (hK : IsCompact K) : ∀ᶠ i in atTop, K ⊆ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (η i) := by
    obtain ⟨A, hA⟩ := hK.bddAbove_image (continuous_abs.comp continuous_snd).continuousOn
    have hpA : 0 < (|A| + 1)⁻¹ := by positivity
    filter_upwards [hηlim.eventually_lt_const hpA] with i hi
    have hwidth : |A| + 1 < (η i)⁻¹ := by
      simpa only [inv_inv] using (inv_lt_inv₀ hpA (hη i)).mpr hi
    intro z hz
    have hzA : |z.2| ≤ A := hA (mem_image_of_mem (fun z : DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder => |z.2|) hz)
    change -(η i)⁻¹ - 1 < z.2 ∧ z.2 < (η i)⁻¹ + 1
    constructor <;> linarith [le_abs_self A, le_abs_self z.2, neg_le_abs z.2]
  have hexhaust := hexhaust_general heps hepslim
  apply Convergence.exists_pointed_convergence_of_local_pullbacks_along_diffeomorph
    (P := Pτ) e.symm (DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) v) rfl f
      (fun i => DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (eps i)) hp psi hpsi hinj hbase hexhaust
  intro K hK
  obtain ⟨n, hn⟩ := (hexhaust_general hδ hδlim K hK).exists
  let _ : SigmaCompactSpace (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)).isOpen)
  refine ⟨DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n), hn, Gm n,
    (hconv n).change_reference _, ?_⟩
  exact (hmetric n).mono fun i hi => by
    obtain ⟨hni, hh⟩ := hi
    exact ⟨DifferentialGeometry.Geometry.Neck.neckBuffer_le_of_le (heps i) hni, hh⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology
