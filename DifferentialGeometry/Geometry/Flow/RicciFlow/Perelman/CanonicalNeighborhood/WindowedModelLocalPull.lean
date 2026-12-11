module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessComparisonConstruction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessBallCapture
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PartialPullback
public import DifferentialGeometry.Geometry.Metric.BallComparison

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Bundle Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Neck.MetricComparisonOn

end DifferentialGeometry.Geometry.Neck.MetricComparisonOn

open DifferentialGeometry.Geometry.Metric.Comparison

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

variable {M : Type*} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ N]

def pullbackOrientationAt (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) {f : N → M}
    (hf : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ f) (y : N) :
    Orientation ℝ (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y) (Fin 3) :=
  Orientation.map (Fin 3) (hf.mfderivToContinuousLinearEquiv (by simp) y).toLinearEquiv.symm
    (o.orientation (f y))

private theorem mem_trivializationAt_baseSet_self (z : M) :
    z ∈ (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) z).baseSet := by
  rw [TangentBundle.trivializationAt_baseSet]
  exact mem_chart_source DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace z

private theorem isCompatibleOrientation_pullbackOrientationAt (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M)
    {f : N → M} (hf : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ f) :
    DifferentialGeometry.Topology.Orientation.VectorBundle.IsCompatibleOrientation (F := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
      (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (pullbackOrientationAt o hf) := by
  intro x
  let t := trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) x
  let T := trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (f x)
  have hxt : x ∈ t.baseSet := mem_trivializationAt_baseSet_self x
  obtain ⟨UM, hUMo, hfxU, hUMT, hconst⟩ :=
    o.locally_constant (f x) (f x) (mem_trivializationAt_baseSet_self (f x))
  set c := Orientation.map (Fin 3)
    (DifferentialGeometry.Topology.Manifold.Background.tangentChartEquiv M (f x) (f x) (mem_trivializationAt_baseSet_self (f x)))
    (o.orientation (f x))
  let A : N → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace :=
    inTangentCoordinates DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel id f (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel f) x
  have hA : ContinuousAt A x :=
    ((hf x).contMDiffAt.mfderiv_const (m := 0) (by simp)).continuousAt
  have hdet : ContinuousAt (fun y => (A y).det) x :=
    ContinuousLinearMap.continuous_det.continuousAt.comp hA
  let e := fun y => (hf.mfderivToContinuousLinearEquiv (by simp) y).toLinearEquiv
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := by simp
  have hkey : ∀ y (hy : y ∈ t.baseSet) (hfy : f y ∈ UM),
      ∃ B : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace, (B : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →ₗ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = (A y).toLinearMap ∧
        Orientation.map (Fin 3) B (Orientation.map (Fin 3) (t.linearEquivAt ℝ y hy)
          (pullbackOrientationAt o hf y)) = c := by
    intro y hy hfy
    let L := t.linearEquivAt ℝ y hy
    let Mf := T.linearEquivAt ℝ (f y) (hUMT hfy)
    refine ⟨L.symm.trans ((e y).trans Mf), ?_, ?_⟩
    · apply LinearMap.ext
      intro v
      change Mf (e y (L.symm v)) = T.continuousLinearMapAt ℝ (f y)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel f y (t.symmL ℝ y v))
      rw [Trivialization.symmL_apply _ hy,
        Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) (e := T) (hUMT hfy)]
      rfl
    · unfold pullbackOrientationAt
      rw [DifferentialGeometry.Topology.Orientation.VectorBundle.map_orientation_trans_between,
        DifferentialGeometry.Topology.Orientation.VectorBundle.map_orientation_trans_between]
      have hMf : (((e y).symm.trans L).trans (L.symm.trans ((e y).trans Mf))) = Mf := by
        apply LinearEquiv.ext
        intro v
        simp
      change Orientation.map (Fin 3) (((e y).symm.trans L).trans (L.symm.trans ((e y).trans Mf)))
        (o.orientation (f y)) = c
      rw [hMf]
      exact hconst (f y) hfy
  have hbaseN : t.baseSet ∩ f ⁻¹' UM ∈ 𝓝 x :=
    inter_mem (t.open_baseSet.mem_nhds hxt)
      (((hf x).contMDiffAt.continuousAt).preimage_mem_nhds (hUMo.mem_nhds hfxU))
  obtain ⟨Bx, hBx, _⟩ := hkey x hxt hfxU
  have hdx : (A x).det ≠ 0 := by
    change LinearMap.det (A x).toLinearMap ≠ 0
    rw [← hBx]
    exact Bx.isUnit_det'.ne_zero
  rcases lt_or_gt_of_ne hdx with hneg | hpos
  · refine ⟨t, inferInstance, t.baseSet ∩ f ⁻¹' UM ∩ {y | (A y).det < 0},
      inter_mem hbaseN (hdet.eventually (isOpen_Iio.mem_nhds hneg)),
      fun y hy => hy.1.1, -c, fun y hy => ?_⟩
    obtain ⟨B, hB, hBc⟩ := hkey y hy.1.1 hy.1.2
    have hBdet : LinearMap.det (B : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →ₗ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) < 0 := by rw [hB]; exact hy.2
    rw [(Orientation.map_eq_neg_iff_det_neg _ B hcard).2 hBdet] at hBc
    change Orientation.map (Fin 3) (t.linearEquivAt ℝ y hy.1.1) (pullbackOrientationAt o hf y) = -c
    rw [← hBc]
    exact (neg_neg (G := Orientation ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (Fin 3)) _).symm
  · refine ⟨t, inferInstance, t.baseSet ∩ f ⁻¹' UM ∩ {y | 0 < (A y).det},
      inter_mem hbaseN (hdet.eventually (isOpen_Ioi.mem_nhds hpos)),
      fun y hy => hy.1.1, c, fun y hy => ?_⟩
    obtain ⟨B, hB, hBc⟩ := hkey y hy.1.1 hy.1.2
    have hBdet : 0 < LinearMap.det (B : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →ₗ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) := by rw [hB]; exact hy.2
    rw [(Orientation.map_eq_iff_det_pos _ B hcard).2 hBdet] at hBc
    exact hBc

def _root_.DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection.pullback (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) {f : N → M}
    (hf : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ f) : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection N where
  orientation := pullbackOrientationAt o hf
  locally_constant := by
    obtain ⟨O, hO⟩ :=
      DifferentialGeometry.Topology.Manifold.exists_manifoldOrientation_eq_of_compatibleOrientation
      DifferentialGeometry.Topology.Manifold.Background.ThreeModel (by simp) _ (isCompatibleOrientation_pullbackOrientationAt o hf)
    rw [← hO]
    exact O.locally_constant

theorem _root_.DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection.preservesTangentOrientationAt_pullback
    (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) {f : N → M}
    (hf : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ f) (y : N) :
    ∃ hb : Function.Bijective (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel f y),
      DifferentialGeometry.Topology.Manifold.Background.PreservesTangentOrientationAt (o.pullback hf) o f y hb := by
  let e := hf.mfderivToContinuousLinearEquiv (by simp) y
  refine ⟨e.bijective, ?_⟩
  have he : LinearEquiv.ofBijective (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel f y).toLinearMap e.bijective =
      e.toLinearEquiv := LinearEquiv.ext fun _ => rfl
  unfold DifferentialGeometry.Topology.Manifold.Background.PreservesTangentOrientationAt
  rw [he]
  change Orientation.map (Fin 3) e.toLinearEquiv
    (Orientation.map (Fin 3) e.toLinearEquiv.symm (o.orientation (f y))) = o.orientation (f y)
  rw [DifferentialGeometry.Topology.Orientation.VectorBundle.map_orientation_trans_between, LinearEquiv.symm_trans_self,
    Orientation.map_refl]
  rfl

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Metric (riemannianBallOf_subset_interior_riemannianClosedBallOf)

section Comparison

variable {P : Type*} [TopologicalSpace P] [ChartedSpace ThreeSpace P] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ P]
  [T2Space P] [SigmaCompactSpace P]
  {L : Type*} [TopologicalSpace L] [ChartedSpace ThreeSpace L] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ L]
  [T2Space L] [SigmaCompactSpace L]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace ThreeSpace Q] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ Q]
  {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]

def _root_.DifferentialGeometry.Geometry.Neck.MetricComparisonOn.transportLocalIsometry {h : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P}
    {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Q} {F : P → Q} {U : Set P} {times : Set ℝ} {order : ℕ}
    {eps : ℝ} (C : MetricComparisonOn h g F U times order eps) (Ψ : L ≃ₘ⟮DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ P)
    (g' : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (G : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L M ∞)
    (hK : IsCompact (Ψ ⁻¹' U)) (hKG : Ψ ⁻¹' U ⊆ G.source)
    (hG : ∀ s ∈ times, ∀ y ∈ Ψ ⁻¹' U, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
      (g s).inner (F (Ψ y)) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F (Ψ y) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Ψ y v))
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F (Ψ y) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Ψ y w)) =
        (g' s).inner (G y) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel G y v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel G y w)) :
    MetricComparisonOn (fun s => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (h s) Ψ)
      g' G (Ψ ⁻¹' U) times order eps := by
  classical
  have hB := fun s => DifferentialGeometry.exists_tensor0SField_eq_partialPullback G hK hKG
    (metricTensorField (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g' s))
  choose B hB using hB
  refine
    { pullback := fun s => if s ∈ times then Geometry.Metric.Convergence.pullbackTensor02FieldCross Ψ (C.pullback s) else B s
      pullback_eq := ?_
      jet := fun b s => if b = 0 ∧ s ∉ times then
          B s - metricTensorField (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
            (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (h s) Ψ)
        else Geometry.Metric.Convergence.pullbackTensor02FieldCross Ψ (C.jet b s)
      jet_zero := ?_
      jet_succ := ?_
      equivalence := ?_
      close := ?_ }
  · intro s y hy v
    by_cases hs : s ∈ times
    · simp only [ite_eq_left hs]
      rw [Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply, C.pullback_eq s (Ψ y) hy]
      exact hG s hs y hy (v 0) (v 1)
    · simp only [ite_eq_right hs]
      rw [hB s y hy v, metricTensorField_apply]
  · intro s y v
    by_cases hs : s ∈ times
    · simp only [hs, not_true_eq_false, and_false, ite_false, ite_true]
      rw [Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply, Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply, C.jet_zero,
        DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]
    · simp only [hs, not_false_eq_true, and_self, ite_true, ite_false]
      simp only [ContMDiffSection.coe_sub, Pi.sub_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.sub_apply,
        metricTensorField_apply]
  · intro b s hs y hy v
    simp only [Nat.add_one_ne_zero, false_and, ite_false]
    rw [Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply, C.jet_succ b s hs (Ψ y) hy]
    apply derivWithin_congr
    · intro a ha
      simp only [ha, not_true_eq_false, and_false, ite_false, Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply]
    · simp only [hs, not_true_eq_false, and_false, ite_false, Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply]
  · intro s hs y hy v
    simp only [ite_eq_left hs]
    rw [Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply,
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]
    exact C.equivalence s hs (Ψ y) hy (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Ψ y v)
  · intro a b hab s hs y hy
    simp only [hs, not_true_eq_false, and_false, ite_false]
    rw [Geometry.Metric.Convergence.tensor02CovDerivNormWith_pullbackTensor02FieldCross]
    exact C.close a b hab s hs (Ψ y) hy

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.preservesTangentOrientationAt_comp {A B C : Type*} [TopologicalSpace A]
    [ChartedSpace ThreeSpace A] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ A] [TopologicalSpace B] [ChartedSpace ThreeSpace B]
    [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ B] [TopologicalSpace C] [ChartedSpace ThreeSpace C] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ C]
    {oA : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection A} {oB : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection B}
    {oC : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection C} {f : A → B} {g : B → C} {y : A}
    (hf : MDifferentiableAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel f y) (hg : MDifferentiableAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel g (f y))
    (hbf : Function.Bijective (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel f y))
    (hbg : Function.Bijective (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel g (f y)))
    (hpf : DifferentialGeometry.Topology.Manifold.Background.PreservesTangentOrientationAt oA oB f y hbf)
    (hpg : DifferentialGeometry.Topology.Manifold.Background.PreservesTangentOrientationAt oB oC g (f y) hbg) :
    ∃ hb : Function.Bijective (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (g ∘ f) y),
      DifferentialGeometry.Topology.Manifold.Background.PreservesTangentOrientationAt oA oC (g ∘ f) y hb := by
  let df : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y →L[ℝ] TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (f y) := mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel f y
  let dg : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (f y) →L[ℝ] TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (g (f y)) := mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel g (f y)
  let ef : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y ≃ₗ[ℝ] TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (f y) :=
    LinearEquiv.ofBijective df.toLinearMap hbf
  let eg : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (f y) ≃ₗ[ℝ] TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (g (f y)) :=
    LinearEquiv.ofBijective dg.toLinearMap hbg
  have hcomp : mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (g ∘ f) y = dg.comp df := mfderiv_comp y hg hf
  have hb : Function.Bijective (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (g ∘ f) y) := hcomp.symm ▸ hbg.comp hbf
  change Orientation.map (Fin 3) ef (oA.orientation y) = oB.orientation (f y) at hpf
  change Orientation.map (Fin 3) eg (oB.orientation (f y)) = oC.orientation (g (f y)) at hpg
  have hp : Orientation.map (Fin 3) (ef.trans eg) (oA.orientation y) =
      oC.orientation (g (f y)) := by
    rw [← DifferentialGeometry.Topology.Orientation.VectorBundle.map_orientation_trans_between]
    exact (congrArg (Orientation.map (Fin 3) eg) hpf).trans hpg
  have he : LinearEquiv.ofBijective (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (g ∘ f) y).toLinearMap hb =
      ef.trans eg := LinearEquiv.ext fun v => DFunLike.congr_fun hcomp v
  refine ⟨hb, ?_⟩
  change Orientation.map (Fin 3)
    (LinearEquiv.ofBijective (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (g ∘ f) y).toLinearMap hb)
    (oA.orientation y) = oC.orientation (g (f y))
  exact (congrArg (fun e : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y ≃ₗ[ℝ] TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (g (f y)) =>
    Orientation.map (Fin 3) e (oA.orientation y)) he).trans hp

end Comparison

universe u v

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  DifferentialGeometry.Topology.uliftChartedSpace DifferentialGeometry.Topology.isManifold_ulift

variable {N : Type v} [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N]
  [T2Space N] {M : Type (max u v)} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
  {DN DM : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := N)}
  {S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} {eps kappa : ℝ} {x : N} {t : ℝ}

def WindowedModelWitness.ofLocalPull (W : WindowedModelWitness eps kappa S DN x t)
    (Φ : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞) (hΦ : Φ.source = univ) (ht : t ∈ DM.carrier)
    (hwin : Icc (t - (eps * S.scalar t x)⁻¹) t ⊆ DM.carrier)
    (hmetric : ∀ τ ∈ Icc (t - (eps * S.scalar t x)⁻¹) t, ∀ y (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y),
      (S.metric τ).inner y v w =
        (S'.metric τ).inner (Φ y) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Φ y v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Φ y w)) :
    WindowedModelWitness eps kappa S' DM (Φ x) t := by
  let _ : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 M := IsManifold.of_le (n := ∞) (by decide)
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  let P := W.model
  let Ψ : ULift.{u} P.M ≃ₘ⟮DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ P.M :=
    (DifferentialGeometry.Topology.uliftDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M).symm
  let P' := P.pullback Ψ
  let G : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (ULift.{u} P.M) M ∞ :=
    Ψ.toPartialDiffeomorph.trans (W.embedding.trans Φ)
  have hΦl : IsLocalDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ Φ := fun y =>
    Φ.isLocalDiffeomorphAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (by rw [hΦ]; exact mem_univ y)
  have hR : 0 ≤ (eps * S.scalar t x)⁻¹ := inv_nonneg.mpr (mul_pos W.eps_pos W.scalar_pos).le
  have htwin : t ∈ Icc (t - (eps * S.scalar t x)⁻¹) t := ⟨by linarith, le_rfl⟩
  have hsc : S'.scalar t (Φ x) = S.scalar t x := by
    have hmet : S.metric t = localPullMetric (S'.metric t) Φ hΦl :=
      SmoothRiemannianMetric.ext_inner fun y v w =>
        (hmetric t htwin y v w).trans (localPullMetric_inner _ _ _ y v w).symm
    change metricScalarAt (S'.metric t) (Φ x) = metricScalarAt (S.metric t) x
    rw [hmet, metricScalarAt_localPull]
  have hQ : 0 < S'.scalar t (Φ x) := hsc ▸ W.scalar_pos
  have hpara : ∀ s ∈ Icc (-modelDepth eps) 0,
      parabolicTime t (S.scalar t x) s ∈ Icc (t - (eps * S.scalar t x)⁻¹) t := by
    intro s hs
    have hQx := W.scalar_pos
    have h1 : -modelDepth eps / S.scalar t x ≤ s / S.scalar t x :=
      div_le_div_of_nonneg_right hs.1 hQx.le
    have h2 : s / S.scalar t x ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs.2 hQx.le
    have h3 : -modelDepth eps / S.scalar t x = -(eps * S.scalar t x)⁻¹ := by
      rw [modelDepth, mul_inv, neg_div, div_eq_mul_inv]
    refine ⟨?_, ?_⟩ <;> dsimp only [parabolicTime] <;> linarith
  have hballs : ∀ r, riemannianClosedBallOf (P'.S.metric 0) P'.basepoint r =
      Ψ ⁻¹' riemannianClosedBallOf (P.S.metric 0) P.basepoint r := fun r =>
    DifferentialGeometry.Geometry.Metric.riemannianClosedBallOf_pullbackMetricCross_symm (P.S.metric 0) Ψ P.basepoint r
  have hGsrc : ∀ y, y ∈ G.source ↔ Ψ y ∈ W.embedding.source := by
    exact (by
      intro y
      change (y ∈ univ ∧ Ψ y ∈ W.embedding.source ∧ W.embedding (Ψ y) ∈ Φ.source) ↔ _
      rw [hΦ]
      simp only [mem_univ, and_true, true_and])
  have hsmall : riemannianClosedBallOf (P.S.metric 0) P.basepoint (modelRadius eps) ⊆
      W.embedding.source :=
    (riemannianClosedBallOf_mono _ _ (by linarith)).trans W.buffered_ball
  have hanc : IsAncientKappaSolution kappa P' :=
    P.pullback_isAncientKappaSolution Ψ W.model_ancient
  have hcpt : IsCompact (riemannianClosedBallOf (P'.S.metric 0) P'.basepoint
      (modelRadius eps)) :=
    DifferentialGeometry.RiemannianMetricComplete.closedEBall_isCompact
      (⟨hanc.complete 0 (by simp)⟩ : RiemannianMetricComplete (P'.S.metric 0)) _ _
  have hGsub : riemannianClosedBallOf (P'.S.metric 0) P'.basepoint (modelRadius eps) ⊆
      G.source := by
    intro y hy
    rw [hballs] at hy
    exact (hGsrc y).2 (hsmall hy)
  let g' := rescaledMetric S' t (S'.scalar t (Φ x)) hQ
  have hcomp : MetricComparisonOn (fun s => P'.S.metric s) g' G
      (riemannianClosedBallOf (P'.S.metric 0) P'.basepoint (modelRadius eps))
      (Icc (-modelDepth eps) 0) (modelOrder eps) eps := by
    have hK := hcpt
    have hKG := hGsub
    rw [hballs] at hK hKG ⊢
    refine DifferentialGeometry.Geometry.Neck.MetricComparisonOn.transportLocalIsometry W.comparison Ψ g' G hK hKG ?_
    intro s hs y hy v w
    have hFd : MDifferentiableAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W.embedding (Ψ y) :=
      W.embedding.mdifferentiableAt (by decide) (hsmall hy)
    have hΨd : MDifferentiableAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Ψ y := (Ψ.contMDiff y).mdifferentiableAt (by decide)
    have hΦd : MDifferentiableAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Φ (W.embedding (Ψ y)) :=
      Φ.mdifferentiableAt (by decide) (by rw [hΦ]; exact mem_univ _)
    have hGd : mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel G y =
        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Φ (W.embedding (Ψ y))).comp
          ((mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W.embedding (Ψ y)).comp (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Ψ y)) := by
      rw [show (G : ULift.{u} P.M → M) = Φ ∘ (W.embedding ∘ Ψ) from by rfl,
        mfderiv_comp y hΦd (hFd.comp y hΨd), mfderiv_comp y hFd hΨd]
      rfl
    rw [hGd]
    simp only [g', rescaledMetric, scaleMetric_inner, hsc]
    rw [hmetric _ (hpara s hs)]
    exact (by rfl)
  have hbase : G P'.basepoint = Φ x := by
    exact (by
      change Φ (W.embedding (Ψ (Ψ.symm P.basepoint))) = Φ x
      rw [Diffeomorph.apply_symm_apply, W.base_map])
  exact
    { eps_pos := W.eps_pos
      eps_lt_one := W.eps_lt_one
      time_mem := ht
      scalar_pos := hQ
      window_mem := by rw [hsc]; exact hwin
      model := P'
      model_ancient := hanc
      model_scalar_base := by
        change (P.S.pullback Ψ).scalar 0 (Ψ.symm P.basepoint) = 1
        rw [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.pullback_scalar, Diffeomorph.apply_symm_apply]
        exact W.model_scalar_base
      embedding := G
      buffered_ball := by
        intro y hy
        rw [hballs] at hy
        exact (hGsrc y).2 (W.buffered_ball hy)
      base_map := hbase
      comparison := hcomp
      source_capture := by
        obtain ⟨eta, heta, hcapture⟩ := MetricComparisonOn.exists_source_capture_reserve
          (fun s => P'.S.metric s) g' G P'.basepoint
          (⟨neg_nonpos.mpr (inv_nonneg.mpr W.eps_pos.le), le_rfl⟩ :
            (0 : ℝ) ∈ Icc (-modelDepth eps) 0)
          W.eps_pos W.eps_lt_one hcomp hcpt hGsub
        intro z hz
        have hz' : z ∈ riemannianClosedBallOf (g' 0) (G P'.basepoint)
            (modelRadius eps - 1 + eta) := by
          rw [hbase]
          exact riemannianClosedBallOf_mono _ _ (by linarith) (interior_subset
            (riemannianBallOf_subset_interior_riemannianClosedBallOf _ _ _ hz))
        obtain ⟨w, hw, rfl⟩ := hcapture hz'
        exact ⟨w, hGsub hw, rfl⟩ }

theorem WindowedModelWitness.ofLocalPull_model (W : WindowedModelWitness eps kappa S DN x t)
    (Φ : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞) (hΦ : Φ.source = univ) (ht : t ∈ DM.carrier)
    (hwin : Icc (t - (eps * S.scalar t x)⁻¹) t ⊆ DM.carrier)
    (hmetric : ∀ τ ∈ Icc (t - (eps * S.scalar t x)⁻¹) t, ∀ y (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y),
      (S.metric τ).inner y v w =
        (S'.metric τ).inner (Φ y) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Φ y v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Φ y w)) :
    (W.ofLocalPull Φ hΦ ht hwin hmetric).model =
      W.model.pullback (DifferentialGeometry.Topology.uliftDiffeomorph.{v, u} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W.model.M).symm :=
  rfl

theorem WindowedModelWitness.ofLocalPull_embedding (W : WindowedModelWitness eps kappa S DN x t)
    (Φ : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞) (hΦ : Φ.source = univ) (ht : t ∈ DM.carrier)
    (hwin : Icc (t - (eps * S.scalar t x)⁻¹) t ⊆ DM.carrier)
    (hmetric : ∀ τ ∈ Icc (t - (eps * S.scalar t x)⁻¹) t, ∀ y (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y),
      (S.metric τ).inner y v w =
        (S'.metric τ).inner (Φ y) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Φ y v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Φ y w)) :
    (W.ofLocalPull Φ hΦ ht hwin hmetric).embedding =
      ((DifferentialGeometry.Topology.uliftDiffeomorph.{v, u} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel
        W.model.M).symm.toPartialDiffeomorph).trans (W.embedding.trans Φ) :=
  rfl

theorem OrientedWitness.ofLocalPull {oN : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection N}
    {o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M} (h : OrientedWitness S DN oN eps kappa x t)
    (Φ : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞) (hΦ : Φ.source = univ)
    (hor : ∀ y, ∃ hb : Function.Bijective (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Φ y),
      DifferentialGeometry.Topology.Manifold.Background.PreservesTangentOrientationAt oN o Φ y hb)
    (ht : t ∈ DM.carrier) (hwin : Icc (t - (eps * S.scalar t x)⁻¹) t ⊆ DM.carrier)
    (hmetric : ∀ τ ∈ Icc (t - (eps * S.scalar t x)⁻¹) t, ∀ y (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y),
      (S.metric τ).inner y v w =
        (S'.metric τ).inner (Φ y) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Φ y v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Φ y w)) :
    OrientedWitness S' DM o eps kappa (Φ x) t := by
  obtain ⟨W, oP, hoP⟩ := h
  let Ψ : ULift.{u} W.model.M ≃ₘ⟮DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ W.model.M :=
    (DifferentialGeometry.Topology.uliftDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W.model.M).symm
  let G : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (ULift.{u} W.model.M) M ∞ :=
    Ψ.toPartialDiffeomorph.trans (W.embedding.trans Φ)
  have hpres : ∀ y ∈ G.source,
      ∃ hb : Function.Bijective (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel G y),
        DifferentialGeometry.Topology.Manifold.Background.PreservesTangentOrientationAt (oP.pullback Ψ.isLocalDiffeomorph) o G y hb := by
    intro y hy
    have hy' : Ψ y ∈ W.embedding.source := by
      change y ∈ univ ∧ Ψ y ∈ W.embedding.source ∧ W.embedding (Ψ y) ∈ Φ.source at hy
      exact hy.2.1
    obtain ⟨hb₁, hp₁⟩ := oP.preservesTangentOrientationAt_pullback Ψ.isLocalDiffeomorph y
    obtain ⟨hb₂, hp₂⟩ := hoP (Ψ y) hy'
    obtain ⟨hb₃, hp₃⟩ := hor (W.embedding (Ψ y))
    have hΨd : MDifferentiableAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Ψ y := (Ψ.contMDiff y).mdifferentiableAt (by decide)
    have hFd : MDifferentiableAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W.embedding (Ψ y) :=
      W.embedding.mdifferentiableAt (by decide) hy'
    have hΦd : MDifferentiableAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Φ (W.embedding (Ψ y)) :=
      Φ.mdifferentiableAt (by decide) (by rw [hΦ]; exact mem_univ _)
    obtain ⟨hb₄, hp₄⟩ := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.preservesTangentOrientationAt_comp (A := ULift.{u} W.model.M) hΨd hFd
      hb₁ hb₂ hp₁ hp₂
    have hFΨd : MDifferentiableAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (W.embedding ∘ Ψ) y := hFd.comp y hΨd
    obtain ⟨hb₅, hp₅⟩ := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.preservesTangentOrientationAt_comp (A := ULift.{u} W.model.M)
      hFΨd hΦd hb₄ hb₃ hp₄ hp₃
    exact ⟨hb₅, hp₅⟩
  exact ⟨W.ofLocalPull Φ hΦ ht hwin hmetric, oP.pullback Ψ.isLocalDiffeomorph, hpres⟩

theorem OrientedWitness.ofLocalPull_of_pullback {o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M}
    (Φ : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞) (hΦ : Φ.source = univ)
    (hΦl : IsLocalDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ Φ) (h : OrientedWitness S DN (o.pullback hΦl) eps kappa x t)
    (ht : t ∈ DM.carrier) (hwin : Icc (t - (eps * S.scalar t x)⁻¹) t ⊆ DM.carrier)
    (hmetric : ∀ τ ∈ Icc (t - (eps * S.scalar t x)⁻¹) t,
      S.metric τ = localPullMetric (S'.metric τ) Φ hΦl) :
    OrientedWitness S' DM o eps kappa (Φ x) t :=
  h.ofLocalPull Φ hΦ (o.preservesTangentOrientationAt_pullback hΦl) ht hwin
    fun τ hτ y v w => by rw [hmetric τ hτ, localPullMetric_inner]

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
