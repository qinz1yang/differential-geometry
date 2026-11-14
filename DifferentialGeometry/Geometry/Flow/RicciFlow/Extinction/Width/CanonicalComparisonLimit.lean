module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.CanonicalClass
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.ComparisonLimit

@[expose] public section

noncomputable section

universe u

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [SimplyConnectedSpace M]
variable {N : Type u} [TopologicalSpace N] [ChartedSpace ThreeSpace N]
  [IsManifold ThreeModel ∞ N] [T2Space N] [CompactSpace N]
  [ConnectedSpace N] [SimplyConnectedSpace N]

omit [ConnectedSpace M] [ConnectedSpace N] in
private theorem positiveHomotopyClass_eq_of_integralHomologyMap (oM : TangentOrientationSection M)
    (oN : TangentOrientationSection N) (f : C(M, N)) (p : M)
    (hf : Topology.integralHomologyMap 3 f (Topology.ThreeManifold.fundamentalClass oM) = Topology.ThreeManifold.fundamentalClass oN) :
    Topology.basedHomotopyMap f p (Topology.ThreeManifold.positiveHomotopyClass oM p) = Topology.ThreeManifold.positiveHomotopyClass oN (f p) := by
  apply (Topology.ThreeManifold.rfs_homotopy_groups (f p)).2.injective
  rw [Topology.hurewiczThree_natural, Topology.ThreeManifold.positiveHomotopyClass_hurewicz, hf,
    Topology.ThreeManifold.positiveHomotopyClass_hurewicz]

private theorem positiveFreeLoopClass_natural_of_integralHomologyMap
    (oM : TangentOrientationSection M) (oN : TangentOrientationSection N) (f : C(M, N))
    (hf : Topology.integralHomologyMap 3 f (Topology.ThreeManifold.fundamentalClass oM) = Topology.ThreeManifold.fundamentalClass oN) :
    FreeHomotopyClass.map (loopPostcompose f) (Topology.positiveFreeLoopClass oM) =
      Topology.positiveFreeLoopClass oN := by
  let q₀ : M := Classical.choice (inferInstance : Nonempty M)
  have hstep : Topology.basedHomotopyMap (loopPostcompose f) (constantLoops q₀)
      (Topology.positiveBasedLoopClass oM q₀) = Topology.positiveBasedLoopClass oN (f q₀) := by
    unfold Topology.positiveBasedLoopClass
    rw [Topology.freeLoopAdjunction_natural f (Topology.ThreeManifold.positiveHomotopyClass oM q₀),
      positiveHomotopyClass_eq_of_integralHomologyMap oM oN f q₀ hf]
  rw [Topology.positiveFreeLoopClass_eq oM q₀, Topology.positiveFreeLoopClass_eq oN (f q₀),
    Topology.forgetBasedSphere_natural f (constantLoops q₀)
      (Topology.positiveBasedLoopClass oM q₀), hstep]
  simp only [loopPostcompose_constantLoops]

theorem positiveFreeContractibleClass_natural_of_integralHomologyMap
    (oM : TangentOrientationSection M) (oN : TangentOrientationSection N) (f : C(M, N))
    (hf : Topology.integralHomologyMap 3 f (Topology.ThreeManifold.fundamentalClass oM) = Topology.ThreeManifold.fundamentalClass oN) :
    FreeHomotopyClass.map (contractibleLoopPostcompose f) (Topology.positiveFreeContractibleClass oM) =
      Topology.positiveFreeContractibleClass oN := by
  unfold Topology.positiveFreeContractibleClass
  rw [← FreeHomotopyClass.map_comp]
  have hcomp : (contractibleLoopPostcompose f).comp (Topology.toContractibleLoops (M := M)) =
      (Topology.toContractibleLoops (M := N)).comp (loopPostcompose f) := rfl
  rw [hcomp, FreeHomotopyClass.map_comp,
    positiveFreeLoopClass_natural_of_integralHomologyMap oM oN f hf]

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.Extinction.Width

open Surgery.Topology

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [SimplyConnectedSpace M]
variable {N : Type u} [TopologicalSpace N] [ChartedSpace ThreeSpace N]
  [IsManifold ThreeModel ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [SimplyConnectedSpace N]

theorem canonicalWidth_le_liminf_of_integralHomologyMap
    (g : ℝ → SmoothRiemannianMetric ThreeModel M) (h : SmoothRiemannianMetric ThreeModel N)
    (oM : TangentOrientationSection M) (oN : TangentOrientationSection N) (f : C(M, N))
    (hdegree : Topology.integralHomologyMap 3 f (Topology.ThreeManifold.fundamentalClass oM) = Topology.ThreeManifold.fundamentalClass oN)
    {t : ℝ} (ell : ℝ → ℝ) (hell : Tendsto ell (𝓝[<] t) (𝓝 1))
    (hlip : ∀ᶠ s in 𝓝[<] t, 0 ≤ ell s ∧ ∀ x y,
      riemannianEDistOf h (f x) (f y) ≤
        ENNReal.ofReal (ell s) * riemannianEDistOf (g s) x y) :
    ENNReal.ofReal (canonicalWidth h oN) ≤
      liminf (fun s => ENNReal.ofReal (canonicalWidth (g s) oM)) (𝓝[<] t) :=
  classWidth_le_liminf_of_lipschitzComparison g h
    (Topology.positiveFreeContractibleClass oM) (Topology.positiveFreeContractibleClass oN)
    (fun _ => f) ell hell
    (Eventually.of_forall fun _ =>
      positiveFreeContractibleClass_natural_of_integralHomologyMap oM oN f hdegree)
    hlip

end DifferentialGeometry.RicciFlow.Extinction.Width
