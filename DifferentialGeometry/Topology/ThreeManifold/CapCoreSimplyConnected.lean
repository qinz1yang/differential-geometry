module

public import Mathlib.Topology.Homeomorph.Quotient
public import DifferentialGeometry.Geometry.Neck.CapRegionStructure
public import DifferentialGeometry.Geometry.Neck.ScalarSeparation
public import DifferentialGeometry.Topology.Manifold.InverseFunction
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph
public import DifferentialGeometry.Topology.Manifold.SphereBoundarySimplyConnected
public import DifferentialGeometry.Topology.ProjectiveSpace.Manifold
public import DifferentialGeometry.Topology.VanKampen.BallChartEmbeddedCellCollar

@[expose] public section

noncomputable section

open Set Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Topology

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace ThreeSpace Z] [IsManifold ThreeSpaceModel ∞ Z]

private theorem _root_.DifferentialGeometry.Geometry.Neck.ProjectivePresentation.nonempty_realProjectiveThree_homeomorph
    (pr : ProjectivePresentation Z) : Nonempty (RealProjectiveThreeSpace ≃ₜ Z) := by
  have hloc : IsLocalDiffeomorph (𝓡 3) ThreeSpaceModel ∞ pr.quotient := by
    intro x
    apply DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
      isOpen_univ (mem_univ x) pr.smooth.contMDiffOn
    exact ⟨(LinearEquiv.ofBijective (mfderiv (𝓡 3) ThreeSpaceModel pr.quotient x).toLinearMap
      (pr.local_diffeo x)).toContinuousLinearEquiv, rfl⟩
  let f : C(Sphere 3, Z) := ⟨pr.quotient, pr.smooth.continuous⟩
  let q : C(Sphere 3, RealProjectiveThreeSpace) :=
    ⟨realProjectiveSpaceQuotientMap,
      (realProjectiveSpaceQuotientMap_isLocalDiffeomorph (n := 3)).contMDiff.continuous⟩
  have hq : IsQuotientMap q :=
    (realProjectiveSpaceQuotientMap_isLocalDiffeomorph (n := 3)).isOpenMap.isQuotientMap
      q.continuous realProjectiveSpaceQuotientMap_surjective
  have hf : IsQuotientMap f := hloc.isOpenMap.isQuotientMap f.continuous pr.onto
  have hker (x y : Sphere 3) : Setoid.ker q x y ↔ Setoid.ker f x y :=
    (realProjectiveSpaceQuotientMap_eq_iff (x := x) (y := y)).trans (pr.fibers x y).symm
  exact ⟨(hq.homeomorph.symm.trans (Homeomorph.Quotient.congrRight hker)).trans hf.homeomorph⟩

theorem _root_.DifferentialGeometry.Geometry.Neck.ProjectivePresentation.not_simplyConnectedSpace_ball_complement
    (pr : ProjectivePresentation Z)
    (ball : PartialDiffeomorph ThreeSpaceModel ThreeSpaceModel ThreeSpace Z ∞)
    (hball : Metric.closedBall (0 : ThreeSpace) 2 ⊆ ball.source) :
    ¬ SimplyConnectedSpace ((ball '' Metric.ball (0 : ThreeSpace) 1)ᶜ : Set Z) := by
  intro h
  obtain ⟨d⟩ := ProjectivePresentation.nonempty_realProjectiveThree_homeomorph pr
  let _ : T2Space Z := d.t2Space
  let c : BallChart 3 ThreeSpaceModel Z := ⟨ball, hball⟩
  let _ : SimplyConnectedSpace Z := c.simplyConnectedSpace_iff_punctured.mpr h
  let _ : SimplyConnectedSpace RealProjectiveThreeSpace := d.toHomotopyEquiv.simplyConnectedSpace
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  exact not_simplyConnectedSpace_realProjectiveSpace (E := EuclideanSpace ℝ (Fin 4))
    (n := 3) (by decide) inferInstance

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

private theorem nonempty_capCore_preimage_opens {N : Type*} [TopologicalSpace N]
    [ChartedSpace ThreeSpace N] {X : Set N} (cap : CapCore X)
    (O : TopologicalSpace.Opens N) (hXO : X ⊆ O) :
    Nonempty (CapCore (Subtype.val ⁻¹' X : Set O)) := by
  obtain ⟨x, hx⟩ := cap.nonempty_carrier
  let inc := DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := ThreeSpaceModel) O
    ⟨⟨x, hXO hx⟩⟩
  have hinc_target : inc.target = (O : Set N) :=
    O.openPartialHomeomorphSubtypeCoe_target _
  have himage : inc.symm '' X = (Subtype.val ⁻¹' X : Set O) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      change inc (inc.symm z) ∈ X
      have ht : z ∈ inc.target := hinc_target.symm ▸ hXO hz
      exact (inc.right_inv' ht).symm ▸ hz
    · intro hy
      exact ⟨y.val, hy, inc.left_inv' (mem_univ y)⟩
  rw [← himage]
  apply cap.image_of_partialDiffeomorph inc.symm
  intro y hy
  change y ∈ inc.target
  exact hinc_target.symm ▸ hXO hy

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace ThreeSpace M] [IsManifold ThreeSpaceModel ∞ M]

theorem exists_ball_of_simplyConnected_capCore [SimplyConnectedSpace M] {K : Set M}
    (cap : CapCore K) :
    ∃ F : PartialDiffeomorph ThreeSpaceModel ThreeSpaceModel ThreeSpace M ∞,
      Metric.closedBall (0 : ThreeSpace) 1 ⊆ F.source ∧
      F '' Metric.closedBall (0 : ThreeSpace) 1 = K := by
  cases cap with
  | ball F hF hK => exact ⟨F, hF, hK⟩
  | projective Z pr b hb F hF hK =>
    have hb1 : Metric.closedBall (0 : ThreeSpace) 1 ⊆ b.source :=
      (_root_.Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2)).trans hb
    exact ((DifferentialGeometry.Geometry.Neck.ProjectivePresentation.not_simplyConnectedSpace_ball_complement pr) b hb
      (DifferentialGeometry.Topology.Manifold.simplyConnectedSpace_ball_complement_of_closed_image
        b F hb1 hF
        (CapCore.isCompact_carrier (CapCore.projective Z pr b hb F hF rfl)).isClosed)).elim

end DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace ThreeSpace M] [IsManifold ThreeSpaceModel ∞ M]

theorem _root_.DifferentialGeometry.Geometry.Neck.CapCore.exists_ball_of_componentwiseSimplyConnected
    (hsc : ∀ x : M, SimplyConnectedSpace (connectedComponent x))
    {K : Set M} (cap : CapCore K) :
    ∃ F : PartialDiffeomorph ThreeSpaceModel ThreeSpaceModel ThreeSpace M ∞,
      Metric.closedBall (0 : ThreeSpace) 1 ⊆ F.source ∧
      F '' Metric.closedBall (0 : ThreeSpace) 1 = K := by
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace ThreeSpace M
  obtain ⟨x, hx⟩ := cap.nonempty_carrier
  let U : TopologicalSpace.Opens M := ⟨connectedComponent x, isOpen_connectedComponent⟩
  let : SimplyConnectedSpace U := hsc x
  have hKU : K ⊆ (U : Set M) :=
    cap.isConnected_carrier.isPreconnected.subset_connectedComponent hx
  obtain ⟨capU⟩ := DifferentialGeometry.Topology.ThreeManifold.nonempty_capCore_preimage_opens
    cap U hKU
  obtain ⟨F, hF, hFK⟩ :=
    DifferentialGeometry.Topology.ThreeManifold.exists_ball_of_simplyConnected_capCore capU
  let inc := DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := ThreeSpaceModel) U
    ⟨⟨x, hKU hx⟩⟩
  refine ⟨F.trans inc, (fun z hz => ⟨hF hz, mem_univ _⟩), ?_⟩
  change (inc ∘ F) '' Metric.closedBall (0 : ThreeSpace) 1 = K
  calc
    (inc ∘ F) '' Metric.closedBall (0 : ThreeSpace) 1 =
        inc '' (F '' Metric.closedBall (0 : ThreeSpace) 1) := by rw [Function.comp_def, image_image]
    _ = inc '' (Subtype.val ⁻¹' K : Set U) := by rw [hFK]
    _ = K := ?_
  change Subtype.val '' (Subtype.val ⁻¹' K : Set U) = K
  apply Subset.antisymm
  · rintro y ⟨z, hz, rfl⟩
    exact hz
  · intro y hy
    exact ⟨⟨y, hKU hy⟩, hy, rfl⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
