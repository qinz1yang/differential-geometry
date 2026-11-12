module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import DifferentialGeometry.Geometry.Neck.CapRegionStructure
public import DifferentialGeometry.Geometry.Neck.PositiveComponent
public import DifferentialGeometry.Topology.Manifold.InverseFunction
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Globalization
public import DifferentialGeometry.Topology.PuncturedConnected
public import DifferentialGeometry.Topology.ThreeManifold.AntipodalPresentation
public import DifferentialGeometry.Topology.ThreeManifold.PoincareStandard
public import DifferentialGeometry.Topology.ThreeManifold.StandardSphere
public import DifferentialGeometry.Topology.ThreeManifold.ProjectiveCapCylinder
public import DifferentialGeometry.Topology.ThreeManifold.ProjectiveCapGluing
public import DifferentialGeometry.Topology.ThreeManifold.TwoBallCover

@[expose] public section

noncomputable section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]

theorem capCore_isConnected_image_closedBall
    (F : PartialDiffeomorph ThreeSpaceModel ThreeSpaceModel ThreeSpace M ∞)
    (h : Metric.closedBall (0 : ThreeSpace) 1 ⊆ F.source) :
    IsConnected (F '' Metric.closedBall (0 : ThreeSpace) 1) :=
  ((convex_closedBall (0 : ThreeSpace) 1).isConnected ⟨0, by simp⟩).image (F : ThreeSpace → M)
    (F.contMDiffOn_toFun.continuousOn.mono h)

theorem CapCore.isConnected_carrier {K : Set M} (cap : CapCore K) : IsConnected K := by
  cases cap with
  | ball F h hK =>
    rw [← hK]
    exact capCore_isConnected_image_closedBall F h
  | projective Z pr b hb F hF hK =>
    let _ : ConnectedSpace (Sphere 3) := isConnected_iff_connectedSpace.mp
      (isConnected_sphere (E := EuclideanSpace ℝ (Fin 4))
        (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 zero_le_one)
    let _ : ConnectedSpace Z := pr.onto.connectedSpace pr.smooth.continuous
    let _ : LocallyPathConnectedSpace Z := ChartedSpace.locallyPathConnectedSpace ThreeSpace Z
    have hb1 : Metric.closedBall (0 : ThreeSpace) 1 ⊆ b.source :=
      (_root_.Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2)).trans hb
    have hconn := DifferentialGeometry.Topology.isPathConnected_compl_image_ball
      b.toOpenPartialHomeomorph
        (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace])) hb1
    rw [← hK]
    exact hconn.isConnected.image F (F.contMDiffOn_toFun.continuousOn.mono hF)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]

section

variable [IsManifold ThreeSpaceModel ∞ M] [T2Space M]

private theorem isLocalDiffeomorph_quotient_of_projectivePresentation
    {Z : Type*} [TopologicalSpace Z] [ChartedSpace ThreeSpace Z]
    [IsManifold ThreeSpaceModel ∞ Z] (pr : ProjectivePresentation Z) :
    IsLocalDiffeomorph (𝓡 3) ThreeSpaceModel ∞ pr.quotient := by
  intro x
  apply DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
    isOpen_univ (mem_univ x) pr.smooth.contMDiffOn
  exact ⟨(LinearEquiv.ofBijective (mfderiv (𝓡 3) ThreeSpaceModel pr.quotient x).toLinearMap
    (pr.local_diffeo x)).toContinuousLinearEquiv, rfl⟩

theorem nonempty_positiveComponent_of_ball_cap_cover
    {K : Set M} (B : PartialDiffeomorph ThreeSpaceModel ThreeSpaceModel ThreeSpace M ∞)
    (hB : Metric.closedBall (0 : ThreeSpace) 1 ⊆ B.source)
    (cap : CapCore K)
    (hcover : B '' Metric.closedBall (0 : ThreeSpace) 1 ∪ K = univ) :
    Nonempty (PositiveComponent (univ : Set M)) := by
  have hBK : IsConnected (B '' Metric.closedBall (0 : ThreeSpace) 1) :=
    capCore_isConnected_image_closedBall B hB
  have hK := cap.isConnected_carrier
  have hclosedK : IsClosed K := cap.isCompact_carrier.isClosed
  have hmeet : (B '' Metric.closedBall (0 : ThreeSpace) 1 ∩ K).Nonempty := by
    by_contra hn
    have hdisj : Disjoint (B '' Metric.closedBall (0 : ThreeSpace) 1) K :=
      Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hn)
    have heq : (B '' Metric.closedBall (0 : ThreeSpace) 1)ᶜ = K := by
      ext x
      constructor
      · intro hx
        have hh : x ∈ B '' Metric.closedBall (0 : ThreeSpace) 1 ∪ K := hcover.symm ▸ Set.mem_univ x
        exact hh.resolve_left hx
      · intro hx hxb
        exact Set.disjoint_left.mp hdisj hxb hx
    have hopen : IsOpen (B '' Metric.closedBall (0 : ThreeSpace) 1) := by
      rw [← isClosed_compl_iff, heq]
      exact hclosedK
    have hclosed : IsClosed (B '' Metric.closedBall (0 : ThreeSpace) 1) :=
      ((isCompact_closedBall (0 : ThreeSpace) 1).image_of_continuousOn
        (B.contMDiffOn_toFun.continuousOn.mono hB)).isClosed
    have hfront : frontier (B '' Metric.closedBall (0 : ThreeSpace) 1) = ∅ :=
      IsClopen.frontier_eq ⟨hclosed, hopen⟩
    have he := B.image_frontier_of_isCompact (isCompact_closedBall (0 : ThreeSpace) 1) hB
    rw [frontier_closedBall _ one_ne_zero, hfront] at he
    have hz : (EuclideanSpace.single 0 1 : ThreeSpace) ∈ Metric.sphere 0 1 := by simp
    have hmem := Set.mem_image_of_mem B hz
    rw [he] at hmem
    exact hmem
  let _ : PreconnectedSpace M := ⟨hcover ▸ (hBK.union hmeet hK).isPreconnected⟩
  cases cap with
  | ball A hA hK =>
    obtain ⟨e, _⟩ :=
      DifferentialGeometry.Topology.Manifold.exists_sphere_diffeomorph_of_ball_chart_cover
        A B hA hB (hK.symm ▸ hcover)
    exact ⟨positiveComponentOfDiffeomorphSphereThree e.symm⟩
  | projective Z pr b hb F hF hK =>
    have hb1 : Metric.closedBall (0 : ThreeSpace) 1 ⊆ b.source :=
      (_root_.Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2)).trans hb
    rcases DifferentialGeometry.Topology.ThreeManifold.exists_sphere_or_projective_diffeomorph_of_cap_cover
      pr.quotient (isLocalDiffeomorph_quotient_of_projectivePresentation pr) pr.onto pr.fibers b F B hb1 hF hB
      (hK.symm ▸ hcover) with ⟨e, _⟩ | ⟨e, _⟩
    · exact ⟨positiveComponentOfDiffeomorphSphereThree e.symm⟩
    · exact ⟨positiveComponentOfDiffeomorphProjective Z pr e.symm⟩

end

theorem isPoincareStandard_of_positiveComponent
    (W : PositiveComponent (univ : Set M)) : isPoincareStandard M := by
  cases W with
  | sphere F hs ht =>
    let e := Perelman.KappaSolutions.globalDiffeomorphOfUniv F hs ht
    exact isPoincareStandard_of_diffeomorph
      (e.symm.trans standardThreeSphereLiftDiffeomorph) isPoincareStandard_sphere
  | projective Z pr F hs ht =>
    let e := Perelman.KappaSolutions.globalDiffeomorphOfUniv F hs ht
    exact isPoincareStandard_of_diffeomorph e.symm
      (isPoincareStandard_of_antipodal_presentation
        pr.quotient (isLocalDiffeomorph_quotient_of_projectivePresentation pr) pr.onto pr.fibers)

variable [IsManifold ThreeSpaceModel ∞ M] [T2Space M]

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeSpaceModel ∞ M] [T2Space M]

private theorem isPoincareStandard_of_ball_cap_cover_generic
    {K : Set M} (B : PartialDiffeomorph ThreeSpaceModel ThreeSpaceModel ThreeSpace M ∞)
    (hB : Metric.closedBall (0 : ThreeSpace) 1 ⊆ B.source)
    (cap : CapCore K)
    (hcover : B '' Metric.closedBall (0 : ThreeSpace) 1 ∪ K = univ) :
    isPoincareStandard M := by
  obtain ⟨W⟩ := nonempty_positiveComponent_of_ball_cap_cover B hB cap hcover
  exact isPoincareStandard_of_positiveComponent W

theorem isPoincareStandard_of_capCore_cover
    {K L : Set M} (capK : CapCore K) (capL : CapCore L)
    (hinter : L ∩ K = frontier K)
    (hcover : K ∪ L = univ) : isPoincareStandard M := by
  have hfrontier : frontier L = frontier K := by
    have hL : L = (interior K)ᶜ := by
      ext x
      constructor
      · intro hx hxint
        have hxf : x ∈ frontier K := hinter ▸ ⟨hx, interior_subset hxint⟩
        exact (mem_interior_iff_notMem_frontier (interior_subset hxint)).mp hxint hxf
      · intro hx
        have hxu : x ∈ K ∪ L := hcover.symm ▸ mem_univ x
        rcases hxu with hxK | hxL
        · have hxf : x ∈ frontier K := (mem_frontier_iff_notMem_interior hxK).mpr hx
          exact ((hinter.symm ▸ hxf : x ∈ L ∩ K)).1
        · exact hxL
    rw [hL, frontier_compl, frontier, capK.closure_interior_carrier, interior_interior,
      capK.isCompact_carrier.isClosed.frontier_eq]
  cases capK with
  | ball B hB hK =>
    exact isPoincareStandard_of_ball_cap_cover_generic B hB capL (hK.symm ▸ hcover)
  | projective Z₀ pr₀ b₀ hb₀ F₀ hF₀ hK =>
    cases capL with
    | ball B hB hL =>
      have cap : CapCore K := CapCore.projective Z₀ pr₀ b₀ hb₀ F₀ hF₀ hK
      apply isPoincareStandard_of_ball_cap_cover_generic B hB cap
      rw [hL, union_comm]
      exact hcover
    | projective Z₁ pr₁ b₁ hb₁ F₁ hF₁ hL =>
      apply isPoincareStandard_of_projective_ball_complement_cover
        pr₀.quotient pr₁.quotient (isLocalDiffeomorph_quotient_of_projectivePresentation pr₀) (isLocalDiffeomorph_quotient_of_projectivePresentation pr₁)
        pr₀.onto pr₁.onto pr₀.fibers pr₁.fibers b₀ b₁ hb₀ hb₁ F₀ F₁ hF₀ hF₁
      · rwa [hK, hL]
      · rwa [hK, hL]
      · rwa [hK, hL]

end DifferentialGeometry.Topology.ThreeManifold
