module

public import DifferentialGeometry.Topology.ThreeManifold.Surgery.TubeSystemDeformationRetract
public import DifferentialGeometry.Topology.FundamentalGroup.Sphere
public import DifferentialGeometry.Topology.VanKampen.HomotopyRetract

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Topology Manifold
open scoped Manifold ContDiff ContinuousMap unitInterval

namespace DifferentialGeometry.Topology.ThreeManifold.TubeSystem



section Retraction

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] (T : TubeSystem M)

def coreInclusion : C(↥T.core, ↥T.puncturedCore) where
  toFun x := ⟨x.1, T.core_subset_puncturedCore x.2⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

def coreRetraction
    (hsm : ∀ a : T.Index, IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (T.tube a)) :
    C(↥T.puncturedCore, ↥T.core) where
  toFun u := ⟨T.coreFun ((1 : I), (u : M)),
    T.coreFun_mem_core (p := ((1 : I), (u : M))) u.2⟩
  continuous_toFun := by
    have hpair : Continuous fun u : ↥T.puncturedCore => ((1 : I), u) :=
      (continuous_const : Continuous fun _ : ↥T.puncturedCore => (1 : I)).prodMk
        (continuous_id : Continuous fun u : ↥T.puncturedCore => u)
    have hmain : Continuous fun u : ↥T.puncturedCore => T.coreFun ((1 : I), (u : M)) :=
      Continuous.comp
        (g := fun p : I × ↥T.puncturedCore => T.coreFun (p.1, (p.2 : M)))
        (f := fun u : ↥T.puncturedCore => ((1 : I), u))
        (T.continuous_coreFun hsm) hpair
    exact hmain.subtype_mk _

omit [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] in
theorem coreRetraction_comp_coreInclusion
    (hsm : ∀ a : T.Index, IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (T.tube a)) :
    (coreRetraction T hsm).comp (coreInclusion T) = ContinuousMap.id ↥T.core := by
  ext x
  simpa [ContinuousMap.comp_apply, coreRetraction, coreInclusion]
    using T.coreFun_eq_self_of_mem_core x.2 1

def coreHomotopy
    (hsm : ∀ a : T.Index, IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (T.tube a)) :
    ContinuousMap.Homotopy (ContinuousMap.id ↥T.puncturedCore)
      ((coreInclusion T).comp (coreRetraction T hsm)) where
  toFun p := ⟨T.coreFun (p.1, (p.2 : M)), T.coreFun_mem_puncturedCore p.2.2⟩
  continuous_toFun := (T.continuous_coreFun hsm).subtype_mk _
  map_zero_left u := Subtype.ext (T.coreFun_zero ((0 : I), (u : M)))
  map_one_left u := by
    apply Subtype.ext
    simp [ContinuousMap.comp_apply, coreRetraction, coreInclusion]

omit [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] in
theorem coreInclusion_comp_coreRetraction_homotopic_id
    (hsm : ∀ a : T.Index, IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (T.tube a)) :
    ((coreInclusion T).comp (coreRetraction T hsm)).Homotopic
      (ContinuousMap.id ↥T.puncturedCore) :=
  ⟨(coreHomotopy T hsm).symm⟩

noncomputable def puncturedCoreHomotopyEquivCore
    (hsm : ∀ a : T.Index, IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (T.tube a)) :
    ↥T.puncturedCore ≃ₕ ↥T.core :=
  (Topology.VanKampen.homotopyEquivOfRetraction (coreInclusion T) (coreRetraction T hsm)
    (coreRetraction_comp_coreInclusion T hsm)
    (coreInclusion_comp_coreRetraction_homotopic_id T hsm)).symm

omit [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] in
theorem simplyConnectedSpace_puncturedCore_iff_core
    (hsm : ∀ a : T.Index, IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (T.tube a)) :
    SimplyConnectedSpace ↥T.puncturedCore ↔ SimplyConnectedSpace ↥T.core :=
  (puncturedCoreHomotopyEquivCore T hsm).simplyConnectedSpace_iff

end Retraction

section CoreFun

variable {M : Type*} [TopologicalSpace M] (T : TubeSystem M)

def tubeComponent (a : T.Index) : ConnectedComponents M :=
  ConnectedComponents.mk (T.tube a (DifferentialGeometry.Topology.sphereTwoNorth, ⟨0, by norm_num⟩))

theorem mk_tube_eq_tubeComponent (a : T.Index) (z : TubeDomain) :
    ConnectedComponents.mk (T.tube a z) = T.tubeComponent a := by
  let : ConnectedSpace (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) :=
    inferInstanceAs (ConnectedSpace DifferentialGeometry.Topology.SphereTwo)
  let : ConnectedSpace (Icc (-2 : ℝ) 2) :=
    isConnected_iff_connectedSpace.mp (isConnected_Icc (by norm_num))
  change ConnectedComponents.mk (T.tube a z) =
    ConnectedComponents.mk (T.tube a (DifferentialGeometry.Topology.sphereTwoNorth, ⟨0, by norm_num⟩))
  apply ConnectedComponents.coe_eq_coe'.mpr
  exact (isPreconnected_range (T.tube a).continuous).subset_connectedComponent
    (Set.mem_range_self (DifferentialGeometry.Topology.sphereTwoNorth, ⟨0, by norm_num⟩)) (Set.mem_range_self z)

theorem tubeComponent_eq_of_mem_range (p : ConnectedComponents M) {a : T.Index}
    {x : M} (hx : ConnectedComponents.mk x = p) (ha : x ∈ Set.range (T.tube a)) :
    T.tubeComponent a = p := by
  obtain ⟨z, rfl⟩ := ha
  exact (T.mk_tube_eq_tubeComponent a z).symm.trans hx

theorem mk_coreFun (s : I) (x : M) :
    ConnectedComponents.mk (T.coreFun (s, x)) = ConnectedComponents.mk x := by
  classical
  by_cases hx : ∃ a, x ∈ T.removedBand a
  · obtain ⟨a, ha⟩ := hx
    rw [T.coreFun_eq_of_mem_removedBand (p := (s, x)) ha]
    exact (T.mk_tube_eq_tubeComponent a _).trans
      (T.tubeComponent_eq_of_mem_range (ConnectedComponents.mk x) rfl
        (Set.image_subset_range (T.tube a) _ ha))
  · rw [T.coreFun_eq_self_of_not_mem (p := (s, x)) (fun a ha => hx ⟨a, ha⟩)]

end CoreFun

section Boundary

variable {M : Type*} [TopologicalSpace M] (T : TubeSystem M)

theorem boundary_not_mem {O : Set M} (hO : IsOpen O) (hOc : O ⊆ T.core) (a : T.Index)
    (u : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) (c : ℝ) (hc : c = 1 ∨ c = -1) (hc2 : c ∈ Icc (-2 : ℝ) 2) :
    T.tube a (u, ⟨c, hc2⟩) ∉ O := by
  intro hw
  let g : ℝ → TubeDomain := fun s =>
    (u, ⟨max (-2) (min 2 s), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩)
  have hcont : Continuous fun s => T.tube a (g s) := by
    refine (T.tube a).continuous.comp (continuous_const.prodMk (Continuous.subtype_mk ?_ _))
    exact continuous_const.max (continuous_const.min continuous_id)
  have hg : g c = (u, ⟨c, hc2⟩) := by
    have : max (-2 : ℝ) (min 2 c) = c := by rcases hc with rfl | rfl <;> norm_num
    simp only [g, this]
  have hmem : (fun s => T.tube a (g s)) ⁻¹' O ∈ nhds c := by
    apply hcont.continuousAt.preimage_mem_nhds
    show O ∈ nhds (T.tube a (g c))
    rw [hg]
    exact hO.mem_nhds hw
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
  set m : ℝ := min ε 1 with hm
  have hm0 : 0 < m := lt_min hε one_pos
  have hm1 : m ≤ 1 := min_le_right _ _
  have hmε : m ≤ ε := min_le_left _ _
  set s : ℝ := c - c * m / 2 with hs
  have hdist : s ∈ Metric.ball c ε := by
    rw [Metric.mem_ball, Real.dist_eq, hs]
    have : c - c * m / 2 - c = -(c * m / 2) := by ring
    rw [this, abs_neg, abs_div, abs_mul]
    rcases hc with rfl | rfl <;> simp [abs_of_pos hm0] <;> linarith
  have hsO := hball hdist
  have hs1 : -1 < s ∧ s < 1 := by
    rcases hc with rfl | rfl <;> simp only [hs] <;> constructor <;> linarith
  have hgs : (g s).2.1 = s := by
    change max (-2 : ℝ) (min 2 s) = s
    rw [min_eq_right (by linarith [hs1.2]), max_eq_right (by linarith [hs1.1])]
  have hband : T.tube a (g s) ∈ T.removedBand a :=
    ⟨g s, by change -1 < (g s).2.1 ∧ (g s).2.1 < 1; rw [hgs]; exact hs1, rfl⟩
  exact hOc hsO (mem_iUnion.mpr ⟨a, hband⟩)

theorem coreFun_one_not_mem {O : Set M} (hO : IsOpen O) (hOc : O ⊆ T.core) {y : M}
    (hy : y ∈ T.puncturedCore) (hyO : y ∉ O) : T.coreFun ((1 : I), y) ∉ O := by
  classical
  by_cases h : ∃ a, y ∈ T.removedBand a
  · obtain ⟨a, z, hz, rfl⟩ := h
    have hz0 : z.2.1 ≠ 0 := by
      intro h0
      exact hy (mem_iUnion.mpr ⟨a, ⟨z, h0, rfl⟩⟩)
    rw [T.coreFun_eq_of_mem_removedBand (p := ((1 : I), T.tube a z)) ⟨z, hz, rfl⟩,
      T.tubeCoord_eq_of_eq_tube (x := T.tube a z) (mem_range_self z) rfl]
    have hc : shrinkTime 1 z.2.1 = 1 ∨ shrinkTime 1 z.2.1 = -1 := by
      rcases lt_or_gt_of_ne hz0 with hneg | hpos
      · right
        rw [shrinkTime_of_nonpos (not_lt.mpr hneg.le)]
        have : min z.2.1 ((1 - (1 : ℝ)) * z.2.1 - 1) = -1 := by
          rw [show (1 - (1 : ℝ)) * z.2.1 - 1 = -1 by ring]
          exact min_eq_right (by linarith [hz.1])
        exact this
      · left
        rw [shrinkTime_of_pos hpos]
        rw [show (1 - (1 : ℝ)) * z.2.1 + 1 = 1 by ring]
        exact max_eq_right (by linarith [hz.2])
    exact boundary_not_mem T hO hOc a z.1 _ hc _
  · rw [T.coreFun_eq_self_of_not_mem (p := ((1 : I), y)) fun a ha => h ⟨a, ha⟩]
    exact hyO

end Boundary

section EmptyIndex

variable {M : Type*} [TopologicalSpace M] (T : TubeSystem M)

noncomputable def puncturedCoreHomeomorphOfIsEmpty [IsEmpty T.Index] : ↥T.puncturedCore ≃ₜ M where
  toFun x := x.1
  invFun x := ⟨x, by rw [puncturedCore_eq_univ_of_isEmpty T]; trivial⟩
  left_inv x := Subtype.ext rfl
  right_inv x := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk fun x => by
    rw [puncturedCore_eq_univ_of_isEmpty T]
    trivial

theorem simplyConnectedSpace_puncturedCore_iff_of_isEmpty [IsEmpty T.Index] :
    SimplyConnectedSpace ↥T.puncturedCore ↔ SimplyConnectedSpace M :=
  (puncturedCoreHomeomorphOfIsEmpty T).toHomotopyEquiv.simplyConnectedSpace_iff

end EmptyIndex



end DifferentialGeometry.Topology.ThreeManifold.TubeSystem
