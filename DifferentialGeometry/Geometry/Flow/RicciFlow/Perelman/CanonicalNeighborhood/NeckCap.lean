module

public import DifferentialGeometry.Geometry.Comparison.Soul.SbrBusemannData
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckCompactSides
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckDiameter
public import DifferentialGeometry.Geometry.Neck.CompactDomain
public import DifferentialGeometry.Topology.SphereSeparation.BicollarSliceEmbedding
public import DifferentialGeometry.Topology.SphereSeparation.SchoenfliesSides
public import DifferentialGeometry.Topology.ThreeManifold.SmoothSchoenflies
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology.Manifold

section

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Analysis.TimeInterval (RealTimeInterval)
open DifferentialGeometry.Topology.Homotopy.LoopModel (ThreeSpace)
open DifferentialGeometry.Topology (SphereTwo)
open DifferentialGeometry.Topology.SphereSeparation

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
  {D : RealTimeInterval} {S : SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}
  {eps t : ℝ} {v : M}

namespace StrongNeck

def compactSideDomain (nk : StrongNeck S D eps v t)
    (ψ : Diffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M ThreeSpace ∞) (c : AxialInterval eps⁻¹) :
    CompactDomain M :=
  DifferentialGeometry.Geometry.Neck.CompactDomain.ofSphereSides
    (isSmoothEmbedding_bicollarSliceMap nk.bicollar nk.bicollar_isSmoothEmbedding c)
    (nk.bicollarSides ψ c) (range_bicollarSliceMap nk.bicollar c)

@[simp] theorem compactSideDomain_carrier (nk : StrongNeck S D eps v t)
    (ψ : Diffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M ThreeSpace ∞) (c : AxialInterval eps⁻¹) :
    (nk.compactSideDomain ψ c).carrier = closure (nk.bicollarSides ψ c).compactSide := rfl

theorem bicollar_slice (nk : StrongNeck S D eps v t) (a : AxialInterval eps⁻¹) :
    sliceImage nk.bicollar a = nk.map '' (Set.univ ×ˢ ({(a : ℝ)} : Set ℝ)) := by
  refine Set.ext fun y => ⟨?_, ?_⟩
  · rintro ⟨p, hp, hpy⟩
    exact ⟨(p.1, (p.2 : ℝ)), ⟨mem_univ _, congrArg Subtype.val hp.2⟩, hpy⟩
  · rintro ⟨p, hp, hpy⟩
    refine ⟨(p.1, a), ⟨mem_univ _, rfl⟩, ?_⟩
    change nk.map (p.1, (a : ℝ)) = y
    have hcoord : (p.1, (a : ℝ)) = p := Prod.ext rfl hp.2.symm
    exact (congrArg nk.map hcoord).trans hpy

def localCapOfCompactSide (nk : StrongNeck S D eps v t)
    (ψ : Diffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M ThreeSpace ∞)
    (ho : IsAxiallyOriented nk.bicollar (nk.bicollarSides ψ))
    (core : DifferentialGeometry.Topology.ThreeManifold.CapCore (closure
      (nk.bicollarSides ψ (axialZero (inv_pos.mpr nk.eps_pos))).compactSide)) (p : M)
    (hp : p ∈ (nk.bicollarSides ψ (axialZero (inv_pos.mpr nk.eps_pos))).compactSide) :
    LocalCap S D eps p t
      (closure (nk.bicollarSides ψ (axialZero (inv_pos.mpr nk.eps_pos))).compactSide ∪
        nk.map '' (Set.univ ×ˢ Set.Icc (0 : ℝ) 1)) := by
  let _ : T2Space M := ψ.symm.toHomeomorph.t2Space
  have ha : 0 < eps⁻¹ := inv_pos.mpr nk.eps_pos
  have h1 : (1 : ℝ) < eps⁻¹ := by
    have h : (1 / 11 : ℝ)⁻¹ < eps⁻¹ :=
      (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 1 / 11) nk.eps_pos).2 nk.eps_small
    norm_num at h
    linarith
  let a : AxialInterval eps⁻¹ := axialZero ha
  let b : AxialInterval eps⁻¹ := ⟨1, by linarith, h1⟩
  have hab : a < b := by change (0 : ℝ) < 1; norm_num
  let d := nk.bicollarSides ψ
  let K := nk.compactSideDomain ψ a
  have hK' : K.carrier = closure (d a).compactSide := rfl
  have hfrK : frontier K.carrier = nk.map '' (Set.univ ×ˢ ({0} : Set ℝ)) := by
    rw [hK', (d a).frontier_closure_compactSide, nk.bicollar_slice]
    rfl
  have hord := bicollar_order_of_atZero ha nk.bicollar nk.bicollar_isSmoothEmbedding
    d ⟨(ho.at_zero ha).1, (ho.at_zero ha).2⟩ hab
  have hU : K.carrier ∪ nk.map '' (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) =
      closure (d b).compactSide := by
    rw [hord.2.1, hK', nk.bicollar_closed_slab]
    rfl
  have hfrU : frontier (K.carrier ∪ nk.map '' (Set.univ ×ˢ Set.Icc (0 : ℝ) 1)) =
      nk.map '' (Set.univ ×ˢ ({1} : Set ℝ)) := by
    rw [hU, (d b).frontier_closure_compactSide, nk.bicollar_slice]
  refine
    { core := K
      core_inside := ?_
      center_inside := ?_
      coreModel := core
      tube := nk.map '' (Set.univ ×ˢ Set.Icc (0 : ℝ) 1)
      tubeMap := nk.map
      tube_domain := nk.tube_window_subset_source
      tube_eq := rfl
      union_eq := rfl
      overlap_eq := ?_
      inner_boundary := hfrK.symm
      outer_boundary := hfrU.symm
      boundary_eq := ?_
      boundaries_disjoint := ?_
      chain := OrderedNeckChain.single nk
      coreBoundaryMap := fun z => nk.map (z, 0)
      core_boundary_eq := fun _ => rfl }
  · change K.carrier ⊆ interior (K.carrier ∪ nk.map '' (Set.univ ×ˢ Set.Icc (0 : ℝ) 1))
    rw [hU, (d b).interior_closure_compactSide, hK']
    exact hord.1.1
  · rw [hK', (d a).interior_closure_compactSide]
    exact hp
  · rw [hK', (d a).frontier_closure_compactSide]
    change closure (d a).compactSide ∩
      nk.map '' (Set.univ ×ˢ Set.Icc (a : ℝ) (b : ℝ)) = sliceImage nk.bicollar a
    rw [← nk.bicollar_closed_slab a b]
    exact ho.compactClosure_inter_closedSlab hab.le
  · change frontier (nk.map '' (Set.univ ×ˢ Set.Icc (0 : ℝ) 1)) =
      frontier K.carrier ∪ frontier (K.carrier ∪ nk.map '' (Set.univ ×ˢ Set.Icc (0 : ℝ) 1))
    rw [nk.frontier_window_eq_union_boundary_spheres, hfrK, hfrU]
  · change Disjoint (frontier K.carrier)
      (frontier (K.carrier ∪ nk.map '' (Set.univ ×ˢ Set.Icc (0 : ℝ) 1)))
    rw [hfrK, hfrU]
    change Disjoint (nk.map '' (Set.univ ×ˢ ({(a : ℝ)} : Set ℝ)))
      (nk.map '' (Set.univ ×ˢ ({(b : ℝ)} : Set ℝ)))
    rw [← nk.bicollar_slice a, ← nk.bicollar_slice b]
    exact (d b).compactSide_disjoint_sphere.mono_left (ho.slice_subset_later_compact hab)

theorem localCapOfCompactSide_selected_neck (nk : StrongNeck S D eps v t)
    (ψ : Diffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M ThreeSpace ∞)
    (ho : IsAxiallyOriented nk.bicollar (nk.bicollarSides ψ))
    (core : DifferentialGeometry.Topology.ThreeManifold.CapCore (closure
      (nk.bicollarSides ψ (axialZero (inv_pos.mpr nk.eps_pos))).compactSide)) (p : M)
    (hp : p ∈ (nk.bicollarSides ψ (axialZero (inv_pos.mpr nk.eps_pos))).compactSide) :
    let cap := nk.localCapOfCompactSide ψ ho core p hp
    cap.core.carrier = closure
        (nk.bicollarSides ψ (axialZero (inv_pos.mpr nk.eps_pos))).compactSide ∧
      cap.tubeMap = nk.map ∧ cap.chain.count = 1 ∧
      (∀ j : Fin cap.chain.count, cap.chain.centers j = v ∧ cap.chain.necks j = nk ∧
        cap.chain.lo j = 0 ∧ cap.chain.hi j = 1) ∧ v ∈ cap.tube := by
  refine ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  exact ⟨(nk.center, 0), ⟨mem_univ _, by norm_num⟩, nk.center_eq⟩

theorem exists_localCap_of_capCore (nk : StrongNeck S D eps v t)
    (ψ : Diffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M ThreeSpace ∞)
    (core : DifferentialGeometry.Topology.ThreeManifold.CapCore (closure
      (nk.bicollarSides ψ (axialZero (inv_pos.mpr nk.eps_pos))).compactSide)) (p : M)
    (hp : p ∈ (nk.bicollarSides ψ (axialZero (inv_pos.mpr nk.eps_pos))).compactSide) :
    ∃ (neck : StrongNeck S D eps v t) (U : Set M) (cap : LocalCap S D eps p t U),
      (neck = nk ∨ neck = nk.axialReflection) ∧
      U = closure (nk.bicollarSides ψ (axialZero (inv_pos.mpr nk.eps_pos))).compactSide ∪
        neck.map '' (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) ∧
      cap.core.carrier = closure
        (nk.bicollarSides ψ (axialZero (inv_pos.mpr nk.eps_pos))).compactSide ∧
      cap.tube = neck.map '' (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) ∧
      cap.tubeMap = neck.map ∧
      ∃ j : Fin cap.chain.count,
        cap.chain.centers j = v ∧ HEq (cap.chain.necks j) neck ∧
        cap.chain.lo j = 0 ∧ cap.chain.hi j = 1 ∧ v ∈ cap.tube := by
  obtain ⟨neck, hneck, ho⟩ := nk.exists_axially_oriented ψ
  have hside :
      (neck.bicollarSides ψ (axialZero (inv_pos.mpr neck.eps_pos))).compactSide =
        (nk.bicollarSides ψ (axialZero (inv_pos.mpr nk.eps_pos))).compactSide := by
    rcases hneck with rfl | rfl
    · rfl
    · exact (nk.axialReflection_bicollar_zero_sides ψ).1
  have hcore : DifferentialGeometry.Topology.ThreeManifold.CapCore (closure
      (neck.bicollarSides ψ (axialZero (inv_pos.mpr neck.eps_pos))).compactSide) := by
    rw [hside]
    exact core
  have hp' : p ∈ (neck.bicollarSides ψ (axialZero (inv_pos.mpr neck.eps_pos))).compactSide := by
    rw [hside]
    exact hp
  let cap := neck.localCapOfCompactSide ψ ho hcore p hp'
  refine ⟨neck, _, cap, hneck, ?_, ?_, rfl, rfl, ?_⟩
  · rw [hside]
  · change closure (neck.bicollarSides ψ
      (axialZero (inv_pos.mpr neck.eps_pos))).compactSide = _
    rw [hside]
  · refine ⟨⟨0, by change 0 < 1; norm_num⟩, rfl, HEq.rfl, rfl, rfl, ?_⟩
    exact ⟨(neck.center, 0), ⟨mem_univ _, by norm_num⟩, neck.center_eq⟩

end StrongNeck

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end

section

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Analysis.TimeInterval (RealTimeInterval)
open DifferentialGeometry.Topology.Homotopy.LoopModel (ThreeSpace)
open DifferentialGeometry.Topology (SphereTwo)
open DifferentialGeometry.Topology.SphereSeparation

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
  {D : RealTimeInterval} {S : SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}
  {eps t : ℝ} {v : M}

namespace StrongNeck

theorem nonempty_capCore_compactSide (nk : StrongNeck S D eps v t)
    (ψ : Diffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M ThreeSpace ∞) (c : AxialInterval eps⁻¹) :
    Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore (closure (nk.bicollarSides ψ c).compactSide)) := by
  let e : SphereTwo → M := bicollarSliceMap nk.bicollar c
  have he : Manifold.IsSmoothEmbedding (𝓡 2) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ e :=
    isSmoothEmbedding_bicollarSliceMap nk.bicollar nk.bicollar_isSmoothEmbedding c
  have hSch : smoothSchoenfliesThree := by
    intro f hf
    obtain ⟨F, hF⟩ := DifferentialGeometry.Topology.ThreeManifold.smooth_schoenflies_three f hf
    exact ⟨F.toPartialDiffeomorph, subset_univ _, hF⟩
  obtain ⟨F, d, _, _, hfill⟩ :=
    exists_ball_sphereSides_of_smoothSchoenflies hSch (ψ ∘ e) (he.postcomp_diffeomorph ψ)
  let d' := (nk.bicollarSides ψ c).image ψ.toHomeomorph
  have hindex : ψ.toHomeomorph '' sliceImage nk.bicollar c = range (ψ ∘ e) := by
    change ψ '' sliceImage nk.bicollar c = range (ψ ∘ e)
    rw [range_comp, range_bicollarSliceMap]
  have hside : d.compactSide = ψ '' (nk.bicollarSides ψ c).compactSide := by
    have hunion : d'.compactSide ∪ d'.endSide = (range (ψ ∘ e))ᶜ := by
      rw [d'.union_eq_compl, hindex]
    exact (d.side_sets_unique_of_core_properties d'.compactSide d'.endSide
      d'.isOpen_compactSide d'.isOpen_endSide d'.isConnected_compactSide
      d'.disjoint hunion d'.isCompact_closure_compactSide).1.symm
  have hcore : F '' _root_.Metric.closedBall (0 : ThreeSpace) 1 =
      ψ '' closure (nk.bicollarSides ψ c).compactSide := by
    rw [← hfill, hside]
    exact (ψ.toHomeomorph.image_closure _).symm
  let G : Diffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ThreeSpace M ∞ := F.trans ψ.symm
  refine ⟨DifferentialGeometry.Topology.ThreeManifold.CapCore.ball G.toPartialDiffeomorph (subset_univ _) ?_⟩
  change (ψ.symm ∘ F) '' _root_.Metric.closedBall (0 : ThreeSpace) 1 = _
  rw [image_comp, hcore]
  exact ψ.toHomeomorph.symm_image_image _

theorem exists_localCap_of_mem_compactSide (nk : StrongNeck S D eps v t)
    (ψ : Diffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M ThreeSpace ∞) (p : M)
    (hp : p ∈ (nk.bicollarSides ψ (axialZero (inv_pos.mpr nk.eps_pos))).compactSide) :
    ∃ (neck : StrongNeck S D eps v t) (U : Set M) (cap : LocalCap S D eps p t U),
      (neck = nk ∨ neck = nk.axialReflection) ∧
      U = closure (nk.bicollarSides ψ (axialZero (inv_pos.mpr nk.eps_pos))).compactSide ∪
        neck.map '' (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) ∧
      cap.core.carrier = closure
        (nk.bicollarSides ψ (axialZero (inv_pos.mpr nk.eps_pos))).compactSide ∧
      cap.tube = neck.map '' (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) ∧
      cap.tubeMap = neck.map ∧
      ∃ j : Fin cap.chain.count,
        cap.chain.centers j = v ∧ HEq (cap.chain.necks j) neck ∧
        cap.chain.lo j = 0 ∧ cap.chain.hi j = 1 ∧ v ∈ cap.tube := by
  obtain ⟨core⟩ := nk.nonempty_capCore_compactSide ψ (axialZero (inv_pos.mpr nk.eps_pos))
  exact nk.exists_localCap_of_capCore ψ core p hp

end StrongNeck

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end

noncomputable section

open Set Bundle
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Analysis.TimeInterval (RealTimeInterval)
open DifferentialGeometry.Topology.Homotopy.LoopModel (ThreeSpace)
open DifferentialGeometry.Topology.SphereSeparation (axialZero)

universe u

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_busemann_upper_bound_on_compactSide :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : Type u) [MetricSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
        [CompleteSpace M] (J : RealTimeInterval) (S : SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
        (eps time : ℝ) (v : M) (nk : StrongNeck S J eps v time)
        (psi : Diffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M ThreeSpace ∞),
        (∀ x y : M, dist x y = metricDistance (S.metric time) x y) →
        ∀ c : ℝ≥0 → M, Isometry c →
          ∀ x ∈ closure (nk.bicollarSides psi (axialZero (inv_pos.mpr nk.eps_pos))).compactSide,
            DifferentialGeometry.Geometry.Comparison.Busemann.Ray.busemann c x ≤ DifferentialGeometry.Geometry.Comparison.Busemann.Ray.busemann c v +
              C / Real.sqrt (S.scalar time v) := by
  obtain ⟨C, hC, hdiam⟩ := metricDistance_core_le_of_neckCoreDiameterBound.{u}
    neckCoreDiameterBound_holds
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ J S eps time v nk psi hintrinsic c hc x hx
  let _ : SigmaCompactSpace M := psi.toHomeomorph.isClosedEmbedding.sigmaCompactSpace
  let _ : ConnectedSpace M := psi.toHomeomorph.connectedSpace_iff.mpr inferInstance
  let g := S.metric time
  let : RiemannianBundle (fun x : M => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle ThreeSpace (fun x : M => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  have hnorm : TensorInner.Tangent.IsMetricNorm (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g :=
    TensorInner.Tangent.isMetricNorm_of_riemannianBundle g
  let : IsRiemannianManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M := by
    refine ⟨fun y z => ?_⟩
    rw [edist_dist, hintrinsic]
    rw [metricDistance, riemannianEDistOf_eq_riemannianEDist g hnorm]
    exact ENNReal.ofReal_toReal (DifferentialGeometry.Geometry.Exponential.riemannianEDist_ne_top y z)
  let side := nk.bicollarSides psi (axialZero (inv_pos.mpr nk.eps_pos))
  obtain ⟨y, hy, hmax⟩ := DifferentialGeometry.Geometry.Comparison.Soul.exists_busemann_maximum_on_frontier g hnorm hc
    side.isCompact_closure_compactSide side.isConnected_compactSide.nonempty.closure
  have hySphere : y ∈ nk.map '' (univ ×ˢ ({0} : Set ℝ)) := by
    rw [side.frontier_closure_compactSide] at hy
    rw [nk.bicollar_slice] at hy
    exact hy
  have hvSphere : v ∈ nk.map '' (univ ×ˢ ({0} : Set ℝ)) :=
    ⟨(nk.center, 0), ⟨mem_univ _, rfl⟩, nk.center_eq⟩
  have hslab : nk.map '' (univ ×ˢ ({0} : Set ℝ)) ⊆
      nk.map '' (univ ×ˢ Icc (-10 : ℝ) 10) := by
    apply image_mono
    rintro z ⟨hz, heq⟩
    exact ⟨hz, heq.symm ▸ (by norm_num : (0 : ℝ) ∈ Icc (-10 : ℝ) 10)⟩
  have hd := hdiam M J S eps v time nk y (hslab hySphere) v (hslab hvSphere)
  have hb := (DifferentialGeometry.Geometry.Comparison.Busemann.Ray.lipschitzWith_busemann hc).dist_le_mul y v
  rw [Real.dist_eq, NNReal.coe_one, one_mul, hintrinsic] at hb
  exact (hmax x hx).trans (by linarith [(abs_le.mp hb).2])

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_busemann_upper_bound_on_localCapOfCompactSide :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : Type u) [MetricSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
        [CompleteSpace M] (J : RealTimeInterval) (S : SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
        (eps time : ℝ) (v : M) (nk : StrongNeck S J eps v time)
        (psi : Diffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M ThreeSpace ∞)
        (ho : DifferentialGeometry.Topology.SphereSeparation.IsAxiallyOriented
          nk.bicollar (nk.bicollarSides psi))
        (core : DifferentialGeometry.Topology.ThreeManifold.CapCore (closure
          (nk.bicollarSides psi (axialZero (inv_pos.mpr nk.eps_pos))).compactSide))
        (p : M) (hp : p ∈ (nk.bicollarSides psi
          (axialZero (inv_pos.mpr nk.eps_pos))).compactSide),
        (∀ x y : M, dist x y = metricDistance (S.metric time) x y) →
        ∀ c : ℝ≥0 → M, Isometry c →
          let cap := nk.localCapOfCompactSide psi ho core p hp
          ∀ x ∈ cap.core.carrier ∪ cap.tube,
            DifferentialGeometry.Geometry.Comparison.Busemann.Ray.busemann c x ≤ DifferentialGeometry.Geometry.Comparison.Busemann.Ray.busemann c v +
              C / Real.sqrt (S.scalar time v) := by
  obtain ⟨Cs, hCs, hside⟩ := exists_busemann_upper_bound_on_compactSide.{u}
  obtain ⟨Cd, hCd, hdiam⟩ := metricDistance_core_le_of_neckCoreDiameterBound.{u}
    neckCoreDiameterBound_holds
  refine ⟨max Cs Cd, lt_max_of_lt_left hCs, ?_⟩
  intro M _ _ _ _ J S eps time v nk psi ho core p hp hintrinsic c hc
  dsimp only
  intro x hx
  let _ : SigmaCompactSpace M := psi.toHomeomorph.isClosedEmbedding.sigmaCompactSpace
  rcases hx with hx | hx
  · have hb := hside M J S eps time v nk psi hintrinsic c hc x hx
    exact hb.trans (add_le_add_right
      (div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)) _)
  · have hcore : x ∈ nk.map '' (univ ×ˢ Icc (-10 : ℝ) 10) := by
      obtain ⟨z, hz, rfl⟩ := hx
      exact ⟨z, ⟨hz.1, by constructor <;> linarith [hz.2.1, hz.2.2]⟩, rfl⟩
    have hv : v ∈ nk.map '' (univ ×ˢ Icc (-10 : ℝ) 10) :=
      ⟨(nk.center, 0), ⟨mem_univ _, by norm_num⟩, nk.center_eq⟩
    have hd := hdiam M J S eps v time nk x hcore v hv
    have hb := (DifferentialGeometry.Geometry.Comparison.Busemann.Ray.lipschitzWith_busemann hc).dist_le_mul x v
    rw [Real.dist_eq, NNReal.coe_one, one_mul, hintrinsic] at hb
    have hbound : DifferentialGeometry.Geometry.Comparison.Busemann.Ray.busemann c x ≤ DifferentialGeometry.Geometry.Comparison.Busemann.Ray.busemann c v +
        Cd / Real.sqrt (S.scalar time v) := by linarith [(abs_le.mp hb).2]
    exact hbound.trans (add_le_add_right
      (div_le_div_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)) _)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
