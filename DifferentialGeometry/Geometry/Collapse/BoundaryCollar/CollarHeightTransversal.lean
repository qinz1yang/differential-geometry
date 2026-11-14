module

public import DifferentialGeometry.Geometry.Collapse.BoundaryCollar.CollarLevelTorus
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspBoundaryInverse
public import DifferentialGeometry.Geometry.Boundary.Transversal
public import DifferentialGeometry.Topology.Compactness.Tube
public import DifferentialGeometry.Geometry.Collapse.CuspEmbeddingOpenImage

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Geometry.Collapse

universe u

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
  {X : Set W.Carrier}

theorem CuspEmbedding.contMDiffOn_height (e : CuspEmbedding W g K δ X) :
    ContMDiffOn W.model 𝓘(ℝ, ℝ) 1 (fun y => (invFunOn e.toFun cuspDomain y).2.val 0)
      (e.toFun '' cuspDomain) :=
  ((contMDiff_halfSpaceOneCoordinate.comp contMDiff_snd).of_le
    (by exact_mod_cast le_top)).comp_contMDiffOn e.contMDiffOn_invFunOn

theorem CuspEmbedding.height_apply (e : CuspEmbedding W g K δ X) {p : CuspHalfSpace}
    (hp : p ∈ cuspDomain) : (invFunOn e.toFun cuspDomain (e.toFun p)).2.val 0 = p.2.val 0 := by
  rw [e.injOn_cuspDomain.leftInvOn_invFunOn hp]

theorem CuspEmbedding.height_nonneg (e : CuspEmbedding W g K δ X) (y : W.Carrier) :
    0 ≤ (invFunOn e.toFun cuspDomain y).2.val 0 :=
  (invFunOn e.toFun cuspDomain y).2.2

theorem CuspEmbedding.mfderiv_height_pos_of_mem (e : CuspEmbedding W g K δ X) {y : W.Carrier}
    (hy : y ∈ X) {v : EuclideanSpace ℝ (Fin 3)} (hv : 0 < v 0) :
    0 < (show ℝ from
      mfderiv W.model 𝓘(ℝ, ℝ) (fun y => (invFunOn e.toFun cuspDomain y).2.val 0) y v) := by
  set z : W.Carrier → ℝ := fun y => (invFunOn e.toFun cuspDomain y).2.val 0 with hzdef
  rw [← e.boundary_image] at hy
  obtain ⟨t, rfl⟩ := hy
  set p : CuspHalfSpace := (t, halfZero) with hpdef
  have hp : p ∈ cuspDomain := by
    change (0 : ℝ) < 100
    norm_num
  have hU : IsOpen (e.toFun '' cuspDomain) := e.isOpen_image_openness
  have hyU : e.toFun p ∈ e.toFun '' cuspDomain := mem_image_of_mem _ hp
  have hby : W.model.IsBoundaryPoint (e.toFun p) := (e.boundary_preimage hp).mpr rfl
  have hz : ContMDiffAt W.model 𝓘(ℝ, ℝ) 1 z (e.toFun p) :=
    e.contMDiffOn_height.contMDiffAt (hU.mem_nhds hyU)
  have hzero : z (e.toFun p) = 0 := by
    rw [hzdef]
    change (invFunOn e.toFun cuspDomain (e.toFun p)).2.val 0 = 0
    rw [e.height_apply hp]
    simp [hpdef, halfZero, halfSpacePoint]
  have hzd : MDifferentiableAt W.model 𝓘(ℝ, ℝ) z (e.toFun p) :=
    hz.mdifferentiableAt (by simp)
  have hne : mfderiv W.model 𝓘(ℝ, ℝ) z (e.toFun p) ≠ 0 := by
    intro hL0
    have hed : MDifferentiableAt halfCollarModel W.model e.toFun p :=
      (e.contMDiffOn.contMDiffAt (isOpen_cuspDomain.mem_nhds hp)).mdifferentiableAt (by simp)
    have hev : (z ∘ e.toFun) =ᶠ[𝓝 p] fun q : CuspHalfSpace => q.2.val 0 :=
      Filter.eventuallyEq_of_mem (isOpen_cuspDomain.mem_nhds hp) fun q hq => e.height_apply hq
    set T : ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1))
        →L[ℝ] ℝ := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toContinuousLinearMap.comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
            (EuclideanSpace ℝ (Fin 1))) with hTdef
    have hheight : HasMFDerivAt halfCollarModel 𝓘(ℝ, ℝ)
        (fun q : CuspHalfSpace => q.2.val 0) p T :=
      (hasMFDerivAt_halfSpaceOneCoordinate p.2).comp p (hasMFDerivAt_snd p)
    have hcomp : HasMFDerivAt halfCollarModel 𝓘(ℝ, ℝ) (fun q : CuspHalfSpace => q.2.val 0) p
        ((mfderiv W.model 𝓘(ℝ, ℝ) z (e.toFun p)).comp
          (mfderiv halfCollarModel W.model e.toFun p)) :=
      (hzd.hasMFDerivAt.comp p hed.hasMFDerivAt).congr_of_eventuallyEq hev.symm
    have huniq : (mfderiv W.model 𝓘(ℝ, ℝ) z (e.toFun p)).comp
        (mfderiv halfCollarModel W.model e.toFun p) = T :=
      hcomp.mfderiv.symm.trans hheight.mfderiv
    rw [hL0] at huniq
    have h1 := congrArg (fun S : ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
      EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ => S ((0, 0), EuclideanSpace.single (0 : Fin 1) 1)) huniq
    simp only [Fin.isValue, hTdef, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearEquiv.coe_coe, PiLp.equivOfUnique_apply, Fin.default_eq_zero,
      PiLp.single_eq_same] at h1
    have h2 : (0 : ℝ) = 1 := h1
    exact zero_ne_one h2
  exact @DifferentialGeometry.Geometry.Boundary.mfderiv_pos_of_boundary_min_of_range
    2 W.kind.Space inferInstance W.kind.model W.Carrier inferInstance W.charts
    z (e.toFun p) hby (CompactCarrier.range_model_eq_of_isBoundaryPoint W hby)
    hz e.height_nonneg hzero hne v hv

theorem CuspEmbedding.continuousOn_mfderiv_height_apply (e : CuspEmbedding W g K δ X)
    {V : (y : W.Carrier) → TangentSpace W.model y}
    (hV : ContMDiff W.model W.model.tangent ∞
      (fun y => (⟨y, V y⟩ : TangentBundle W.model W.Carrier))) :
    ContinuousOn (fun y => (show ℝ from mfderiv W.model 𝓘(ℝ, ℝ)
      (fun y => (invFunOn e.toFun cuspDomain y).2.val 0) y (V y))) (e.toFun '' cuspDomain) := by
  set z : W.Carrier → ℝ := fun y => (invFunOn e.toFun cuspDomain y).2.val 0 with hzdef
  have hU : IsOpen (e.toFun '' cuspDomain) := e.isOpen_image_openness
  have ht := e.contMDiffOn_height.continuousOn_tangentMapWithin le_rfl hU.uniqueMDiffOn
  have hsec : ContinuousOn (fun y => (⟨y, V y⟩ : TangentBundle W.model W.Carrier))
      (e.toFun '' cuspDomain) := hV.continuous.continuousOn
  have hcomp :=
    ((contMDiff_snd_tangentBundle_modelSpace (n := 1) ℝ 𝓘(ℝ, ℝ)).continuous.comp_continuousOn
      (ht.comp hsec fun y hy => hy))
  refine hcomp.congr fun y hy => ?_
  change mfderiv W.model 𝓘(ℝ, ℝ) z y (V y) =
    mfderivWithin W.model 𝓘(ℝ, ℝ) z (e.toFun '' cuspDomain) y (V y)
  rw [mfderivWithin_of_isOpen hU hy]

theorem CuspEmbedding.exists_pos_on_collar (e : CuspEmbedding W g K δ X) {G : W.Carrier → ℝ}
    (hG : ContinuousOn G (e.toFun '' cuspDomain)) (hX : ∀ y ∈ X, 0 < G y) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ ≤ 1 ∧ ∀ x : Topology.Torus, ∀ s ∈ Icc (0 : ℝ) s₀,
      0 < G (e.toFun (x, halfSpaceOneLift s)) := by
  set G' : Topology.Torus × ℝ → ℝ := fun q => G (e.toFun (q.1, halfSpaceOneLift q.2)) with hGdef
  set D₀ : Set (Topology.Torus × ℝ) := univ ×ˢ Icc (0 : ℝ) 1 with hD₀
  have hmem : ∀ q ∈ D₀, ((q.1, halfSpaceOneLift q.2) : CuspHalfSpace) ∈ cuspDomain := by
    intro q hq
    change (halfSpaceOneLift q.2).1 0 < cuspDepth
    rw [halfSpaceOneLift_val_zero, max_eq_left hq.2.1]
    exact hq.2.2.trans_lt (by norm_num [cuspDepth])
  have hφc : ContinuousOn (fun q : Topology.Torus × ℝ => e.toFun (q.1, halfSpaceOneLift q.2)) D₀ :=
    e.contMDiffOn.continuousOn.comp
      (contMDiffOn_cuspVertical.continuousOn.mono (prod_mono subset_rfl fun s hs => hs.1))
      hmem
  have hGc : ContinuousOn G' D₀ := hG.comp hφc fun q hq => mem_image_of_mem _ (hmem q hq)
  have hG0 : ∀ x : Topology.Torus, 0 < G' (x, 0) := by
    intro x
    have h0 : halfSpaceOneLift 0 = halfZero := by
      apply Subtype.ext
      ext i
      fin_cases i
      simp [halfSpaceOneLift_val_zero, halfZero, halfSpacePoint]
    change 0 < G (e.toFun (x, halfSpaceOneLift 0))
    rw [h0]
    exact hX _ ((Set.ext_iff.mp e.boundary_image _).mp ⟨x, rfl⟩)
  obtain ⟨s₀, hs₀, hs₀1, hpos⟩ :=
    DifferentialGeometry.Topology.exists_pos_of_compact_zero_level hGc hG0
  exact ⟨s₀, hs₀, hs₀1, fun x s hs => hpos x s hs⟩

end DifferentialGeometry.Geometry.Collapse
