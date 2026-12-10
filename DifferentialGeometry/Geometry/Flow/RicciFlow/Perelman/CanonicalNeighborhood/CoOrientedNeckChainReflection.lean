module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CylinderCoOrientationReduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckCompactSides
public import DifferentialGeometry.Geometry.Neck.AxialReflection
public import DifferentialGeometry.Geometry.Neck.CylinderCoOrientation
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorphTrans

public section

noncomputable section
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} {eps t : ℝ} {x : M}

section MapDistinctness

omit [T2Space M] [SigmaCompactSpace M] in
theorem StrongNeck.map_cast {y : M} (h : y = x) (nk : StrongNeck S D eps x t) :
    (h ▸ nk).map = nk.map := by
  cases h
  rfl

omit [T2Space M] [SigmaCompactSpace M] in
theorem StrongNeck.one_lt_inv_eps (nk : StrongNeck S D eps x t) : (1 : ℝ) < eps⁻¹ := by
  have h : (1 / 11 : ℝ)⁻¹ < eps⁻¹ :=
    (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 1 / 11) nk.eps_pos).2 nk.eps_small
  norm_num at h
  linarith

omit [T2Space M] [SigmaCompactSpace M] in
theorem StrongNeck.mem_source_of_abs_lt_inv (nk : StrongNeck S D eps x t) {a : ℝ}
    (ha : |a| < eps⁻¹) : (nk.center, a) ∈ nk.map.source := by
  refine nk.domain ⟨trivial, ?_⟩
  rwa [abs_lt] at ha

omit [T2Space M] [SigmaCompactSpace M] in
theorem StrongNeck.axialReflection_map_ne (nk : StrongNeck S D eps x t) :
    nk.axialReflection.map ≠ nk.map := by
  rw [StrongNeck.axialReflection_map]
  exact Geometry.Neck.cylinderAxialReflection_trans_ne
    (nk.mem_source_of_abs_lt_inv (by rw [abs_one]; exact nk.one_lt_inv_eps))
    (nk.mem_source_of_abs_lt_inv (by rw [abs_neg, abs_one]; exact nk.one_lt_inv_eps))

end MapDistinctness

section ReflectionObstruction

omit [T2Space M] [SigmaCompactSpace M] in
theorem not_cylinderCoOriented_of_map_eq_axialReflection (nk : StrongNeck S D eps x t)
    {Ψ : PartialDiffeomorph Geometry.Neck.CylinderModel Geometry.Neck.CylinderModel Geometry.Neck.Cylinder Geometry.Neck.Cylinder ∞}
    (h : nk.axialReflection.map = Ψ.trans nk.map) : ¬ Geometry.Neck.CylinderCoOriented Ψ := by
  have hsource : (nk.axialReflection.map).source = (Ψ.trans nk.map).source :=
    congrArg (fun Φ : PartialDiffeomorph Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Geometry.Neck.Cylinder M ∞ => Φ.source) h
  have hmap : Ψ.trans nk.map = Geometry.Neck.cylinderAxialReflection.trans nk.map := by
    rw [← h, StrongNeck.axialReflection_map]
  have hfun : ∀ z : Geometry.Neck.Cylinder, nk.map (Ψ z) = nk.map (Geometry.Neck.cylinderAxialReflection z) := by
    intro z
    have hpt : (Ψ.trans nk.map) z = (Geometry.Neck.cylinderAxialReflection.trans nk.map) z := by rw [hmap]
    rwa [PartialDiffeomorph.trans_apply, PartialDiffeomorph.trans_apply] at hpt
  have hsrc0 : (nk.center, (0 : ℝ)) ∈ (nk.axialReflection.map).source :=
    nk.axialReflection.mem_source_of_abs_lt_inv (by rw [abs_zero]; exact inv_pos.mpr nk.eps_pos)
  have hwin : {a : ℝ | (nk.center, a) ∈ (nk.axialReflection.map).source} ∈ 𝓝 (0 : ℝ) :=
    (nk.axialReflection.map.open_source.preimage (Continuous.prodMk_right nk.center)).mem_nhds
      hsrc0
  have h0mem : (0 : ℝ) ∈ Set.Ioo (-eps⁻¹) eps⁻¹ :=
    ⟨by linarith [inv_pos.mpr nk.eps_pos], inv_pos.mpr nk.eps_pos⟩
  have hev : ∀ᶠ a in 𝓝 (0 : ℝ),
      Ψ (nk.center, a) = Geometry.Neck.cylinderAxialReflection (nk.center, a) := by
    refine Filter.eventually_of_mem (Filter.inter_mem hwin (isOpen_Ioo.mem_nhds h0mem))
      fun a ha => ?_
    obtain ⟨hsrc, haIoo⟩ := ha
    have hsource_pt : (nk.center, a) ∈ (Ψ.trans nk.map).source := hsource ▸ hsrc
    rw [PartialDiffeomorph.trans_source] at hsource_pt
    obtain ⟨_, htarget⟩ := hsource_pt
    have hrefl : Geometry.Neck.cylinderAxialReflection (nk.center, a) ∈ nk.map.source := by
      rw [Geometry.Neck.cylinderAxialReflection_apply]
      have h1 := nk.one_lt_inv_eps
      refine nk.domain ⟨trivial, ?_⟩
      constructor <;> linarith [haIoo.1, haIoo.2, h1]
    have h3 := nk.map.left_inv' htarget
    have h4 := nk.map.left_inv' hrefl
    rw [hfun (nk.center, a)] at h3
    exact h3.symm.trans h4
  have hmem : (nk.center, (0 : ℝ)) ∈ Ψ.source := by
    have hpt : (nk.center, (0 : ℝ)) ∈ (Ψ.trans nk.map).source := hsource ▸ hsrc0
    rw [PartialDiffeomorph.trans_source] at hpt
    exact hpt.1
  exact Geometry.Neck.not_cylinderCoOriented_of_eventuallyEq_axialReflection hmem hev

end ReflectionObstruction

section PositiveInstance

omit [T2Space M] [SigmaCompactSpace M] in
theorem StrongNeck.axialReflection_map_symm_apply (nk : StrongNeck S D eps x t) {w : M}
    (hw : w ∈ nk.map.target) :
    nk.axialReflection.map.symm w = Geometry.Neck.cylinderAxialReflection.symm (nk.map.symm w) := by
  have hsrc : nk.map.symm w ∈ nk.map.source := nk.map.map_target' hw
  rw [StrongNeck.axialReflection_map]
  conv_lhs => rw [← nk.map.right_inv' hw]
  exact PartialDiffeomorph.trans_symm_apply Geometry.Neck.cylinderAxialReflection nk.map hsrc

omit [T2Space M] [SigmaCompactSpace M] in
theorem StrongNeck.axialReflection_transition_axial_fderiv_flip {nk₀ nk₁ : StrongNeck S D eps x t}
    {z : Geometry.Neck.Cylinder} (hz : z ∈ nk₀.map.source) (hzt : nk₀.map z ∈ nk₁.map.target) :
    fderiv ℝ (fun a : ℝ => (nk₁.axialReflection.map.symm (nk₀.map (z.1, a))).2) z.2 1 =
      -fderiv ℝ (fun a : ℝ => (nk₁.map.symm (nk₀.map (z.1, a))).2) z.2 1 := by
  have hpre : {a : ℝ | nk₀.map (z.1, a) ∈ nk₁.map.target} ∈ 𝓝 z.2 := by
    have hcurve : ContinuousAt (fun a : ℝ => (z.1, a)) z.2 :=
      (Continuous.prodMk_right z.1).continuousAt
    have hmap : ContinuousAt (nk₀.map : Geometry.Neck.Cylinder → M) (z.1, z.2) :=
      nk₀.map.contMDiffOn_toFun.continuousOn.continuousAt
        (nk₀.map.open_source.mem_nhds hz)
    exact (hmap.comp hcurve).preimage_mem_nhds (nk₁.map.open_target.mem_nhds hzt)
  have hev : (fun a : ℝ => (nk₁.axialReflection.map.symm (nk₀.map (z.1, a))).2) =ᶠ[𝓝 z.2]
      fun a : ℝ => -(nk₁.map.symm (nk₀.map (z.1, a))).2 := by
    refine Filter.eventually_of_mem hpre fun a ha => ?_
    simp only [StrongNeck.axialReflection_map_symm_apply nk₁ ha, Geometry.Neck.cylinderAxialReflection_symm_apply]
  have hval : (fderiv ℝ (fun a : ℝ => -(nk₁.map.symm (nk₀.map (z.1, a))).2) z.2) 1 =
      -(fderiv ℝ (fun a : ℝ => (nk₁.map.symm (nk₀.map (z.1, a))).2) z.2) 1 := by
    have hfun : (fun a : ℝ => -(nk₁.map.symm (nk₀.map (z.1, a))).2) =
        -(fun a : ℝ => (nk₁.map.symm (nk₀.map (z.1, a))).2) := by
      funext a
      rfl
    rw [hfun, fderiv_neg, neg_apply]
  rw [hev.fderiv_eq, hval]

omit [T2Space M] [SigmaCompactSpace M] in
theorem StrongNeck.transition_axial_fderiv_eq_one_of_map_eq {nk₀ nk₁ : StrongNeck S D eps x t}
    (h : nk₁.map = nk₀.map) {z : Geometry.Neck.Cylinder} (hz : z ∈ nk₀.map.source) :
    fderiv ℝ (fun a : ℝ => (nk₁.map.symm (nk₀.map (z.1, a))).2) z.2 1 = 1 := by
  have h' : nk₁.map = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.cylinderIdentity.trans nk₀.map := by
    rw [DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.cylinderIdentity_trans]
    exact h
  rw [Geometry.Neck.partialDiffeomorph_trans_symm_axial_fderiv (Φ := nk₀.map) (Ψ := nk₁.map) h' hz]
  have hfun : (fun a : ℝ => (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.cylinderIdentity.symm (z.1, a)).2) = fun a : ℝ => a := by
    funext a
    rfl
  rw [hfun]
  simp

end PositiveInstance

section ChainObstruction

omit [T2Space M] [SigmaCompactSpace M] in
theorem CoOrientedNeckChain.not_necks_eq_axialReflection {V : Set M}
    (c : CoOrientedNeckChain S D eps t V) {i j : Fin c.count} (hij : j.val = i.val + 1)
    (hc : c.centers j = c.centers i) :
    c.necks j ≠ hc ▸ (c.necks i).axialReflection := by
  intro h
  have hmap : (c.necks j).map = ((c.necks i).axialReflection).map := by
    rw [h, StrongNeck.map_cast hc]
  have hkey : ((c.necks i).axialReflection).map =
      (c.reparam i j hij).trans (c.necks i).map := by
    rw [← hmap, c.reparam_map i j hij]
  exact (not_cylinderCoOriented_of_map_eq_axialReflection (c.necks i) hkey)
    (c.reparam_cooriented i j hij)

end ChainObstruction

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
