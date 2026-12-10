module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Chart
public import DifferentialGeometry.Topology.Manifold.InteriorChart
public import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.InverseFunction
public import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.ManifoldDerivative
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

def extChartAtPartialDiffeomorph (n : ℕ∞ω) [IsManifold I n M] (x : M) :
    PartialDiffeomorph I 𝓘(𝕜, E) M E n :=
  DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.extChartAt I n x

theorem isLocalDiffeomorphAt_of_contDiffOn_of_bijective {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (hbij : Bijective (fderiv ℝ f x)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x := by
  apply DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
    hU hx (contMDiffOn_iff_contDiffOn.mpr hf)
  rw [mfderiv_eq_fderiv]
  exact ⟨((LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap hbij).toContinuousLinearEquiv),
    rfl⟩

theorem isLocalDiffeomorphAt_of_bijective_of_isInteriorPoint {E E' H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E' H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : E → M} {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U)
    (hf : ContMDiffOn 𝓘(ℝ, E) I ∞ f U) (hbij : Bijective (mfderiv 𝓘(ℝ, E) I f x))
    (hint : I.IsInteriorPoint (f x)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ f x := by
  let c := DifferentialGeometry.Manifold.interiorChart I ∞ (f x)
  have hfx : f x ∈ c.source :=
    (DifferentialGeometry.Manifold.mem_interiorChart_source_iff I ∞ (f x)).mpr hint
  set V : Set E := U ∩ f ⁻¹' c.source with hV
  have hVo : IsOpen V := hf.continuousOn.isOpen_inter_preimage hU c.open_source
  have hxV : x ∈ V := ⟨hx, hfx⟩
  have hg : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ (c ∘ f) V :=
    c.contMDiffOn_toFun.comp (hf.mono inter_subset_left) (fun y hy => hy.2)
  have hcd : MDifferentiableAt I 𝓘(ℝ, E') c (f x) :=
    (c.isLocalDiffeomorphAt I 𝓘(ℝ, E') ∞ hfx).mdifferentiableAt (by simp)
  have hfd : MDifferentiableAt 𝓘(ℝ, E) I f x :=
    (hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hinv : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (c ∘ f) x).IsInvertible := by
    rw [mfderiv_comp x hcd hfd]
    have hc : Bijective (mfderiv I 𝓘(ℝ, E') c (f x)) :=
      ((c.isLocalDiffeomorphAt I 𝓘(ℝ, E') ∞ hfx).mfderivToContinuousLinearEquiv (by simp)).bijective
    exact ⟨(LinearEquiv.ofBijective ((mfderiv I 𝓘(ℝ, E') c (f x)).comp
      (mfderiv 𝓘(ℝ, E) I f x)).toLinearMap (hc.comp hbij)).toContinuousLinearEquiv, rfl⟩
  have hgl : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ (c ∘ f) x :=
    DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
      hVo hxV hg hinv
  have hcs : IsLocalDiffeomorphAt 𝓘(ℝ, E') I ∞ c.symm ((c ∘ f) x) :=
    c.symm.isLocalDiffeomorphAt 𝓘(ℝ, E') I ∞ (c.map_source hfx)
  have hcomp := hgl.comp I M hcs
  apply DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq _ hcomp
  filter_upwards [hVo.mem_nhds hxV] with y hy
  exact (c.left_inv hy.2).symm


section InteriorBijective

variable {E' F' H' H'' S' M' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [TopologicalSpace H'] [TopologicalSpace H'']
  {I' : ModelWithCorners ℝ E' H'} {J' : ModelWithCorners ℝ F' H''}
  [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
  [TopologicalSpace M'] [ChartedSpace H'' M'] [IsManifold J' ∞ M']

omit [IsManifold I' ∞ S'] [IsManifold J' ∞ M'] in
private theorem isLocalDiffeomorphAt_of_bijective_in_charts {f : S' → M'} {U : Set S'}
    (hU : IsOpen U) (hf : ContMDiffOn I' J' ∞ f U) {x : S'} (hxU : x ∈ U)
    (cS : PartialDiffeomorph I' 𝓘(ℝ, E') S' E' ∞)
    (cM : PartialDiffeomorph J' 𝓘(ℝ, F') M' F' ∞)
    (hxS : x ∈ cS.source) (hxM : f x ∈ cM.source)
    (hbij : Bijective (mfderiv I' J' f x)) : IsLocalDiffeomorphAt I' J' ∞ f x := by
  have hxx : cS.symm (cS x) = x := cS.left_inv hxS
  have hfat : ContMDiffAt I' J' ∞ f x := hf.contMDiffAt (hU.mem_nhds hxU)
  let G : E' → F' := cM ∘ f ∘ cS.symm
  let D₀ : Set S' := U ∩ f ⁻¹' cM.source
  have hD₀ : IsOpen D₀ := hf.continuousOn.isOpen_inter_preimage hU cM.open_source
  let V : Set E' := cS.target ∩ cS.symm ⁻¹' D₀
  have hV : IsOpen V := cS.toOpenPartialHomeomorph.isOpen_inter_preimage_symm hD₀
  have hcx : cS x ∈ V := ⟨cS.map_source hxS, by
    change cS.symm (cS x) ∈ D₀
    rw [hxx]
    exact ⟨hxU, hxM⟩⟩
  have hG : ContMDiffOn 𝓘(ℝ, E') 𝓘(ℝ, F') ∞ G V :=
    cM.contMDiffOn_toFun.comp ((hf.mono inter_subset_left).comp
      (cS.contMDiffOn_invFun.mono inter_subset_left) (fun y hy => hy.2))
      (fun y hy => hy.2.2)
  have hcS : IsLocalDiffeomorphAt 𝓘(ℝ, E') I' ∞ cS.symm (cS x) :=
    cS.symm.isLocalDiffeomorphAt _ _ _ (cS.map_source hxS)
  have hcM : IsLocalDiffeomorphAt J' 𝓘(ℝ, F') ∞ cM (f x) := cM.isLocalDiffeomorphAt _ _ _ hxM
  let A₁ : E' ≃L[ℝ] E' := hcS.mfderivToContinuousLinearEquiv (by simp)
  let A₂ : E' ≃L[ℝ] F' :=
    (LinearEquiv.ofBijective (mfderiv I' J' f x).toLinearMap hbij).toContinuousLinearEquiv
  let A₃ : F' ≃L[ℝ] F' := hcM.mfderivToContinuousLinearEquiv (by simp)
  have h1 : HasMFDerivAt 𝓘(ℝ, E') I' cS.symm (cS x) (A₁ : E' →L[ℝ] E') :=
    (hcS.mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : HasMFDerivAt I' J' f (cS.symm (cS x)) (A₂ : E' →L[ℝ] F') := by
    rw [hxx]
    exact (hfat.mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 : HasMFDerivAt J' 𝓘(ℝ, F') cM (f (cS.symm (cS x))) (A₃ : F' →L[ℝ] F') := by
    rw [hxx]
    exact (hcM.mdifferentiableAt (by simp)).hasMFDerivAt
  have hGd : HasMFDerivAt 𝓘(ℝ, E') 𝓘(ℝ, F') G (cS x) ((A₁.trans (A₂.trans A₃) : E' ≃L[ℝ] F') :
      E' →L[ℝ] F') := by
    have hc := h3.comp (cS x) (h2.comp (cS x) h1)
    have heq : ((A₁.trans (A₂.trans A₃) : E' ≃L[ℝ] F') : E' →L[ℝ] F') =
        (A₃ : F' →L[ℝ] F').comp ((A₂ : E' →L[ℝ] F').comp (A₁ : E' →L[ℝ] E')) := by
      ext v
      rfl
    rw [heq]
    exact hc
  have hGloc : IsLocalDiffeomorphAt 𝓘(ℝ, E') 𝓘(ℝ, F') ∞ G (cS x) :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv
      G hG hV (cS x) hcx _ hGd
  have hGx : G (cS x) ∈ cM.target := by
    change cM (f (cS.symm (cS x))) ∈ cM.target
    rw [hxx]
    exact cM.map_source hxM
  have hcMs : IsLocalDiffeomorphAt 𝓘(ℝ, F') J' ∞ cM.symm (G (cS x)) :=
    cM.symm.isLocalDiffeomorphAt _ _ _ hGx
  have htot := ((cS.isLocalDiffeomorphAt _ _ _ hxS).comp _ _ hGloc).comp _ _ hcMs
  apply DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq _ htot
  filter_upwards [cS.open_source.mem_nhds hxS,
    hf.continuousOn.continuousAt (hU.mem_nhds hxU) |>.preimage_mem_nhds
      (cM.open_source.mem_nhds hxM)] with y hy hyM
  have ey : cS.toPartialEquiv.symm (cS.toPartialEquiv y) = y := cS.toPartialEquiv.left_inv hy
  have eM : cM.toPartialEquiv.symm (cM.toPartialEquiv (f y)) = f y :=
    cM.toPartialEquiv.left_inv hyM
  change f y = cM.toPartialEquiv.symm (cM.toPartialEquiv (f (cS.toPartialEquiv.symm
    (cS.toPartialEquiv y))))
  rw [ey, eM]

theorem isLocalDiffeomorphAt_of_interior_bijective_on {f : S' → M'} {U : Set S'} (hU : IsOpen U)
    (hf : ContMDiffOn I' J' ∞ f U) {x : S'} (hxU : x ∈ U)
    (hx : I'.IsInteriorPoint x) (hfx : J'.IsInteriorPoint (f x))
    (hbij : Bijective (mfderiv I' J' f x)) : IsLocalDiffeomorphAt I' J' ∞ f x := by
  let cS := DifferentialGeometry.Manifold.interiorChart I' ∞ x
  let cM := DifferentialGeometry.Manifold.interiorChart J' ∞ (f x)
  have hxS : x ∈ cS.source := (DifferentialGeometry.Manifold.mem_interiorChart_source_iff I' ∞ x).mpr hx
  have hxM : f x ∈ cM.source :=
    (DifferentialGeometry.Manifold.mem_interiorChart_source_iff J' ∞ (f x)).mpr hfx
  exact isLocalDiffeomorphAt_of_bijective_in_charts hU hf hxU cS cM hxS hxM hbij

end InteriorBijective
