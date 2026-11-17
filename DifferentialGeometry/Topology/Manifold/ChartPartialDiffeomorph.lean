module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Chart
public import DifferentialGeometry.Topology.Manifold.InteriorChart
public import DifferentialGeometry.Topology.Manifold.InverseFunction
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
  DifferentialGeometry.PartialDiffeomorph.extChartAt I n x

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
  apply DifferentialGeometry.IsLocalDiffeomorphAt.of_eventuallyEq _ hcomp
  filter_upwards [hVo.mem_nhds hxV] with y hy
  exact (c.left_inv hy.2).symm
