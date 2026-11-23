module

public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.Instances.Real
public import DifferentialGeometry.Topology.Manifold.Corner

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry.Boundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private def chartPath (I : ModelWithCorners ℝ E H) (x : M) (v : E) (t : ℝ) : M :=
  (extChartAt I x).symm (extChartAt I x x + t • v)

private def dirDeriv (I : ModelWithCorners ℝ E H) (f : M → ℝ) (x : M) (v : E) : ℝ :=
  DifferentialGeometry.Topology.Manifold.mderivR I f x v

private theorem mderivR_ne_zero {f : M → ℝ} {x : M}
    (hf : mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) : DifferentialGeometry.Topology.Manifold.mderivR I f x ≠ 0 := by
  intro h
  exact hf h

private theorem tendsto_chartPath (x : M) (v : E) :
    Tendsto (chartPath I x v) (𝓝 0) (𝓝 x) := by
  have h2 : Tendsto (fun t : ℝ => extChartAt I x x + t • v) (𝓝 0) (𝓝 (extChartAt I x x)) := by
    have hc : Continuous (fun t : ℝ => extChartAt I x x + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using hc.tendsto 0
  have h := (continuousAt_extChartAt_symm (I := I) x).tendsto.comp h2
  rwa [extChartAt_to_inv] at h

private theorem chartPath_zero (x : M) (v : E) : chartPath I x v 0 = x := by
  simp [chartPath]

private theorem hasDerivAt_chartPath {f : M → ℝ} {x : M} (hx : I.IsInteriorPoint x) (v : E)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) :
    HasDerivAt (fun t : ℝ => f (chartPath I x v t)) (dirDeriv I f x v) 0 := by
  have hfd : HasFDerivWithinAt (writtenInExtChartAt I 𝓘(ℝ, ℝ) x f)
      (mfderiv I 𝓘(ℝ, ℝ) f x) (range I) (extChartAt I x x) := hf.hasMFDerivAt.2
  have hfd' := hfd.hasFDerivAt (mem_interior_iff_mem_nhds.1 hx)
  have hline : HasDerivAt (fun t : ℝ => extChartAt I x x + t • v) v 0 := by
    have h1 := HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) v
    have h2 := HasDerivAt.const_add (extChartAt I x x) h1
    simpa using h2
  have hfd'' : HasFDerivAt (writtenInExtChartAt I 𝓘(ℝ, ℝ) x f) (mfderiv I 𝓘(ℝ, ℝ) f x)
      (extChartAt I x x + (0 : ℝ) • v) := by simpa using hfd'
  have hcomp := hfd''.comp_hasDerivAt (0 : ℝ) hline
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards with t
  simp [chartPath, writtenInExtChartAt]

private theorem eventually_lt_of_hasDerivAt_neg {g : ℝ → ℝ} {g' : ℝ}
    (h : HasDerivAt g g' 0) (hg' : g' < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), g t < g 0 := by
  have hslope := h.tendsto_slope_zero_right
  have hev := hslope (Iio_mem_nhds hg')
  filter_upwards [hev, self_mem_nhdsWithin] with t ht htpos
  simp only [mem_preimage, mem_Iio, zero_add, smul_eq_mul] at ht
  have htpos' : (0 : ℝ) < t := htpos
  by_contra hcon
  push Not at hcon
  have hnonneg : 0 ≤ g t - g 0 := by linarith
  have := mul_nonneg (inv_nonneg.2 htpos'.le) hnonneg
  linarith

private theorem eventually_pos_of_hasDerivAt_pos {g : ℝ → ℝ} {g' : ℝ}
    (h : HasDerivAt g g' 0) (hg' : 0 < g') :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), g 0 < g t := by
  have hneg : HasDerivAt (-g) (-g') 0 := h.neg
  have hlt : -g' < 0 := by linarith
  have h' := eventually_lt_of_hasDerivAt_neg hneg hlt
  filter_upwards [h'] with t ht
  simp only [Pi.neg_apply] at ht
  linarith

private theorem eventually_lt_chartPath {f : M → ℝ} {x : M} (hx : I.IsInteriorPoint x) (v : E)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (hf0 : f x = 0)
    (hv : dirDeriv I f x v < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f (chartPath I x v t) < 0 := by
  have h := eventually_lt_of_hasDerivAt_neg (hasDerivAt_chartPath (I := I) hx v hf) hv
  filter_upwards [h] with t ht
  simpa only [chartPath_zero, hf0] using ht

private theorem eventually_pos_chartPath {f : M → ℝ} {x : M} (hx : I.IsInteriorPoint x) (v : E)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (hf0 : f x = 0)
    (hv : 0 < dirDeriv I f x v) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f (chartPath I x v t) := by
  have h := eventually_pos_of_hasDerivAt_pos (hasDerivAt_chartPath (I := I) hx v hf) hv
  filter_upwards [h] with t ht
  simpa only [chartPath_zero, hf0] using ht

theorem not_pos_of_sublevel [I.Boundaryless] {K : Set M} {z : M} {φ ψ : M → ℝ}
    (hφd : MDifferentiableAt I 𝓘(ℝ, ℝ) φ z)
    (hψd : MDifferentiableAt I 𝓘(ℝ, ℝ) ψ z)
    (hφ0 : φ z = 0) (hψ0 : ψ z = 0)
    (hφK : ∀ᶠ u in 𝓝 z, u ∈ K ↔ φ u ≤ 0)
    (hψK : ∀ᶠ u in 𝓝 z, u ∈ K ↔ ψ u ≤ 0)
    {v : E} (hv : DifferentialGeometry.Topology.Manifold.mderivR I φ z v < 0) :
    ¬ 0 < DifferentialGeometry.Topology.Manifold.mderivR I ψ z v := by
  intro hpos
  have hx : I.IsInteriorPoint z := BoundarylessManifold.isInteriorPoint (I := I)
  have h1 := eventually_lt_chartPath (I := I) hx v hφd hφ0 hv
  have h2 := eventually_pos_chartPath (I := I) hx v hψd hψ0 hpos
  have hT : Tendsto (chartPath I z v) (𝓝[>] (0 : ℝ)) (𝓝 z) :=
    (tendsto_chartPath (I := I) z v).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht1, ht2, ht3, ht4⟩ :=
    (h1.and (h2.and ((hT.eventually hφK).and (hT.eventually hψK)))).exists
  have hK : chartPath I z v t ∈ K := ht3.2 ht1.le
  have hψle : ψ (chartPath I z v t) ≤ 0 := ht4.1 hK
  linarith

private theorem exists_apply_neg_of_ne_zero {L : E →L[ℝ] ℝ} (hL : L ≠ 0) :
    ∃ u : E, L u < 0 := by
  by_contra h
  push Not at h
  apply hL
  ext u
  change L u = 0
  have h1 := h u
  have h2 := h (-u)
  rw [map_neg] at h2
  linarith

theorem dirDeriv_neg_of_sublevel_of_regular [I.Boundaryless] {K : Set M} {z : M} {φ ψ : M → ℝ}
    (hφd : MDifferentiableAt I 𝓘(ℝ, ℝ) φ z)
    (hψd : MDifferentiableAt I 𝓘(ℝ, ℝ) ψ z)
    (hφ0 : φ z = 0) (hψ0 : ψ z = 0)
    (hψr : mfderiv I 𝓘(ℝ, ℝ) ψ z ≠ 0)
    (hφK : ∀ᶠ u in 𝓝 z, u ∈ K ↔ φ u ≤ 0)
    (hψK : ∀ᶠ u in 𝓝 z, u ∈ K ↔ ψ u ≤ 0)
    {v : E} (hv : DifferentialGeometry.Topology.Manifold.mderivR I φ z v < 0) :
    DifferentialGeometry.Topology.Manifold.mderivR I ψ z v < 0 := by
  by_contra hge
  push Not at hge
  have hψr' : DifferentialGeometry.Topology.Manifold.mderivR I ψ z ≠ 0 := mderivR_ne_zero hψr
  obtain ⟨u, hu⟩ := exists_apply_neg_of_ne_zero hψr'
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentialGeometry.Topology.Manifold.mderivR I φ z (v + s • (-u)) < 0 := by
    have hc : Continuous fun s : ℝ => DifferentialGeometry.Topology.Manifold.mderivR I φ z (v + s • (-u)) :=
      (DifferentialGeometry.Topology.Manifold.mderivR I φ z).continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))
    exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using hv)
  have hev' : ∀ᶠ s in 𝓝[>] (0 : ℝ), DifferentialGeometry.Topology.Manifold.mderivR I φ z (v + s • (-u)) < 0 :=
    nhdsWithin_le_nhds hev
  obtain ⟨s, hs, hspos⟩ := (hev'.and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
  apply not_pos_of_sublevel (I := I) hφd hψd hφ0 hψ0 hφK hψK hs
  rw [map_add, map_smul, map_neg]
  simp only [smul_eq_mul]
  have hspos' : (0 : ℝ) < s := hspos
  nlinarith

end DifferentialGeometry.Geometry.Boundary
