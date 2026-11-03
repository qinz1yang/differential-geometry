module

public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped Manifold Topology

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private def regularLevelChartLine (I : ModelWithCorners ℝ E H) (x : M) (v : E) (t : ℝ) : M :=
  (extChartAt I x).symm (extChartAt I x x + t • v)

private def regularLevelMderiv (I : ModelWithCorners ℝ E H) (f : M → ℝ) (x : M) : E →L[ℝ] ℝ :=
  mfderiv I 𝓘(ℝ, ℝ) f x

private def regularLevelDirDeriv (I : ModelWithCorners ℝ E H) (f : M → ℝ) (x : M) (v : E) : ℝ :=
  regularLevelMderiv I f x v

private theorem tendsto_regularLevelChartLine (x : M) (v : E) :
    Tendsto (regularLevelChartLine I x v) (𝓝 0) (𝓝 x) := by
  have h2 : Tendsto (fun t : ℝ => extChartAt I x x + t • v) (𝓝 0) (𝓝 (extChartAt I x x)) := by
    have hc : Continuous (fun t : ℝ => extChartAt I x x + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using hc.tendsto 0
  have h := (continuousAt_extChartAt_symm (I := I) x).tendsto.comp h2
  rwa [extChartAt_to_inv] at h

private theorem eventually_lt_regularLevelChartLine {x : M} (hx : I.IsInteriorPoint x) (v : E)
    {f : M → ℝ} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (hv : regularLevelDirDeriv I f x v < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f (regularLevelChartLine I x v t) < f x := by
  have hfd : HasFDerivWithinAt (writtenInExtChartAt I 𝓘(ℝ, ℝ) x f)
      (mfderiv I 𝓘(ℝ, ℝ) f x) (range I) (extChartAt I x x) := hf.hasMFDerivAt.2
  have hfd' := hfd.hasFDerivAt (mem_interior_iff_mem_nhds.1 hx)
  have hline : HasDerivAt (fun t : ℝ => extChartAt I x x + t • v) v 0 := by
    have h1 := HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) v
    have h2 := HasDerivAt.const_add (extChartAt I x x) h1
    simpa using h2
  have hcomp : HasDerivAt
      (fun t : ℝ => writtenInExtChartAt I 𝓘(ℝ, ℝ) x f (extChartAt I x x + t • v))
      (regularLevelDirDeriv I f x v) 0 := by
    have hfd'' : HasFDerivAt (writtenInExtChartAt I 𝓘(ℝ, ℝ) x f) (mfderiv I 𝓘(ℝ, ℝ) f x)
        (extChartAt I x x + (0 : ℝ) • v) := by simpa using hfd'
    exact hfd''.comp_hasDerivAt (0 : ℝ) hline
  have hslope := hcomp.tendsto_slope_zero_right
  have hev := hslope (Iio_mem_nhds hv)
  filter_upwards [hev, self_mem_nhdsWithin] with t ht htpos
  simp only [mem_preimage, mem_Iio, zero_add, zero_smul, add_zero, smul_eq_mul] at ht
  have hw : ∀ y, writtenInExtChartAt I 𝓘(ℝ, ℝ) x f y = f ((extChartAt I x).symm y) := by
    intro y
    simp [writtenInExtChartAt]
  rw [hw, hw, extChartAt_to_inv] at ht
  have htpos' : (0 : ℝ) < t := htpos
  unfold regularLevelChartLine
  have : f ((extChartAt I x).symm (extChartAt I x x + t • v)) - f x < 0 := by
    by_contra hcon
    push Not at hcon
    have := mul_nonneg (inv_nonneg.2 htpos'.le) hcon
    linarith
  linarith

private theorem regularLevelDirDeriv_neg (f : M → ℝ) (x : M) (v : E) :
    regularLevelDirDeriv I f x (-v) = -regularLevelDirDeriv I f x v := by
  unfold regularLevelDirDeriv
  rw [map_neg]

private theorem exists_regularLevelDirDeriv_neg {f : M → ℝ} {x : M}
    (hf : mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    ∃ w : E, regularLevelDirDeriv I f x w < 0 := by
  by_contra hcon
  push Not at hcon
  have hz : ∀ u : E, regularLevelDirDeriv I f x u = 0 := by
    intro u
    have h1 := hcon u
    have h2 := hcon (-u)
    rw [regularLevelDirDeriv_neg] at h2
    linarith
  apply hf
  ext u
  exact hz u

theorem exists_lt_and_pos_of_mfderiv_ne_zero {f : M → ℝ} {x : M}
    (hx : I.IsInteriorPoint x) (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (h0 : f x = 0)
    (hdf : mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) {s : Set M} (hs : s ∈ 𝓝 x) :
    (∃ y ∈ s, f y < 0) ∧ ∃ y ∈ s, 0 < f y := by
  have key : ∀ g : M → ℝ, MDifferentiableAt I 𝓘(ℝ, ℝ) g x → g x = 0 →
      mfderiv I 𝓘(ℝ, ℝ) g x ≠ 0 → ∃ y ∈ s, g y < 0 := by
    intro g hg hg0 hdg
    obtain ⟨v, hv⟩ := exists_regularLevelDirDeriv_neg (I := I) (f := g) (x := x) hdg
    have h1 := eventually_lt_regularLevelChartLine (I := I) hx v hg hv
    rw [hg0] at h1
    have h2 := ((tendsto_regularLevelChartLine (I := I) x v).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).eventually (eventually_mem_nhds_iff.2 hs)
    obtain ⟨t, ht1, ht2⟩ := (h1.and h2).exists
    exact ⟨_, mem_of_mem_nhds ht2, ht1⟩
  refine ⟨key f hf h0 hdf, ?_⟩
  obtain ⟨y, hy, hlt⟩ := key (fun z => -f z) hf.neg (by simp [h0]) (by
    change mfderiv I 𝓘(ℝ, ℝ) (-f) x ≠ 0
    rw [mfderiv_neg]
    exact neg_ne_zero.2 hdf)
  exact ⟨y, hy, by linarith⟩

end DifferentialGeometry
