module

public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent

public section

set_option autoImplicit false

noncomputable section

open Set Filter Function Manifold
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry

variable {E F H Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
variable {E' H' P : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {IP : ModelWithCorners ℝ E' H'}
  [TopologicalSpace P] [ChartedSpace H' P] [IsManifold IP ∞ P]

omit [FiniteDimensional ℝ E] in
theorem isOpen_setOf_surjective_mfderiv_slice
    (h : Y × P → F) (hh : ContMDiff (I.prod IP) 𝓘(ℝ, F) ∞ h) :
    IsOpen {x : Y × P | Surjective (mfderiv I 𝓘(ℝ, F) (fun y => h (y, x.2)) x.1)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x₀ hx₀
  let A : Y × P → E →L[ℝ] F :=
    inTangentCoordinates I 𝓘(ℝ, F) Prod.fst h
      (fun x => mfderiv I 𝓘(ℝ, F) (fun y => h (y, x.2)) x.1) x₀
  have hbase : ContMDiffAt ((I.prod IP).prod I) 𝓘(ℝ, F) ∞
      (fun q : (Y × P) × Y => h (q.2, q.1.2)) (x₀, x₀.1) :=
    (hh _).comp _ (contMDiffAt_snd.prodMk contMDiffAt_fst.snd)
  have hA : ContinuousAt A x₀ :=
    (hbase.mfderiv (fun x : Y × P => fun y : Y => h (y, x.2)) Prod.fst
      contMDiffAt_fst (by simp : (0 : ℕ∞ω) + 1 ≤ ∞)).continuousAt
  have hA₀ : A x₀ = mfderiv I 𝓘(ℝ, F) (fun y => h (y, x₀.2)) x₀.1 := by
    dsimp only [A]
    erw [inTangentCoordinates_eq_mfderiv_comp_abuse (f := Prod.fst)
      (g := h) (x₀ := x₀) (x := x₀) (mem_chart_source H x₀.1)
      (mem_chart_source F (h x₀))]
    simp only [mfderiv_extChartAt_self,
      mfderivWithin_range_extChartAt_symm]
    ext v
    rfl
  have hAsurj : Surjective (A x₀) := by
    rw [hA₀]
    exact hx₀
  let hsplit := ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional hAsurj
  let R := hsplit.rightInverse
  have hAR : (A x₀).comp R = ContinuousLinearMap.id ℝ F := by
    ext v
    exact hsplit.rightInverse_rightInverse v
  have hnear : ∀ᶠ x in 𝓝 x₀, ((A x).comp R).IsInvertible := by
    change (fun x => (A x).comp R) ⁻¹'
      {L : F →L[ℝ] F | L.IsInvertible} ∈ 𝓝 x₀
    apply (hA.clm_comp (continuousAt_const (y := R))).preimage_mem_nhds
    apply ContinuousLinearEquiv.isOpen.mem_nhds
    rw [hAR]
    exact ⟨ContinuousLinearEquiv.refl ℝ F, rfl⟩
  have hsource : ∀ᶠ x : Y × P in 𝓝 x₀, x.1 ∈ (chartAt H x₀.1).source :=
    continuous_fst.continuousAt.eventually
      ((chartAt H x₀.1).open_source.mem_nhds (mem_chart_source H x₀.1))
  have htarget : ∀ᶠ x in 𝓝 x₀, h x ∈ (chartAt F (h x₀)).source :=
    hh.continuous.continuousAt.eventually
      ((chartAt F (h x₀)).open_source.mem_nhds (mem_chart_source F (h x₀)))
  filter_upwards [hnear, hsource, htarget] with x hx hxs hxt
  have hsurj : Surjective (A x) := by
    intro v
    obtain ⟨w, hw⟩ := hx.surjective v
    exact ⟨R w, hw⟩
  dsimp only [A] at hsurj
  erw [inTangentCoordinates_eq_mfderiv_comp (f := Prod.fst)
    (g := h) (x₀ := x₀) (x := x) hxs hxt] at hsurj
  let L := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) (h x₀)) (h x)
  have hL : L.IsInvertible := isInvertible_mfderiv_extChartAt
    (by simpa only [extChartAt_source] using hxt)
  intro v
  obtain ⟨w, hw⟩ := hsurj (L v)
  refine ⟨mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀.1).symm (range I)
    (extChartAt I x₀.1 x.1) w, ?_⟩
  exact hL.injective hw

end DifferentialGeometry.Geometry
