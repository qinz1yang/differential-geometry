module

public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import DifferentialGeometry.Analysis.Calculus.Cutoff.SmoothReparametrization
public import DifferentialGeometry.Topology.Manifold.CurveExtension

@[expose] public section

noncomputable section

open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem exists_contMDiffAt_hasMFDerivAt_of_tangent (x : M) (v : TangentSpace I x) :
    ∃ c : ℝ → M, ContMDiffAt 𝓘(ℝ, ℝ) I ∞ c 0 ∧ c 0 = x ∧
      HasMFDerivAt 𝓘(ℝ, ℝ) I c 0 ((1 : ℝ →L[ℝ] ℝ).smulRight v) := by
  obtain ⟨γ, hγ, -, hvel⟩ :=
    exists_contMDiff_curve_with_velocity_range_subset (I := I)
      (BoundarylessManifold.isInteriorPoint (I := I) (x := x)) v
      (show (Set.univ : Set M) ∈ 𝓝 x from univ_mem)
  have hbase : γ 0 = x := (TotalSpace.mk.inj hvel).1
  subst x
  refine ⟨γ, hγ.contMDiffAt, rfl, ?_⟩
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0 :=
    hγ.contMDiffAt.mdifferentiableAt (by simp)
  have hderiv : mfderiv 𝓘(ℝ, ℝ) I γ 0 = (1 : ℝ →L[ℝ] ℝ).smulRight v := by
    let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) (0 : ℝ)
    have hv : (mfderiv 𝓘(ℝ, ℝ) I γ 0) (e.symm 1) = v :=
      eq_of_heq (TotalSpace.mk.inj hvel).2
    have hcomp : (mfderiv 𝓘(ℝ, ℝ) I γ 0).comp e.symm.toContinuousLinearMap =
        (1 : ℝ →L[ℝ] ℝ).smulRight v := by
      apply ContinuousLinearMap.ext_ring
      rw [ContinuousLinearMap.comp_apply]
      have hg1 : ((1 : ℝ →L[ℝ] ℝ).smulRight v) (1 : ℝ) = v := by
        simp [ContinuousLinearMap.smulRight_apply]
      rw [hg1]
      exact hv
    have hcomp_apply (r : ℝ) :
        (mfderiv 𝓘(ℝ, ℝ) I γ 0) (e.symm r) = r • v := by
      have h := congrArg (fun L : ℝ →L[ℝ] TangentSpace I (γ 0) => L r) hcomp
      rw [ContinuousLinearMap.comp_apply] at h
      simpa [ContinuousLinearMap.smulRight_apply] using h
    apply ContinuousLinearMap.ext
    intro u
    let r : ℝ := e u
    have hu : u = e.symm r := by
      dsimp [r]
      exact (e.symm_apply_apply u).symm
    rw [hu]
    calc
      (mfderiv 𝓘(ℝ, ℝ) I γ 0) (e.symm r) = r • v := hcomp_apply r
      _ = ((1 : ℝ →L[ℝ] ℝ).smulRight v) (e.symm r) := by
        have harg : (e.symm r : ℝ) = r := rfl
        rw [show e.symm r = (r : ℝ) from harg]
        simp [ContinuousLinearMap.smulRight_apply]
  exact hderiv ▸ hmd.hasMFDerivAt


omit [I.Boundaryless] in
theorem exists_contMDiff_tangentCurve_reparametrization
    {alpha : ℝ → M} {Y : ∀ s, TangentSpace I (alpha s)}
    {K : Set ℝ} {s0 b : ℝ}
    (hKopen : IsOpen K) (hsb : s0 < b) (hseg : Icc s0 b ⊆ K)
    (hfield : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun s : ℝ ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (alpha s) (Y s) : TangentBundle I M)) K) :
    ∃ rho : ℝ → ℝ, ∃ a d : ℝ,
      a < s0 ∧ b < d ∧ ContDiff ℝ ∞ rho ∧
      Set.EqOn rho id (Icc a d) ∧
      (∀ s ∈ Icc a d, HasDerivAt rho 1 s) ∧
      (∀ s : ℝ, rho s ∈ K) ∧
      ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
        (fun s : ℝ ↦
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (alpha (rho s)) (Y (rho s)) : TangentBundle I M)) ∧
      Set.EqOn
        (fun s : ℝ ↦
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (alpha (rho s)) (Y (rho s)) : TangentBundle I M))
        (fun s : ℝ ↦
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (alpha s) (Y s) : TangentBundle I M))
        (Icc a d) := by
  have hcompact : IsCompact (Set.Icc s0 b) := isCompact_Icc
  obtain ⟨δ, hδ, hthick⟩ :=
    hcompact.exists_thickening_subset_open hKopen hseg
  let a₀ : ℝ := s0 - δ / 2
  let d₀ : ℝ := b + δ / 2
  have ha₀ : a₀ < s0 := by dsimp [a₀]; linarith
  have hb₀ : b < d₀ := by dsimp [d₀]; linarith
  have hseg₀ : Set.Icc a₀ d₀ ⊆ K := by
    intro t ht
    apply hthick
    rw [Metric.mem_thickening_iff]
    by_cases hleft : t < s0
    · refine ⟨s0, ⟨le_rfl, hsb.le⟩, ?_⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> dsimp [a₀] at ht ⊢ <;> linarith [ht.1]
    · by_cases hright : b < t
      · refine ⟨b, ⟨hsb.le, le_rfl⟩, ?_⟩
        rw [Real.dist_eq, abs_lt]
        constructor <;> dsimp [d₀] at ht ⊢ <;> linarith [ht.2]
      · have htseg : t ∈ Set.Icc s0 b :=
          ⟨le_of_not_gt hleft, le_of_not_gt hright⟩
        exact ⟨t, htseg, by simpa using hδ⟩
  let a : ℝ := s0 - δ / 4
  let d : ℝ := b + δ / 4
  have ha : a < s0 := by dsimp [a]; linarith
  have hb : b < d := by dsimp [d]; linarith
  have hseg_ad : Set.Icc a d ⊆ Set.Icc a₀ d₀ := by
    intro t ht
    exact ⟨by dsimp [a, a₀] at ht ⊢; linarith [ht.1],
      by dsimp [d, d₀] at ht ⊢; linarith [ht.2]⟩
  let f : ℝ → TangentBundle I M := fun t =>
    TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (alpha t) (Y t)
  obtain ⟨rho, hrho, hrange, hrho_id, hsmooth, hrho_eq⟩ :=
    DifferentialGeometry.exists_contMDiff_reparametrization
      (I := I.tangent) (H := ModelProd H E) hKopen (by linarith : a₀ < d₀) hseg₀
      (by simpa [f] using hfield)
  refine ⟨rho, a, d, ha, hb, hrho, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact hrho_id (hseg_ad ht)
  · intro t ht
    have htIoo : t ∈ Set.Ioo a₀ d₀ := by
      refine ⟨?_, ?_⟩
      · dsimp [a₀, a] at ht ⊢; linarith [ht.1]
      · dsimp [d₀, d] at ht ⊢; linarith [ht.2]
    have heq : rho =ᶠ[𝓝 t] id := by
      filter_upwards [Ioo_mem_nhds htIoo.1 htIoo.2] with u hu
      exact hrho_id (Set.Ioo_subset_Icc_self hu)
    exact (hasDerivAt_id t).congr_of_eventuallyEq heq
  · exact hrange
  · simpa [f, Function.comp_def] using hsmooth
  · intro t ht
    exact hrho_eq (hseg_ad ht)


end Variation
end Riemannian
end Geometry
end DifferentialGeometry
