module

public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskDifferential
public import DifferentialGeometry.Analysis.InnerProductSpace.ConformalComposition
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Topology.Manifold.LocalImmersionFactor

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Function Manifold DifferentialGeometry DifferentialGeometry.Analysis
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry

theorem isConformalMap_of_comp_bilin {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] (G : F →L[ℝ] F →L[ℝ] ℝ) (hsymm : ∀ v w, G v w = G w v)
    (hpos : ∀ v, v ≠ 0 → 0 < G v v) (B : ℂ →L[ℝ] F) (A : ℂ →L[ℝ] ℂ)
    (hBi : Injective B) (hAi : Injective A)
    (hB1 : G (B 1) (B Complex.I) = 0) (hB2 : G (B 1) (B 1) = G (B Complex.I) (B Complex.I))
    (hBA1 : G (B (A 1)) (B (A Complex.I)) = 0)
    (hBA2 : G (B (A 1)) (B (A 1)) = G (B (A Complex.I)) (B (A Complex.I))) :
    IsConformalMap A :=
  DifferentialGeometry.Analysis.InnerProductSpace.isConformalMap_of_comp_bilin
    G hsymm hpos B A hBi hAi hB1 hB2 hBA1 hBA2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem exists_local_factor {U V : ℂ → M} {s t : Set ℂ} (hs : IsOpen s) (ht : IsOpen t)
    (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s) (hV : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ V t)
    {z W : ℂ} (hz : z ∈ s) (hW : W ∈ t)
    (hVi : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) V W))
    (hval : U z = V W) (hgerm : Filter.map U (𝓝 z) ≤ Filter.map V (𝓝 W))
    {O : Set ℂ} (hO : O ∈ 𝓝 W) :
    ∃ (N : Set ℂ) (Φ : ℂ → ℂ), IsOpen N ∧ z ∈ N ∧ N ⊆ s ∧ ContDiffOn ℝ ∞ Φ N ∧ Φ z = W ∧
      MapsTo Φ N (O ∩ t) ∧ ∀ z' ∈ N, U z' = V (Φ z') :=
  DifferentialGeometry.Topology.Manifold.exists_local_factor_of_injective_mfderiv
    hs ht hU hV hz hW hVi hval hgerm hO

omit [TopologicalSpace M] in
theorem map_nhds_eq_of_local_factor {U V : ℂ → M} {Φ : ℂ → ℂ} {N : Set ℂ} (hN : IsOpen N)
    {z : ℂ} (hz : z ∈ N) (hΦ : ContDiffOn ℝ ∞ Φ N) (hfac : ∀ z' ∈ N, U z' = V (Φ z'))
    (hinj : Injective (fderiv ℝ Φ z)) :
    Filter.map U (𝓝 z) = Filter.map V (𝓝 (Φ z)) := by
  have hΦz : ContDiffAt ℝ ∞ Φ z := (hΦ z hz).contDiffAt (hN.mem_nhds hz)
  have hbij : Bijective (fderiv ℝ Φ z) :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let D : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective (fderiv ℝ Φ z).toLinearMap hbij).toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt Φ (D : ℂ →L[ℝ] ℂ) z := by
    have h := hΦz.hasStrictFDerivAt (by simp)
    convert h using 1
    exact ContinuousLinearMap.ext fun v => rfl
  have hmap : Filter.map Φ (𝓝 z) = 𝓝 (Φ z) := hstrict.map_nhds_eq_of_equiv
  have heq : U =ᶠ[𝓝 z] V ∘ Φ := by
    filter_upwards [hN.mem_nhds hz] with z' hz'
    exact hfac z' hz'
  rw [Filter.map_congr heq, ← Filter.map_map, hmap]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem mfderiv_eq_comp_of_local_factor {U V : ℂ → M} {Φ : ℂ → ℂ} {N : Set ℂ}
    (hN : IsOpen N) {z : ℂ} (hz : z ∈ N) (hΦ : ContDiffOn ℝ ∞ Φ N)
    (hfac : ∀ z' ∈ N, U z' = V (Φ z'))
    (hV : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) V (Φ z)) :
    (show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z) =
      (show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) V (Φ z)).comp (fderiv ℝ Φ z) := by
  have heq : U =ᶠ[𝓝 z] V ∘ Φ := by
    filter_upwards [hN.mem_nhds hz] with z' hz'
    exact hfac z' hz'
  have hΦd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z :=
    (((hΦ z hz).contDiffAt (hN.mem_nhds hz)).differentiableAt (by simp)).mdifferentiableAt
  change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z = _
  rw [heq.mfderiv_eq, mfderiv_comp z hV hΦd, mfderiv_eq_fderiv]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem injective_fderiv_of_local_factor {U V : ℂ → M} {Φ : ℂ → ℂ} {N : Set ℂ}
    (hN : IsOpen N) {z : ℂ} (hz : z ∈ N) (hΦ : ContDiffOn ℝ ∞ Φ N)
    (hfac : ∀ z' ∈ N, U z' = V (Φ z'))
    (hV : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) V (Φ z))
    (hUi : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z)) :
    Injective (fderiv ℝ Φ z) := by
  have hcomp := mfderiv_eq_comp_of_local_factor hN hz hΦ hfac hV
  set B : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) V (Φ z) with hBdef
  set A : ℂ →L[ℝ] ℂ := fderiv ℝ Φ z with hAdef
  set D : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z with hDdef
  have hDA : ∀ v : ℂ, D v = B (A v) := fun v => congrArg (fun L : ℂ →L[ℝ] E => L v) hcomp
  intro v w hvw
  apply hUi
  change D v = D w
  rw [hDA, hDA, hvw]

omit [FiniteDimensional ℝ E] in
theorem conformalAt_of_local_factor (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {U V : ℂ → M} {Φ : ℂ → ℂ} {N : Set ℂ} (hN : IsOpen N) {z : ℂ} (hz : z ∈ N)
    (hΦ : ContDiffOn ℝ ∞ Φ N) (hfac : ∀ z' ∈ N, U z' = V (Φ z'))
    (hV : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) V (Φ z))
    (hUi : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z))
    (hVi : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) V (Φ z)))
    (hUc : DiskMapConformalAt g U z) (hVc : DiskMapConformalAt g V (Φ z)) :
    ConformalAt Φ z := by
  have hcomp := mfderiv_eq_comp_of_local_factor hN hz hΦ hfac hV
  have hΦd : DifferentiableAt ℝ Φ z :=
    ((hΦ z hz).contDiffAt (hN.mem_nhds hz)).differentiableAt (by simp)
  have hx : U z = V (Φ z) := hfac z hz
  set B : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) V (Φ z) with hBdef
  set A : ℂ →L[ℝ] ℂ := fderiv ℝ Φ z with hAdef
  set D : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z with hDdef
  have hDA : ∀ v : ℂ, D v = B (A v) := fun v => congrArg (fun L : ℂ →L[ℝ] E => L v) hcomp
  have hAi : Injective A := by
    intro v w hvw
    apply hUi
    change D v = D w
    rw [hDA, hDA, hvw]
  set G₂ : E →L[ℝ] E →L[ℝ] ℝ := g.inner (V (Φ z)) with hG₂
  have hG : (g.inner (U z) : E →L[ℝ] E →L[ℝ] ℝ) = G₂ := by rw [hG₂, hx]
  obtain ⟨hU1, hU2⟩ := hUc
  obtain ⟨hV1, hV2⟩ := hVc
  have hU1' : G₂ (B (A 1)) (B (A Complex.I)) = 0 := by
    rw [← hDA, ← hDA, ← hG]
    exact hU1
  have hU2' : G₂ (B (A 1)) (B (A 1)) = G₂ (B (A Complex.I)) (B (A Complex.I)) := by
    rw [← hDA, ← hDA, ← hG]
    exact hU2
  have hV1' : G₂ (B 1) (B Complex.I) = 0 := hV1
  have hV2' : G₂ (B 1) (B 1) = G₂ (B Complex.I) (B Complex.I) := hV2
  exact ⟨A, hΦd.hasFDerivAt, isConformalMap_of_comp_bilin G₂ (g.symm _) (g.pos _) B A hVi
    hAi hV1' hV2' hU1' hU2'⟩

end DifferentialGeometry.Geometry
