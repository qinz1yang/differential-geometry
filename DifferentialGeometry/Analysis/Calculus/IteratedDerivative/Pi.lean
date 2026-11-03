module

public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry

open scoped ContDiff

variable {𝕜 E F : Type*}
  [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

theorem iteratedFDeriv_pi
    {ι : Type*} [Fintype ι] {n : WithTop ℕ∞} {f : ι → E → F} {x : E}
    (hf : ∀ i, ContDiffAt 𝕜 n (f i) x) {r : ℕ} (hr : (r : WithTop ℕ∞) ≤ n) :
    iteratedFDeriv 𝕜 r (fun y i => f i y) x =
      ContinuousMultilinearMap.pi (fun i => iteratedFDeriv 𝕜 r (f i) x) := by
  have hpi : ContDiffAt 𝕜 n (fun y i => f i y) x :=
    contDiffAt_pi' (fun i => hf i)
  ext m i
  rw [ContinuousMultilinearMap.pi_apply]
  have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_left
    (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ι => F) i) hpi hr
  have hfun :
      (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ι => F) i ∘
        fun y (j : ι) => f j y) = f i := rfl
  rw [hfun] at hcomp
  rw [hcomp]
  rfl

theorem continuousOn_iteratedFDeriv_pi
    {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ι → ℝ → E → F} {J : Set ℝ} {V : Set E}
    (hV : IsOpen V)
    (hs : ∀ i t, t ∈ J → ContDiffOn ℝ ∞ (f i t) V)
    (hj : ∀ i r, ContinuousOn
      (fun p : ℝ × E => iteratedFDeriv ℝ r (f i p.1) p.2) (J ×ˢ V))
    (r : ℕ) :
    ContinuousOn (fun p : ℝ × E =>
      iteratedFDeriv ℝ r (fun x i => f i p.1 x) p.2) (J ×ˢ V) := by
  let L : (ι → E [×r]→L[ℝ] F) ≃ₗᵢ[ℝ] (E [×r]→L[ℝ] (ι → F)) :=
    ContinuousMultilinearMap.piₗᵢ _ _
  have hh := L.continuous.comp_continuousOn (continuousOn_pi.mpr fun i => hj i r)
  apply hh.congr
  intro p hp
  exact iteratedFDeriv_pi
    (fun i => (hs i p.1 hp.1 p.2 hp.2).contDiffAt (hV.mem_nhds hp.2))
    (by exact_mod_cast le_top)

end DifferentialGeometry
