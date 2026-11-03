module

public import DifferentialGeometry.Topology.Manifold.LinearChartMaps

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Filter
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Topology.Manifold

variable {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {I : ModelWithCorners ℝ EN HN} {Mf : Type*} [TopologicalSpace Mf] [ChartedSpace HN Mf]
  {EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {J : ModelWithCorners ℝ EX HX} {Xs : Type*} [TopologicalSpace Xs] [ChartedSpace HX Xs]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem surjective_mfderiv_of_comp_surjective {ψ : Xs → Mf} {g : Mf → F} (p : Xs)
    {f : Xs → F} (hfg : ∀ q, f q = g (ψ q)) (hψ : MDifferentiableAt J I ψ p)
    (hg : MDifferentiableAt I 𝓘(ℝ, F) g (ψ p))
    (h : Function.Surjective (mfderiv J 𝓘(ℝ, F) f p)) :
    Function.Surjective (mfderiv I 𝓘(ℝ, F) g (ψ p)) := by
  have hff : f = g ∘ ψ := funext hfg
  subst hff
  have hcomp : mfderiv J 𝓘(ℝ, F) (g ∘ ψ) p =
      (mfderiv I 𝓘(ℝ, F) g (ψ p)).comp (mfderiv J I ψ p) := mfderiv_comp p hg hψ
  have h' : Function.Surjective ((mfderiv I 𝓘(ℝ, F) g (ψ p)).comp (mfderiv J I ψ p)) := by
    rw [← hcomp]
    exact h
  exact Function.Surjective.of_comp h'

theorem surjective_mfderiv_subtype_val (U : TopologicalSpace.Opens Mf) {f : Mf → F}
    {g : U → F} (hg : ∀ z : U, g z = f z) (x : U) (hf : MDifferentiableAt I 𝓘(ℝ, F) f (x : Mf))
    (h : Function.Surjective (mfderiv I 𝓘(ℝ, F) f (x : Mf))) :
    Function.Surjective (mfderiv I 𝓘(ℝ, F) g x) := by
  have h0 := mfderiv_comp_subtype_val (I := I) U hg x hf
  intro t
  obtain ⟨v, hv⟩ := h t
  exact ⟨v, (congrArg (fun L => L v) h0).trans hv⟩

variable {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {W : Set H} [ChartedSpace E W]

theorem surjective_mfderiv_of_coord_surjective
    (hval : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, H) ∞ (Subtype.val : W → H)) (κ : H →L[ℝ] E)
    {f : Xs → W} (hf : ContMDiff J 𝓘(ℝ, E) ∞ f) (x : Xs)
    (h : Function.Surjective (mfderiv J 𝓘(ℝ, E) (fun z => κ (f z : H)) x)) :
    Function.Surjective (mfderiv J 𝓘(ℝ, E) f x) := by
  have hfd : MDifferentiableAt J 𝓘(ℝ, E) f x := hf.mdifferentiableAt (by simp)
  have hvd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, H) (Subtype.val : W → H) (f x) :=
    hval.mdifferentiableAt (by simp)
  have hkd : MDifferentiableAt 𝓘(ℝ, H) 𝓘(ℝ, E) κ ((f x : W) : H) :=
    κ.differentiableAt.mdifferentiableAt
  have h1 : mfderiv J 𝓘(ℝ, E) (κ ∘ (Subtype.val : W → H) ∘ f) x =
      (mfderiv 𝓘(ℝ, H) 𝓘(ℝ, E) κ ((f x : W) : H)).comp
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, H) (Subtype.val : W → H) (f x)).comp
          (mfderiv J 𝓘(ℝ, E) f x)) := by
    have hvf : MDifferentiableAt J 𝓘(ℝ, H) ((Subtype.val : W → H) ∘ f) x := hvd.comp x hfd
    rw [mfderiv_comp x hkd hvf, mfderiv_comp x hvd hfd]
    rfl
  let C : E →L[ℝ] E := (mfderiv 𝓘(ℝ, H) 𝓘(ℝ, E) κ ((f x : W) : H)).comp
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, H) (Subtype.val : W → H) (f x))
  have hcomp : Function.Surjective (C.comp (mfderiv J 𝓘(ℝ, E) f x)) := by
    have : mfderiv J 𝓘(ℝ, E) (κ ∘ (Subtype.val : W → H) ∘ f) x =
        C.comp (mfderiv J 𝓘(ℝ, E) f x) := h1
    rw [← this]
    exact h
  have hCs : Function.Surjective C := Function.Surjective.of_comp hcomp
  have hCi : Function.Injective C :=
    (LinearMap.injective_iff_surjective (f := (C : E →ₗ[ℝ] E))).mpr hCs
  intro t
  obtain ⟨v, hv⟩ := hcomp (C t)
  exact ⟨v, hCi hv⟩

end DifferentialGeometry.Topology.Manifold
