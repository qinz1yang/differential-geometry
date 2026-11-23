module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.ODE.ExistUnique

@[expose] public section

section HalfSpaceDerivativeBody

open scoped Topology

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem derivative_comp_eq_id_of_left_inverse_on_halfspace
    {f : E × ℝ → F × ℝ} {g : F × ℝ → E × ℝ} {p : E}
    {A : E × ℝ →L[ℝ] F × ℝ} {B : F × ℝ →L[ℝ] E × ℝ}
    (hf : HasFDerivWithinAt f A {q : E × ℝ | 0 ≤ q.2} (p, 0))
    (hg : HasFDerivWithinAt g B {q : F × ℝ | 0 ≤ q.2} (f (p, 0)))
    (hleft : (g ∘ f) =ᶠ[𝓝[{q : E × ℝ | 0 ≤ q.2}] (p, (0 : ℝ))] id)
    (hmap : ∀ᶠ q in 𝓝[{q : E × ℝ | 0 ≤ q.2}] (p, (0 : ℝ)), 0 ≤ (f q).2) :
    B.comp A = ContinuousLinearMap.id ℝ (E × ℝ) := by
  have hUD : UniqueDiffWithinAt ℝ {q : E × ℝ | 0 ≤ q.2} (p, 0) := by
    simpa only [Set.univ_prod, Set.preimage, Set.mem_Ici] using
      (uniqueDiffWithinAt_univ (𝕜 := ℝ) (x := p)).prod (uniqueDiffWithinAt_Ici 0)
  have hcomp := hg.comp_of_tendsto (p, 0) hf
    (tendsto_nhdsWithin_iff.mpr ⟨hf.continuousWithinAt, hmap⟩)
  exact hUD.eq
    (hcomp.congr_of_eventuallyEq hleft.symm
      (hleft.eq_of_nhdsWithin (by simp)).symm)
    (hasFDerivWithinAt_id (p, 0) {q : E × ℝ | 0 ≤ q.2})

theorem derivative_injective_of_left_inverse_on_halfspace
    {f : E × ℝ → F × ℝ} {g : F × ℝ → E × ℝ} {p : E}
    {A : E × ℝ →L[ℝ] F × ℝ} {B : F × ℝ →L[ℝ] E × ℝ}
    (hf : HasFDerivWithinAt f A {q : E × ℝ | 0 ≤ q.2} (p, 0))
    (hg : HasFDerivWithinAt g B {q : F × ℝ | 0 ≤ q.2} (f (p, 0)))
    (hleft : (g ∘ f) =ᶠ[𝓝[{q : E × ℝ | 0 ≤ q.2}] (p, (0 : ℝ))] id)
    (hmap : ∀ᶠ q in 𝓝[{q : E × ℝ | 0 ≤ q.2}] (p, (0 : ℝ)), 0 ≤ (f q).2) :
    Function.Injective A := by
  have hcomp := derivative_comp_eq_id_of_left_inverse_on_halfspace hf hg hleft hmap
  have hBA (v : E × ℝ) : B (A v) = v :=
    congrArg (fun L : E × ℝ →L[ℝ] E × ℝ => L v) hcomp
  exact Function.LeftInverse.injective hBA

end DifferentialGeometry.Analysis

end HalfSpaceDerivativeBody

section OneSidedUniquenessBody

open Set Filter Topology
open scoped ContDiff

namespace DifferentialGeometry.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem locallyLipschitzOn_open_prod
    {f : E × ℝ → F} {V : Set E} {J : Set ℝ}
    (hV : IsOpen V) (hJ : Convex ℝ J) (hf : ContDiffOn ℝ 1 f (V ×ˢ J)) :
    LocallyLipschitzOn (V ×ˢ J) f := by
  intro x hx
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hx.1)
  let B := Metric.ball x.1 δ ×ˢ (univ : Set ℝ)
  let S := Metric.ball x.1 δ ×ˢ J
  have hsub : S ⊆ V ×ˢ J := prod_mono hδV Subset.rfl
  obtain ⟨K, T, hT, hfT⟩ := ((hf x hx).mono hsub).exists_lipschitzOnWith
    ((convex_ball _ _).prod hJ)
  have hBS : B ∩ (V ×ˢ J) = S := by
    ext z
    exact ⟨fun hz ↦ ⟨hz.1.1, hz.2.2⟩,
      fun hz ↦ ⟨⟨hz.1, mem_univ _⟩, hδV hz.1, hz.2⟩⟩
  have hB : B ∈ 𝓝 x := (Metric.isOpen_ball.prod isOpen_univ).mem_nhds
    ⟨Metric.mem_ball_self hδ, mem_univ _⟩
  have hnhds : 𝓝[S] x = 𝓝[V ×ˢ J] x := by
    rw [← hBS, nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds hB)]
  exact ⟨K, T, hnhds ▸ hT, hfT⟩

theorem eqOn_of_one_sided_integral_curves
    {v : E × ℝ → E × ℝ} {V : Set E} {J : Set ℝ} {a b : ℝ}
    {γ η : ℝ → E × ℝ}
    (hV : IsOpen V) (hJ : Convex ℝ J) (hv : ContDiffOn ℝ 1 v (V ×ˢ J))
    (hγ : ContinuousOn γ (Icc a b))
    (hγd : ∀ t ∈ Ico a b, HasDerivWithinAt γ (v (γ t)) (Ici t) t)
    (hγmem : MapsTo γ (Icc a b) (V ×ˢ J))
    (hη : ContinuousOn η (Icc a b))
    (hηd : ∀ t ∈ Ico a b, HasDerivWithinAt η (v (η t)) (Ici t) t)
    (hηmem : MapsTo η (Icc a b) (V ×ˢ J)) (hinit : γ a = η a) :
    EqOn γ η (Icc a b) := by
  let K := γ '' Icc a b ∪ η '' Icc a b
  have hK : IsCompact K := (isCompact_Icc.image_of_continuousOn hγ).union
    (isCompact_Icc.image_of_continuousOn hη)
  have hKS : K ⊆ V ×ˢ J := union_subset hγmem.image_subset hηmem.image_subset
  obtain ⟨L, hL⟩ := ((locallyLipschitzOn_open_prod hV hJ hv).mono hKS).exists_lipschitzOnWith_of_compact hK
  exact ODE_solution_unique_of_mem_Icc_right (fun _ _ ↦ hL) hγ hγd
    (fun t ht ↦ Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩) hη hηd
    (fun t ht ↦ Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩) hinit

end DifferentialGeometry.Analysis

end OneSidedUniquenessBody

section

noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace OpenPartialHomeomorph

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem fderiv_comp_symm_eq_id
    (e : OpenPartialHomeomorph E F) {z : F} (hz : z ∈ e.target)
    (he : DifferentiableAt ℝ e (e.symm z)) (hi : DifferentiableAt ℝ e.symm z) :
    (fderiv ℝ e (e.symm z)).comp (fderiv ℝ e.symm z) = ContinuousLinearMap.id ℝ F := by
  have hh := (he.hasFDerivAt.comp z hi.hasFDerivAt).fderiv
  have heq : (fun w => e (e.symm w)) =ᶠ[𝓝 z] id := e.eventually_right_inverse hz
  have hd := heq.fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (fun w => e (e.symm w)) z = _ at hh
  rw [hh] at hd
  exact hd.trans fderiv_id

theorem fderiv_ne_zero_of_differentiable_symm [Nontrivial F]
    (e : OpenPartialHomeomorph E F) {z : F} (hz : z ∈ e.target)
    (he : DifferentiableAt ℝ e (e.symm z)) (hi : DifferentiableAt ℝ e.symm z) :
    fderiv ℝ e (e.symm z) ≠ 0 := by
  intro hzero
  have hh := e.fderiv_comp_symm_eq_id hz he hi
  rw [hzero, ContinuousLinearMap.zero_comp] at hh
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  have hc := congrArg (fun L : F →L[ℝ] F => L v) hh
  exact hv hc.symm

end OpenPartialHomeomorph

namespace HasFDerivAt

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E → F} {g : F → E} {f' : E →L[ℝ] F} {g' : F →L[ℝ] E} {x : E}

theorem injective_of_leftInverse (hf : HasFDerivAt f f' x)
    (hg : HasFDerivAt g g' (f x))
    (h : ∀ᶠ y in 𝓝 x, g (f y) = y) : Function.Injective f' := by
  have hcomp : HasFDerivAt (g ∘ f) (g'.comp f') x := HasFDerivAt.comp x hg hf
  have hid : HasFDerivAt (g ∘ f) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).congr_of_eventuallyEq h
  have hderiv : g'.comp f' = ContinuousLinearMap.id ℝ E := hcomp.unique hid
  intro u v huv
  have h1 := congrArg (fun L : E →L[ℝ] E => L u) hderiv
  have h2 := congrArg (fun L : E →L[ℝ] E => L v) hderiv
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
  calc
    u = g' (f' u) := h1.symm
    _ = g' (f' v) := by rw [huv]
    _ = v := h2

end HasFDerivAt

end

end
