module

public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import DifferentialGeometry.Topology.Manifold.ImmersionCriterion

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Manifold Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

theorem exists_isotopy_graph_to_section
    (φ : PartialDiffeomorph (I.prod 𝓘(ℝ)) (𝓡 3) (B × ℝ) M ∞)
    {a : ℝ} (ha : 0 < a)
    (hsource : univ ×ˢ Ioo (-a) a ⊆ φ.source)
    (h : B → ℝ) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (hrange : ∀ x, h x ∈ Ioo (-a) a)
    {U : Set M} (hU : φ '' (univ ×ˢ Ioo (-a) a) ⊆ U) :
    ∃ H : ℝ × B → M,
      (∀ x, H x = φ (x.2, (1 - x.1) * h x.2)) ∧
      ContMDiffOn (𝓘(ℝ).prod I) (𝓡 3) ∞ H (Icc (0 : ℝ) 1 ×ˢ univ) ∧
      (∀ x, H (0, x) = φ (x, h x)) ∧
      (∀ x, H (1, x) = φ (x, 0)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, IsSmoothEmbedding I (𝓡 3) ∞ (fun x => H (s, x))) ∧
      (∀ x ∈ Icc (0 : ℝ) 1 ×ˢ univ, H x ∈ U) := by
  let H : ℝ × B → M := fun z => φ (z.2, (1 - z.1) * h z.2)
  have hmem (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x : B) :
      (x, (1 - s) * h x) ∈ univ ×ˢ Ioo (-a) a := by
    refine ⟨mem_univ _, ?_⟩
    have hzero : (0 : ℝ) ∈ Ioo (-a) a := ⟨by linarith, ha⟩
    have hconv := (convex_Ioo (-a) a) (hrange x) hzero
      (by linarith [hs.2]) hs.1 (by ring : (1 - s) + s = 1)
    simpa only [smul_eq_mul, mul_zero, add_zero] using hconv
  have hΦ : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ)) ∞
      (fun z : ℝ × B => (z.2, (1 - z.1) * h z.2)) :=
    contMDiff_snd.prodMk ((contMDiff_const.sub contMDiff_fst).mul (hh.comp contMDiff_snd))
  have hH : ContMDiffOn (𝓘(ℝ).prod I) (𝓡 3) ∞ H (Icc (0 : ℝ) 1 ×ˢ univ) :=
    φ.contMDiffOn_toFun.comp hΦ.contMDiffOn
      (fun z hz => hsource (hmem z.1 hz.1 z.2))
  have hγemb (s : ℝ) : IsEmbedding (fun x : B => (x, (1 - s) * h x)) :=
    Function.LeftInverse.isEmbedding (f := Prod.fst)
      (g := fun x : B => (x, (1 - s) * h x)) (fun x => rfl) continuous_fst
      (continuous_id.prodMk (continuous_const.mul hh.continuous))
  have hφemb : IsEmbedding (φ.source.domRestrict φ.toFun) :=
    φ.toOpenPartialHomeomorph.isEmbedding_restrict
  have hsliceEmb (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      IsEmbedding (fun x : B => H (s, x)) := by
    let f : B → φ.source :=
      fun x => ⟨(x, (1 - s) * h x), hsource (hmem s hs x)⟩
    have hfcont : Continuous f :=
      (continuous_id.prodMk (continuous_const.mul hh.continuous)).subtype_mk _
    have hfemb : IsEmbedding f := by
      apply IsEmbedding.of_comp (g := (Subtype.val : φ.source → B × ℝ)) hfcont
        continuous_subtype_val
      have hgf : ((Subtype.val : φ.source → B × ℝ) ∘ f) =
          fun x : B => (x, (1 - s) * h x) := rfl
      rw [hgf]
      exact hγemb s
    have hcomp : (fun x : B => H (s, x)) = (φ.source.domRestrict φ.toFun) ∘ f := rfl
    rw [hcomp]
    exact hφemb.comp hfemb
  have hsliceCont (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ContMDiff I (𝓡 3) ∞ (fun x : B => H (s, x)) := by
    have hf : ContMDiff I (I.prod 𝓘(ℝ)) ∞
        (fun x : B => (x, (1 - s) * h x)) :=
      contMDiff_id.prodMk (contMDiff_const.mul hh)
    exact contMDiffOn_univ.mp (φ.contMDiffOn_toFun.comp hf.contMDiffOn
      (fun x _ => hsource (hmem s hs x)))
  have hslice_mfderiv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x : B) :
      Function.Injective (mfderiv I (𝓡 3) (fun x => H (s, x)) x) := by
    let f : B → B × ℝ := fun x => (x, (1 - s) * h x)
    have hf : ContMDiff I (I.prod 𝓘(ℝ)) ∞ f :=
      contMDiff_id.prodMk (contMDiff_const.mul hh)
    have hf_inj : Function.Injective (mfderiv I (I.prod 𝓘(ℝ)) f x) := by
      intro v w hvw
      have hderiv := mfderiv_comp x
        (mdifferentiableAt_fst : MDifferentiableAt (I.prod 𝓘(ℝ)) I Prod.fst (f x))
        (hf.mdifferentiable (by simp) x)
      rw [show Prod.fst ∘ f = id from rfl, mfderiv_id] at hderiv
      have hv := DFunLike.congr_fun hderiv v
      have hw := DFunLike.congr_fun hderiv w
      change v = (mfderiv (I.prod 𝓘(ℝ)) I Prod.fst (f x))
        (mfderiv I (I.prod 𝓘(ℝ)) f x v) at hv
      change w = (mfderiv (I.prod 𝓘(ℝ)) I Prod.fst (f x))
        (mfderiv I (I.prod 𝓘(ℝ)) f x w) at hw
      exact hv.trans ((congrArg
        (fun z => mfderiv (I.prod 𝓘(ℝ)) I Prod.fst (f x) z) hvw).trans hw.symm)
    have hφmd : MDifferentiableAt (I.prod 𝓘(ℝ)) (𝓡 3) φ (f x) :=
      φ.mdifferentiableAt (by simp) (hsource (hmem s hs x))
    have hmd : φ.toOpenPartialHomeomorph.MDifferentiable (I.prod 𝓘(ℝ)) (𝓡 3) :=
      ⟨φ.contMDiffOn_toFun.mdifferentiableOn (by simp),
        φ.contMDiffOn_invFun.mdifferentiableOn (by simp)⟩
    change Function.Injective (mfderiv I (𝓡 3) (φ ∘ f) x)
    rw [mfderiv_comp x hφmd (hf.mdifferentiable (by simp) x)]
    exact (hmd.mfderiv_injective (hsource (hmem s hs x))).comp hf_inj
  have hslice (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      IsSmoothEmbedding I (𝓡 3) ∞ (fun x => H (s, x)) :=
    ⟨isImmersion_of_injective_mfderiv (by decide) (hsliceCont s hs) (hslice_mfderiv s hs),
      hsliceEmb s hs⟩
  refine ⟨H, ?_, hH, ?_, ?_, hslice, ?_⟩
  · intro x
    rfl
  · intro x
    dsimp only [H]
    rw [sub_zero, one_mul]
  · intro x
    dsimp only [H]
    rw [sub_self, zero_mul]
  · rintro ⟨s, x⟩ hx
    exact hU ⟨(x, (1 - s) * h x), hmem s hx.1 x, rfl⟩

end DifferentialGeometry.Topology.Manifold
