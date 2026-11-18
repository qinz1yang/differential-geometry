module

public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Geometry.Manifold.Instances.Real
public import DifferentialGeometry.Analysis.Calculus.ManifoldDerivative
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier
public import DifferentialGeometry.Topology.Manifold.InteriorAtlas
public import DifferentialGeometry.Topology.Manifold.InteriorEmbedding
public import DifferentialGeometry.Analysis.Calculus.AdjustmentStepPointwise

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function Manifold
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem mfderiv_comp_ne_zero_of_deriv_ne_zero {f : M → ℝ} {φ : ℝ → ℝ} {p : M} {c : ℝ}
    (hφ : HasDerivAt φ c (f p)) (hc : c ≠ 0)
    (hf : mfderiv I 𝓘(ℝ, ℝ) f p ≠ 0) :
    mfderiv I 𝓘(ℝ, ℝ) (φ ∘ f) p ≠ 0 := by
  have hfd : MDifferentiableAt I 𝓘(ℝ, ℝ) f p := by
    by_contra h
    exact hf (mfderiv_zero_of_not_mdifferentiableAt h)
  let L : TangentSpace I p →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) f p
  have hL : HasMFDerivAt I 𝓘(ℝ, ℝ) f p L := hfd.hasMFDerivAt
  have hφL : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ (f p)
      (ContinuousLinearMap.toSpanSingleton ℝ c) := hφ.hasFDerivAt.hasMFDerivAt
  have hcomp := hφL.comp p hL
  intro hzero
  rw [hcomp.mfderiv] at hzero
  obtain ⟨v, hv⟩ : ∃ v : TangentSpace I p, mfderiv I 𝓘(ℝ, ℝ) f p v ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (ContinuousLinearMap.ext h)
  have hvL : L v ≠ 0 := by
    change mfderiv I 𝓘(ℝ, ℝ) f p v ≠ 0
    exact hv
  have happ : ((ContinuousLinearMap.toSpanSingleton ℝ c).comp L) v = 0 :=
    congrArg (fun M : TangentSpace I p →L[ℝ] ℝ => M v) hzero
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply] at happ
  exact (smul_ne_zero hvL hc) happ

end DifferentialGeometry

namespace DifferentialGeometry.Analysis

section Rank

variable {EM HM M EF HF F : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup EF] [NormedSpace ℝ EF] [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  [TopologicalSpace F] [ChartedSpace HF F] {k : ℕ}

theorem mfderiv_ne_zero_of_comp_fst {φ : EuclideanSpace ℝ (Fin k) × F → M} {G : M → ℝ}
    {h : EuclideanSpace ℝ (Fin k) → ℝ} {x₀ : EuclideanSpace ℝ (Fin k) × F}
    (hφ : MDifferentiableAt ((𝓡 k).prod IF) IM φ x₀)
    (hG : MDifferentiableAt IM 𝓘(ℝ, ℝ) G (φ x₀)) (hcomp : ∀ x, G (φ x) = h x.1)
    (hh : DifferentiableAt ℝ h x₀.1) (hh0 : fderiv ℝ h x₀.1 ≠ 0) :
    mfderiv IM 𝓘(ℝ, ℝ) G (φ x₀) ≠ 0 := by
  intro hG0
  have hd : MDifferentiableAt (𝓡 k) 𝓘(ℝ, ℝ) h x₀.1 := hh.mdifferentiableAt
  have e1 : mfderiv ((𝓡 k).prod IF) 𝓘(ℝ, ℝ) (G ∘ φ) x₀ =
      (mfderiv IM 𝓘(ℝ, ℝ) G (φ x₀)).comp (mfderiv ((𝓡 k).prod IF) IM φ x₀) :=
    mfderiv_comp x₀ hG hφ
  have e2 : mfderiv ((𝓡 k).prod IF) 𝓘(ℝ, ℝ) (h ∘ Prod.fst) x₀ =
      (mfderiv (𝓡 k) 𝓘(ℝ, ℝ) h x₀.1).comp (mfderiv ((𝓡 k).prod IF) (𝓡 k) Prod.fst x₀) :=
    mfderiv_comp x₀ hd mdifferentiableAt_fst
  have e3 : G ∘ φ = h ∘ Prod.fst := funext hcomp
  obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ h x₀.1 v ≠ 0 := by
    by_contra hcon
    exact hh0 (ContinuousLinearMap.ext fun v => not_not.mp fun hv => hcon ⟨v, hv⟩)
  have hfst : mfderiv ((𝓡 k).prod IF) (𝓡 k) Prod.fst x₀ =
      ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin k)) EF := mfderiv_fst
  have hmh : mfderiv (𝓡 k) 𝓘(ℝ, ℝ) h x₀.1 = fderiv ℝ h x₀.1 := mfderiv_eq_fderiv
  have h2 : mfderiv ((𝓡 k).prod IF) 𝓘(ℝ, ℝ) (h ∘ Prod.fst) x₀
      ((v, (0 : EF)) : EuclideanSpace ℝ (Fin k) × EF) = fderiv ℝ h x₀.1 v := by
    rw [e2, hfst, hmh]
    rfl
  have h1 : mfderiv ((𝓡 k).prod IF) 𝓘(ℝ, ℝ) (G ∘ φ) x₀
      ((v, (0 : EF)) : EuclideanSpace ℝ (Fin k) × EF) = 0 := by
    rw [e1, hG0]
    rfl
  rw [e3] at h1
  exact hv (h2.symm.trans h1)

end Rank

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem surjective_mfderiv_of_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f f' : M → F} (h : f = f') {x : M}
    (hs : Function.Surjective (mfderiv I 𝓘(ℝ, F) f' x)) :
    Function.Surjective (mfderiv I 𝓘(ℝ, F) f x) := by
  subst h
  exact hs

theorem clm_comp_mfderiv_ne_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → F} (L : F →L[ℝ] ℝ) {p : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f p)
    (h : mfderiv I 𝓘(ℝ, ℝ) (L ∘ f) p ≠ 0) :
    L.comp (mfderiv I 𝓘(ℝ, F) f p) ≠ 0 := by
  have h1 := mfderiv_comp p L.mdifferentiableAt hf
  rw [L.mfderiv_eq] at h1
  intro h0
  apply h
  rw [h1]
  exact h0

theorem fderiv_ne_zero_of_comp_fst {EF HF F : Type*} [NormedAddCommGroup EF]
    [NormedSpace ℝ EF] [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
    [TopologicalSpace F] [ChartedSpace HF F]
    {k : ℕ} {φ : EuclideanSpace ℝ (Fin k) × F → M} {G : M → ℝ}
    {h : EuclideanSpace ℝ (Fin k) → ℝ} {x₀ : EuclideanSpace ℝ (Fin k) × F}
    (hφ : MDifferentiableAt ((𝓡 k).prod IF) I φ x₀)
    (hφs : Function.Surjective (mfderiv ((𝓡 k).prod IF) I φ x₀))
    (hG : MDifferentiableAt I 𝓘(ℝ, ℝ) G (φ x₀))
    (hG0 : mfderiv I 𝓘(ℝ, ℝ) G (φ x₀) ≠ 0)
    (hcomp : ∀ x, G (φ x) = h x.1) : fderiv ℝ h x₀.1 ≠ 0 := by
  exact (fderiv_ne_zero_iff_of_surjective_comp_fst (I := IF) (J := I)
    (X := F) (M := M) (k := k) hφ hφs hG hcomp).1 hG0

theorem surjective_mfderiv_congr_eventually {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f f' : M → F} {x : M} (h : f =ᶠ[𝓝 x] f')
    (hs : Function.Surjective (mfderiv I 𝓘(ℝ, F) f' x)) :
    Function.Surjective (mfderiv I 𝓘(ℝ, F) f x) := by
  rw [h.mfderiv_eq]
  exact hs

theorem mvfderiv_comp_real {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : M → ℝ} {x : M} (hU : MDifferentiableAt I 𝓘(ℝ, ℝ) U x) {G : ℝ → V}
    (hG : DifferentiableAt ℝ G (U x)) (w : TangentSpace I x) :
    mvfderiv I (fun y => G (U y)) x w = fderiv ℝ G (U x) (mvfderiv I U x w) := by
  have h := hG.hasFDerivAt.hasMFDerivAt.comp x hU.hasMFDerivAt
  change mfderiv I 𝓘(ℝ, V) (G ∘ U) x w =
    fderiv ℝ G (U x) (mfderiv I 𝓘(ℝ, ℝ) U x w)
  rw [h.mfderiv]
  rfl

end General

theorem injective_mfderiv_of_injective_mfderiv_comp {E F G H H' H'' M N P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H] [TopologicalSpace H']
    [TopologicalSpace H'']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'} {K : ModelWithCorners ℝ G H''}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
    [TopologicalSpace P] [ChartedSpace H'' P] {f : M → N} {g : N → P} {x : M}
    (hg : MDifferentiableAt J K g (f x)) (hf : MDifferentiableAt I J f x)
    (h : Injective (mfderiv I K (g ∘ f) x)) : Injective (mfderiv I J f x) := by
  rw [mfderiv_comp x hg hf] at h
  exact Injective.of_comp h

section Slice

variable {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M]
  {EF HF F : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} [TopologicalSpace F] [ChartedSpace HF F]

theorem mfderiv_comp_vertical
    {φ : EuclideanSpace ℝ (Fin 1) × F → M} (hφ : IsSmoothEmbedding ((𝓡 1).prod IF) IM ∞ φ)
    {Fd : M → ℝ} (hFd : ContMDiff IM 𝓘(ℝ, ℝ) ∞ Fd) {z₀ : F} {c : ℝ}
    (hzero : ∀ z, Fd (φ (0, z)) = c) (b : EF) :
    mfderiv ((𝓡 1).prod IF) 𝓘(ℝ, ℝ) (Fd ∘ φ) (0, z₀)
      (show TangentSpace ((𝓡 1).prod IF) ((0 : EuclideanSpace ℝ (Fin 1)), z₀) from (0, b)) = 0 := by
  have hA : ContMDiff ((𝓡 1).prod IF) 𝓘(ℝ, ℝ) ∞ (Fd ∘ φ) := hFd.comp hφ.contMDiff
  have hι : MDifferentiableAt IF ((𝓡 1).prod IF)
      (fun z : F => ((0 : EuclideanSpace ℝ (Fin 1)), z)) z₀ :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have hcomp := mfderiv_comp z₀ ((hA (0, z₀)).mdifferentiableAt (by simp)) hι
  have hconst : ((Fd ∘ φ) ∘ fun z : F => ((0 : EuclideanSpace ℝ (Fin 1)), z)) =
      fun _ => c := funext hzero
  have hder := mfderiv_prodMk (I := IF) (I' := 𝓡 1) (I'' := IF)
    (f := fun _ : F => (0 : EuclideanSpace ℝ (Fin 1))) (g := id) (x := z₀)
    mdifferentiableAt_const mdifferentiableAt_id
  rw [hconst] at hcomp
  have h2 := congrArg (fun L => L b) hcomp
  have hmk : mfderiv IF ((𝓡 1).prod IF) (Prod.mk (0 : EuclideanSpace ℝ (Fin 1))) z₀ =
      (mfderiv IF (𝓡 1) (fun _ : F => (0 : EuclideanSpace ℝ (Fin 1))) z₀).prod
        (mfderiv IF IF id z₀) := hder
  rw [mfderiv_const, mfderiv_id] at hmk
  simp only [mfderiv_const, hmk] at h2
  exact h2.symm

theorem mfderiv_comp_horizontal
    {φ : EuclideanSpace ℝ (Fin 1) × F → M} (hφ : IsSmoothEmbedding ((𝓡 1).prod IF) IM ∞ φ)
    {Fd : M → ℝ} (hFd : ContMDiff IM 𝓘(ℝ, ℝ) ∞ Fd) {z₀ : F} (a : EuclideanSpace ℝ (Fin 1)) :
    DifferentiableAt ℝ (fun t : EuclideanSpace ℝ (Fin 1) => Fd (φ (t, z₀))) 0 ∧
    fderiv ℝ (fun t : EuclideanSpace ℝ (Fin 1) => Fd (φ (t, z₀))) 0 a =
      mfderiv ((𝓡 1).prod IF) 𝓘(ℝ, ℝ) (Fd ∘ φ) (0, z₀)
        (show TangentSpace ((𝓡 1).prod IF) ((0 : EuclideanSpace ℝ (Fin 1)), z₀) from (a, 0)) := by
  have hA : ContMDiff ((𝓡 1).prod IF) 𝓘(ℝ, ℝ) ∞ (Fd ∘ φ) := hFd.comp hφ.contMDiff
  have hι : MDifferentiableAt (𝓡 1) ((𝓡 1).prod IF)
      (fun t : EuclideanSpace ℝ (Fin 1) => (t, z₀)) 0 :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hAd : MDifferentiableAt ((𝓡 1).prod IF) 𝓘(ℝ, ℝ) (Fd ∘ φ)
      ((0 : EuclideanSpace ℝ (Fin 1)), z₀) :=
    (hA (0, z₀)).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ)
      ((Fd ∘ φ) ∘ fun t : EuclideanSpace ℝ (Fin 1) => (t, z₀)) 0 := hAd.comp 0 hι
  refine ⟨hg.differentiableAt, ?_⟩
  have hcomp := mfderiv_comp (0 : EuclideanSpace ℝ (Fin 1)) hAd hι
  have hder := mfderiv_prodMk (I := 𝓡 1) (I' := 𝓡 1) (I'' := IF)
    (f := id) (g := fun _ : EuclideanSpace ℝ (Fin 1) => z₀) (x := (0 : EuclideanSpace ℝ (Fin 1)))
    mdifferentiableAt_id mdifferentiableAt_const
  have hmk : mfderiv (𝓡 1) ((𝓡 1).prod IF) (fun t : EuclideanSpace ℝ (Fin 1) => (t, z₀)) 0 =
      (mfderiv (𝓡 1) (𝓡 1) id 0).prod
        (mfderiv (𝓡 1) IF (fun _ : EuclideanSpace ℝ (Fin 1) => z₀) 0) := hder
  rw [mfderiv_const, mfderiv_id] at hmk
  have h2 := congrArg (fun L => L a) hcomp
  simp only [hmk] at h2
  have h3 : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) ((Fd ∘ φ) ∘ fun t : EuclideanSpace ℝ (Fin 1) => (t, z₀)) 0 a =
      fderiv ℝ (fun t : EuclideanSpace ℝ (Fin 1) => Fd (φ (t, z₀))) 0 a := by
    rw [mfderiv_eq_fderiv]
    rfl
  exact h3.symm.trans h2

end Slice

section Kernel

variable {E H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem ker_mfderiv_comp_eq_of_left_inverse {f : M → F} {Θ : F → G}
    {lam : G → F} {p : M} (hf : MDifferentiableAt I 𝓘(ℝ, F) f p)
    (hΘ : DifferentiableAt ℝ Θ (f p)) (hlam : DifferentiableAt ℝ lam (Θ (f p)))
    (hleft : (fun y => lam (Θ (f y))) =ᶠ[𝓝 p] f) :
    LinearMap.ker (mfderiv I 𝓘(ℝ, G) (Θ ∘ f) p).toLinearMap =
      LinearMap.ker (mfderiv I 𝓘(ℝ, F) f p).toLinearMap := by
  have h1 : mfderiv I 𝓘(ℝ, G) (Θ ∘ f) p =
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, G) Θ (f p)).comp (mfderiv I 𝓘(ℝ, F) f p) :=
    mfderiv_comp p hΘ.mdifferentiableAt hf
  have h2 : mfderiv I 𝓘(ℝ, F) (lam ∘ (Θ ∘ f)) p =
      (mfderiv 𝓘(ℝ, G) 𝓘(ℝ, F) lam (Θ (f p))).comp (mfderiv I 𝓘(ℝ, G) (Θ ∘ f) p) :=
    mfderiv_comp p hlam.mdifferentiableAt (hΘ.mdifferentiableAt.comp p hf)
  have h3 : mfderiv I 𝓘(ℝ, F) (lam ∘ (Θ ∘ f)) p = mfderiv I 𝓘(ℝ, F) f p :=
    hleft.mfderiv_eq
  ext v
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · intro h
    have h4 := congrArg (fun T => T v) (h2.symm.trans h3)
    simp only [ContinuousLinearMap.comp_apply] at h4
    exact h4.symm.trans (by rw [h, map_zero]; rfl)
  · intro h
    rw [h1, ContinuousLinearMap.comp_apply, h, map_zero]

end Kernel


section PairConstSub

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

theorem surjective_mfderiv_pair_const_sub {g : M → EuclideanSpace ℝ (Fin 1)} {t : M → ℝ} {x : M}
    (a : ℝ)
    (hg : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) g x)
    (ht : MDifferentiableAt I 𝓘(ℝ, ℝ) t x)
    (hs : Surjective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℝ) (fun z => (g z, t z)) x)) :
    Surjective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℝ) (fun z => (g z, a - t z)) x) := by
  let L : (EuclideanSpace ℝ (Fin 1) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℝ :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) ℝ).prod
      (-(ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) ℝ))
  have hF : HasMFDerivAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℝ) (fun z => (g z, t z)) x
      (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℝ) (fun z => (g z, t z)) x) :=
    (hg.prodMk_space ht).hasMFDerivAt
  have hA := ((L.hasMFDerivAt (x := (g x, t x))).comp x hF).add
    (hasMFDerivAt_const (I := I) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℝ))
      ((0 : EuclideanSpace ℝ (Fin 1)), a) x)
  have heq : (fun z => (g z, a - t z)) =
      ((L ∘ fun z => (g z, t z)) + fun _ => ((0 : EuclideanSpace ℝ (Fin 1)), a)) := by
    funext z
    refine Prod.ext (add_zero _).symm ?_
    change a - t z = -t z + a
    ring
  intro q
  obtain ⟨v, hv⟩ := hs (q.1, -q.2)
  refine ⟨v, ?_⟩
  rw [heq, hA.mfderiv]
  change L (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℝ) (fun z => (g z, t z)) x v) + 0 = q
  rw [hv, add_zero]
  exact Prod.ext rfl (neg_neg _)

end PairConstSub

section PieceInterior

variable {W : Topology.ThreeManifold.CompactCarrier.{0}}

local instance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (W.pieceInterior ⊤) :=
  Manifold.interiorChartedSpace W.model ∞

local instance : IsManifold (𝓡 3) ∞ (W.pieceInterior ⊤) :=
  Manifold.interiorIsManifold W.model ∞

private theorem pieceInterior_isLocalDiffeomorph :
    letI := Manifold.interiorChartedSpace W.model ∞ (M := W.pieceInterior ⊤)
    IsLocalDiffeomorph (𝓡 3) W.model ∞ (Subtype.val : W.pieceInterior ⊤ → W.Carrier) :=
  letI := Manifold.interiorChartedSpace W.model ∞ (M := W.pieceInterior ⊤)
  isLocalDiffeomorph_comp (isLocalDiffeomorph_subtype_val (I := W.model) (W.pieceInterior ⊤))
    (Manifold.interiorAtlasDiffeomorph W.model ∞ (M := W.pieceInterior ⊤)).symm.isLocalDiffeomorph

private theorem mdifferentiableAt_val (x : W.pieceInterior ⊤) :
    MDifferentiableAt (𝓡 3) W.model (Subtype.val : W.pieceInterior ⊤ → W.Carrier) x :=
  (pieceInterior_isLocalDiffeomorph).contMDiff.contMDiffAt.mdifferentiableAt (by simp)

theorem mfderiv_fn_ne_zero (fn : W.Carrier → ℝ) (hfn : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ fn)
    (u : W.pieceInterior ⊤)
    (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun v : W.pieceInterior ⊤ => fn v.1) u)) :
    mfderiv W.model 𝓘(ℝ, ℝ) fn u.1 ≠ 0 := by
  exact Topology.Manifold.mfderiv_ne_zero_of_surjective_comp
    (pieceInterior_isLocalDiffeomorph).contMDiff.contMDiffAt fn hfn hs

private theorem mvfderiv_comp_val' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : W.Carrier → F) (x : W.pieceInterior ⊤)
    (hf : MDifferentiableAt W.model 𝓘(ℝ, F) f x) (u : TangentSpace (𝓡 3) x) :
    mvfderiv (𝓡 3) (fun y : W.pieceInterior ⊤ => f y) x u =
      mvfderiv W.model f x (mfderiv (𝓡 3) W.model Subtype.val x u) := by
  have hval := mdifferentiableAt_val x
  have hcomp := mfderiv_comp (I := 𝓡 3) (I' := W.model) (I'' := 𝓘(ℝ, F)) x hf hval
  change (NormedSpace.fromTangentSpace (f x)).toContinuousLinearMap
      (mfderiv (𝓡 3) 𝓘(ℝ, F) (f ∘ Subtype.val) x u) =
    (NormedSpace.fromTangentSpace (f x)).toContinuousLinearMap
      (mfderiv W.model 𝓘(ℝ, F) f x (mfderiv (𝓡 3) W.model Subtype.val x u))
  rw [hcomp]
  rfl

theorem mvfderiv_clm_comp_subtype {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) (f : W.Carrier → F)
    (x : W.pieceInterior ⊤) (hf : MDifferentiableAt W.model 𝓘(ℝ, F) f x)
    (u : TangentSpace (𝓡 3) x) :
    mvfderiv (𝓡 3) (fun y : W.pieceInterior ⊤ => L (f y)) x u =
      L (mvfderiv W.model f x (mfderiv (𝓡 3) W.model Subtype.val x u)) := by
  have hfL : MDifferentiableAt W.model 𝓘(ℝ, G) (fun y => L (f y)) x :=
    L.differentiableAt.mdifferentiableAt.comp (x := (x : W.Carrier)) hf
  rw [mvfderiv_comp_val' (fun y => L (f y)) x hfL u]
  have h := mvfderiv_comp_apply_of_differentiableAt (I := W.model) (Ψ := L) hf
    L.differentiableAt (mfderiv (𝓡 3) W.model Subtype.val x u)
  rw [ContinuousLinearMap.fderiv] at h
  exact h

end PieceInterior

end DifferentialGeometry.Analysis
