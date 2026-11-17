module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.IsBotOne
import all Mathlib.Algebra.Order.Monoid.Canonical.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.NhdsWithin

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Topology.Manifold.SmoothApproximation

theorem contDiffOn_infty_of_inverse_pair
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} {T : Set F} (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    {f : E → F} {g : F → E} (hf : ContDiffOn ℝ ∞ f S) (hg : ContDiffOn ℝ 1 g T)
    (hfS : MapsTo f S T) (hgT : MapsTo g T S)
    (hfg : ∀ y ∈ T, f (g y) = y) (hgf : ∀ x ∈ S, g (f x) = x) :
    ContDiffOn ℝ ∞ g T := by
  have hdf : ∀ x ∈ S, DifferentiableWithinAt ℝ f S x := fun x hx =>
    (hf.differentiableOn (by simp)) x hx
  have hdg : ∀ y ∈ T, DifferentiableWithinAt ℝ g T y := fun y hy =>
    (hg.differentiableOn one_ne_zero) y hy
  have h1 : ∀ y ∈ T, (fderivWithin ℝ f S (g y)).comp (fderivWithin ℝ g T y) =
      ContinuousLinearMap.id ℝ F := by
    intro y hy
    rw [← fderivWithin_comp y (hdf _ (hgT hy)) (hdg y hy) hgT (hT y hy)]
    have e1 : fderivWithin ℝ (f ∘ g) T y = fderivWithin ℝ id T y :=
      fderivWithin_congr (fun z hz => hfg z hz) (hfg y hy)
    rw [e1]
    exact fderivWithin_id (hT y hy)
  have h2 : ∀ y ∈ T, (fderivWithin ℝ g T y).comp (fderivWithin ℝ f S (g y)) =
      ContinuousLinearMap.id ℝ E := by
    intro y hy
    have hx := hgT hy
    have hcomp := fderivWithin_comp (g y) (hdg _ (hfS hx)) (hdf _ hx) hfS (hS _ hx)
    rw [hfg y hy] at hcomp
    have e2 : fderivWithin ℝ (g ∘ f) S (g y) = fderivWithin ℝ id S (g y) :=
      fderivWithin_congr (fun z hz => hgf z hz) (hgf _ hx)
    rw [← hcomp, e2]
    exact fderivWithin_id (hS _ hx)
  let L : ∀ y ∈ T, E ≃L[ℝ] F := fun y hy =>
    ContinuousLinearEquiv.equivOfInverse (fderivWithin ℝ f S (g y)) (fderivWithin ℝ g T y)
      (fun v => by simpa using congrArg (fun T => T v) (h2 y hy))
      (fun w => by simpa using congrArg (fun T => T w) (h1 y hy))
  have hL : ∀ y (hy : y ∈ T), ((L y hy : E ≃L[ℝ] F) : E →L[ℝ] F) = fderivWithin ℝ f S (g y) :=
    fun _ _ => rfl
  have hform : ∀ y ∈ T, fderivWithin ℝ g T y =
      ContinuousLinearMap.inverse (fderivWithin ℝ f S (g y)) := by
    intro y hy
    rw [← hL y hy, ContinuousLinearMap.inverse_equiv]
    rfl
  rw [contDiffOn_infty]
  intro m
  induction m with
  | zero => exact hg.of_le (by simp)
  | succ m ih =>
    have hcast : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 := by push_cast; rfl
    rw [hcast, contDiffOn_succ_iff_fderivWithin hT]
    refine ⟨hg.differentiableOn one_ne_zero, by simp, ?_⟩
    have hDf : ContDiffOn ℝ m (fun x => fderivWithin ℝ f S x) S :=
      hf.fderivWithin hS (by exact_mod_cast le_top)
    have hcomp : ContDiffOn ℝ m (fun y => fderivWithin ℝ f S (g y)) T := hDf.comp ih hgT
    have hinv : ContDiffOn ℝ m
        (fun y => ContinuousLinearMap.inverse (fderivWithin ℝ f S (g y))) T := by
      intro y hy
      have hat : ContDiffAt ℝ m ContinuousLinearMap.inverse
          (fderivWithin ℝ f S (g y)) := by
        rw [← hL y hy]
        exact contDiffAt_map_inverse (L y hy)
      exact hat.comp_contDiffWithinAt y (hcomp y hy)
    exact hinv.congr fun y hy => hform y hy

theorem contDiffOn_of_leftInverse_of_invertible
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} {T : Set F} (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    {f : E → F} {g : F → E} (hf : ContDiffOn ℝ ∞ f S) (hg : ContinuousOn g T)
    (hfS : MapsTo f S T) (hgT : MapsTo g T S)
    (hfg : ∀ y ∈ T, f (g y) = y) (hgf : ∀ x ∈ S, g (f x) = x)
    (hinv : ∀ x ∈ S, ∃ e : E ≃L[ℝ] F, (e : E →L[ℝ] F) = fderivWithin ℝ f S x) :
    ContDiffOn ℝ ∞ g T := by
  have hderiv : ∀ y ∈ T, HasFDerivWithinAt g
      (ContinuousLinearMap.inverse (fderivWithin ℝ f S (g y))) T y := by
    intro y hy
    obtain ⟨e, he⟩ := hinv (g y) (hgT hy)
    have hf' : HasFDerivWithinAt f (e : E →L[ℝ] F) S (g y) := by
      rw [he]
      exact ((hf.differentiableOn (by simp)) (g y) (hgT hy)).hasFDerivWithinAt
    rw [← he, ContinuousLinearMap.inverse_equiv]
    exact hf'.of_local_left_inverse ((hg y hy).tendsto_nhdsWithin hgT) hy
      (eventually_nhdsWithin_of_forall hfg)
  have hdiff : DifferentiableOn ℝ g T := fun y hy => (hderiv y hy).differentiableWithinAt
  have heq : ∀ y ∈ T, fderivWithin ℝ g T y =
      ContinuousLinearMap.inverse (fderivWithin ℝ f S (g y)) :=
    fun y hy => (hderiv y hy).fderivWithin (hT y hy)
  have hcontD : ContinuousOn (fun x => fderivWithin ℝ f S x) S :=
    hf.continuousOn_fderivWithin hS (by simp)
  have hcont : ContinuousOn (fun y => fderivWithin ℝ g T y) T := by
    refine ContinuousOn.congr (f := fun y =>
      ContinuousLinearMap.inverse (fderivWithin ℝ f S (g y))) ?_ heq
    intro y hy
    obtain ⟨e, he⟩ := hinv (g y) (hgT hy)
    have hinvc : ContinuousAt (ContinuousLinearMap.inverse : (E →L[ℝ] F) → (F →L[ℝ] E))
        (fderivWithin ℝ f S (g y)) := by
      rw [← he]
      exact (contDiffAt_map_inverse (n := 0) e).continuousAt
    exact ContinuousAt.comp_continuousWithinAt (g := ContinuousLinearMap.inverse)
      (f := fun y => fderivWithin ℝ f S (g y)) hinvc ((hcontD.comp hg hgT) y hy)
  have hg1 : ContDiffOn ℝ 1 g T := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderivWithin hT]
    exact ⟨hdiff, by simp, contDiffOn_zero.mpr hcont⟩
  exact contDiffOn_infty_of_inverse_pair hS hT hf hg1 hfS hgT hfg hgf

theorem contMDiffOn_of_leftInverse_of_bijective_mfderiv
    {E H M F G N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace G]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
    {f : M → N} {g : N → M} {A : Set M} {B : Set N} (hA : IsOpen A) (hB : IsOpen B)
    (hf : ContMDiffOn I J ∞ f A) (hfA : MapsTo f A B) (hgB : MapsTo g B A)
    (hfg : ∀ y ∈ B, f (g y) = y) (hgf : ∀ x ∈ A, g (f x) = x) (hg : ContinuousOn g B)
    (hbij : ∀ x ∈ A, Bijective (mfderiv I J f x)) : ContMDiffOn J I ∞ g B := by
  intro y hy
  have hx : g y ∈ A := hgB hy
  have hfy : f (g y) = y := hfg y hy
  refine ContMDiffAt.contMDiffWithinAt ?_
  rw [contMDiffAt_iff]
  refine ⟨hg.continuousAt (hB.mem_nhds hy), ?_⟩
  set φ := extChartAt I (g y) with hφ
  set ψ := extChartAt J y with hψ
  let F' : E → F := ψ ∘ f ∘ φ.symm
  let G' : F → E := φ ∘ g ∘ ψ.symm
  have hO : IsOpen (A ∩ f ⁻¹' ψ.source) :=
    hf.continuousOn.isOpen_inter_preimage hA (isOpen_extChartAt_source y)
  let S1 : Set E := φ.target ∩ φ.symm ⁻¹' (A ∩ f ⁻¹' ψ.source)
  have hS1nhds : ∀ u ∈ S1, S1 ∈ 𝓝[range I] u := by
    intro u hu
    refine inter_mem (extChartAt_target_mem_nhdsWithin_of_mem hu.1)
      (mem_nhdsWithin_of_mem_nhds ?_)
    have hsrc : φ.symm u ∈ φ.source := φ.map_target hu.1
    have h := extChartAt_preimage_mem_nhds' hsrc (hO.mem_nhds hu.2)
    rwa [φ.right_inv hu.1] at h
  have hS1sub : S1 ⊆ range I := fun u hu => extChartAt_target_subset_range _ hu.1
  have hS1 : UniqueDiffOn ℝ S1 := fun u hu => by
    have h := (I.uniqueDiffOn u (hS1sub hu)).inter' (hS1nhds u hu)
    rwa [inter_eq_right.mpr hS1sub] at h
  have hF1 : ContDiffOn ℝ ∞ F' S1 := (contMDiffOn_iff.mp hf).2 (g y) y
  let D : E → E →L[ℝ] F := fun u => fderivWithin ℝ F' S1 u
  have hDc : ContinuousOn D S1 := hF1.continuousOn_fderivWithin hS1 (by simp)
  let Ω : Set (E →L[ℝ] F) := range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F)
  have hΩ : IsOpen Ω := ContinuousLinearEquiv.isOpen
  have hu₀ : φ (g y) ∈ S1 := by
    refine ⟨mem_extChartAt_target _, ?_⟩
    change φ.symm (φ (g y)) ∈ A ∩ f ⁻¹' ψ.source
    rw [φ.left_inv (mem_extChartAt_source _)]
    exact ⟨hx, by rw [mem_preimage, hfy]; exact mem_extChartAt_source y⟩
  have hmd : MDifferentiableAt I J f (g y) :=
    (hf.contMDiffAt (hA.mem_nhds hx)).mdifferentiableAt (by simp)
  have hDu₀ : D (φ (g y)) = mfderiv I J f (g y) := by
    rw [hmd.mfderiv]
    have hw : writtenInExtChartAt I J (g y) f = F' := by
      simp only [writtenInExtChartAt, hfy]
      rfl
    rw [hw]
    exact (fderivWithin_of_mem_nhdsWithin (hS1nhds _ hu₀) (I.uniqueDiffOn _ (hS1sub hu₀))
      ((hF1.differentiableOn (by simp)) _ hu₀)).symm
  have hDΩ : D (φ (g y)) ∈ Ω := by
    rw [hDu₀]
    refine ⟨(LinearEquiv.ofBijective (mfderiv I J f (g y)).toLinearMap
      (hbij (g y) hx)).toContinuousLinearEquiv, ?_⟩
    ext v
    rfl
  let S0 : Set E := S1 ∩ D ⁻¹' Ω
  have hS0rel : ∀ u ∈ S0, S0 ∈ 𝓝[S1] u := fun u hu =>
    inter_mem self_mem_nhdsWithin ((hDc u hu.1).preimage_mem_nhdsWithin (hΩ.mem_nhds hu.2))
  have hS0nhds : ∀ u ∈ S0, S0 ∈ 𝓝[range I] u := fun u hu =>
    nhdsWithin_le_of_mem (hS1nhds u hu.1) (hS0rel u hu)
  have hS0sub : S0 ⊆ range I := fun u hu => hS1sub hu.1
  have hS0 : UniqueDiffOn ℝ S0 := fun u hu => by
    have h := (I.uniqueDiffOn u (hS0sub hu)).inter' (hS0nhds u hu)
    rwa [inter_eq_right.mpr hS0sub] at h
  have hF0 : ContDiffOn ℝ ∞ F' S0 := hF1.mono inter_subset_left
  have hinv0 : ∀ u ∈ S0, ∃ e : E ≃L[ℝ] F, (e : E →L[ℝ] F) = fderivWithin ℝ F' S0 u := by
    intro u hu
    obtain ⟨e, he⟩ := hu.2
    refine ⟨e, ?_⟩
    rw [he]
    exact fderivWithin_of_mem_nhdsWithin (hS0rel u hu) (hS1 u hu.1)
      ((hF0.differentiableOn (by simp)) u hu)
  let T0 : Set F := F' '' S0
  have hT0nhds : ∀ u ∈ S0, T0 ∈ 𝓝[range J] (F' u) := by
    intro u hu
    have hx' : φ.symm u ∈ φ.source := φ.map_target hu.1.1
    have hA' : φ.symm u ∈ A := hu.1.2.1
    have hψ' : f (φ.symm u) ∈ ψ.source := hu.1.2.2
    have hφS0 : φ.source ∩ φ ⁻¹' S0 ∈ 𝓝 (φ.symm u) := by
      refine inter_mem ((isOpen_extChartAt_source (g y)).mem_nhds hx') ?_
      have h := hS0nhds u hu
      rw [← φ.right_inv hu.1.1, ← map_extChartAt_nhds' hx'] at h
      exact h
    have hgy' : g (f (φ.symm u)) = φ.symm u := hgf _ hA'
    have hBy' : f (φ.symm u) ∈ B := hfA hA'
    have hNy : B ∩ ψ.source ∩ g ⁻¹' (φ.source ∩ φ ⁻¹' S0) ∈ 𝓝 (f (φ.symm u)) := by
      refine inter_mem (inter_mem (hB.mem_nhds hBy')
        ((isOpen_extChartAt_source y).mem_nhds hψ')) ?_
      apply (hg.continuousAt (hB.mem_nhds hBy')).preimage_mem_nhds
      rw [hgy']
      exact hφS0
    have himg : ψ '' (B ∩ ψ.source ∩ g ⁻¹' (φ.source ∩ φ ⁻¹' S0)) ⊆ T0 := by
      rintro _ ⟨y'', ⟨⟨hy''B, hy''ψ⟩, hy''φ, hy''S0⟩, rfl⟩
      refine ⟨φ (g y''), hy''S0, ?_⟩
      change ψ (f (φ.symm (φ (g y'')))) = ψ y''
      rw [φ.left_inv hy''φ, hfg y'' hy''B]
    have hmap := map_extChartAt_nhds' (I := J) hψ'
    have hmem : ψ '' (B ∩ ψ.source ∩ g ⁻¹' (φ.source ∩ φ ⁻¹' S0)) ∈
        𝓝[range J] (ψ (f (φ.symm u))) := by
      rw [← hmap]
      exact image_mem_map hNy
    exact mem_of_superset hmem himg
  have hT0sub : T0 ⊆ ψ.target := by
    rintro _ ⟨u, hu, rfl⟩
    exact ψ.map_source hu.1.2.2
  have hT0 : UniqueDiffOn ℝ T0 := by
    rintro _ ⟨u, hu, rfl⟩
    have hr : T0 ⊆ range J := fun v hv => extChartAt_target_subset_range _ (hT0sub hv)
    have h := (J.uniqueDiffOn (F' u) (hr ⟨u, hu, rfl⟩)).inter' (hT0nhds u hu)
    rwa [inter_eq_right.mpr hr] at h
  have hGF : ∀ u ∈ S0, G' (F' u) = u := by
    intro u hu
    change φ (g (ψ.symm (ψ (f (φ.symm u))))) = u
    rw [ψ.left_inv hu.1.2.2, hgf _ hu.1.2.1, φ.right_inv hu.1.1]
  have hG0 : ContinuousOn G' T0 := by
    refine (continuousOn_extChartAt (g y)).comp (hg.comp
      ((continuousOn_extChartAt_symm y).mono hT0sub) ?_) ?_
    · rintro _ ⟨u, hu, rfl⟩
      change ψ.symm (ψ (f (φ.symm u))) ∈ B
      rw [ψ.left_inv hu.1.2.2]
      exact hfA hu.1.2.1
    · rintro _ ⟨u, hu, rfl⟩
      change g (ψ.symm (ψ (f (φ.symm u)))) ∈ φ.source
      rw [ψ.left_inv hu.1.2.2, hgf _ hu.1.2.1]
      exact φ.map_target hu.1.1
  have hG : ContDiffOn ℝ ∞ G' T0 :=
    contDiffOn_of_leftInverse_of_invertible hS0 hT0 hF0 hG0 (mapsTo_image F' S0)
      (by rintro _ ⟨u, hu, rfl⟩; rw [hGF u hu]; exact hu)
      (by rintro _ ⟨u, hu, rfl⟩; rw [hGF u hu]) hGF hinv0
  have hyF : F' (φ (g y)) = ψ y := by
    change ψ (f (φ.symm (φ (g y)))) = ψ y
    rw [φ.left_inv (mem_extChartAt_source _), hfy]
  have hyT : ψ y ∈ T0 := ⟨φ (g y), ⟨hu₀, hDΩ⟩, hyF⟩
  have hnhds := hT0nhds (φ (g y)) ⟨hu₀, hDΩ⟩
  rw [hyF] at hnhds
  exact (hG.contDiffWithinAt hyT).mono_of_mem_nhdsWithin hnhds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

omit [CompleteSpace E] [IsManifold I ∞ M] in
private theorem uniqueDiffOn_extChartAt_image {x : M} {W : Set M} (hW : IsOpen W)
    (hWs : W ⊆ (extChartAt I x).source) : UniqueDiffOn ℝ (extChartAt I x '' W) := by
  rw [(extChartAt I x).image_eq_target_inter_inv_preimage hWs]
  intro z hz
  refine (uniqueDiffOn_extChartAt_target x z hz.1).inter' (mem_nhdsWithin_of_mem_nhds ?_)
  have hzs : (extChartAt I x).symm z ∈ (extChartAt I x).source :=
    (extChartAt I x).map_target hz.1
  have h := extChartAt_preimage_mem_nhds' (I := I) hzs (hW.mem_nhds hz.2)
  rwa [(extChartAt I x).right_inv hz.1] at h

theorem contMDiffOn_diffeomorph_symm_image {k : ℕ∞ω} (hk : 1 ≤ k)
    (h : M ≃ₘ^k⟮I, J⟯ N) {U : Set M} (hU : IsOpen U) (hh : ContMDiffOn I J ∞ h U) :
    ContMDiffOn J I ∞ h.symm (h '' U) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  rintro _ ⟨x, hxU, rfl⟩
  set W : Set M := U ∩ (chartAt H x).source ∩ h ⁻¹' (chartAt H' (h x)).source with hWdef
  have hWo : IsOpen W :=
    (hU.inter (chartAt H x).open_source).inter
      ((chartAt H' (h x)).open_source.preimage h.continuous)
  have hxW : x ∈ W := ⟨⟨hxU, mem_chart_source H x⟩, mem_chart_source H' (h x)⟩
  have hhW : IsOpen (h '' W) := h.toHomeomorph.isOpenMap W hWo
  have hWs : W ⊆ (chartAt H x).source := fun z hz => hz.1.2
  have hWt : MapsTo h W (chartAt H' (h x)).source := fun z hz => hz.2
  have hhWs : h '' W ⊆ (chartAt H' (h x)).source := by
    rintro _ ⟨z, hz, rfl⟩; exact hz.2
  have hhWt : MapsTo h.symm (h '' W) (chartAt H x).source := by
    rintro _ ⟨z, hz, rfl⟩; rw [h.symm_apply_apply]; exact hz.1.2
  have hFsm := (contMDiffOn_iff_of_subset_source hWs hWt).mp (hh.mono fun z hz => hz.1.1)
  have hGk : ContMDiffOn J I 1 h.symm (h '' W) :=
    (h.symm.contMDiff.of_le hk).contMDiffOn
  have hG1 := (contMDiffOn_iff_of_subset_source hhWs hhWt).mp hGk
  have hsrcW : W ⊆ (extChartAt I x).source := by rw [extChartAt_source]; exact hWs
  have hsrchW : h '' W ⊆ (extChartAt J (h x)).source := by rw [extChartAt_source]; exact hhWs
  have hS : UniqueDiffOn ℝ (extChartAt I x '' W) := uniqueDiffOn_extChartAt_image hWo hsrcW
  have hT : UniqueDiffOn ℝ (extChartAt J (h x) '' (h '' W)) :=
    uniqueDiffOn_extChartAt_image hhW hsrchW
  have hmapF : MapsTo (extChartAt J (h x) ∘ h ∘ (extChartAt I x).symm)
      (extChartAt I x '' W) (extChartAt J (h x) '' (h '' W)) := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨h z, ⟨z, hz, rfl⟩, ?_⟩
    simp only [comp_apply, (extChartAt I x).left_inv (hsrcW hz)]
  have hmapG : MapsTo (extChartAt I x ∘ h.symm ∘ (extChartAt J (h x)).symm)
      (extChartAt J (h x) '' (h '' W)) (extChartAt I x '' W) := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨z, hz, ?_⟩
    simp only [comp_apply, (extChartAt J (h x)).left_inv (hsrchW ⟨z, hz, rfl⟩),
      h.symm_apply_apply]
  have hFG : ∀ y ∈ extChartAt J (h x) '' (h '' W),
      (extChartAt J (h x) ∘ h ∘ (extChartAt I x).symm)
        ((extChartAt I x ∘ h.symm ∘ (extChartAt J (h x)).symm) y) = y := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    simp only [comp_apply, (extChartAt J (h x)).left_inv (hsrchW ⟨z, hz, rfl⟩),
      h.symm_apply_apply, (extChartAt I x).left_inv (hsrcW hz)]
  have hGF : ∀ y ∈ extChartAt I x '' W,
      (extChartAt I x ∘ h.symm ∘ (extChartAt J (h x)).symm)
        ((extChartAt J (h x) ∘ h ∘ (extChartAt I x).symm) y) = y := by
    rintro _ ⟨z, hz, rfl⟩
    simp only [comp_apply, (extChartAt I x).left_inv (hsrcW hz),
      (extChartAt J (h x)).left_inv (hsrchW ⟨z, hz, rfl⟩), h.symm_apply_apply]
  have hGsm := contDiffOn_infty_of_inverse_pair hS hT hFsm.2 hG1.2 hmapF hmapG hFG hGF
  have hon : ContMDiffOn J I ∞ h.symm (h '' W) :=
    (contMDiffOn_iff_of_subset_source hhWs hhWt).mpr ⟨hG1.1, hGsm⟩
  exact (hon.contMDiffAt (hhW.mem_nhds ⟨x, hxW, rfl⟩)).contMDiffWithinAt

theorem isLocalDiffeomorphAt_of_eqOn_diffeomorph {k : ℕ∞ω} (hk : 1 ≤ k)
    (h : M ≃ₘ^k⟮I, J⟯ N) {U : Set M} (hU : IsOpen U) (hh : ContMDiffOn I J ∞ h U)
    {f : M → N} (hf : EqOn f h U) {x : M} (hx : x ∈ U) : IsLocalDiffeomorphAt I J ∞ f x :=
  ⟨{ toPartialEquiv := h.toEquiv.toPartialEquivOfImageEq U (h '' U) rfl
     open_source := hU
     open_target := h.toHomeomorph.isOpenMap U hU
     contMDiffOn_toFun := hh
     contMDiffOn_invFun := contMDiffOn_diffeomorph_symm_image hk h hU hh }, hx,
    fun _ hy => hf hy⟩

end DifferentialGeometry.Topology.Manifold.SmoothApproximation
