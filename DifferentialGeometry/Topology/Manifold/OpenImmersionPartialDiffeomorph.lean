module

public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Topology.Manifold.InjectiveLocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Manifold

universe u

variable {E : Type*} {E'' : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E'' G}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
  {f : M → N}

theorem exists_partialDiffeomorph_of_open_injOn_immersion [Nonempty M] {S : Set M}
    (hS : IsOpen S) (hf : ∀ y ∈ S, IsImmersionAt I J ∞ f y)
    (hopen : ∀ y ∈ S, 𝓝 (f y) ≤ Filter.map f (𝓝 y)) (hinj : InjOn f S) :
    ∃ d : PartialDiffeomorph I J M N ∞,
      d.source = S ∧ d.target = f '' S ∧ (d : M → N) = f := by
  have hsm : ∀ y ∈ S, ContMDiffAt I J ∞ f y := fun y hy => (hf y hy).contMDiffAt
  let e₀ := hinj.toPartialEquiv f S
  have hopenmap : IsOpenMap (S.domRestrict f) := by
    apply IsOpenMap.of_nhds_le
    intro y
    change 𝓝 (f y.1) ≤ Filter.map (f ∘ Subtype.val) (𝓝 y)
    rw [← Filter.map_map, hS.isOpenEmbedding_subtypeVal.map_nhds_eq]
    exact hopen y.1 y.2
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict e₀
    (fun y hy => (hsm y hy).continuousAt.continuousWithinAt) hopenmap hS
  have hi : ContMDiffOn J I ∞ e.symm e.target := by
    intro y hy
    have hx : e.symm y ∈ S := e.map_target hy
    have himm : IsImmersionAt I J ∞ f (e.symm y) := hf _ hx
    have hcont : ContinuousAt e.symm y := e.continuousAt_symm hy
    have hcomp : ContMDiffAt J J ∞ (f ∘ e.symm) y := by
      have hid : ContMDiffAt J J ∞ (id : N → N) y := contMDiffAt_id
      refine hid.congr_of_eventuallyEq ?_
      filter_upwards [e.open_target.mem_nhds hy] with z hz
      exact e.right_inv hz
    exact ((ContMDiffAt.iff_comp_isImmersionAt (f := e.symm) (x := y) (φ := f) himm).mpr
      ⟨hcont, hcomp⟩).contMDiffWithinAt
  exact ⟨{ toPartialEquiv := e.toPartialEquiv
           open_source := hS
           open_target := e.open_target
           contMDiffOn_toFun := fun y hy => (hsm y hy).contMDiffWithinAt
           contMDiffOn_invFun := hi }, rfl, rfl, rfl⟩

end Manifold

namespace PartialDiffeomorph

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

theorem exists_partialDiffeomorph_of_sphere_prod_Icc
    (F₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Icc (0 : ℝ) 1 → N)
    (hF : ContMDiff ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3) ∞ F₀) (hinj : Injective F₀)
    (hbij : ∀ p, Bijective (mfderiv ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3) F₀ p)) :
    ∃ φ : PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) N ∞,
      φ.source = {p | 0 < p.2 ∧ p.2 < 1} ∧
      ∀ p (hp : p.2 ∈ Icc (0 : ℝ) 1), p ∈ φ.source → φ p = F₀ (p.1, ⟨p.2, hp⟩) := by
  let V : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) := {p | 0 < p.2 ∧ p.2 < 1}
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_snd continuous_const)
  let ι : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Icc (0 : ℝ) 1 :=
    Prod.map id (Set.projIcc (0 : ℝ) 1 zero_le_one)
  let g := F₀ ∘ ι
  have hpr : ∀ s : ℝ, 0 < s → s < 1 →
      ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (Set.projIcc (0 : ℝ) 1 zero_le_one) s := fun s h0 h1 =>
    (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1)).contMDiffAt
      (Icc_mem_nhds h0 h1)
  have hι : ∀ p ∈ V, ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod (𝓡∂ 1)) ∞ ι p := fun p hp =>
    contMDiffAt_id.prodMap (hpr p.2 hp.1 hp.2)
  have hg : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ g V := fun p hp =>
    ((hF.contMDiffAt).comp p (hι p hp)).contMDiffWithinAt
  have hprBij : ∀ s : ℝ, 0 < s → s < 1 →
      Bijective (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 1) (Set.projIcc (0 : ℝ) 1 zero_le_one) s) := by
    intro s h0 h1
    have hev : (fun z : Icc (0 : ℝ) 1 => (z : ℝ)) ∘ Set.projIcc (0 : ℝ) 1 zero_le_one =ᶠ[𝓝 s] id := by
      filter_upwards [Icc_mem_nhds h0 h1] with t ht
      exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ht)
    have hcomp := mfderiv_comp s
      ((contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)).mdifferentiableAt (by simp))
      ((hpr s h0 h1).mdifferentiableAt (by simp))
    rw [hev.mfderiv_eq, mfderiv_id] at hcomp
    have hinj' : Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 1) (Set.projIcc (0 : ℝ) 1 zero_le_one) s) := by
      intro v w hvw
      have h := congrArg (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun z : Icc (0 : ℝ) 1 => (z : ℝ))
        (Set.projIcc (0 : ℝ) 1 zero_le_one s)) hvw
      have hv := DFunLike.congr_fun hcomp v
      have hw := DFunLike.congr_fun hcomp w
      exact hv.trans (h.trans hw.symm)
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 1) (Set.projIcc (0 : ℝ) 1 zero_le_one) s
    have hL : Injective L := hinj'
    have hd : Module.finrank ℝ ℝ = Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) := by simp
    exact ⟨hinj', (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hL⟩
  have hgBij : ∀ p ∈ V, Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) g p) := by
    intro p hp
    rw [show g = F₀ ∘ ι from rfl, mfderiv_comp p (hF.mdifferentiableAt (by simp))
      ((hι p hp).mdifferentiableAt (by simp))]
    refine (hbij _).comp ?_
    rw [mfderiv_prodMap mdifferentiableAt_id ((hpr p.2 hp.1 hp.2).mdifferentiableAt (by simp)),
      mfderiv_id]
    exact Function.bijective_id.prodMap (hprBij p.2 hp.1 hp.2)
  have hlocal : IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ g V := by
    intro p
    have hb := hgBij p.val p.property
    have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by simp
    let A : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (LinearEquiv.ofBijective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) g p.val).toLinearMap
        hb).toContinuousLinearEquiv
    exact DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv g hg hV p.val p.property A
      ((hg.contMDiffAt (hV.mem_nhds p.property)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hinjOn : InjOn g V := by
    intro p hp q hq h
    have h' := hinj h
    have h2 : ((Set.projIcc (0 : ℝ) 1 zero_le_one p.2 : Icc (0 : ℝ) 1) : ℝ) =
        Set.projIcc (0 : ℝ) 1 zero_le_one q.2 := congrArg (fun r => (r.2 : ℝ)) h'
    rw [Set.projIcc_of_mem _ ⟨hp.1.le, hp.2.le⟩, Set.projIcc_of_mem _ ⟨hq.1.le, hq.2.le⟩] at h2
    have h1 := congrArg Prod.fst h'
    exact Prod.ext h1 h2
  have hne : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :=
    ⟨(⟨EuclideanSpace.single 0 1, by simp⟩, 0)⟩
  obtain ⟨φ, hsrc, -, hφ⟩ := DifferentialGeometry.Topology.Manifold.exists_partialDiffeomorph_of_injOn hV hlocal hinjOn
  refine ⟨φ, hsrc, fun p hp _ => ?_⟩
  rw [hφ]
  change F₀ (p.1, Set.projIcc (0 : ℝ) 1 zero_le_one p.2) = _
  rw [Set.projIcc_of_mem _ hp]

end PartialDiffeomorph

