module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.Instances.Real
public import DifferentialGeometry.Topology.Morse.RegularLevel.LevelSet
public import DifferentialGeometry.Analysis.Calculus.ImplicitFunction
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Submodule
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Noetherian.Basic
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.UniformSpace.Pi

@[expose] public section

open Set DifferentialGeometry.Topology.Morse
open scoped Manifold ContDiff Topology
set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Manifold.RegularLevel

private theorem exists_euclidean_regular_coordinates {m : ℕ}
    {g : MorseModel (m + 1) → ℝ} {s : Set (MorseModel (m + 1))}
    (hs : IsOpen s) (hg : ContDiffOn ℝ ∞ g s) {x : MorseModel (m + 1)}
    (hx : x ∈ s) (hreg : fderiv ℝ g x ≠ 0) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, MorseModel (m + 1))
      𝓘(ℝ, ℝ × MorseModel m) (MorseModel (m + 1)) (ℝ × MorseModel m) ∞,
      x ∈ Φ.source ∧ Φ.source ⊆ s ∧ ∀ y ∈ Φ.source, (Φ y).1 = g y := by
  have hregL : (fderiv ℝ g x).toLinearMap ≠ 0 := by
    intro h
    apply hreg
    ext v
    exact congrArg (fun f => f v) h
  have hsurj : Function.Surjective (fderiv ℝ g x) := by
    have htop : LinearMap.range (fderiv ℝ g x).toLinearMap = ⊤ :=
      Module.Dual.range_eq_top_of_ne_zero hregL
    intro y
    change y ∈ LinearMap.range (fderiv ℝ g x).toLinearMap
    rw [htop]
    trivial
  have hker : (fderiv ℝ g x).ker.ClosedComplemented :=
    (fderiv ℝ g x).ker_closedComplemented_of_finiteDimensional_range
  obtain ⟨Φ, hxΦ, hΦS, hΦcoord, _⟩ :=
    DifferentialGeometry.Analysis.exists_coordinates_of_surjective_fderiv (n := ∞) (by simp)
      hs hg hx hsurj hker
  have hdim : Module.finrank ℝ (fderiv ℝ g x).ker = m := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero
      (f := (fderiv ℝ g x).toLinearMap) hregL
    have h' : Module.finrank ℝ (fderiv ℝ g x).ker + 1 = m + 1 := by
      simpa only [MorseModel, Module.finrank_fin_fun] using h
    omega
  let e : (fderiv ℝ g x).ker ≃L[ℝ] MorseModel m :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [hdim])
  let A : (ℝ × (fderiv ℝ g x).ker) ≃L[ℝ] (ℝ × MorseModel m) :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr e
  refine ⟨Φ.trans A.toDiffeomorph.toPartialDiffeomorph, ⟨hxΦ, mem_univ _⟩, ?_, ?_⟩
  · intro y hy
    exact hΦS hy.1
  · intro y _
    change (Φ y).1 = g y
    exact hΦcoord y

private def heightSplitDiffeomorph (m : ℕ) (a : ℝ) :
    Diffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, MorseModel m)) 𝓘(ℝ, MorseModel (m + 1))
      (ℝ × MorseModel m) (MorseModel (m + 1)) ∞ where
  toEquiv := (((Equiv.subLeft a).prodCongr (Equiv.refl (MorseModel m))).trans
    (Equiv.prodComm ℝ (MorseModel m))).trans (levelSetSplit m)
  contMDiff_toFun := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact ((levelSetSplit m).toContinuousLinearEquiv.contDiff.comp
      (contDiff_snd.prodMk (contDiff_const.sub contDiff_fst))).contMDiff
  contMDiff_invFun := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    change ContMDiff 𝓘(ℝ, MorseModel (m + 1)) 𝓘(ℝ, ℝ × MorseModel m) ∞
      (fun v => (-v (Fin.last m) + a, levelSetSplitFst m v))
    exact (((contDiff_apply ℝ (fun _ => ℝ) (Fin.last m)).neg.add contDiff_const).prodMk
      (levelSetSplitFst m).contDiff).contMDiff

private theorem heightSplitDiffeomorph_last (m : ℕ) (a : ℝ) (z : ℝ × MorseModel m) :
    heightSplitDiffeomorph m a z (Fin.last m) = a - z.1 := by
  change levelSetSplit m (z.2, a - z.1) (Fin.last m) = a - z.1
  simp [levelSetSplit]

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {m : ℕ} {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless] [IsManifold I ∞ M]

theorem exists_product_coordinates_of_contMDiffOn
    (hdim : Module.finrank ℝ E = m + 1)
    {f : M → ℝ} {s : Set M} (hs : IsOpen s) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f s)
    {x : M} (hx : x ∈ s) (hreg : mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    ∃ Φ : PartialDiffeomorph I (𝓘(ℝ, ℝ).prod (𝓡 m)) M
        (ℝ × EuclideanSpace ℝ (Fin m)) ∞,
      x ∈ Φ.source ∧ Φ.source ⊆ s ∧ ∀ y ∈ Φ.source, (Φ y).1 = f y := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  let L : E ≃L[ℝ] MorseModel (m + 1) := ContinuousLinearEquiv.ofFinrankEq (by
    simpa only [MorseModel, Module.finrank_fin_fun] using hdim)
  let c : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞ := {
    toPartialEquiv := extChartAt I x
    open_source := isOpen_extChartAt_source x
    open_target := isOpen_extChartAt_target x
    contMDiffOn_toFun := by simpa only [extChartAt_source] using
      (contMDiffOn_extChartAt (I := I) (x := x) (n := ∞))
    contMDiffOn_invFun := contMDiffOn_extChartAt_symm x }
  let c' := c.trans L.toDiffeomorph.toPartialDiffeomorph
  let e := c'.toOpenPartialHomeomorph.restrOpen s hs
  let σ : PartialDiffeomorph I 𝓘(ℝ, MorseModel (m + 1)) M (MorseModel (m + 1)) ∞ := {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := c'.contMDiffOn.mono inter_subset_left
    contMDiffOn_invFun := c'.symm.contMDiffOn.mono inter_subset_left }
  have hxσ : x ∈ σ.source := ⟨⟨mem_extChartAt_source x, mem_univ _⟩, hx⟩
  let g : MorseModel (m + 1) → ℝ := f ∘ σ.symm
  have hg : ContDiffOn ℝ ∞ g σ.target :=
    contMDiffOn_iff_contDiffOn.mp
      (hf.comp σ.symm.contMDiffOn (fun y hy => (σ.map_target hy).2))
  have hgx : ContDiffAt ℝ ∞ g (σ x) := hg.contDiffAt (σ.open_target.mem_nhds (σ.map_source hxσ))
  have hgreg : fderiv ℝ g (σ x) ≠ 0 := by
    intro hzero
    have heq : g ∘ σ =ᶠ[𝓝 x] f :=
      Filter.eventuallyEq_of_mem (σ.open_source.mem_nhds hxσ)
        (fun y hy => congrArg f (σ.left_inv hy))
    have hh := mfderiv_comp x (hgx.contMDiffAt.mdifferentiableAt (by simp))
      (σ.mdifferentiableAt (by simp) hxσ)
    erw [heq.mfderiv_eq, mfderiv_eq_fderiv, hzero, ContinuousLinearMap.zero_comp] at hh
    exact hreg hh
  obtain ⟨Ψ, hxΨ, _, hΨcoord⟩ :=
    exists_euclidean_regular_coordinates σ.open_target hg (σ.map_source hxσ) hgreg
  let A : (ℝ × MorseModel m) ≃L[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (EuclideanSpace.equiv (Fin m) ℝ).symm
  let Φ := (σ.trans Ψ).trans A.toDiffeomorph.toPartialDiffeomorph
  refine ⟨Φ, ⟨⟨hxσ, hxΨ⟩, mem_univ _⟩, ?_, ?_⟩
  · intro y hy
    exact hy.1.1.2
  · intro y hy
    change (Ψ (σ y)).1 = f y
    rw [hΨcoord (σ y) hy.1.2]
    exact congrArg f (σ.left_inv hy.1.1)

end General

variable {m : ℕ} {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M]

theorem exists_coordinates_of_contMDiffOn {f : M → ℝ} {s : Set M}
    (hs : IsOpen s) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f s)
    {x : M} (hx : x ∈ s) (hreg : mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) (a : ℝ) :
    ∃ Φ : PartialDiffeomorph I 𝓘(ℝ, MorseModel (m + 1)) M (MorseModel (m + 1)) ∞,
      x ∈ Φ.source ∧ Φ.source ⊆ s ∧
      ∀ y ∈ Φ.source, Φ y (Fin.last m) = a - f y := by
  obtain ⟨Φ, hxΦ, hsub, hcoord⟩ := exists_product_coordinates_of_contMDiffOn (m := m) I
    (by simp [MorseModel]) hs hf hx hreg
  let B : Diffeomorph (𝓡 m) 𝓘(ℝ, MorseModel m)
      (EuclideanSpace ℝ (Fin m)) (MorseModel m) ∞ :=
    (EuclideanSpace.equiv (Fin m) ℝ).toDiffeomorph
  let A : Diffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, MorseModel m))
      (ℝ × EuclideanSpace ℝ (Fin m)) (ℝ × MorseModel m) ∞ :=
    { toEquiv := (Equiv.refl ℝ).prodCongr B.toEquiv
      contMDiff_toFun := contMDiff_fst.prodMk (B.contMDiff.comp contMDiff_snd)
      contMDiff_invFun := contMDiff_fst.prodMk (B.symm.contMDiff.comp contMDiff_snd) }
  let Ψ := (Φ.trans A.toPartialDiffeomorph).trans (heightSplitDiffeomorph m a).toPartialDiffeomorph
  refine ⟨Ψ, ⟨⟨hxΦ, mem_univ _⟩, mem_univ _⟩, ?_, ?_⟩
  · intro y hy
    exact hsub hy.1.1
  · intro y hy
    change heightSplitDiffeomorph m a (A (Φ y)) (Fin.last m) = a - f y
    rw [heightSplitDiffeomorph_last]
    change a - (Φ y).1 = a - f y
    rw [hcoord y hy.1.1]

theorem exists_level_coordinates {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {x : M} {a : ℝ} (hlevel : f x = a) (hreg : mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    ∃ Φ : PartialDiffeomorph I 𝓘(ℝ, MorseModel (m + 1)) M (MorseModel (m + 1)) ∞,
      x ∈ Φ.source ∧ Φ x (Fin.last m) = 0 ∧
      (∀ y ∈ Φ.source, Φ y (Fin.last m) = a - f y) ∧
      Φ '' (Φ.source ∩ {y | f y ≤ a}) = Φ.target ∩ {z | 0 ≤ z (Fin.last m)} ∧
      Φ '' (Φ.source ∩ {y | f y = a}) = Φ.target ∩ {z | z (Fin.last m) = 0} := by
  obtain ⟨Φ, hx, _, hcoord⟩ := exists_coordinates_of_contMDiffOn I isOpen_univ
    hf.contMDiffOn (mem_univ x) hreg a
  refine ⟨Φ, hx, ?_, hcoord, ?_, ?_⟩
  · rw [hcoord x hx, hlevel, sub_self]
  · ext z
    constructor
    · rintro ⟨y, ⟨hy, hfya⟩, rfl⟩
      refine ⟨Φ.map_source hy, ?_⟩
      change 0 ≤ Φ y (Fin.last m)
      rw [hcoord y hy]
      exact sub_nonneg.mpr hfya
    · rintro ⟨hz, hpos⟩
      change 0 ≤ z (Fin.last m) at hpos
      have hsrc := Φ.map_target hz
      have hval : Φ (Φ.symm z) (Fin.last m) = z (Fin.last m) :=
        congrArg (fun w : MorseModel (m + 1) => w (Fin.last m)) (Φ.right_inv hz)
      have hh := hcoord (Φ.symm z) hsrc
      have hfya : f (Φ.symm z) ≤ a := by rw [hval] at hh; linarith
      exact ⟨Φ.symm z, ⟨hsrc, hfya⟩, Φ.right_inv hz⟩
  · ext z
    constructor
    · rintro ⟨y, ⟨hy, hfya⟩, rfl⟩
      refine ⟨Φ.map_source hy, ?_⟩
      change Φ y (Fin.last m) = 0
      change f y = a at hfya
      rw [hcoord y hy, hfya, sub_self]
    · rintro ⟨hz, hzero⟩
      change z (Fin.last m) = 0 at hzero
      have hsrc := Φ.map_target hz
      have hval : Φ (Φ.symm z) (Fin.last m) = z (Fin.last m) :=
        congrArg (fun w : MorseModel (m + 1) => w (Fin.last m)) (Φ.right_inv hz)
      have hh := hcoord (Φ.symm z) hsrc
      have hfya : f (Φ.symm z) = a := by rw [hval, hzero] at hh; linarith
      exact ⟨Φ.symm z, ⟨hsrc, hfya⟩, Φ.right_inv hz⟩

omit [I.Boundaryless] [IsManifold I ∞ M] in
theorem coordinate_change {f : M → ℝ} {a : ℝ}
    (Φ Ψ : PartialDiffeomorph I 𝓘(ℝ, MorseModel (m + 1)) M (MorseModel (m + 1)) ∞)
    (hΦ : ∀ y ∈ Φ.source, Φ y (Fin.last m) = a - f y)
    (hΨ : ∀ y ∈ Ψ.source, Ψ y (Fin.last m) = a - f y) :
    ContDiffOn ℝ ∞ (Ψ ∘ Φ.symm) (Φ.target ∩ Φ.symm ⁻¹' Ψ.source) ∧
    ∀ z ∈ Φ.target ∩ Φ.symm ⁻¹' Ψ.source,
      Ψ (Φ.symm z) (Fin.last m) = z (Fin.last m) := by
  refine ⟨contMDiffOn_iff_contDiffOn.mp (Φ.symm.trans Ψ).contMDiffOn, ?_⟩
  intro z hz
  calc
    Ψ (Φ.symm z) (Fin.last m) = a - f (Φ.symm z) := hΨ _ hz.2
    _ = Φ (Φ.symm z) (Fin.last m) := (hΦ _ (Φ.map_target hz.1)).symm
    _ = z (Fin.last m) := congrArg (fun w : MorseModel (m + 1) => w (Fin.last m))
      (Φ.right_inv hz.1)

end DifferentialGeometry.Manifold.RegularLevel
