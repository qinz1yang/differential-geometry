/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.PLHomeomorph
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplicesSubcomplex
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.CategoryTheory.Adhesive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.Data.Nat.Nth
public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.RingTheory.Finiteness.Prod

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def IsPLHomeomorphOn.toOpenPartialHomeomorph [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F]
    {f : E → F} {P : Set E} {Q : Set F} (hf : IsPLHomeomorphOn f P Q) (hP : IsOpen P) (hQ : IsOpen
        Q) :
    OpenPartialHomeomorph E F where
  toFun := f
  invFun := Function.invFunOn f P
  source := P
  target := Q
  map_source' := hf.bijOn.mapsTo
  map_target' := hf.bijOn.surjOn.mapsTo_invFunOn
  left_inv' := hf.bijOn.invOn_invFunOn.1
  right_inv' := hf.bijOn.invOn_invFunOn.2
  open_source := hP
  open_target := hQ
  continuousOn_toFun := hf.isPiecewiseAffineOn.continuousOn
  continuousOn_invFun := hf.isPiecewiseAffineOn_invFunOn.continuousOn

theorem isPLHomeomorphOn_openPartialHomeomorph [FiniteDimensional ℝ E]
    (e : OpenPartialHomeomorph E E) (he : IsPiecewiseAffineOn e e.source) :
    IsPLHomeomorphOn e e.source e.target := by
  refine ⟨e.bijOn, he, he.symm.congr ?_⟩
  intro y hy
  exact e.injOn (e.bijOn.surjOn.mapsTo_invFunOn hy) (e.map_target hy)
    ((e.bijOn.invOn_invFunOn.2 hy).trans (e.right_inv hy).symm)

theorem IsPLHomeomorphOn.postcomp_openPartialHomeomorph [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] {f : E → F} {P : Set E} {Q : Set F} (hf : IsPLHomeomorphOn f P Q)
    (e : OpenPartialHomeomorph F F) (he : IsPiecewiseAffineOn e e.source) (hQ : Q ⊆ e.source) :
    IsPLHomeomorphOn (e ∘ f) P (e '' Q) := by
  have hbij : BijOn (e ∘ f) P (e '' Q) := ((e.injOn.mono hQ).bijOn_image).comp hf.bijOn
  have hdom : P ∩ f ⁻¹' e.source = P := inter_eq_left.mpr fun x hx => hQ (hf.bijOn.mapsTo hx)
  have himage : e.target ∩ e.symm ⁻¹' Q = e '' Q := by
    rw [← e.image_source_inter_eq', inter_eq_right.mpr hQ]
  refine ⟨hbij, ?_, ?_⟩
  · have hpl := he.comp hf.isPiecewiseAffineOn
    rwa [hdom] at hpl
  · have hpl := hf.isPiecewiseAffineOn_invFunOn.comp he.symm
    rw [himage] at hpl
    refine hpl.congr fun y hy => ?_
    have hy' : y ∈ e.target ∩ e.symm ⁻¹' Q := himage.symm ▸ hy
    have hcomp : (e ∘ f) (Function.invFunOn f P (e.symm y)) = y := by
      dsimp only [Function.comp_apply]
      rw [hf.bijOn.invOn_invFunOn.2 hy'.2, e.right_inv hy'.1]
    exact hbij.injOn (hbij.surjOn.mapsTo_invFunOn hy) (hf.bijOn.surjOn.mapsTo_invFunOn hy'.2)
      ((hbij.invOn_invFunOn.2 hy).trans hcomp.symm)

end DifferentialGeometry.Topology.PiecewiseLinear

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem isPLHomeomorphOn_iUnion {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} {U : ι → Set E} {V : ι → Set F} {Φ : E → F}
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i))
    (hPL : ∀ i, IsPLHomeomorphOn Φ (U i) (V i)) (hinj : InjOn Φ (⋃ i, U i)) :
    IsPLHomeomorphOn Φ (⋃ i, U i) (⋃ i, V i) := by
  have himage : Φ '' (⋃ i, U i) = ⋃ i, V i := by
    rw [image_iUnion]
    exact iUnion_congr fun i => (hPL i).image_eq
  refine ⟨himage ▸ hinj.bijOn_image, ?_, ?_⟩
  · refine isPiecewiseAffineOn_of_locally fun x hx => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    refine ⟨U i, hU i, hi, ?_⟩
    rw [inter_eq_right.mpr (subset_iUnion U i)]
    exact (hPL i).isPiecewiseAffineOn
  · refine isPiecewiseAffineOn_of_locally fun z hz => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    refine ⟨V i, hV i, hi, ?_⟩
    rw [inter_eq_right.mpr (subset_iUnion V i)]
    refine ((hPL i).isPiecewiseAffineOn_invFunOn).congr fun w hw => ?_
    have h1 : Function.invFunOn Φ (U i) w ∈ U i := (hPL i).bijOn.surjOn.mapsTo_invFunOn hw
    have h2 : Φ (Function.invFunOn Φ (U i) w) = w := (hPL i).bijOn.invOn_invFunOn.2 hw
    have hwU : w ∈ Φ '' (⋃ i, U i) := by
      rw [himage]
      exact mem_iUnion.mpr ⟨i, hw⟩
    have h3 : Function.invFunOn Φ (⋃ i, U i) w ∈ ⋃ i, U i :=
      (hinj.bijOn_image).surjOn.mapsTo_invFunOn hwU
    have h4 : Φ (Function.invFunOn Φ (⋃ i, U i) w) = w :=
      (hinj.bijOn_image).invOn_invFunOn.2 hwU
    exact hinj h3 (mem_iUnion.mpr ⟨i, h1⟩) (h4.trans h2.symm)

omit [FiniteDimensional ℝ E] in
theorem isPLHomeomorphOn_iUnion_of_forall {ι : Type*} {U : ι → Set E}
    {V : ι → Set (ℝ × ℝ × ℝ)} {Φ : E → ℝ × ℝ × ℝ} (hU : ∀ i, IsOpen (U i))
    (hV : ∀ i, IsOpen (V i))
    (hPL : ∀ i, IsPLHomeomorphOn Φ (U i) (V i)) (hinj : InjOn Φ (⋃ i, U i)) :
    IsPLHomeomorphOn Φ (⋃ i, U i) (⋃ i, V i) :=
  isPLHomeomorphOn_iUnion hU hV hPL hinj

omit [FiniteDimensional ℝ E] in
theorem exists_chart_branch_chain {ι : Type*} {U : ι → Set E} {V : ι → Set (ℝ × ℝ × ℝ)}
    {Φ : E → ℝ × ℝ × ℝ} {A B S T W : Set E}
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i))
    (hPL : ∀ i, IsPLHomeomorphOn Φ (U i) (V i)) (hinj : InjOn Φ (⋃ i, U i))
    (hA : ∀ i, ∀ y ∈ U i, y ∈ A → (Φ y).2.2 = 0)
    (hB : ∀ i, ∀ y ∈ U i, y ∈ B → (Φ y).2.1 = 0)
    (hthird : ∀ i, U i ∩ T = ∅)
    (hSU : S ⊆ ⋃ i, U i) (hUW : (⋃ i, U i) ⊆ W) :
    ∃ O : Set E, IsOpen O ∧ S ⊆ O ∧ O ⊆ W ∧ O ∩ T = ∅ ∧
      IsPLHomeomorphOn Φ O (⋃ i, V i) ∧
        (∀ y ∈ O, y ∈ A → (Φ y).2.2 = 0) ∧ (∀ y ∈ O, y ∈ B → (Φ y).2.1 = 0) := by
  refine ⟨⋃ i, U i, isOpen_iUnion hU, hSU, hUW, ?_,
    isPLHomeomorphOn_iUnion hU hV hPL hinj, ?_, ?_⟩
  · rw [iUnion_inter]
    exact iUnion_eq_empty.mpr hthird
  · intro y hy hyA
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    exact hA i y hi hyA
  · intro y hy hyB
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    exact hB i y hi hyB

theorem exists_openPartialHomeomorph_branch_chain {ι : Type*} {U : ι → Set E}
    {V : ι → Set (ℝ × ℝ × ℝ)} {Φ : E → ℝ × ℝ × ℝ} {A B S T W : Set E}
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i))
    (hPL : ∀ i, IsPLHomeomorphOn Φ (U i) (V i)) (hinj : InjOn Φ (⋃ i, U i))
    (hA : ∀ i, ∀ y ∈ U i, y ∈ A → (Φ y).2.2 = 0)
    (hB : ∀ i, ∀ y ∈ U i, y ∈ B → (Φ y).2.1 = 0)
    (hthird : ∀ i, U i ∩ T = ∅)
    (hSU : S ⊆ ⋃ i, U i) (hUW : (⋃ i, U i) ⊆ W) :
    ∃ e : OpenPartialHomeomorph E (ℝ × ℝ × ℝ), S ⊆ e.source ∧ e.source ⊆ W ∧
      e.source ∩ T = ∅ ∧ IsPiecewiseAffineOn e e.source ∧
        IsPiecewiseAffineOn e.symm e.target ∧
          (∀ y ∈ e.source, y ∈ A → (e y).2.2 = 0) ∧
            (∀ y ∈ e.source, y ∈ B → (e y).2.1 = 0) := by
  have hglue : IsPLHomeomorphOn Φ (⋃ i, U i) (⋃ i, V i) :=
    isPLHomeomorphOn_iUnion hU hV hPL hinj
  refine ⟨hglue.toOpenPartialHomeomorph (isOpen_iUnion hU) (isOpen_iUnion hV), hSU, hUW, ?_,
    hglue.isPiecewiseAffineOn, hglue.isPiecewiseAffineOn_invFunOn, ?_, ?_⟩
  · change (⋃ i, U i) ∩ T = ∅
    rw [iUnion_inter]
    exact iUnion_eq_empty.mpr hthird
  · intro y hy hyA
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    exact hA i y hi hyA
  · intro y hy hyB
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    exact hB i y hi hyB

theorem image_inter_source_eq_of_forall_mem_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : OpenPartialHomeomorph X Y) {P : Set X} {Q : Set Y}
    (h : ∀ y ∈ e.source, y ∈ P ↔ e y ∈ Q) : e '' (P ∩ e.source) = e.target ∩ Q := by
  ext z
  constructor
  · rintro ⟨y, ⟨hyP, hys⟩, rfl⟩
    exact ⟨e.map_source hys, (h y hys).mp hyP⟩
  · rintro ⟨hzt, hzQ⟩
    refine ⟨e.symm z, ⟨(h _ (e.map_target hzt)).mpr ?_, e.map_target hzt⟩, e.right_inv hzt⟩
    rw [e.right_inv hzt]
    exact hzQ

theorem exists_openPartialHomeomorph_branch_chain_slab {ι : Type*} {U : ι → Set E}
    {V : ι → Set (ℝ × ℝ × ℝ)} {Φ : E → ℝ × ℝ × ℝ} {A B S T W M BdM : Set E} {c : ℝ}
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i))
    (hPL : ∀ i, IsPLHomeomorphOn Φ (U i) (V i)) (hinj : InjOn Φ (⋃ i, U i))
    (hA : ∀ i, ∀ y ∈ U i, y ∈ A → (Φ y).2.2 = 0)
    (hB : ∀ i, ∀ y ∈ U i, y ∈ B → (Φ y).2.1 = 0)
    (hM : ∀ i, ∀ y ∈ U i, y ∈ M ↔ 0 ≤ (Φ y).1 ∧ (Φ y).1 ≤ c)
    (hBd : ∀ i, ∀ y ∈ U i, y ∈ BdM ↔ (Φ y).1 = 0 ∨ (Φ y).1 = c)
    (hthird : ∀ i, U i ∩ T = ∅)
    (hSU : S ⊆ ⋃ i, U i) (hUW : (⋃ i, U i) ⊆ W) :
    ∃ e : OpenPartialHomeomorph E (ℝ × ℝ × ℝ), S ⊆ e.source ∧ e.source ⊆ W ∧
      e.source ∩ T = ∅ ∧ IsPiecewiseAffineOn e e.source ∧
        IsPiecewiseAffineOn e.symm e.target ∧
          (∀ y ∈ e.source, y ∈ A → (e y).2.2 = 0) ∧
            (∀ y ∈ e.source, y ∈ B → (e y).2.1 = 0) ∧
              (∀ y ∈ e.source, y ∈ M ↔ 0 ≤ (e y).1 ∧ (e y).1 ≤ c) ∧
                (∀ y ∈ e.source, y ∈ BdM ↔ (e y).1 = 0 ∨ (e y).1 = c) ∧
                  e '' (M ∩ e.source) = e.target ∩ {p | 0 ≤ p.1 ∧ p.1 ≤ c} ∧
                    e '' (BdM ∩ e.source) = e.target ∩ {p | p.1 = 0 ∨ p.1 = c} := by
  have hglue : IsPLHomeomorphOn Φ (⋃ i, U i) (⋃ i, V i) :=
    isPLHomeomorphOn_iUnion hU hV hPL hinj
  have hM' : ∀ y ∈ ⋃ i, U i, y ∈ M ↔ 0 ≤ (Φ y).1 ∧ (Φ y).1 ≤ c := by
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    exact hM i y hi
  have hBd' : ∀ y ∈ ⋃ i, U i, y ∈ BdM ↔ (Φ y).1 = 0 ∨ (Φ y).1 = c := by
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    exact hBd i y hi
  refine ⟨hglue.toOpenPartialHomeomorph (isOpen_iUnion hU) (isOpen_iUnion hV), hSU, hUW, ?_,
    hglue.isPiecewiseAffineOn, hglue.isPiecewiseAffineOn_invFunOn, ?_, ?_, hM', hBd',
    image_inter_source_eq_of_forall_mem_iff _ hM', image_inter_source_eq_of_forall_mem_iff _ hBd'⟩
  · change (⋃ i, U i) ∩ T = ∅
    rw [iUnion_inter]
    exact iUnion_eq_empty.mpr hthird
  · intro y hy hyA
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    exact hA i y hi hyA
  · intro y hy hyB
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    exact hB i y hi hyB

theorem exists_slab_branch_chain_instance {c : ℝ} (hc : 0 < c) :
    ∃ (S M BdM A B : Set (ℝ × ℝ × ℝ)) (p q : ℝ × ℝ × ℝ),
      p ≠ q ∧ p ∈ BdM ∧ q ∈ BdM ∧ S = A ∩ B ∩ M ∧ p ∈ S ∧ q ∈ S ∧
        ∃ e : OpenPartialHomeomorph (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ), S ⊆ e.source ∧
          (∀ y ∈ e.source, y ∈ A → (e y).2.2 = 0) ∧
            (∀ y ∈ e.source, y ∈ B → (e y).2.1 = 0) ∧
              (∀ y ∈ e.source, y ∈ M ↔ 0 ≤ (e y).1 ∧ (e y).1 ≤ c) ∧
                (∀ y ∈ e.source, y ∈ BdM ↔ (e y).1 = 0 ∨ (e y).1 = c) := by
  have hpa : IsPiecewiseAffineOn (id : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) univ :=
    isPiecewiseAffineOn_id isOpen_univ
  have hid : IsPLHomeomorphOn (id : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) univ univ :=
    ⟨bijOn_id univ, hpa, hpa.congr fun _ hx => (bijOn_id univ).invOn_invFunOn.1 hx⟩
  refine ⟨{p : ℝ × ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ c ∧ p.2 = 0}, {p : ℝ × ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ c},
    {p : ℝ × ℝ × ℝ | p.1 = 0 ∨ p.1 = c},
    {p : ℝ × ℝ × ℝ | p.2.2 = 0}, {p : ℝ × ℝ × ℝ | p.2.1 = 0}, (0, 0, 0), (c, 0, 0),
    fun h => hc.ne (congrArg Prod.fst h),
    Or.inl rfl, Or.inr rfl, ?_, ⟨le_rfl, hc.le, rfl⟩, ⟨hc.le, le_rfl, rfl⟩, ?_⟩
  · ext p
    change (0 ≤ p.1 ∧ p.1 ≤ c ∧ p.2 = 0) ↔ (p.2.2 = 0 ∧ p.2.1 = 0) ∧ (0 ≤ p.1 ∧ p.1 ≤ c)
    simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
    tauto
  · obtain ⟨e, hS, -, -, -, -, hA, hB, hM, hBd, -, -⟩ :=
      exists_openPartialHomeomorph_branch_chain_slab (ι := Unit) (U := fun _ => univ)
        (V := fun _ => univ) (Φ := id) (A := {p | p.2.2 = 0}) (B := {p | p.2.1 = 0})
        (S := {p | 0 ≤ p.1 ∧ p.1 ≤ c ∧ p.2 = 0}) (T := ∅) (W := univ)
        (M := {p | 0 ≤ p.1 ∧ p.1 ≤ c}) (BdM := {p | p.1 = 0 ∨ p.1 = c}) (c := c)
        (fun _ => isOpen_univ) (fun _ => isOpen_univ) (fun _ => hid) (injOn_id _)
        (fun _ y _ hy => hy) (fun _ y _ hy => hy) (fun _ y _ => Iff.rfl) (fun _ y _ => Iff.rfl)
        (fun _ => inter_empty _) ((subset_univ _).trans (subset_iUnion (fun _ : Unit => (univ : Set
            (ℝ × ℝ × ℝ))) ()))
        (subset_univ _)
    exact ⟨e, hS, hA, hB, hM, hBd⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end
