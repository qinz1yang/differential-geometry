/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Topology.MetricSpace.PartitionOfUnity
public import DifferentialGeometry.Topology.PiecewiseLinear.FrontierBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.LocallyFinitePieceTowerExistence
public import DifferentialGeometry.Topology.Homeomorph.SmallPerturbation

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

private def compactExhaustion_of_pieceTower {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] {U : Set X}
    (T : LocallyFinitePieceTower n X U) (hU : IsOpen U) : CompactExhaustion U where
  toFun i := Subtype.val ⁻¹' T.N i
  isCompact' i := Topology.IsInducing.subtypeVal.isCompact_preimage' (T.isCompact i)
    (by simpa only [Subtype.range_coe] using T.subset i)
  subset_interior_succ' i := fun x hx =>
    preimage_interior_subset_interior_preimage continuous_subtype_val (T.subset_interior hU i hx)
  iUnion_eq' := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    have hx : (x : X) ∈ ⋃ i, T.N i := by
      rw [T.iUnion_eq]
      exact x.property
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact ⟨i, hi⟩

private def compactExhaustion_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (K : CompactExhaustion X) (e : X ≃ₜ Y) : CompactExhaustion Y where
  toFun i := e '' K i
  isCompact' i := (K.isCompact i).image e.continuous
  subset_interior_succ' i := by
    rw [← e.image_interior]
    exact image_mono (K.subset_interior_succ i)
  iUnion_eq' := by
    rw [← image_iUnion, K.iUnion_eq, image_univ, e.surjective.range_eq]

section HomeomorphInto

variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]

def IsPLHomeomorphInto (n : ℕ) {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] (f : M → N) (K : Set M) : Prop :=
  IsPLOn n n f K ∧ InjOn f K ∧
    ∀ y ∈ f '' K, ∃ g : N → M, IsPLWithinAt n n g (f '' K) y ∧ LeftInvOn g f K

variable {f : M → N} {K : Set M}

theorem IsPLHomeomorphInto.isPLOn (hf : IsPLHomeomorphInto n f K) : IsPLOn n n f K :=
  hf.1

theorem IsPLHomeomorphInto.injOn (hf : IsPLHomeomorphInto n f K) : InjOn f K :=
  hf.2.1

theorem IsPLHomeomorphInto.continuousOn (hf : IsPLHomeomorphInto n f K) : ContinuousOn f K :=
  fun x hx => (hf.isPLOn x hx).continuousWithinAt

theorem IsPLHomeomorphInto.isPLOn_inverse (hf : IsPLHomeomorphInto n f K)
    {g : N → M} (hg : LeftInvOn g f K) : IsPLOn n n g (f '' K) := by
  intro y hy
  obtain ⟨g', hg', hleft⟩ := hf.2.2 y hy
  apply piecewiseAffineProperty_localInvariantProp.liftPropWithinAt_congr_of_mem hg' _ hy
  rintro z ⟨x, hx, rfl⟩
  exact (hg hx).trans (hleft hx).symm

theorem isPLHomeomorphInto_iff_exists_inverse [Nonempty M] :
    IsPLHomeomorphInto n f K ↔
      IsPLOn n n f K ∧ InjOn f K ∧
        ∃ g : N → M, IsPLOn n n g (f '' K) ∧ LeftInvOn g f K := by
  constructor
  · intro hf
    have hleft := hf.injOn.leftInvOn_invFunOn
    exact ⟨hf.isPLOn, hf.injOn, Function.invFunOn f K, hf.isPLOn_inverse hleft, hleft⟩
  · rintro ⟨hf, hinj, g, hg, hleft⟩
    exact ⟨hf, hinj, fun y hy => ⟨g, hg y hy, hleft⟩⟩

theorem isPLHomeomorphInto_empty (f : M → N) : IsPLHomeomorphInto n f ∅ := by
  refine ⟨fun _ hx => False.elim hx, fun _ hx => False.elim hx, ?_⟩
  simp

theorem IsPLHomeomorphInto.isOpen_image (hf : IsPLHomeomorphInto n f K) (hK : IsOpen K) :
    IsOpen (f '' K) :=
  isOpen_image_of_continuousOn_injOn (E := EuclideanSpace ℝ (Fin n))
    hK hf.continuousOn hf.injOn

theorem IsPLHomeomorphInto.isOpenMap_domRestrict (hf : IsPLHomeomorphInto n f K)
    (hK : IsOpen K) : IsOpenMap (K.domRestrict f) := by
  intro W hW
  have hWK : Subtype.val '' W ⊆ K := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hopen := isOpen_image_of_continuousOn_injOn (E := EuclideanSpace ℝ (Fin n))
    (hK.isOpenMap_subtype_val W hW) (hf.continuousOn.mono hWK) (hf.injOn.mono hWK)
  change IsOpen ((fun x : K => f x) '' W)
  simpa only [image_image] using hopen

theorem IsPLHomeomorphInto.image_frontier [T2Space M] [T2Space N]
    (hf : IsPLHomeomorphInto n f K) (hK : IsOpen K) {P : Set M}
    (hP : IsCompact P) (hPK : P ⊆ K) : f '' frontier P = frontier (f '' P) := by
  let C : Set K := Subtype.val ⁻¹' P
  have hPrange : P ⊆ range (Subtype.val : K → M) := by
    simpa only [Subtype.range_coe] using hPK
  have hC : IsCompact C := Topology.IsInducing.subtypeVal.isCompact_preimage' hP hPrange
  have hCP : Subtype.val '' C = P := image_preimage_eq_of_subset hPrange
  have hsub := image_frontier_of_continuous_injective_isOpenMap_of_isCompact continuous_subtype_val Subtype.val_injective
    hK.isOpenMap_subtype_val hC
  rw [hCP] at hsub
  have hinj : Function.Injective (K.domRestrict f) := by
    intro x y hxy
    exact Subtype.ext (hf.injOn x.property y.property hxy)
  have hmain := image_frontier_of_continuous_injective_isOpenMap_of_isCompact hf.continuousOn.domRestrict hinj
    (hf.isOpenMap_domRestrict hK) hC
  have himage : (K.domRestrict f) '' C = f '' P := by
    rw [← hCP, image_image]
    rfl
  rw [himage] at hmain
  rw [← hsub, image_image]
  exact hmain

end HomeomorphInto

theorem IsPLHomeomorphInto.image_polyhedralBoundary {m : ℕ} {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N] [T2Space M] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) N]
    {f : M → N} {U P : Set M} (hf : IsPLHomeomorphInto (m + 1) f U) (hU : IsOpen U)
    (hP : IsPolyhedralManifoldWithBoundary (n := m + 1) (m + 1) P) (hPU : P ⊆ U) :
    f '' polyhedralBoundary (m + 1) P hP = frontier (f '' P) := by
  rw [← frontier_eq_polyhedralBoundary hP]
  exact hf.image_frontier hU hP.isCompact hPU

def PLApproximationOfPolyhedralManifold (n : ℕ) : Prop :=
  ∀ {M₁ M₂ : Type u} [TopologicalSpace M₁] [T2Space M₁] [SecondCountableTopology M₁]
    [MetricSpace M₂] [SecondCountableTopology M₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₂]
    [HasGroupoid M₁ (plGroupoid n)] [HasGroupoid M₂ (plGroupoid n)]
    {K : Set M₁}, IsLocallyFinitePolyhedralManifoldWithBoundary (n := n) n K →
    ∀ {h : M₁ → M₂}, Topology.IsEmbedding (K.domRestrict h) →
    ∀ (φ : M₁ → ℝ), ContinuousOn φ K → (∀ x ∈ K, 0 < φ x) →
    ∃ f : M₁ → M₂, IsPLHomeomorphInto n f K ∧ ∀ x ∈ K, dist (f x) (h x) < φ x

theorem PLApproximationOfPolyhedralManifold.exists_approx_of_isOpen {m : ℕ} (h352 : PLApproximationOfPolyhedralManifold.{u} (m + 1))
    {M₁ M₂ : Type u} [TopologicalSpace M₁] [T2Space M₁] [SecondCountableTopology M₁]
    [MetricSpace M₂] [SecondCountableTopology M₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M₂]
    [HasGroupoid M₁ (plGroupoid (m + 1))] [HasGroupoid M₂ (plGroupoid (m + 1))]
    {U : Set M₁} (hU : IsOpen U) {h : M₁ → M₂} (hh : Topology.IsEmbedding (U.domRestrict h))
    (φ : M₁ → ℝ) (hφ : ContinuousOn φ U) (hpos : ∀ x ∈ U, 0 < φ x) :
    ∃ f : M₁ → M₂, IsPLHomeomorphInto (m + 1) f U ∧
      ∀ x ∈ U, dist (f x) (h x) < φ x := by
  by_cases hne : U.Nonempty
  · let : Nonempty M₁ := ⟨hne.choose⟩
    exact h352 (isLocallyFinitePolyhedralManifoldWithBoundary_of_isOpen hU) hh φ hφ hpos
  · have hUempty : U = ∅ := not_nonempty_iff_eq_empty.mp hne
    subst U
    exact ⟨h, isPLHomeomorphInto_empty h, fun _ hx => False.elim hx⟩

theorem PLApproximationOfPolyhedralManifold.exists_approx_image_eq_of_isOpen {m : ℕ} (h352 : PLApproximationOfPolyhedralManifold.{u} (m + 1))
    {M₁ M₂ : Type u} [TopologicalSpace M₁] [T2Space M₁] [SecondCountableTopology M₁]
    [MetricSpace M₂] [SecondCountableTopology M₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M₂]
    [HasGroupoid M₁ (plGroupoid (m + 1))] [HasGroupoid M₂ (plGroupoid (m + 1))]
    {U : Set M₁} (hU : IsOpen U) {h : M₁ → M₂} (hh : Topology.IsEmbedding (U.domRestrict h))
    (φ : M₁ → ℝ) (hφ : ContinuousOn φ U) (hpos : ∀ x ∈ U, 0 < φ x) :
    ∃ f : M₁ → M₂, IsPLHomeomorphInto (m + 1) f U ∧ f '' U = h '' U ∧
      ∀ x ∈ U, dist (f x) (h x) < φ x := by
  classical
  by_cases hne : U.Nonempty
  · let : Nonempty M₁ := ⟨hne.choose⟩
    obtain ⟨T, hT⟩ := exists_locallyFinitePieceTower_of_isOpen (m := m) hU
    have hhcont : ContinuousOn h U := continuousOn_iff_continuous_domRestrict.mpr hh.continuous
    have hhinj : InjOn h U := by
      intro x hx y hy hxy
      exact congrArg Subtype.val (hh.injective (show (U.domRestrict h) ⟨x, hx⟩ =
        (U.domRestrict h) ⟨y, hy⟩ from hxy))
    let V : Set M₂ := range (U.domRestrict h)
    have hV : IsOpen V := by
      change IsOpen (range (U.domRestrict h))
      rw [Set.range_domRestrict]
      exact isOpen_image_of_continuousOn_injOn (E := EuclideanSpace ℝ (Fin (m + 1))) hU hhcont hhinj
    let e : U ≃ₜ V := hh.toHomeomorph
    let : LocallyPathConnectedSpace M₂ :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin (m + 1))) M₂
    let : LocallyPathConnectedSpace V := hV.locallyPathConnectedSpace
    let K : CompactExhaustion V := compactExhaustion_homeomorph (compactExhaustion_of_pieceTower T
        hU) e
    obtain ⟨δ, hδpos, hδ⟩ := exists_continuous_pos_surjective_of_dist_lt K
    obtain ⟨r, hrpos, hr⟩ := DifferentialGeometry.Topology.Homeomorph.exists_continuous_pos_ball_subset_of_isOpen hV
    let ε : M₁ → ℝ := fun x => if hx : x ∈ U then
      min (φ x) (min (r (e ⟨x, hx⟩)) (δ (e ⟨x, hx⟩))) else 0
    have hε : ∀ x : U, ε x = min (φ x) (min (r (e x)) (δ (e x))) := by
      intro x
      simp only [ε, dite_eq_left x.property]
    have hεcont : ContinuousOn ε U := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : U.domRestrict ε = fun x : U => min (φ x) (min (r (e x)) (δ (e x))) := funext hε
      rw [heq]
      exact hφ.domRestrict.min ((r.continuous.comp e.continuous).min (δ.continuous.comp
          e.continuous))
    have hεpos : ∀ x ∈ U, 0 < ε x := by
      intro x hx
      rw [hε ⟨x, hx⟩]
      exact lt_min (hpos x hx) (lt_min (hrpos _) (hδpos _))
    obtain ⟨f, hf, hclose⟩ := h352 ⟨T, hT⟩ hh ε hεcont hεpos
    have hsmall : ∀ x : U, dist (f x) (h x) < min (φ x) (min (r (e x)) (δ (e x))) := by
      intro x
      rw [← hε]
      exact hclose x x.property
    have hfV : ∀ x : U, f x ∈ V := by
      intro x
      apply hr (e x)
      exact Metric.mem_ball.mpr ((hsmall x).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    let F : U → V := fun x => ⟨f x, hfV x⟩
    have hFcont : Continuous F := hf.continuousOn.domRestrict.subtype_mk hfV
    have hFinj : Function.Injective F := by
      intro x y hxy
      apply Subtype.ext
      exact hf.injOn x.property y.property (congrArg Subtype.val hxy)
    have hFopen : IsOpenMap F := (hf.isOpenMap_domRestrict hU).codRestrict hfV
    let g : V → V := F ∘ e.symm
    have hg : Function.Surjective g := by
      apply hδ g (hFcont.comp e.symm.continuous) (hFinj.comp e.symm.injective)
        (hFopen.comp e.symm.isOpenMap)
      intro y
      have hbound := (hsmall (e.symm y)).trans_le ((min_le_right _ _).trans (min_le_right _ _))
      change dist (F (e.symm y)) (e (e.symm y)) < δ (e (e.symm y)) at hbound
      change dist (F (e.symm y)) y < δ y
      simpa only [e.apply_symm_apply] using hbound
    refine ⟨f, hf, ?_, fun x hx => (hsmall ⟨x, hx⟩).trans_le (min_le_left _ _)⟩
    apply Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      have hy := hfV ⟨x, hx⟩
      change f x ∈ range (U.domRestrict h) at hy
      rwa [Set.range_domRestrict] at hy
    · intro y hy
      have hyV : y ∈ V := by
        change y ∈ range (U.domRestrict h)
        rwa [Set.range_domRestrict]
      obtain ⟨z, hz⟩ := hg ⟨y, hyV⟩
      exact ⟨e.symm z, (e.symm z).property, congrArg Subtype.val hz⟩
  · have hUempty : U = ∅ := not_nonempty_iff_eq_empty.mp hne
    subst U
    exact ⟨h, isPLHomeomorphInto_empty h, rfl, fun _ hx => False.elim hx⟩

theorem exists_plh_approx_of_isOpen (h352 : PLApproximationOfPolyhedralManifold.{u} 3)
    {M₁ M₂ : Type u} [TopologicalSpace M₁] [T2Space M₁] [SecondCountableTopology M₁]
    [MetricSpace M₂] [SecondCountableTopology M₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
    [HasGroupoid M₁ (plGroupoid 3)] [HasGroupoid M₂ (plGroupoid 3)]
    {U : Set M₁} (hU : IsOpen U) {h : M₁ → M₂} (hh : Topology.IsEmbedding (U.domRestrict h))
    (φ : M₁ → ℝ) (hφ : ContinuousOn φ U) (hpos : ∀ x ∈ U, 0 < φ x) :
    ∃ f : M₁ → M₂, IsPLHomeomorphInto 3 f U ∧ f '' U = h '' U ∧
      ∀ x ∈ U, dist (f x) (h x) < φ x :=
  h352.exists_approx_image_eq_of_isOpen hU hh φ hφ hpos

end DifferentialGeometry.Topology.PiecewiseLinear
