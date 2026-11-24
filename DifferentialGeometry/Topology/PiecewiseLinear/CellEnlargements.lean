/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bennett Chow
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
public import DifferentialGeometry.Topology.PiecewiseLinear.CellEnlargement
public import DifferentialGeometry.Topology.PiecewiseLinear.LocallyPolyhedral
public import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldApproximation
public import DifferentialGeometry.Topology.PiecewiseLinear.Manifold
public import DifferentialGeometry.Topology.PiecewiseLinear.PLPiece
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSupportedMotionTopology

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem PLPieceIn.isPLOn_conjugate {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} {X : Type*}
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    {W : Set X} (T : PLPieceIn E n X W) {τ : E → E}
    (hτ : IsPiecewiseAffineOn τ T.complex.space) (hmap : MapsTo τ T.complex.space T.complex.space) :
    IsPLOn n n (T.map ∘ τ ∘ Function.invFunOn T.map T.complex.space) W := by
  obtain ⟨R⟩ := T.exists_pLPiece
  let q := Function.invFunOn T.map T.complex.space ∘ R.piece.map
  have hq : IsPLHomeomorphOn q R.piece.complex.space T.complex.space :=
    R.piece.isPLHomeomorphOn_transition T
  have hpa : IsPiecewiseAffineOn (τ ∘ q) R.piece.complex.space := by
    have hp := hτ.comp hq.isPiecewiseAffineOn
    have hs : R.piece.complex.space ⊆ q ⁻¹' T.complex.space := hq.bijOn.mapsTo
    rwa [inter_eq_left.mpr hs] at hp
  have hpl := T.isPLOn_comp hpa (hmap.comp hq.bijOn.mapsTo)
  apply R.piece.isPLOn_of_eqOn_comp_invFunOn hpl
  intro x hx
  dsimp [q, Function.comp_def]
  rw [R.piece.bijOn.invOn_invFunOn.2 hx]

theorem bicollar_sides_of_regular_closed {X : Type*} [TopologicalSpace X]
    {C W : Set X} {ρ : X × ℝ → X} (hC : IsClosed C)
    (hregular : closure (interior C) = C) (hS : IsConnected (frontier C))
    (hW : W ∈ 𝓝ˢ (frontier C))
    (hρ : ContinuousOn ρ (frontier C ×ˢ Icc (-1 : ℝ) 1))
    (hbij : BijOn ρ (frontier C ×ˢ Icc (-1 : ℝ) 1) W)
    (hzero : ∀ x ∈ frontier C, ρ (x, 0) = x) :
    (ρ '' (frontier C ×ˢ Ico (-1 : ℝ) 0) ⊆ interior C ∧
      ρ '' (frontier C ×ˢ Ioc (0 : ℝ) 1) ⊆ Cᶜ) ∨
    (ρ '' (frontier C ×ˢ Ico (-1 : ℝ) 0) ⊆ Cᶜ ∧
      ρ '' (frontier C ×ˢ Ioc (0 : ℝ) 1) ⊆ interior C) := by
  let P := ρ '' (frontier C ×ˢ Ico (-1 : ℝ) 0)
  let Q := ρ '' (frontier C ×ˢ Ioc (0 : ℝ) 1)
  have hneg : frontier C ×ˢ Ico (-1 : ℝ) 0 ⊆ frontier C ×ˢ Icc (-1 : ℝ) 1 :=
    fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.le.trans zero_le_one⟩
  have hpos : frontier C ×ˢ Ioc (0 : ℝ) 1 ⊆ frontier C ×ˢ Icc (-1 : ℝ) 1 :=
    fun _ hx => ⟨hx.1, (by norm_num : (-1 : ℝ) ≤ 0).trans hx.2.1.le, hx.2.2⟩
  have havoid (z : X × ℝ) (hz : z ∈ frontier C ×ˢ Icc (-1 : ℝ) 1)
      (ht : z.2 ≠ 0) : ρ z ∉ frontier C := by
    intro hzC
    have heq := hbij.injOn hz ⟨hzC, by norm_num, by norm_num⟩ (hzero _ hzC).symm
    exact ht (congrArg Prod.snd heq)
  have hcover : P ∪ Q = W \ frontier C := by
    apply Subset.antisymm
    · rintro y (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · exact ⟨hbij.mapsTo (hneg hz), havoid z (hneg hz) hz.2.2.ne⟩
      · exact ⟨hbij.mapsTo (hpos hz), havoid z (hpos hz) hz.2.1.ne'⟩
    · rintro y ⟨hyW, hyC⟩
      obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hbij.surjOn hyW
      have ht0 : t ≠ 0 := by
        rintro rfl
        rw [hzero x hx] at hyC
        exact hyC hx
      rcases lt_or_gt_of_ne ht0 with h | h
      · exact Or.inl ⟨(x, t), ⟨hx, ht.1, h⟩, rfl⟩
      · exact Or.inr ⟨(x, t), ⟨hx, h, ht.2⟩, rfl⟩
  have hside {A : Set X} (hA : IsPreconnected A) (hAS : A ⊆ (frontier C)ᶜ) :
      A ⊆ interior C ∨ A ⊆ Cᶜ := by
    apply hA.subset_or_subset isOpen_interior hC.isOpen_compl
      (Set.disjoint_left.mpr fun x hx hn => hn (interior_subset hx))
    intro x hx
    by_cases hxC : x ∈ C
    · left
      by_contra hxI
      exact hAS hx ⟨subset_closure hxC, hxI⟩
    · exact Or.inr hxC
  have hP := hside ((hS.prod (isConnected_Ico (by norm_num : (-1 : ℝ) < 0))).image
    ρ (hρ.mono hneg)).isPreconnected
    (fun x hx => (hcover.subset (Or.inl hx)).2)
  have hQ := hside ((hS.prod (isConnected_Ioc zero_lt_one)).image
    ρ (hρ.mono hpos)).isPreconnected
    (fun x hx => (hcover.subset (Or.inr hx)).2)
  obtain ⟨x, hx⟩ := hS.nonempty
  have hxW := mem_nhdsSet_iff_forall.mp hW x hx
  have hinside : (W ∩ interior C).Nonempty := by
    apply mem_closure_iff_nhds.mp (hregular.symm ▸ hC.frontier_subset hx) W hxW
  have houtside : (W ∩ Cᶜ).Nonempty := by
    have hxout : x ∈ closure Cᶜ := by
      rw [frontier_eq_closure_inter_closure] at hx
      exact hx.2
    exact mem_closure_iff_nhds.mp hxout W hxW
  rcases hP with hP | hP <;> rcases hQ with hQ | hQ
  · obtain ⟨y, hyW, hyC⟩ := houtside
    have hy : y ∈ P ∪ Q := hcover.symm.subset ⟨hyW, fun hy => hyC (hC.frontier_subset hy)⟩
    exact (hyC (interior_subset (hy.elim (fun hp => hP hp) (fun hq => hQ hq)))).elim
  · exact Or.inl ⟨hP, hQ⟩
  · exact Or.inr ⟨hP, hQ⟩
  · obtain ⟨y, hyW, hyC⟩ := hinside
    have hy : y ∈ P ∪ Q := hcover.symm.subset ⟨hyW, fun hy => hy.2 hyC⟩
    exact (hy.elim (fun hp => hP hp) (fun hq => hQ hq) (interior_subset hyC)).elim

theorem IsPLCellOn.enlargement_of_bicollar_shift
    {X : Type*} [MetricSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    {C B W O : Set X} {ρ : X × ℝ → X} {β : ℝ → ℝ}
    (hC : IsPLCellOn 3 C B) (f : X ≃ₜ X) (hf : IsPL 3 3 f)
    (hCO : C ⊆ O) (hWO : W ⊆ O) (hW : frontier C ⊆ W)
    (hbij : BijOn ρ (frontier C ×ˢ Icc (-1 : ℝ) 1) W)
    (hnegative : ρ '' (frontier C ×ˢ Ico (-1 : ℝ) 0) ⊆ interior C)
    (hpositive : ρ '' (frontier C ×ˢ Ioc (0 : ℝ) 1) ⊆ Cᶜ)
    (hβ : StrictMono β) (hβzero : 0 < β 0)
    (hβsurj : SurjOn β (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1))
    (hmove : ∀ x ∈ frontier C, ∀ t ∈ Icc (-1 : ℝ) 1, f (ρ (x, t)) = ρ (x, β t))
    (hfix : EqOn f id Wᶜ) :
    IsPLCellOn 3 (f '' C) (frontier (f '' C)) ∧ C ⊆ interior (f '' C) ∧ f '' C ⊆ O := by
  have hcell : IsPLCell 3 C B := isPLCell_iff_isPLCellOn.mpr hC
  have h := IsPLCellOn.isPLCellOn_image_of_bicollar_shift (n := 3) hcell f hf
    hCO hWO hW hbij hnegative hpositive hβ hβzero hβsurj hmove hfix
  exact ⟨isPLCell_iff_isPLCellOn.mp h.1, h.2⟩

end DifferentialGeometry.Topology.PiecewiseLinear
