/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.SingularGeneralPosition
public import DifferentialGeometry.Topology.PiecewiseLinear.PLHomeomorph
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Geometry.Manifold.HasGroupoid
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import DifferentialGeometry.Topology.PiecewiseLinear.Polytope
public import DifferentialGeometry.Topology.PiecewiseLinear.Pasting
public import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.Basic
public import DifferentialGeometry.Topology.PiecewiseLinear.Combinatorial
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSimplicialApproximationTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.TriangleCoordinates

@[expose] public section

section CarrierPerturbation

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem carrierFace_eq_singleton {K : Geometry.SimplicialComplex ℝ E} {v : E}
    (hv : v ∈ K.vertices) : carrierFace K v = {v} := by
  have hx := K.vertices_subset_space hv
  have hsingle : v ∈ convexHull ℝ (({v} : Finset E) : Set E) := by simp
  apply Finset.Subset.antisymm (carrierFace_subset hx hv hsingle)
  exact face_subset_of_mem_openSimplex_of_mem_convexHull K hv (carrierFace_mem hx)
    (mem_openSimplex_singleton v) (mem_convexHull_carrierFace hx)

theorem eq_of_mem_affineSpan_carrierFace_of_mem_vertices
    {K : Geometry.SimplicialComplex ℝ E} {v w : E} (hv : v ∈ K.vertices)
    (hw : w ∈ affineSpan ℝ (carrierFace K v : Set E)) : w = v := by
  rw [carrierFace_eq_singleton hv, Finset.coe_singleton] at hw
  exact (AffineSubspace.mem_affineSpan_singleton ℝ E).mp hw

theorem eqOn_vertices_of_mem_affineSpan_carrierFace
    (K : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    {φ ψ : E → F} (hφ : MapsTo φ K.vertices L.vertices)
    (hψ : ∀ v ∈ K.vertices, ψ v ∈ affineSpan ℝ (carrierFace L (φ v) : Set F)) :
    EqOn ψ φ K.vertices :=
  fun _ hv => eq_of_mem_affineSpan_carrierFace_of_mem_vertices (hφ hv) (hψ _ hv)

theorem simplicialMap_eqOn_of_mem_affineSpan_carrierFace
    (K : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    {φ ψ : E → F} (hφ : MapsTo φ K.vertices L.vertices)
    (hψ : ∀ v ∈ K.vertices, ψ v ∈ affineSpan ℝ (carrierFace L (φ v) : Set F)) :
    EqOn (simplicialMap K ψ) (simplicialMap K φ) K.space :=
  simplicialMap_eqOn_of_eqOn_vertices K (eqOn_vertices_of_mem_affineSpan_carrierFace K L hφ hψ)

theorem doublePointSet_simplicialMap_eq_of_mem_affineSpan_carrierFace
    (K : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    {φ ψ : E → F} (hφ : MapsTo φ K.vertices L.vertices)
    (hψ : ∀ v ∈ K.vertices, ψ v ∈ affineSpan ℝ (carrierFace L (φ v) : Set F)) :
    doublePointSet (simplicialMap K ψ) K.space = doublePointSet (simplicialMap K φ) K.space := by
  have heq := simplicialMap_eqOn_of_mem_affineSpan_carrierFace K L hφ hψ
  ext y
  constructor
  · rintro ⟨a, ha, b, hb, hab, hay, hby⟩
    exact ⟨a, ha, b, hb, hab, (heq ha).symm.trans hay, (heq hb).symm.trans hby⟩
  · rintro ⟨a, ha, b, hb, hab, hay, hby⟩
    exact ⟨a, ha, b, hb, hab, (heq ha).trans hay, (heq hb).trans hby⟩

theorem not_disjoint_doublePointSet_vertices_of_mem_affineSpan_carrierFace
    (K : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F)
    {φ ψ : E → F} (hφ : MapsTo φ K.vertices L.vertices)
    (hψ : ∀ v ∈ K.vertices, ψ v ∈ affineSpan ℝ (carrierFace L (φ v) : Set F))
    {a b : E} (ha : a ∈ K.vertices) (hb : b ∈ K.vertices) (hab : a ≠ b) (heq : φ a = φ b) :
    ¬ Disjoint (doublePointSet (simplicialMap K ψ) K.space) L.vertices := by
  rw [doublePointSet_simplicialMap_eq_of_mem_affineSpan_carrierFace K L hφ hψ]
  intro hd
  apply Set.disjoint_left.mp hd _ (hφ ha)
  exact ⟨a, K.vertices_subset_space ha, b, K.vertices_subset_space hb, hab,
    simplicialMap_vertex K φ ha, (simplicialMap_vertex K φ hb).trans heq.symm⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end CarrierPerturbation

section PiecewiseAffineCover

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_eqOn_of_affine_cover {ι : Type*} (C : ι → Set E) (A : ι → E →ᵃ[ℝ] F)
    (hcompat : ∀ i j, EqOn (A i) (A j) (C i ∩ C j)) :
    ∃ f : E → F, ∀ i, EqOn f (A i) (C i) := by
  classical
  refine ⟨fun x => if h : ∃ i, x ∈ C i then A h.choose x else 0, fun i x hx => ?_⟩
  have h : ∃ j, x ∈ C j := ⟨i, hx⟩
  simp only [dite_eq_left h]
  exact hcompat h.choose i ⟨h.choose_spec, hx⟩

theorem exists_isPiecewiseAffineOn_of_affine_cover {ι : Type*} [Finite ι] (C : ι → Set E)
    (hC : ∀ i, IsHPolytope (C i)) (A : ι → E →ᵃ[ℝ] F)
    (hcompat : ∀ i j, EqOn (A i) (A j) (C i ∩ C j)) :
    ∃ f : E → F, IsPiecewiseAffineOn f (⋃ i, C i) ∧ ∀ i, EqOn f (A i) (C i) := by
  obtain ⟨f, hf⟩ := exists_eqOn_of_affine_cover C A hcompat
  exact ⟨f, isPiecewiseAffineOn_of_forall_isHPolytope C hC (fun i => ⟨A i, hf i⟩), hf⟩

theorem mapsTo_of_affine_cover {ι : Type*} {C : ι → Set E} {A : ι → E →ᵃ[ℝ] F} {f : E → F}
    (hf : ∀ i, EqOn f (A i) (C i)) {S : Set F} (hS : ∀ i, MapsTo (A i) (C i) S) :
    MapsTo f (⋃ i, C i) S := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  rw [hf i hi]
  exact hS i hi

theorem eqOn_of_affineMap_eq_of_mem_segment {A B : E →ᵃ[ℝ] F} {p q : E}
    (hp : A p = B p) (hq : A q = B q) : EqOn A B (segment ℝ p q) := by
  rintro x ⟨a, b, ha, hb, hab, rfl⟩
  have key : ∀ C : E →ᵃ[ℝ] F, C (a • p + b • q) = C p + b • (C q - C p) := by
    intro C
    have ha' : a = 1 - b := by linarith
    have h1 : a • p + b • q - p = b • (q - p) := by
      rw [ha']
      module
    have h2 : C.linear (a • p + b • q - p) = C (a • p + b • q) - C p := by
      simpa using C.linearMap_vsub (a • p + b • q) p
    have h3 : C.linear (q - p) = C q - C p := by simpa using C.linearMap_vsub q p
    rw [h1, LinearMap.map_smul, h3] at h2
    rw [← h2.symm]
    abel
  rw [key A, key B, hp, hq]

end DifferentialGeometry.Topology.PiecewiseLinear

end PiecewiseAffineCover

section ConeLayers

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def coneCoeffSet (a b : E) (σ' σ : ℝ) : Set E :=
  {z | ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ σ' ≤ α + β ∧ α + β ≤ σ ∧ z = α • a + β • b}

theorem convexHull_zero_pair (a b : E) :
    convexHull ℝ ({0, a, b} : Set E) = coneCoeffSet a b 0 1 := by
  refine Subset.antisymm (convexHull_min ?_ ?_) ?_
  · rintro z (rfl | rfl | rfl)
    · exact ⟨0, 0, le_rfl, le_rfl, by norm_num, by norm_num, by simp⟩
    · exact ⟨1, 0, zero_le_one, le_rfl, by norm_num, by norm_num, by simp⟩
    · exact ⟨0, 1, le_rfl, zero_le_one, by norm_num, by norm_num, by simp⟩
  · rintro z ⟨α, β, hα, hβ, -, hs, rfl⟩ w ⟨α', β', hα', hβ', -, hs', rfl⟩ p q hp hq hpq
    refine ⟨p * α + q * α', p * β + q * β', by positivity, by positivity, by positivity, ?_, ?_⟩
    · nlinarith
    · module
  · rintro z ⟨α, β, hα, hβ, -, hs, rfl⟩
    have h0 : (0 : E) ∈ ({0, a, b} : Set E) := mem_insert _ _
    have ha : a ∈ ({0, a, b} : Set E) := mem_insert_of_mem _ (mem_insert _ _)
    have hb : b ∈ ({0, a, b} : Set E) := mem_insert_of_mem _ (mem_insert_of_mem _ rfl)
    have hsum : α • a + β • b
        = ∑ i : Fin 3, ![1 - α - β, α, β] i • ![(0 : E), a, b] i := by
      simp [Fin.sum_univ_three]
    rw [hsum]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => ?_) ?_ (fun i _ => ?_)
    · fin_cases i <;> simp <;> linarith
    · rw [Fin.sum_univ_three]
      change (1 - α - β) + α + β = (1 : ℝ)
      ring
    · fin_cases i
      · exact subset_convexHull ℝ _ h0
      · exact subset_convexHull ℝ _ ha
      · exact subset_convexHull ℝ _ hb

theorem convex_coneCoeffSet (a b : E) (σ' σ : ℝ) : Convex ℝ (coneCoeffSet a b σ' σ) := by
  rintro z ⟨α, β, hα, hβ, h1, h2, rfl⟩ w ⟨α', β', hα', hβ', h1', h2', rfl⟩ p q hp hq hpq
  refine ⟨p * α + q * α', p * β + q * β', by positivity, by positivity, ?_, ?_, by module⟩
  · nlinarith
  · nlinarith

theorem mem_coneCoeffSet_smul (a b : E) {σ' σ t : ℝ} (ht' : σ' ≤ t) (ht : t ≤ σ) (hσ' : 0 ≤ σ') :
    t • a ∈ coneCoeffSet a b σ' σ ∧ t • b ∈ coneCoeffSet a b σ' σ := by
  have ht0 : 0 ≤ t := le_trans hσ' ht'
  exact ⟨⟨t, 0, ht0, le_rfl, by linarith, by linarith, by simp⟩,
    ⟨0, t, le_rfl, ht0, by linarith, by linarith, by simp⟩⟩

theorem coneCoeffSet_subset_convexHull (a b : E) {σ' σ : ℝ} (hσ' : 0 ≤ σ') (hσ : σ' ≤ σ) :
    coneCoeffSet a b σ' σ ⊆ convexHull ℝ ({σ' • a, σ' • b, σ • a, σ • b} : Set E) := by
  rintro z ⟨α, β, hα, hβ, h1, h2, rfl⟩
  have hS : ∀ x ∈ ({σ' • a, σ' • b, σ • a, σ • b} : Set E),
      x ∈ convexHull ℝ ({σ' • a, σ' • b, σ • a, σ • b} : Set E) := fun x hx =>
    subset_convexHull ℝ _ hx
  rcases eq_or_lt_of_le (le_trans hσ' h1) with hτ | hτ
  · have hα0 : α = 0 := by linarith
    have hβ0 : β = 0 := by linarith
    have hσ'0 : σ' = 0 := le_antisymm (by linarith) hσ'
    rw [hα0, hβ0]
    have : (0 : ℝ) • a + (0 : ℝ) • b = σ' • a := by rw [hσ'0]; simp
    rw [this]
    exact hS _ (mem_insert _ _)
  · set τ := α + β with hτdef
    set μ : ℝ := if σ = σ' then 0 else (τ - σ') / (σ - σ') with hμdef
    have hμ0 : 0 ≤ μ := by
      rw [hμdef]
      split_ifs with h
      · exact le_rfl
      · exact div_nonneg (by linarith) (by cases lt_or_eq_of_le hσ with
          | inl hl => linarith
          | inr hr => exact absurd hr.symm h)
    have hμ1 : μ ≤ 1 := by
      rw [hμdef]
      split_ifs with h
      · exact zero_le_one
      · rw [div_le_one (by cases lt_or_eq_of_le hσ with
          | inl hl => linarith
          | inr hr => exact absurd hr.symm h)]
        linarith
    have hkey : (1 - μ) * σ' + μ * σ = τ := by
      rw [hμdef]
      split_ifs with h
      · have hτσ : τ = σ' := le_antisymm (h ▸ h2) h1
        rw [hτσ]
        ring
      · have hne : σ - σ' ≠ 0 := by
          cases lt_or_eq_of_le hσ with
          | inl hl => exact sub_ne_zero.mpr (ne_of_gt hl)
          | inr hr => exact absurd hr.symm h
        field_simp
        ring
    have hτ0 : τ ≠ 0 := ne_of_gt hτ
    have e1 : (1 - μ) * α / τ * σ' + μ * α / τ * σ = α := by
      field_simp
      nlinarith [hkey]
    have e2 : (1 - μ) * β / τ * σ' + μ * β / τ * σ = β := by
      field_simp
      nlinarith [hkey]
    have hsum : α • a + β • b
        = ∑ i : Fin 4, ![(1 - μ) * α / τ, (1 - μ) * β / τ, μ * α / τ, μ * β / τ] i •
            ![σ' • a, σ' • b, σ • a, σ • b] i := by
      rw [Fin.sum_univ_four]
      have hexp : ((1 - μ) * α / τ) • (σ' • a) + ((1 - μ) * β / τ) • (σ' • b)
          + (μ * α / τ) • (σ • a) + (μ * β / τ) • (σ • b)
          = ((1 - μ) * α / τ * σ' + μ * α / τ * σ) • a
            + ((1 - μ) * β / τ * σ' + μ * β / τ * σ) • b := by module
      change α • a + β • b = ((1 - μ) * α / τ) • (σ' • a) + ((1 - μ) * β / τ) • (σ' • b)
        + (μ * α / τ) • (σ • a) + (μ * β / τ) • (σ • b)
      rw [hexp, e1, e2]
    rw [hsum]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => ?_) ?_ (fun i _ => ?_)
    · fin_cases i <;>
        first
        | positivity
        | exact div_nonneg (by nlinarith) hτ.le
    · rw [Fin.sum_univ_four]
      change (1 - μ) * α / τ + (1 - μ) * β / τ + μ * α / τ + μ * β / τ = (1 : ℝ)
      field_simp
      ring
    · fin_cases i
      · exact hS _ (mem_insert _ _)
      · exact hS _ (mem_insert_of_mem _ (mem_insert _ _))
      · exact hS _ (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert _ _)))
      · exact hS _ (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert_of_mem _ rfl)))

theorem coneCoeffSet_eq_convexHull (a b : E) {σ' σ : ℝ} (hσ' : 0 ≤ σ') (hσ : σ' ≤ σ) :
    coneCoeffSet a b σ' σ = convexHull ℝ ({σ' • a, σ' • b, σ • a, σ • b} : Set E) := by
  refine Subset.antisymm (coneCoeffSet_subset_convexHull a b hσ' hσ) ?_
  refine convexHull_min ?_ (convex_coneCoeffSet a b σ' σ)
  rintro x (rfl | rfl | rfl | rfl)
  · exact (mem_coneCoeffSet_smul a b le_rfl hσ hσ').1
  · exact (mem_coneCoeffSet_smul a b le_rfl hσ hσ').2
  · exact (mem_coneCoeffSet_smul a b hσ le_rfl hσ').1
  · exact (mem_coneCoeffSet_smul a b hσ le_rfl hσ').2

theorem coneCoeffSet_union (a b : E) {σ₀ σ₁ σ₂ : ℝ} (h01 : σ₀ ≤ σ₁) (h12 : σ₁ ≤ σ₂) :
    coneCoeffSet a b σ₀ σ₁ ∪ coneCoeffSet a b σ₁ σ₂ = coneCoeffSet a b σ₀ σ₂ := by
  refine Subset.antisymm ?_ ?_
  · rintro z (⟨α, β, hα, hβ, h1, h2, rfl⟩ | ⟨α, β, hα, hβ, h1, h2, rfl⟩)
    · exact ⟨α, β, hα, hβ, h1, by linarith, rfl⟩
    · exact ⟨α, β, hα, hβ, by linarith, h2, rfl⟩
  · rintro z ⟨α, β, hα, hβ, h1, h2, rfl⟩
    rcases le_total (α + β) σ₁ with h | h
    · exact Or.inl ⟨α, β, hα, hβ, h1, h, rfl⟩
    · exact Or.inr ⟨α, β, hα, hβ, h, h2, rfl⟩

theorem le_of_chain {σ : ℕ → ℝ} {N : ℕ} (hmono : ∀ k ≤ N, σ k ≤ σ (k + 1)) :
    ∀ j ≤ N + 1, ∀ i ≤ j, σ i ≤ σ j := by
  intro j
  induction j with
  | zero => intro _ i hi; rw [Nat.le_zero.mp hi]
  | succ j ih =>
    intro hj i hi
    rcases Nat.lt_or_ge i (j + 1) with hlt | hge
    · exact (ih (by omega) i (by omega)).trans (hmono j (by omega))
    · rw [Nat.le_antisymm hi hge]

theorem coneCoeffSet_biUnion (a b : E) (σ : ℕ → ℝ) (N : ℕ)
    (hmono : ∀ k ≤ N, σ k ≤ σ (k + 1)) :
    ⋃ k ∈ Finset.range (N + 1), coneCoeffSet a b (σ k) (σ (k + 1))
      = coneCoeffSet a b (σ 0) (σ (N + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.range_add_one, Finset.set_biUnion_insert,
      ih (fun k hk => hmono k (by omega)), union_comm]
    exact coneCoeffSet_union a b (le_of_chain (fun k hk => hmono k (by omega)) (N + 1)
      le_rfl 0 (Nat.zero_le _)) (hmono (N + 1) le_rfl)

end DifferentialGeometry.Topology.PiecewiseLinear

end ConeLayers

section StdConeLayers

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

def stdCone : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1}

def stdConeLayer (σ' σ : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ σ' ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ σ}

def stdConeLayerLow (σ' σ : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ σ' ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ σ ∧
    σ' * z.1 + σ * z.2 ≤ σ' * σ}

def stdConeLayerHigh (σ' σ : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ σ' ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ σ ∧
    σ' * σ ≤ σ' * z.1 + σ * z.2}

theorem stdConeLayer_union_split (σ' σ : ℝ) :
    stdConeLayerLow σ' σ ∪ stdConeLayerHigh σ' σ = stdConeLayer σ' σ := by
  ext z
  constructor
  · rintro (⟨h1, h2, h3, h4, -⟩ | ⟨h1, h2, h3, h4, -⟩) <;> exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    rcases le_total (σ' * z.1 + σ * z.2) (σ' * σ) with h | h
    · exact Or.inl ⟨h1, h2, h3, h4, h⟩
    · exact Or.inr ⟨h1, h2, h3, h4, h⟩

theorem stdConeLayer_union (σ : ℕ → ℝ) (N : ℕ) (hmono : ∀ k ≤ N, σ k ≤ σ (k + 1))
    (h0 : σ 0 = 0) (hN : σ (N + 1) = 1) :
    ⋃ k ∈ Finset.range (N + 1), stdConeLayer (σ k) (σ (k + 1)) = stdCone := by
  have hchain := le_of_chain hmono
  ext z
  simp only [mem_iUnion₂, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, h1, h2, h3, h4⟩
    exact ⟨h1, h2, h4.trans (by rw [← hN]; exact hchain (N + 1) le_rfl (k + 1) (by omega))⟩
  · rintro ⟨h1, h2, h3⟩
    have hex : ∃ k, k < N + 1 ∧ σ k ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ σ (k + 1) := by
      classical
      have hP0 : (fun k => σ k ≤ z.1 + z.2) 0 := by
        change σ 0 ≤ z.1 + z.2
        rw [h0]
        linarith
      have hPlam : (fun k => σ k ≤ z.1 + z.2)
          (Nat.findGreatest (fun k => σ k ≤ z.1 + z.2) N) :=
        Nat.findGreatest_spec (P := fun k => σ k ≤ z.1 + z.2) (Nat.zero_le N) hP0
      have hPk : σ (Nat.findGreatest (fun k => σ k ≤ z.1 + z.2) N) ≤ z.1 + z.2 := hPlam
      have hkle : Nat.findGreatest (fun k => σ k ≤ z.1 + z.2) N ≤ N := Nat.findGreatest_le N
      rcases eq_or_lt_of_le hkle with heq | hlt
      · refine ⟨N, by omega, heq ▸ hPk, ?_⟩
        rw [hN]
        exact h3
      · have hnotlam : ¬ (fun k => σ k ≤ z.1 + z.2)
            (Nat.findGreatest (fun k => σ k ≤ z.1 + z.2) N + 1) :=
          Nat.findGreatest_is_greatest (P := fun k => σ k ≤ z.1 + z.2) (Nat.lt_succ_self _)
            (Nat.succ_le_of_lt hlt)
        have hnot : ¬ (σ (Nat.findGreatest (fun k => σ k ≤ z.1 + z.2) N + 1) ≤ z.1 + z.2) :=
          hnotlam
        exact ⟨_, by omega, hPk, (lt_of_not_ge hnot).le⟩
    obtain ⟨k, hk, hk1, hk2⟩ := hex
    exact ⟨k, hk, h1, h2, hk1, hk2⟩

theorem stdConeLayerLow_subset {σ' σ : ℝ} (hσ1 : σ ≤ 1) :
    stdConeLayerLow σ' σ ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  rintro ⟨x, y⟩ ⟨h1, h2, h3, h4, -⟩
  exact ⟨⟨h1, by simp only at *; linarith⟩, ⟨h2, by simp only at *; linarith⟩⟩

theorem stdConeLayerHigh_subset {σ' σ : ℝ} (hσ1 : σ ≤ 1) :
    stdConeLayerHigh σ' σ ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  rintro ⟨x, y⟩ ⟨h1, h2, h3, h4, -⟩
  exact ⟨⟨h1, by simp only at *; linarith⟩, ⟨h2, by simp only at *; linarith⟩⟩

theorem isHPolytope_stdConeLayerLow {σ' σ : ℝ} (hσ1 : σ ≤ 1) :
    IsHPolytope (stdConeLayerLow σ' σ) := by
  refine ⟨?_, Fin 5, inferInstance,
    ![-(LinearMap.fst ℝ ℝ ℝ), -(LinearMap.snd ℝ ℝ ℝ),
      -(LinearMap.fst ℝ ℝ ℝ) - LinearMap.snd ℝ ℝ ℝ,
      LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ,
      σ' • LinearMap.fst ℝ ℝ ℝ + σ • LinearMap.snd ℝ ℝ ℝ],
    ![0, 0, -σ', σ, σ' * σ], ?_⟩
  · refine IsCompact.of_isClosed_subset (isCompact_Icc.prod isCompact_Icc) ?_
      (stdConeLayerLow_subset hσ1)
    have hrw : stdConeLayerLow σ' σ = ({z : ℝ × ℝ | 0 ≤ z.1} ∩ {z : ℝ × ℝ | 0 ≤ z.2}) ∩
        (({z : ℝ × ℝ | σ' ≤ z.1 + z.2} ∩ {z : ℝ × ℝ | z.1 + z.2 ≤ σ}) ∩
          {z : ℝ × ℝ | σ' * z.1 + σ * z.2 ≤ σ' * σ}) := by
      ext z
      exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, ⟨⟨h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩⟩,
        fun h => ⟨h.1.1, h.1.2, h.2.1.1, h.2.1.2, h.2.2⟩⟩
    rw [hrw]
    refine (((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_const continuous_snd)).inter
      (((isClosed_le continuous_const (continuous_fst.add continuous_snd)).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const)).inter
        (isClosed_le ((continuous_const.mul continuous_fst).add
          (continuous_const.mul continuous_snd)) continuous_const)))
  · ext z
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩ i
      fin_cases i <;> simp <;> linarith
    · intro h
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      have h3 := h 3
      have h4 := h 4
      simp at h0 h1 h2 h3 h4
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem isHPolytope_stdConeLayerHigh {σ' σ : ℝ} (hσ1 : σ ≤ 1) :
    IsHPolytope (stdConeLayerHigh σ' σ) := by
  refine ⟨?_, Fin 5, inferInstance,
    ![-(LinearMap.fst ℝ ℝ ℝ), -(LinearMap.snd ℝ ℝ ℝ),
      -(LinearMap.fst ℝ ℝ ℝ) - LinearMap.snd ℝ ℝ ℝ,
      LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ,
      -(σ' • LinearMap.fst ℝ ℝ ℝ) - σ • LinearMap.snd ℝ ℝ ℝ],
    ![0, 0, -σ', σ, -(σ' * σ)], ?_⟩
  · refine IsCompact.of_isClosed_subset (isCompact_Icc.prod isCompact_Icc) ?_
      (stdConeLayerHigh_subset hσ1)
    have hrw : stdConeLayerHigh σ' σ = ({z : ℝ × ℝ | 0 ≤ z.1} ∩ {z : ℝ × ℝ | 0 ≤ z.2}) ∩
        (({z : ℝ × ℝ | σ' ≤ z.1 + z.2} ∩ {z : ℝ × ℝ | z.1 + z.2 ≤ σ}) ∩
          {z : ℝ × ℝ | σ' * σ ≤ σ' * z.1 + σ * z.2}) := by
      ext z
      exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, ⟨⟨h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩⟩,
        fun h => ⟨h.1.1, h.1.2, h.2.1.1, h.2.1.2, h.2.2⟩⟩
    rw [hrw]
    refine (((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_const continuous_snd)).inter
      (((isClosed_le continuous_const (continuous_fst.add continuous_snd)).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const)).inter
        (isClosed_le continuous_const ((continuous_const.mul continuous_fst).add
          (continuous_const.mul continuous_snd)))))
  · ext z
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩ i
      fin_cases i <;> simp <;> linarith
    · intro h
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      have h3 := h 3
      have h4 := h 4
      simp at h0 h1 h2 h3 h4
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem stdConeLayer_zero_one : stdConeLayer 0 1 = stdCone := by
  ext z
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.2⟩, fun h => ⟨h.1, h.2.1, by linarith [h.1, h.2.1], h.2.2⟩⟩

theorem stdConeLayer_union_consecutive {σ' σ : ℝ} (h2 : σ' ≤ σ) :
    stdConeLayer 0 σ' ∪ stdConeLayer σ' σ = stdConeLayer 0 σ := by
  ext z
  constructor
  · rintro (⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩)
    · exact ⟨a1, a2, a3, by linarith⟩
    · exact ⟨a1, a2, by linarith, a4⟩
  · rintro ⟨a1, a2, a3, a4⟩
    rcases le_total (z.1 + z.2) σ' with h | h
    · exact Or.inl ⟨a1, a2, a3, h⟩
    · exact Or.inr ⟨a1, a2, h, a4⟩

theorem stdConeLayer_subset {σ' σ : ℝ} (hσ1 : σ ≤ 1) :
    stdConeLayer σ' σ ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  rintro ⟨x, y⟩ ⟨h1, h2, h3, h4⟩
  exact ⟨⟨h1, by simp only at *; linarith⟩, ⟨h2, by simp only at *; linarith⟩⟩

theorem isHPolytope_stdConeLayer {σ' σ : ℝ} (hσ1 : σ ≤ 1) : IsHPolytope (stdConeLayer σ' σ) := by
  refine ⟨?_, Fin 4, inferInstance,
    ![-(LinearMap.fst ℝ ℝ ℝ), -(LinearMap.snd ℝ ℝ ℝ),
      -(LinearMap.fst ℝ ℝ ℝ) - LinearMap.snd ℝ ℝ ℝ,
      LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ],
    ![0, 0, -σ', σ], ?_⟩
  · refine IsCompact.of_isClosed_subset (isCompact_Icc.prod isCompact_Icc) ?_
      (stdConeLayer_subset hσ1)
    have hrw : stdConeLayer σ' σ = ({z : ℝ × ℝ | 0 ≤ z.1} ∩ {z : ℝ × ℝ | 0 ≤ z.2}) ∩
        ({z : ℝ × ℝ | σ' ≤ z.1 + z.2} ∩ {z : ℝ × ℝ | z.1 + z.2 ≤ σ}) := by
      ext z
      exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩, fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩⟩
    rw [hrw]
    exact ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_const continuous_snd)).inter
      ((isClosed_le continuous_const (continuous_fst.add continuous_snd)).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  · ext z
    constructor
    · rintro ⟨h1, h2, h3, h4⟩ i
      fin_cases i <;> simp <;> linarith
    · intro h
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      have h3 := h 3
      simp at h0 h1 h2 h3
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end StdConeLayers

section LayerAffineMap

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def coeffLin (p q : ℝ) : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  p • LinearMap.fst ℝ ℝ ℝ + q • LinearMap.snd ℝ ℝ ℝ

theorem coeffLin_apply (p q : ℝ) (z : ℝ × ℝ) : coeffLin p q z = p * z.1 + q * z.2 := by
  simp [coeffLin]

noncomputable def affineOfCoeffs (l₁ l₂ : (ℝ × ℝ) →ₗ[ℝ] ℝ) (c w₁ w₂ : F) : (ℝ × ℝ) →ᵃ[ℝ] F :=
  AffineMap.const ℝ (ℝ × ℝ) c + (l₁.smulRight w₁ + l₂.smulRight w₂).toAffineMap

theorem affineOfCoeffs_apply (l₁ l₂ : (ℝ × ℝ) →ₗ[ℝ] ℝ) (c w₁ w₂ : F) (z : ℝ × ℝ) :
    affineOfCoeffs l₁ l₂ c w₁ w₂ z = c + l₁ z • w₁ + l₂ z • w₂ := by
  simp [affineOfCoeffs, add_assoc]

noncomputable def layerLowMap (σ' σ : ℝ) (v₀ v₁ v₂ : F) : (ℝ × ℝ) →ᵃ[ℝ] F :=
  affineOfCoeffs (coeffLin 0 (1 / σ')) (coeffLin (1 / (σ - σ')) (1 / (σ - σ')))
    (v₀ - (σ' / (σ - σ')) • (v₂ - v₀)) (v₁ - v₀) (v₂ - v₀)

noncomputable def layerHighMap (σ' σ : ℝ) (v₁ v₂ v₃ : F) : (ℝ × ℝ) →ᵃ[ℝ] F :=
  affineOfCoeffs (coeffLin (1 / σ) 0) (coeffLin (σ' / (σ * (σ - σ'))) (1 / (σ - σ')))
    (v₁ - (σ' / (σ - σ')) • (v₃ - v₁)) (v₂ - v₁) (v₃ - v₁)

theorem layerLowMap_vertex₀ {σ' σ : ℝ} (hσ' : 0 < σ') (hσ : σ' < σ) (v₀ v₁ v₂ : F) :
    layerLowMap σ' σ v₀ v₁ v₂ (σ', 0) = v₀ := by
  have hd : σ - σ' ≠ 0 := sub_ne_zero.mpr (ne_of_gt hσ)
  have hs' : σ' ≠ 0 := ne_of_gt hσ'
  have hs : σ ≠ 0 := ne_of_gt (lt_trans hσ' hσ)
  rw [layerLowMap, affineOfCoeffs_apply, coeffLin_apply, coeffLin_apply]
  match_scalars <;> field_simp <;> ring

theorem layerLowMap_vertex₁ {σ' σ : ℝ} (hσ' : 0 < σ') (hσ : σ' < σ) (v₀ v₁ v₂ : F) :
    layerLowMap σ' σ v₀ v₁ v₂ (0, σ') = v₁ := by
  have hd : σ - σ' ≠ 0 := sub_ne_zero.mpr (ne_of_gt hσ)
  have hs' : σ' ≠ 0 := ne_of_gt hσ'
  have hs : σ ≠ 0 := ne_of_gt (lt_trans hσ' hσ)
  rw [layerLowMap, affineOfCoeffs_apply, coeffLin_apply, coeffLin_apply]
  match_scalars <;> field_simp <;> ring

theorem layerLowMap_vertex₂ {σ' σ : ℝ} (hσ' : 0 < σ') (hσ : σ' < σ) (v₀ v₁ v₂ : F) :
    layerLowMap σ' σ v₀ v₁ v₂ (σ, 0) = v₂ := by
  have hd : σ - σ' ≠ 0 := sub_ne_zero.mpr (ne_of_gt hσ)
  have hs' : σ' ≠ 0 := ne_of_gt hσ'
  have hs : σ ≠ 0 := ne_of_gt (lt_trans hσ' hσ)
  rw [layerLowMap, affineOfCoeffs_apply, coeffLin_apply, coeffLin_apply]
  match_scalars <;> field_simp <;> ring

theorem layerHighMap_vertex₁ {σ' σ : ℝ} (hσ' : 0 < σ') (hσ : σ' < σ) (v₁ v₂ v₃ : F) :
    layerHighMap σ' σ v₁ v₂ v₃ (0, σ') = v₁ := by
  have hd : σ - σ' ≠ 0 := sub_ne_zero.mpr (ne_of_gt hσ)
  have hs' : σ' ≠ 0 := ne_of_gt hσ'
  have hs : σ ≠ 0 := ne_of_gt (lt_trans hσ' hσ)
  rw [layerHighMap, affineOfCoeffs_apply, coeffLin_apply, coeffLin_apply]
  match_scalars <;> field_simp <;> ring

theorem layerHighMap_vertex₂ {σ' σ : ℝ} (hσ' : 0 < σ') (hσ : σ' < σ) (v₁ v₂ v₃ : F) :
    layerHighMap σ' σ v₁ v₂ v₃ (σ, 0) = v₂ := by
  have hd : σ - σ' ≠ 0 := sub_ne_zero.mpr (ne_of_gt hσ)
  have hs' : σ' ≠ 0 := ne_of_gt hσ'
  have hs : σ ≠ 0 := ne_of_gt (lt_trans hσ' hσ)
  rw [layerHighMap, affineOfCoeffs_apply, coeffLin_apply, coeffLin_apply]
  match_scalars <;> field_simp <;> ring

theorem layerHighMap_vertex₃ {σ' σ : ℝ} (hσ' : 0 < σ') (hσ : σ' < σ) (v₁ v₂ v₃ : F) :
    layerHighMap σ' σ v₁ v₂ v₃ (0, σ) = v₃ := by
  have hd : σ - σ' ≠ 0 := sub_ne_zero.mpr (ne_of_gt hσ)
  have hs' : σ' ≠ 0 := ne_of_gt hσ'
  have hs : σ ≠ 0 := ne_of_gt (lt_trans hσ' hσ)
  rw [layerHighMap, affineOfCoeffs_apply, coeffLin_apply, coeffLin_apply]
  match_scalars <;> field_simp <;> ring

theorem inter_layer_subset_segment {σ' σ : ℝ} (hσ' : 0 < σ') (hσ : σ' < σ) :
    stdConeLayerLow σ' σ ∩ stdConeLayerHigh σ' σ ⊆
      segment ℝ ((0, σ') : ℝ × ℝ) ((σ, 0) : ℝ × ℝ) := by
  rintro ⟨x, y⟩ ⟨⟨h1, h2, h3, h4, h5⟩, -, -, -, -, h6⟩
  have hσ0 : (0 : ℝ) < σ := lt_trans hσ' hσ
  have hline : σ' * x + σ * y = σ' * σ := le_antisymm h5 h6
  have hx : x ≤ σ := by simp only at *; linarith
  refine ⟨1 - x / σ, x / σ, by
      rw [sub_nonneg, div_le_one hσ0]
      exact hx, by positivity, by ring, ?_⟩
  have hy : y = σ' * (σ - x) / σ := by
    field_simp at hline ⊢
    linarith
  rw [Prod.ext_iff]
  constructor
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    field_simp
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [hy]
    field_simp
    ring

theorem eqOn_layerMaps {σ' σ : ℝ} (hσ' : 0 < σ') (hσ : σ' < σ) (v₀ v₁ v₂ v₃ : F) :
    EqOn (layerLowMap σ' σ v₀ v₁ v₂) (layerHighMap σ' σ v₁ v₂ v₃)
      (stdConeLayerLow σ' σ ∩ stdConeLayerHigh σ' σ) :=
  fun _ hz => eqOn_of_affineMap_eq_of_mem_segment
    ((layerLowMap_vertex₁ hσ' hσ v₀ v₁ v₂).trans (layerHighMap_vertex₁ hσ' hσ v₁ v₂ v₃).symm)
    ((layerLowMap_vertex₂ hσ' hσ v₀ v₁ v₂).trans (layerHighMap_vertex₂ hσ' hσ v₁ v₂ v₃).symm)
    (inter_layer_subset_segment hσ' hσ hz)

noncomputable def centralConeMap (σ : ℝ) (vc v₁ v₂ : F) : (ℝ × ℝ) →ᵃ[ℝ] F :=
  affineOfCoeffs (coeffLin (1 / σ) 0) (coeffLin 0 (1 / σ)) vc (v₁ - vc) (v₂ - vc)

theorem centralConeMap_apex (σ : ℝ) (vc v₁ v₂ : F) : centralConeMap σ vc v₁ v₂ (0, 0) = vc := by
  rw [centralConeMap, affineOfCoeffs_apply, coeffLin_apply, coeffLin_apply]
  simp

theorem centralConeMap_vertex₁ {σ : ℝ} (hσ : 0 < σ) (vc v₁ v₂ : F) :
    centralConeMap σ vc v₁ v₂ (σ, 0) = v₁ := by
  have hs : σ ≠ 0 := ne_of_gt hσ
  rw [centralConeMap, affineOfCoeffs_apply, coeffLin_apply, coeffLin_apply]
  match_scalars <;> field_simp <;> ring

theorem centralConeMap_vertex₂ {σ : ℝ} (hσ : 0 < σ) (vc v₁ v₂ : F) :
    centralConeMap σ vc v₁ v₂ (0, σ) = v₂ := by
  have hs : σ ≠ 0 := ne_of_gt hσ
  rw [centralConeMap, affineOfCoeffs_apply, coeffLin_apply, coeffLin_apply]
  match_scalars <;> field_simp <;> ring

theorem sum_eq_subset_segment {σ : ℝ} (hσ : 0 < σ) :
    {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 = σ} ⊆
      segment ℝ ((σ, 0) : ℝ × ℝ) ((0, σ) : ℝ × ℝ) := by
  rintro ⟨x, y⟩ ⟨h1, h2, h3⟩
  refine ⟨x / σ, y / σ, by positivity, by positivity, ?_, ?_⟩
  · field_simp
    simp only at h3
    linarith
  · rw [Prod.ext_iff]
    constructor
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      field_simp
      linarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp
      linarith

theorem eqOn_central_low {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ : σ₁ < σ₂) (vc v₁ v₂ v₃ : F) :
    EqOn (centralConeMap σ₁ vc v₁ v₂) (layerLowMap σ₁ σ₂ v₁ v₂ v₃)
      {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 = σ₁} :=
  fun _ hz => eqOn_of_affineMap_eq_of_mem_segment
    ((centralConeMap_vertex₁ hσ₁ vc v₁ v₂).trans (layerLowMap_vertex₀ hσ₁ hσ v₁ v₂ v₃).symm)
    ((centralConeMap_vertex₂ hσ₁ vc v₁ v₂).trans (layerLowMap_vertex₁ hσ₁ hσ v₁ v₂ v₃).symm)
    (sum_eq_subset_segment hσ₁ hz)

theorem eqOn_high_low {σ₀ σ₁ σ₂ : ℝ} (hσ₀ : 0 < σ₀) (h01 : σ₀ < σ₁) (h12 : σ₁ < σ₂)
    (v₀ v₁ v₂ v₃ : F) :
    EqOn (layerHighMap σ₀ σ₁ v₀ v₁ v₂) (layerLowMap σ₁ σ₂ v₁ v₂ v₃)
      {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 = σ₁} :=
  fun _ hz => eqOn_of_affineMap_eq_of_mem_segment
    ((layerHighMap_vertex₂ hσ₀ h01 v₀ v₁ v₂).trans
      (layerLowMap_vertex₀ (lt_trans hσ₀ h01) h12 v₁ v₂ v₃).symm)
    ((layerHighMap_vertex₃ hσ₀ h01 v₀ v₁ v₂).trans
      (layerLowMap_vertex₁ (lt_trans hσ₀ h01) h12 v₁ v₂ v₃).symm)
    (sum_eq_subset_segment (lt_trans hσ₀ h01) hz)

theorem layerLowMap_eq_combo {σ' σ : ℝ} (v₀ v₁ v₂ : F) (z : ℝ × ℝ) :
    layerLowMap σ' σ v₀ v₁ v₂ z =
      (1 - z.2 / σ' - (z.1 + z.2 - σ') / (σ - σ')) • v₀ + (z.2 / σ') • v₁ +
        ((z.1 + z.2 - σ') / (σ - σ')) • v₂ := by
  rw [layerLowMap, affineOfCoeffs_apply, coeffLin_apply, coeffLin_apply]
  match_scalars <;> ring

theorem layerHighMap_eq_combo {σ' σ : ℝ} (hσ : σ ≠ 0) (hd : σ - σ' ≠ 0)
    (v₁ v₂ v₃ : F) (z : ℝ × ℝ) :
    layerHighMap σ' σ v₁ v₂ v₃ z =
      (1 - z.1 / σ - (σ' * z.1 / σ + z.2 - σ') / (σ - σ')) • v₁ + (z.1 / σ) • v₂ +
        ((σ' * z.1 / σ + z.2 - σ') / (σ - σ')) • v₃ := by
  rw [layerHighMap, affineOfCoeffs_apply, coeffLin_apply, coeffLin_apply]
  match_scalars <;> field_simp <;> ring

theorem centralConeMap_eq_combo {σ : ℝ} (vc v₁ v₂ : F) (z : ℝ × ℝ) :
    centralConeMap σ vc v₁ v₂ z =
      (1 - z.1 / σ - z.2 / σ) • vc + (z.1 / σ) • v₁ + (z.2 / σ) • v₂ := by
  rw [centralConeMap, affineOfCoeffs_apply, coeffLin_apply, coeffLin_apply]
  match_scalars <;> ring

end DifferentialGeometry.Topology.PiecewiseLinear

end LayerAffineMap

section ConeLayerMap

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem inner_edge_subset_low {σ' σ : ℝ} (hσ' : 0 < σ') (hσ : σ' ≤ σ) :
    {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 = σ'} ⊆ stdConeLayerLow σ' σ := by
  rintro ⟨x, y⟩ ⟨h1, h2, h3⟩
  simp only at h1 h2 h3
  refine ⟨h1, h2, le_of_eq h3.symm, by linarith, ?_⟩
  have : σ' * x + σ * y = σ' * σ' + (σ - σ') * y := by nlinarith
  rw [this]
  nlinarith

theorem outer_edge_subset_high {σ' σ : ℝ} (hσ' : 0 ≤ σ') (hσ : σ' ≤ σ) :
    {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 = σ} ⊆ stdConeLayerHigh σ' σ := by
  rintro ⟨x, y⟩ ⟨h1, h2, h3⟩
  simp only at h1 h2 h3
  refine ⟨h1, h2, by linarith, le_of_eq h3, ?_⟩
  have : σ' * x + σ * y = σ' * σ + (σ - σ') * y := by nlinarith
  rw [this]
  nlinarith

open Classical in
theorem exists_isPiecewiseAffineOn_layer {σ' σ : ℝ} (hσ' : 0 < σ') (hσ : σ' < σ) (hσ1 : σ ≤ 1)
    (v₀ v₁ v₂ v₃ : F) :
    ∃ Ψ : ℝ × ℝ → F, IsPiecewiseAffineOn Ψ (stdConeLayer σ' σ) ∧
      EqOn Ψ (layerLowMap σ' σ v₀ v₁ v₂) (stdConeLayerLow σ' σ) ∧
      EqOn Ψ (layerHighMap σ' σ v₁ v₂ v₃) (stdConeLayerHigh σ' σ) := by
  classical
  set Ψ : ℝ × ℝ → F :=
    @Set.piecewise (ℝ × ℝ) (fun _ => F) (stdConeLayerLow σ' σ)
      (layerLowMap σ' σ v₀ v₁ v₂) (layerHighMap σ' σ v₁ v₂ v₃)
      (fun j => Classical.propDecidable _) with hΨdef
  have hmem : ∀ z ∈ stdConeLayerLow σ' σ, Ψ z = layerLowMap σ' σ v₀ v₁ v₂ z := by
    intro z hz
    rw [hΨdef]
    exact ite_eq_left hz
  have hnot : ∀ z ∉ stdConeLayerLow σ' σ, Ψ z = layerHighMap σ' σ v₁ v₂ v₃ z := by
    intro z hz
    rw [hΨdef]
    exact ite_eq_right hz
  refine ⟨Ψ, ?_, hmem, ?_⟩
  · rw [← stdConeLayer_union_split]
    exact (isPiecewiseAffineOn_of_affine_of_isHPolytope _
      (isHPolytope_stdConeLayerLow hσ1)).piecewise_of_isClosed
      (isPiecewiseAffineOn_of_affine_of_isHPolytope _ (isHPolytope_stdConeLayerHigh hσ1))
      (isHPolytope_stdConeLayerLow hσ1).isClosed (isHPolytope_stdConeLayerHigh hσ1).isClosed
      (eqOn_layerMaps hσ' hσ v₀ v₁ v₂ v₃)
  · intro z hz
    by_cases hzl : z ∈ stdConeLayerLow σ' σ
    · rw [hmem z hzl]
      exact eqOn_layerMaps hσ' hσ v₀ v₁ v₂ v₃ ⟨hzl, hz⟩
    · rw [hnot z hzl]

theorem mem_convexHull_triple {v₀ v₁ v₂ : F} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (habc : a + b + c = 1) : a • v₀ + b • v₁ + c • v₂ ∈ convexHull ℝ ({v₀, v₁, v₂} : Set F) := by
  have h0 : v₀ ∈ ({v₀, v₁, v₂} : Set F) := mem_insert _ _
  have h1 : v₁ ∈ ({v₀, v₁, v₂} : Set F) := mem_insert_of_mem _ (mem_insert _ _)
  have h2 : v₂ ∈ ({v₀, v₁, v₂} : Set F) := mem_insert_of_mem _ (mem_insert_of_mem _ rfl)
  have hsum : a • v₀ + b • v₁ + c • v₂ = ∑ i : Fin 3, ![a, b, c] i • ![v₀, v₁, v₂] i := by
    simp [Fin.sum_univ_three]
  rw [hsum]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => ?_) ?_ (fun i _ => ?_)
  · fin_cases i <;> assumption
  · rw [Fin.sum_univ_three]
    change a + b + c = (1 : ℝ)
    exact habc
  · fin_cases i
    · exact subset_convexHull ℝ _ h0
    · exact subset_convexHull ℝ _ h1
    · exact subset_convexHull ℝ _ h2

theorem layerLowMap_mem_convexHull {σ' σ : ℝ} (hσ' : 0 < σ') (hσ : σ' < σ) (v₀ v₁ v₂ : F)
    {z : ℝ × ℝ} (hz : z ∈ stdConeLayerLow σ' σ) :
    layerLowMap σ' σ v₀ v₁ v₂ z ∈ convexHull ℝ ({v₀, v₁, v₂} : Set F) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hz
  have hd : (0 : ℝ) < σ - σ' := by linarith
  have hkey : 1 - z.2 / σ' - (z.1 + z.2 - σ') / (σ - σ')
      = (σ' * σ - (σ' * z.1 + σ * z.2)) / (σ' * (σ - σ')) := by
    field_simp
    ring
  rw [layerLowMap_eq_combo]
  refine mem_convexHull_triple ?_ (by positivity) (div_nonneg (by linarith) hd.le) ?_
  · rw [hkey]
    exact div_nonneg (by linarith) (by positivity)
  · field_simp
    ring

theorem layerHighMap_mem_convexHull {σ' σ : ℝ} (hσ' : 0 < σ') (hσ : σ' < σ) (v₁ v₂ v₃ : F)
    {z : ℝ × ℝ} (hz : z ∈ stdConeLayerHigh σ' σ) :
    layerHighMap σ' σ v₁ v₂ v₃ z ∈ convexHull ℝ ({v₁, v₂, v₃} : Set F) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hz
  have hσ0 : (0 : ℝ) < σ := lt_trans hσ' hσ
  have hd : (0 : ℝ) < σ - σ' := by linarith
  have hw₂ : (σ' * z.1 / σ + z.2 - σ') / (σ - σ')
      = (σ' * z.1 + σ * z.2 - σ' * σ) / (σ * (σ - σ')) := by
    field_simp
  have hw₀ : 1 - z.1 / σ - (σ' * z.1 / σ + z.2 - σ') / (σ - σ')
      = (σ - z.1 - z.2) / (σ - σ') := by
    field_simp
    ring
  rw [layerHighMap_eq_combo (ne_of_gt hσ0) (ne_of_gt hd)]
  refine mem_convexHull_triple ?_ (by positivity) ?_ ?_
  · rw [hw₀]
    exact div_nonneg (by linarith) hd.le
  · rw [hw₂]
    exact div_nonneg (by linarith) (by positivity)
  · field_simp
    ring

theorem centralConeMap_mem_convexHull {σ : ℝ} (hσ : 0 < σ) (vc v₁ v₂ : F)
    {z : ℝ × ℝ} (hz : z ∈ stdConeLayer 0 σ) :
    centralConeMap σ vc v₁ v₂ z ∈ convexHull ℝ ({vc, v₁, v₂} : Set F) := by
  obtain ⟨h1, h2, -, h4⟩ := hz
  rw [centralConeMap_eq_combo]
  refine mem_convexHull_triple ?_ (by positivity) (by positivity) (by ring)
  have hkey : 1 - z.1 / σ - z.2 / σ = (σ - z.1 - z.2) / σ := by
    field_simp
  rw [hkey]
  exact div_nonneg (by linarith) hσ.le

theorem eqOn_layerLow_central {σ' σ : ℝ} (hσ' : 0 < σ') (hσ : σ' < σ) (v₀ v₁ v₂ : F) :
    EqOn (layerLowMap σ' σ v₀ v₁ v₂) (centralConeMap σ' 0 v₀ v₁)
      {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 = σ'} :=
  fun _ hz => eqOn_of_affineMap_eq_of_mem_segment
    ((layerLowMap_vertex₀ hσ' hσ v₀ v₁ v₂).trans (centralConeMap_vertex₁ hσ' 0 v₀ v₁).symm)
    ((layerLowMap_vertex₁ hσ' hσ v₀ v₁ v₂).trans (centralConeMap_vertex₂ hσ' 0 v₀ v₁).symm)
    (sum_eq_subset_segment hσ' hz)

theorem eqOn_layerHigh_central {σ' σ : ℝ} (hσ' : 0 < σ') (hσ : σ' < σ) (v₁ v₂ v₃ : F) :
    EqOn (layerHighMap σ' σ v₁ v₂ v₃) (centralConeMap σ 0 v₂ v₃)
      {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 = σ} :=
  fun _ hz => eqOn_of_affineMap_eq_of_mem_segment
    ((layerHighMap_vertex₂ hσ' hσ v₁ v₂ v₃).trans
      (centralConeMap_vertex₁ (lt_trans hσ' hσ) 0 v₂ v₃).symm)
    ((layerHighMap_vertex₃ hσ' hσ v₁ v₂ v₃).trans
      (centralConeMap_vertex₂ (lt_trans hσ' hσ) 0 v₂ v₃).symm)
    (sum_eq_subset_segment (lt_trans hσ' hσ) hz)

theorem eqOn_central_central {σ : ℝ} (hσ : 0 < σ) (vc v₁ v₂ : F) :
    EqOn (centralConeMap σ vc v₁ v₂) (centralConeMap σ 0 v₁ v₂)
      {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 = σ} :=
  fun _ hz => eqOn_of_affineMap_eq_of_mem_segment
    ((centralConeMap_vertex₁ hσ vc v₁ v₂).trans (centralConeMap_vertex₁ hσ 0 v₁ v₂).symm)
    ((centralConeMap_vertex₂ hσ vc v₁ v₂).trans (centralConeMap_vertex₂ hσ 0 v₁ v₂).symm)
    (sum_eq_subset_segment hσ hz)

end DifferentialGeometry.Topology.PiecewiseLinear

end ConeLayerMap

section StdConePiecewiseAffine

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem inter_stdConeLayer_subset_edge {σ' σ : ℝ} :
    stdConeLayer 0 σ' ∩ stdConeLayer σ' σ ⊆ {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 = σ'} := by
  rintro z ⟨⟨h1, h2, -, h4⟩, ⟨-, -, h5, -⟩⟩
  exact ⟨h1, h2, le_antisymm h4 h5⟩

theorem mem_stdConeLayerLow_bottom {p q t : ℝ} (hp : 0 ≤ p) (ht : t ∈ Icc p q) :
    ((t, 0) : ℝ × ℝ) ∈ stdConeLayerLow p q := by
  obtain ⟨h1, h2⟩ := ht
  refine ⟨le_trans hp h1, le_rfl, by simpa using h1, by simpa using h2, ?_⟩
  simp only
  nlinarith

theorem mem_stdConeLayerHigh_left {p q t : ℝ} (hp : 0 ≤ p) (hq : p ≤ q) (ht : t ∈ Icc p q) :
    ((0, t) : ℝ × ℝ) ∈ stdConeLayerHigh p q := by
  obtain ⟨h1, h2⟩ := ht
  refine ⟨le_rfl, le_trans hp h1, by simpa using h1, by simpa using h2, ?_⟩
  simp only
  nlinarith

open Classical in
theorem exists_isPiecewiseAffineOn_stdCone_of_layers {N : ℕ} {σ : ℕ → ℝ} (A B : ℕ → F)
    (hσ0 : σ 0 = 0) (hσN : σ (N + 1) = 1) (hmono : ∀ k ≤ N, σ k < σ (k + 1))
    (hAB : A 0 = B 0) :
    ∃ Ψ : ℝ × ℝ → F, IsPiecewiseAffineOn Ψ stdCone ∧ Ψ (0, 0) = A 0 ∧
      EqOn Ψ (centralConeMap 1 0 (A (N + 1)) (B (N + 1)))
        {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 = 1} ∧
      (∀ k ≤ N, ∀ t ∈ Icc (σ k) (σ (k + 1)),
        Ψ (t, 0) = AffineMap.lineMap (A k) (A (k + 1)) ((t - σ k) / (σ (k + 1) - σ k))) ∧
      (∀ k ≤ N, ∀ t ∈ Icc (σ k) (σ (k + 1)),
        Ψ (0, t) = AffineMap.lineMap (B k) (B (k + 1)) ((t - σ k) / (σ (k + 1) - σ k))) ∧
      ∀ z ∈ stdCone, ∃ k ≤ N, z ∈ stdConeLayer (σ k) (σ (k + 1)) ∧
        Ψ z ∈ convexHull ℝ ({A k, B k, A (k + 1), B (k + 1)} : Set F) := by
  classical
  have hchain := le_of_chain (fun k hk => (hmono k hk).le)
  have hσnn : ∀ k ≤ N + 1, 0 ≤ σ k := by
    intro k hk
    have h := hchain k hk 0 (Nat.zero_le _)
    rwa [hσ0] at h
  have hpos : ∀ k ≤ N, 0 < σ (k + 1) :=
    fun k hk => lt_of_le_of_lt (hσnn k (by omega)) (hmono k hk)
  have hle : ∀ k ≤ N + 1, σ k ≤ 1 := by
    intro k hk
    have h := hchain (N + 1) le_rfl k hk
    rwa [hσN] at h
  have hsub : ∀ a b c d : F, convexHull ℝ ({a, c, d} : Set F) ⊆
      convexHull ℝ ({a, b, c, d} : Set F) := by
    intro a b c d
    refine convexHull_mono ?_
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢
    tauto
  have hsubL : ∀ a b c d : F, convexHull ℝ ({a, b, c} : Set F) ⊆
      convexHull ℝ ({a, b, c, d} : Set F) := by
    intro a b c d
    refine convexHull_mono ?_
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢
    tauto
  have hsub' : ∀ a b c d : F, convexHull ℝ ({b, c, d} : Set F) ⊆
      convexHull ℝ ({a, b, c, d} : Set F) := by
    intro a b c d
    refine convexHull_mono ?_
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢
    tauto
  have key : ∀ k, k ≤ N → ∃ Ψ : ℝ × ℝ → F,
      IsPiecewiseAffineOn Ψ (stdConeLayer 0 (σ (k + 1))) ∧ Ψ (0, 0) = A 0 ∧
      EqOn Ψ (centralConeMap (σ (k + 1)) 0 (A (k + 1)) (B (k + 1)))
        {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 = σ (k + 1)} ∧
      (∀ j ≤ k, ∀ t ∈ Icc (σ j) (σ (j + 1)),
        Ψ (t, 0) = AffineMap.lineMap (A j) (A (j + 1)) ((t - σ j) / (σ (j + 1) - σ j))) ∧
      (∀ j ≤ k, ∀ t ∈ Icc (σ j) (σ (j + 1)),
        Ψ (0, t) = AffineMap.lineMap (B j) (B (j + 1)) ((t - σ j) / (σ (j + 1) - σ j))) ∧
      ∀ z ∈ stdConeLayer 0 (σ (k + 1)), ∃ j ≤ k, z ∈ stdConeLayer (σ j) (σ (j + 1)) ∧
        Ψ z ∈ convexHull ℝ ({A j, B j, A (j + 1), B (j + 1)} : Set F) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hs : σ 1 ≠ 0 := ne_of_gt (hpos 0 hk)
      refine ⟨centralConeMap (σ 1) (A 0) (A 1) (B 1), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact isPiecewiseAffineOn_of_affine_of_isHPolytope _
          (isHPolytope_stdConeLayer (hle 1 (by omega)))
      · exact centralConeMap_apex _ _ _ _
      · exact eqOn_central_central (hpos 0 hk) _ _ _
      · intro j hj t _
        have hj0 : j = 0 := by omega
        subst hj0
        rw [centralConeMap, affineOfCoeffs_apply, coeffLin_apply, coeffLin_apply,
          AffineMap.lineMap_apply_module, hσ0]
        match_scalars <;> field_simp <;> ring
      · intro j hj t _
        have hj0 : j = 0 := by omega
        subst hj0
        rw [centralConeMap, affineOfCoeffs_apply, coeffLin_apply, coeffLin_apply,
          AffineMap.lineMap_apply_module, hσ0, ← hAB]
        match_scalars <;> field_simp <;> ring
      · intro z hz
        refine ⟨0, le_rfl, ?_, hsub (A 0) (B 0) (A 1) (B 1)
          (centralConeMap_mem_convexHull (hpos 0 hk) _ _ _ hz)⟩
        rw [hσ0]
        exact hz
    | succ k ih =>
      intro hk
      obtain ⟨Ψ, hPA, hapex, hedge, hbot, hleft, himg⟩ := ih (by omega)
      obtain ⟨Φ, hΦPA, hΦlow, hΦhigh⟩ :=
        exists_isPiecewiseAffineOn_layer (hpos k (by omega)) (hmono (k + 1) hk)
          (hle (k + 1 + 1) (by omega)) (A (k + 1)) (B (k + 1)) (A (k + 1 + 1)) (B (k + 1 + 1))
      have hcompat : EqOn Ψ Φ (stdConeLayer 0 (σ (k + 1)) ∩
          stdConeLayer (σ (k + 1)) (σ (k + 1 + 1))) := by
        intro z hz
        have hzedge := inter_stdConeLayer_subset_edge hz
        rw [hedge hzedge, hΦlow (inner_edge_subset_low (hpos k (by omega))
          (hmono (k + 1) hk).le hzedge)]
        exact (eqOn_layerLow_central (hpos k (by omega)) (hmono (k + 1) hk) _ _ _ hzedge).symm
      have hΦval : ∀ z ∈ stdConeLayer (σ (k + 1)) (σ (k + 1 + 1)),
          (stdConeLayer 0 (σ (k + 1))).piecewise Ψ Φ z = Φ z := by
        intro z hz
        by_cases hmem : z ∈ stdConeLayer 0 (σ (k + 1))
        · rw [piecewise_eq_of_mem _ _ _ hmem]
          exact hcompat ⟨hmem, hz⟩
        · exact piecewise_eq_of_notMem _ _ _ hmem
      refine ⟨(stdConeLayer 0 (σ (k + 1))).piecewise Ψ Φ, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← stdConeLayer_union_consecutive (hmono (k + 1) hk).le]
        exact hPA.piecewise_of_isClosed hΦPA
          (isHPolytope_stdConeLayer (hle (k + 1) (by omega))).isClosed
          (isHPolytope_stdConeLayer (hle (k + 1 + 1) (by omega))).isClosed hcompat
      · have h00 : ((0, 0) : ℝ × ℝ) ∈ stdConeLayer 0 (σ (k + 1)) := by
          refine ⟨le_rfl, le_rfl, by norm_num, ?_⟩
          simpa using (hpos k (by omega)).le
        rw [piecewise_eq_of_mem _ _ _ h00]
        exact hapex
      · rintro z ⟨hz1, hz2, hz3⟩
        have hznot : z ∉ stdConeLayer 0 (σ (k + 1)) := by
          rintro ⟨-, -, -, h4⟩
          rw [hz3] at h4
          exact absurd h4 (not_le.mpr (hmono (k + 1) hk))
        rw [piecewise_eq_of_notMem _ _ _ hznot,
          hΦhigh (outer_edge_subset_high (hpos k (by omega)).le (hmono (k + 1) hk).le
            ⟨hz1, hz2, hz3⟩)]
        exact eqOn_layerHigh_central (hpos k (by omega)) (hmono (k + 1) hk) _ _ _
          ⟨hz1, hz2, hz3⟩
      · intro j hj t ht
        rcases Nat.lt_or_ge j (k + 1) with hjk | hjk
        · have hmem : ((t, 0) : ℝ × ℝ) ∈ stdConeLayer 0 (σ (k + 1)) :=
            ⟨le_trans (hσnn j (by omega)) ht.1, le_rfl,
              by simpa using le_trans (hσnn j (by omega)) ht.1,
              by simpa using le_trans ht.2 (hchain (k + 1) (by omega) (j + 1) (by omega))⟩
          rw [piecewise_eq_of_mem _ _ _ hmem]
          exact hbot j (by omega) t ht
        · have hj1 : j = k + 1 := by omega
          subst hj1
          have hlow : ((t, 0) : ℝ × ℝ) ∈ stdConeLayerLow (σ (k + 1)) (σ (k + 1 + 1)) :=
            mem_stdConeLayerLow_bottom (hσnn (k + 1) (by omega)) ht
          have hmem : ((t, 0) : ℝ × ℝ) ∈ stdConeLayer (σ (k + 1)) (σ (k + 1 + 1)) := by
            rw [← stdConeLayer_union_split]
            exact Or.inl hlow
          have hd : σ (k + 1 + 1) - σ (k + 1) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (hmono (k + 1) hk))
          have hs2 : σ (k + 1) ≠ 0 := ne_of_gt (hpos k (by omega))
          have hs : σ (k + 1 + 1) ≠ 0 := ne_of_gt (hpos (k + 1) hk)
          rw [hΦval _ hmem, hΦlow hlow, layerLowMap, affineOfCoeffs_apply, coeffLin_apply,
            coeffLin_apply, AffineMap.lineMap_apply_module]
          match_scalars <;> field_simp <;> ring
      · intro j hj t ht
        rcases Nat.lt_or_ge j (k + 1) with hjk | hjk
        · have hmem : ((0, t) : ℝ × ℝ) ∈ stdConeLayer 0 (σ (k + 1)) :=
            ⟨le_rfl, le_trans (hσnn j (by omega)) ht.1,
              by simpa using le_trans (hσnn j (by omega)) ht.1,
              by simpa using le_trans ht.2 (hchain (k + 1) (by omega) (j + 1) (by omega))⟩
          rw [piecewise_eq_of_mem _ _ _ hmem]
          exact hleft j (by omega) t ht
        · have hj1 : j = k + 1 := by omega
          subst hj1
          have hhigh : ((0, t) : ℝ × ℝ) ∈ stdConeLayerHigh (σ (k + 1)) (σ (k + 1 + 1)) :=
            mem_stdConeLayerHigh_left (hσnn (k + 1) (by omega)) (hmono (k + 1) hk).le ht
          have hmem : ((0, t) : ℝ × ℝ) ∈ stdConeLayer (σ (k + 1)) (σ (k + 1 + 1)) := by
            rw [← stdConeLayer_union_split]
            exact Or.inr hhigh
          have hd : σ (k + 1 + 1) - σ (k + 1) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (hmono (k + 1) hk))
          have hs2 : σ (k + 1) ≠ 0 := ne_of_gt (hpos k (by omega))
          have hs : σ (k + 1 + 1) ≠ 0 := ne_of_gt (hpos (k + 1) hk)
          rw [hΦval _ hmem, hΦhigh hhigh, layerHighMap, affineOfCoeffs_apply, coeffLin_apply,
            coeffLin_apply, AffineMap.lineMap_apply_module]
          match_scalars <;> field_simp <;> ring
      · rintro z ⟨hz1, hz2, -, hz4⟩
        by_cases hzP : z ∈ stdConeLayer 0 (σ (k + 1))
        · obtain ⟨j, hj, hjloc, hjmem⟩ := himg z hzP
          refine ⟨j, by omega, hjloc, ?_⟩
          rwa [piecewise_eq_of_mem _ _ _ hzP]
        · have hzQ : z ∈ stdConeLayer (σ (k + 1)) (σ (k + 1 + 1)) :=
            ⟨hz1, hz2, not_lt.mp (fun hlt => hzP ⟨hz1, hz2, by linarith, hlt.le⟩), hz4⟩
          have hzu : z ∈ stdConeLayerLow (σ (k + 1)) (σ (k + 1 + 1)) ∪
              stdConeLayerHigh (σ (k + 1)) (σ (k + 1 + 1)) := by
            rw [stdConeLayer_union_split]
            exact hzQ
          rw [piecewise_eq_of_notMem _ _ _ hzP]
          refine ⟨k + 1, le_rfl, hzQ, ?_⟩
          rcases hzu with hl | hh
          · rw [hΦlow hl]
            exact hsubL _ _ _ (B (k + 1 + 1)) (layerLowMap_mem_convexHull (hpos k (by omega))
              (hmono (k + 1) hk) _ _ _ hl)
          · rw [hΦhigh hh]
            exact hsub' (A (k + 1)) _ _ _ (layerHighMap_mem_convexHull (hpos k (by omega))
              (hmono (k + 1) hk) _ _ _ hh)
  obtain ⟨Ψ, hPA, hapex, hedge, hbot, hleft, himg⟩ := key N le_rfl
  rw [hσN] at hedge
  rw [hσN, stdConeLayer_zero_one] at hPA himg
  exact ⟨Ψ, hPA, hapex, hedge, hbot, hleft, himg⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end StdConePiecewiseAffine

section StdConeSector

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

def stdConeSector (u u' : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1 ∧ u * (z.1 + z.2) ≤ z.2 ∧ z.2 ≤ u' * (z.1 + z.2)}

noncomputable def sectorCoeffFst (u u' : ℝ) : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  (u' / (u' - u)) • LinearMap.fst ℝ ℝ ℝ + ((u' - 1) / (u' - u)) • LinearMap.snd ℝ ℝ ℝ

noncomputable def sectorCoeffSnd (u u' : ℝ) : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  (-u / (u' - u)) • LinearMap.fst ℝ ℝ ℝ + ((1 - u) / (u' - u)) • LinearMap.snd ℝ ℝ ℝ

noncomputable def sectorCoord (u u' : ℝ) : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ :=
  (sectorCoeffFst u u').prod (sectorCoeffSnd u u')

theorem sectorCoord_apply (u u' : ℝ) (z : ℝ × ℝ) :
    sectorCoord u u' z =
      (u' / (u' - u) * z.1 + (u' - 1) / (u' - u) * z.2,
        -u / (u' - u) * z.1 + (1 - u) / (u' - u) * z.2) := rfl

theorem sectorCoord_fst (u u' : ℝ) (z : ℝ × ℝ) :
    (sectorCoord u u' z).1 = (u' * (z.1 + z.2) - z.2) / (u' - u) := by
  rw [sectorCoord_apply]
  simp only
  ring

theorem sectorCoord_snd (u u' : ℝ) (z : ℝ × ℝ) :
    (sectorCoord u u' z).2 = (z.2 - u * (z.1 + z.2)) / (u' - u) := by
  rw [sectorCoord_apply]
  simp only
  ring

theorem sectorCoord_add {u u' : ℝ} (h : u < u') (z : ℝ × ℝ) :
    (sectorCoord u u' z).1 + (sectorCoord u u' z).2 = z.1 + z.2 := by
  have hne : u' - u ≠ 0 := sub_ne_zero.mpr (ne_of_gt h)
  rw [sectorCoord_fst, sectorCoord_snd]
  field_simp
  ring

theorem mapsTo_sectorCoord {u u' : ℝ} (h : u < u') :
    MapsTo (sectorCoord u u') (stdConeSector u u') stdCone := by
  rintro z ⟨h1, h2, h3, h4, h5⟩
  have hd : 0 < u' - u := sub_pos.mpr h
  refine ⟨?_, ?_, ?_⟩
  · rw [sectorCoord_fst]
    exact div_nonneg (by linarith) hd.le
  · rw [sectorCoord_snd]
    exact div_nonneg (by linarith) hd.le
  · rw [sectorCoord_add h]
    exact h3

theorem sectorCoord_smul_left {u u' : ℝ} (h : u < u') (t : ℝ) :
    sectorCoord u u' (t * (1 - u), t * u) = (t, 0) := by
  have hne : u' - u ≠ 0 := sub_ne_zero.mpr (ne_of_gt h)
  rw [sectorCoord_apply]
  refine Prod.ext ?_ ?_ <;> simp only <;> field_simp <;> ring

theorem sectorCoord_smul_right {u u' : ℝ} (h : u < u') (t : ℝ) :
    sectorCoord u u' (t * (1 - u'), t * u') = (0, t) := by
  have hne : u' - u ≠ 0 := sub_ne_zero.mpr (ne_of_gt h)
  rw [sectorCoord_apply]
  refine Prod.ext ?_ ?_ <;> simp only <;> field_simp <;> ring

theorem sectorCoord_outer {u u' : ℝ} (h : u < u') (r : ℝ) :
    sectorCoord u u' (1 - r, r) = ((u' - r) / (u' - u), (r - u) / (u' - u)) := by
  have hne : u' - u ≠ 0 := sub_ne_zero.mpr (ne_of_gt h)
  rw [sectorCoord_apply]
  refine Prod.ext ?_ ?_ <;> simp only <;> field_simp <;> ring

theorem mem_stdConeSector_smul_left {u u' : ℝ} (h : u ≤ u') (hu : 0 ≤ u) (hu' : u' ≤ 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((t * (1 - u), t * u) : ℝ × ℝ) ∈ stdConeSector u u' := by
  obtain ⟨h1, h2⟩ := ht
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem mem_stdConeSector_smul_right {u u' : ℝ} (h : u ≤ u') (hu : 0 ≤ u) (hu' : u' ≤ 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((t * (1 - u'), t * u') : ℝ × ℝ) ∈ stdConeSector u u' := by
  obtain ⟨h1, h2⟩ := ht
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem stdConeSector_subset (u u' : ℝ) :
    stdConeSector u u' ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  rintro z ⟨h1, h2, h3, -, -⟩
  exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩

theorem stdConeSector_subset_stdCone (u u' : ℝ) : stdConeSector u u' ⊆ stdCone := by
  rintro z ⟨h1, h2, h3, -, -⟩
  exact ⟨h1, h2, h3⟩

theorem isHPolytope_stdConeSector (u u' : ℝ) : IsHPolytope (stdConeSector u u') := by
  refine ⟨?_, Fin 5, inferInstance,
    ![-(LinearMap.fst ℝ ℝ ℝ), -(LinearMap.snd ℝ ℝ ℝ),
      LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ,
      u • LinearMap.fst ℝ ℝ ℝ + (u - 1) • LinearMap.snd ℝ ℝ ℝ,
      (-u') • LinearMap.fst ℝ ℝ ℝ + (1 - u') • LinearMap.snd ℝ ℝ ℝ],
    ![0, 0, 1, 0, 0], ?_⟩
  · refine IsCompact.of_isClosed_subset (isCompact_Icc.prod isCompact_Icc) ?_
      (stdConeSector_subset u u')
    have hrw : stdConeSector u u' = ({z : ℝ × ℝ | 0 ≤ z.1} ∩ {z : ℝ × ℝ | 0 ≤ z.2}) ∩
        ({z : ℝ × ℝ | z.1 + z.2 ≤ 1} ∩
          ({z : ℝ × ℝ | u * (z.1 + z.2) ≤ z.2} ∩ {z : ℝ × ℝ | z.2 ≤ u' * (z.1 + z.2)})) := by
      ext z
      exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, ⟨h.2.2.2.1, h.2.2.2.2⟩⟩⟩,
        fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2.1, h.2.2.2⟩⟩
    rw [hrw]
    exact ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_const continuous_snd)).inter
      ((isClosed_le (continuous_fst.add continuous_snd) continuous_const).inter
        ((isClosed_le (continuous_const.mul (continuous_fst.add continuous_snd))
            continuous_snd).inter
          (isClosed_le continuous_snd (continuous_const.mul (continuous_fst.add continuous_snd)))))
  · ext z
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩ i
      fin_cases i <;> simp <;> linarith
    · intro h
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      have h3 := h 3
      have h4 := h 4
      simp at h0 h1 h2 h3 h4
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem exists_mem_Icc_of_subdivision {N : ℕ} {σ : ℕ → ℝ} (hσ0 : σ 0 = 0) (hσN : σ (N + 1) = 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ k ≤ N, t ∈ Icc (σ k) (σ (k + 1)) := by
  classical
  have hP0 : (fun j => σ j ≤ t) 0 := by
    change σ 0 ≤ t
    rw [hσ0]
    exact ht.1
  set k := Nat.findGreatest (fun j => σ j ≤ t) N with hk
  have hkle : k ≤ N := Nat.findGreatest_le N
  have hspec : (fun j => σ j ≤ t) k := Nat.findGreatest_spec (P := fun j => σ j ≤ t)
    (Nat.zero_le N) hP0
  refine ⟨k, hkle, hspec, ?_⟩
  rcases eq_or_lt_of_le hkle with heq | hlt
  · rw [heq, hσN]
    exact ht.2
  · by_contra hcon
    have hkk : Nat.findGreatest (fun j => σ j ≤ t) N < k + 1 := by rw [← hk]; omega
    have hgt : ¬ ((fun j => σ j ≤ t) (k + 1)) :=
      Nat.findGreatest_is_greatest (P := fun j => σ j ≤ t) hkk (by omega)
    exact absurd ((not_le.mp hcon).le : σ (k + 1) ≤ t) hgt

theorem stdConeSector_union {M : ℕ} {u : ℕ → ℝ} (hu0 : u 0 = 0) (huM : u (M + 1) = 1) :
    ⋃ j ≤ M, stdConeSector (u j) (u (j + 1)) = stdCone := by
  ext z
  constructor
  · intro hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨j, -, hj⟩ := hz
    exact stdConeSector_subset_stdCone _ _ hj
  · rintro ⟨h1, h2, h3⟩
    simp only [Set.mem_iUnion]
    rcases eq_or_lt_of_le (by linarith : (0 : ℝ) ≤ z.1 + z.2) with hzero | hpos
    · refine ⟨0, by omega, ?_⟩
      have hx : z.1 = 0 := by linarith
      have hy : z.2 = 0 := by linarith
      refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩ <;> rw [hx, hy] <;> simp
    · have hmem : z.2 / (z.1 + z.2) ∈ Icc (0 : ℝ) 1 := by
        constructor
        · exact div_nonneg h2 hpos.le
        · rw [div_le_one hpos]
          linarith
      obtain ⟨j, hj, hj1, hj2⟩ := exists_mem_Icc_of_subdivision hu0 huM hmem
      refine ⟨j, by omega, h1, h2, h3, ?_, ?_⟩
      · rw [le_div_iff₀ hpos] at hj1
        linarith
      · rw [div_le_iff₀ hpos] at hj2
        linarith

theorem eq_smul_of_snd_eq {u : ℝ} {z : ℝ × ℝ} (h : z.2 = u * (z.1 + z.2)) :
    z = ((z.1 + z.2) * (1 - u), (z.1 + z.2) * u) := by
  refine Prod.ext ?_ ?_ <;> simp only <;> nlinarith

theorem eq_smul_of_mem_inter {ua ub uc ud : ℝ} (h : ub ≤ uc) {z : ℝ × ℝ}
    (hz : z ∈ stdConeSector ua ub) (hz' : z ∈ stdConeSector uc ud) :
    z = ((z.1 + z.2) * (1 - uc), (z.1 + z.2) * uc) := by
  obtain ⟨h1, h2, -, -, h5⟩ := hz
  obtain ⟨-, -, -, h9, -⟩ := hz'
  exact eq_smul_of_snd_eq (by nlinarith)

end DifferentialGeometry.Topology.PiecewiseLinear

end StdConeSector

section ConeFan

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem centralConeMap_one_eq_lineMap (a b : F) {z : ℝ × ℝ} (hz : z.1 + z.2 = 1) :
    centralConeMap 1 0 a b z = AffineMap.lineMap a b z.2 := by
  rw [centralConeMap_eq_combo, AffineMap.lineMap_apply_module]
  have h1 : z.1 = 1 - z.2 := by linarith
  rw [h1]
  match_scalars <;> ring

theorem exists_isPiecewiseAffineOn_stdConeSector {N : ℕ} {σ : ℕ → ℝ} {u u' : ℝ} (hu : u < u')
    (A B : ℕ → F) (hσ0 : σ 0 = 0) (hσN : σ (N + 1) = 1) (hmono : ∀ k ≤ N, σ k < σ (k + 1))
    (hAB : A 0 = B 0) :
    ∃ Φ : ℝ × ℝ → F, IsPiecewiseAffineOn Φ (stdConeSector u u') ∧ Φ (0, 0) = A 0 ∧
      (∀ k ≤ N, ∀ t ∈ Icc (σ k) (σ (k + 1)),
        Φ (t * (1 - u), t * u) =
          AffineMap.lineMap (A k) (A (k + 1)) ((t - σ k) / (σ (k + 1) - σ k))) ∧
      (∀ k ≤ N, ∀ t ∈ Icc (σ k) (σ (k + 1)),
        Φ (t * (1 - u'), t * u') =
          AffineMap.lineMap (B k) (B (k + 1)) ((t - σ k) / (σ (k + 1) - σ k))) ∧
      (∀ r ∈ Icc u u',
        Φ (1 - r, r) = AffineMap.lineMap (A (N + 1)) (B (N + 1)) ((r - u) / (u' - u))) ∧
      (∀ z ∈ stdConeSector u u', ∃ k ≤ N, σ k ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ σ (k + 1) ∧
        Φ z ∈ convexHull ℝ ({A k, B k, A (k + 1), B (k + 1)} : Set F)) := by
  obtain ⟨Ψ, hPA, hapex, hedge, hbot, hleft, himg⟩ :=
    exists_isPiecewiseAffineOn_stdCone_of_layers A B hσ0 hσN hmono hAB
  have hd : 0 < u' - u := sub_pos.mpr hu
  have hmaps := mapsTo_sectorCoord hu
  refine ⟨Ψ ∘ (sectorCoord u u'), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hsub : stdConeSector u u' ⊆ ⇑(sectorCoord u u').toAffineMap ⁻¹' stdCone :=
      fun z hz => hmaps hz
    have hcomp := hPA.comp (isPiecewiseAffineOn_of_affine_of_isHPolytope
      (sectorCoord u u').toAffineMap (isHPolytope_stdConeSector u u'))
    rw [inter_eq_self_of_subset_left hsub] at hcomp
    exact hcomp
  · have h0 : sectorCoord u u' (0, 0) = (0, 0) := by
      rw [sectorCoord_apply]
      refine Prod.ext ?_ ?_ <;> simp
    simp only [Function.comp_apply, h0]
    exact hapex
  · intro k hk t ht
    simp only [Function.comp_apply, sectorCoord_smul_left hu]
    exact hbot k hk t ht
  · intro k hk t ht
    simp only [Function.comp_apply, sectorCoord_smul_right hu]
    exact hleft k hk t ht
  · intro r hr
    simp only [Function.comp_apply, sectorCoord_outer hu]
    have hne : u' - u ≠ 0 := ne_of_gt hd
    have hsum : (u' - r) / (u' - u) + (r - u) / (u' - u) = 1 := by
      have hrw : (u' - r) + (r - u) = u' - u := by ring
      rw [← add_div, hrw, div_self hne]
    rw [hedge ⟨div_nonneg (by linarith [hr.2]) hd.le, div_nonneg (by linarith [hr.1]) hd.le,
      hsum⟩]
    exact centralConeMap_one_eq_lineMap _ _ hsum
  · intro z hz
    obtain ⟨k, hk, hloc, hmem⟩ := himg _ (hmaps hz)
    refine ⟨k, hk, ?_, ?_, hmem⟩
    · rw [← sectorCoord_add hu z]
      exact hloc.2.2.1
    · rw [← sectorCoord_add hu z]
      exact hloc.2.2.2

theorem dist_cellCorner_le {u u' p q a b : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ stdConeSector u u') (h1 : p ≤ z.1 + z.2) (h2 : z.1 + z.2 ≤ q)
    (ha : a ∈ Icc p q) (hb : b ∈ Icc u u') (hu : 0 ≤ u) (hu' : u' ≤ 1) :
    dist ((a * (1 - b), a * b) : ℝ × ℝ) z ≤ 2 * (q - p) + (u' - u) := by
  obtain ⟨hz1, hz2, hz3, hz4, hz5⟩ := hz
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  have hs0 : 0 ≤ z.1 + z.2 := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hb1' : b ≤ 1 := by linarith
  have hqp : 0 ≤ q - p := by linarith
  have hkey : |a * b - z.2| ≤ q - p + (u' - u) := by
    rw [abs_le]
    constructor <;>
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ q - p - (a - (z.1 + z.2))) hb0,
        mul_nonneg (by linarith : (0 : ℝ) ≤ a - (z.1 + z.2) - (p - q)) hb0,
        mul_nonneg hqp (by linarith : (0 : ℝ) ≤ 1 - b),
        mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ u' - b),
        mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ b - u),
        mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - (z.1 + z.2)) (by linarith : (0 : ℝ) ≤ u' - u)]
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]
  rw [abs_le] at hkey
  refine ⟨?_, ?_⟩
  · rw [abs_le]
    constructor <;> nlinarith [hkey.1, hkey.2]
  · rw [abs_le]
    constructor <;> nlinarith [hkey.1, hkey.2]

open Classical in
theorem exists_isPiecewiseAffineOn_stdCone_fan {M N : ℕ} {u σ : ℕ → ℝ} (w : ℕ → ℕ → F)
    (hu0 : u 0 = 0) (huM : u (M + 1) = 1) (humono : ∀ j ≤ M, u j < u (j + 1))
    (hσ0 : σ 0 = 0) (hσN : σ (N + 1) = 1) (hσmono : ∀ k ≤ N, σ k < σ (k + 1))
    (hw0 : ∀ j, w 0 j = w 0 0) :
    ∃ Ψ : ℝ × ℝ → F, IsPiecewiseAffineOn Ψ stdCone ∧ Ψ (0, 0) = w 0 0 ∧
      (∀ k ≤ N, ∀ t ∈ Icc (σ k) (σ (k + 1)),
        Ψ (t * (1 - u 0), t * u 0) =
          AffineMap.lineMap (w k 0) (w (k + 1) 0) ((t - σ k) / (σ (k + 1) - σ k))) ∧
      (∀ k ≤ N, ∀ t ∈ Icc (σ k) (σ (k + 1)),
        Ψ (t * (1 - u (M + 1)), t * u (M + 1)) =
          AffineMap.lineMap (w k (M + 1)) (w (k + 1) (M + 1))
            ((t - σ k) / (σ (k + 1) - σ k))) ∧
      (∀ j ≤ M, ∀ r ∈ Icc (u j) (u (j + 1)),
        Ψ (1 - r, r) =
          AffineMap.lineMap (w (N + 1) j) (w (N + 1) (j + 1)) ((r - u j) / (u (j + 1) - u j))) ∧
      (∀ z ∈ stdCone, ∃ k ≤ N, ∃ j ≤ M, σ k ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ σ (k + 1) ∧
        z ∈ stdConeSector (u j) (u (j + 1)) ∧
        Ψ z ∈ convexHull ℝ ({w k j, w k (j + 1), w (k + 1) j, w (k + 1) (j + 1)} : Set F)) := by
  classical
  have huchain := le_of_chain (fun j hj => (humono j hj).le)
  have hσchain := le_of_chain (fun k hk => (hσmono k hk).le)
  have hunn : ∀ j ≤ M + 1, 0 ≤ u j := by
    intro j hj
    have h := huchain j hj 0 (Nat.zero_le _)
    rwa [hu0] at h
  have hule : ∀ j ≤ M + 1, u j ≤ 1 := by
    intro j hj
    have h := huchain (M + 1) le_rfl j hj
    rwa [huM] at h
  have hσ01 : ∀ k ≤ N, ∀ t ∈ Icc (σ k) (σ (k + 1)), t ∈ Icc (0 : ℝ) 1 := by
    intro k hk t ht
    have h1 := hσchain k (by omega) 0 (Nat.zero_le _)
    have h2 := hσchain (N + 1) le_rfl (k + 1) (by omega)
    rw [hσ0] at h1
    rw [hσN] at h2
    exact ⟨le_trans h1 ht.1, le_trans ht.2 h2⟩
  have hUclosed : ∀ j : ℕ, IsClosed (⋃ i ≤ j, stdConeSector (u i) (u (i + 1))) := by
    intro j
    exact Set.Finite.isClosed_biUnion (Set.finite_Iic j)
      (fun i _ => (isHPolytope_stdConeSector _ _).isClosed)
  have hmemOuter : ∀ i ≤ M, ∀ r ∈ Icc (u i) (u (i + 1)),
      ((1 - r, r) : ℝ × ℝ) ∈ stdConeSector (u i) (u (i + 1)) := by
    intro i hi r hr
    have h1 : 0 ≤ u i := hunn i (by omega)
    have h2 : u (i + 1) ≤ 1 := hule (i + 1) (by omega)
    exact ⟨by linarith [hr.2], by linarith [hr.1], by linarith, by linarith [hr.1],
      by linarith [hr.2]⟩
  have key : ∀ j, j ≤ M → ∃ Ψ : ℝ × ℝ → F,
      IsPiecewiseAffineOn Ψ (⋃ i ≤ j, stdConeSector (u i) (u (i + 1))) ∧ Ψ (0, 0) = w 0 0 ∧
      (∀ k ≤ N, ∀ t ∈ Icc (σ k) (σ (k + 1)),
        Ψ (t * (1 - u 0), t * u 0) =
          AffineMap.lineMap (w k 0) (w (k + 1) 0) ((t - σ k) / (σ (k + 1) - σ k))) ∧
      (∀ k ≤ N, ∀ t ∈ Icc (σ k) (σ (k + 1)),
        Ψ (t * (1 - u (j + 1)), t * u (j + 1)) =
          AffineMap.lineMap (w k (j + 1)) (w (k + 1) (j + 1)) ((t - σ k) / (σ (k + 1) - σ k))) ∧
      (∀ i ≤ j, ∀ r ∈ Icc (u i) (u (i + 1)),
        Ψ (1 - r, r) =
          AffineMap.lineMap (w (N + 1) i) (w (N + 1) (i + 1)) ((r - u i) / (u (i + 1) - u i))) ∧
      (∀ z ∈ ⋃ i ≤ j, stdConeSector (u i) (u (i + 1)), ∃ k ≤ N, ∃ i ≤ j,
        σ k ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ σ (k + 1) ∧ z ∈ stdConeSector (u i) (u (i + 1)) ∧
        Ψ z ∈ convexHull ℝ ({w k i, w k (i + 1), w (k + 1) i, w (k + 1) (i + 1)} : Set F)) := by
    intro j
    induction j with
    | zero =>
      intro hj
      obtain ⟨Φ, hΦPA, hΦapex, hΦbot, hΦleft, hΦouter, hΦimg⟩ :=
        exists_isPiecewiseAffineOn_stdConeSector (humono 0 hj) (fun k => w k 0)
          (fun k => w k (0 + 1)) hσ0 hσN hσmono (by rw [hw0 0, hw0 (0 + 1)])
      have hU : (⋃ i ≤ 0, stdConeSector (u i) (u (i + 1))) = stdConeSector (u 0) (u (0 + 1)) := by
        ext z
        simp only [mem_iUnion, exists_prop]
        constructor
        · rintro ⟨i, hi, hz⟩
          have hi0 : i = 0 := by omega
          subst hi0
          exact hz
        · intro hz
          exact ⟨0, le_rfl, hz⟩
      refine ⟨Φ, ?_, ?_, hΦbot, hΦleft, ?_, ?_⟩
      · rw [hU]
        exact hΦPA
      · exact hΦapex
      · intro i hi r hr
        have hi0 : i = 0 := by omega
        subst hi0
        exact hΦouter r hr
      · rw [hU]
        intro z hz
        obtain ⟨k, hk, h1, h2, hmem⟩ := hΦimg z hz
        exact ⟨k, hk, 0, le_rfl, h1, h2, hz, hmem⟩
    | succ j ih =>
      intro hj
      obtain ⟨Ψ, hPA, hapex, hray0, hray, houterj, himgj⟩ := ih (by omega)
      obtain ⟨Φ, hΦPA, hΦapex, hΦbot, hΦleft, hΦouter, hΦimg⟩ :=
        exists_isPiecewiseAffineOn_stdConeSector (humono (j + 1) hj) (fun k => w k (j + 1))
          (fun k => w k (j + 1 + 1)) hσ0 hσN hσmono (by rw [hw0 (j + 1), hw0 (j + 1 + 1)])
      have hUsucc : (⋃ i ≤ j + 1, stdConeSector (u i) (u (i + 1))) =
          (⋃ i ≤ j, stdConeSector (u i) (u (i + 1))) ∪
            stdConeSector (u (j + 1)) (u (j + 1 + 1)) := by
        ext z
        simp only [mem_iUnion, mem_union, exists_prop]
        constructor
        · rintro ⟨i, hi, hz⟩
          rcases Nat.lt_or_ge i (j + 1) with h | h
          · exact Or.inl ⟨i, by omega, hz⟩
          · have hij : i = j + 1 := by omega
            subst hij
            exact Or.inr hz
        · rintro (⟨i, hi, hz⟩ | hz)
          · exact ⟨i, by omega, hz⟩
          · exact ⟨j + 1, le_rfl, hz⟩
      have hcompat : EqOn Ψ Φ ((⋃ i ≤ j, stdConeSector (u i) (u (i + 1))) ∩
          stdConeSector (u (j + 1)) (u (j + 1 + 1))) := by
        rintro z ⟨hz1, hz2⟩
        simp only [mem_iUnion, exists_prop] at hz1
        obtain ⟨i, hi, hzi⟩ := hz1
        have hiu : u (i + 1) ≤ u (j + 1) := huchain (j + 1) (by omega) (i + 1) (by omega)
        have hzray := eq_smul_of_mem_inter hiu hzi hz2
        have hzst : z ∈ stdCone := stdConeSector_subset_stdCone _ _ hz2
        have ht01 : z.1 + z.2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hzst.1, hzst.2.1], hzst.2.2⟩
        obtain ⟨k, hk, hkt⟩ := exists_mem_Icc_of_subdivision hσ0 hσN ht01
        have hΨz : Ψ z = Ψ ((z.1 + z.2) * (1 - u (j + 1)), (z.1 + z.2) * u (j + 1)) :=
          congrArg Ψ hzray
        have hΦz : Φ z = Φ ((z.1 + z.2) * (1 - u (j + 1)), (z.1 + z.2) * u (j + 1)) :=
          congrArg Φ hzray
        rw [hΨz, hΦz, hray k hk _ hkt]
        exact (hΦbot k hk _ hkt).symm
      have hΦval : ∀ z ∈ stdConeSector (u (j + 1)) (u (j + 1 + 1)),
          (⋃ i ≤ j, stdConeSector (u i) (u (i + 1))).piecewise Ψ Φ z = Φ z := by
        intro z hz
        by_cases hmem : z ∈ ⋃ i ≤ j, stdConeSector (u i) (u (i + 1))
        · rw [piecewise_eq_of_mem _ _ _ hmem]
          exact hcompat ⟨hmem, hz⟩
        · exact piecewise_eq_of_notMem _ _ _ hmem
      refine ⟨(⋃ i ≤ j, stdConeSector (u i) (u (i + 1))).piecewise Ψ Φ, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hUsucc]
        exact hPA.piecewise_of_isClosed hΦPA (hUclosed j)
          (isHPolytope_stdConeSector _ _).isClosed hcompat
      · have h00 : ((0, 0) : ℝ × ℝ) ∈ ⋃ i ≤ j, stdConeSector (u i) (u (i + 1)) := by
          simp only [mem_iUnion, exists_prop]
          exact ⟨0, Nat.zero_le _, le_rfl, le_rfl, by norm_num, by simp, by simp⟩
        rw [piecewise_eq_of_mem _ _ _ h00]
        exact hapex
      · intro k hk t ht
        have hmem0 : ((t * (1 - u 0), t * u 0) : ℝ × ℝ) ∈
            ⋃ i ≤ j, stdConeSector (u i) (u (i + 1)) := by
          simp only [mem_iUnion, exists_prop]
          exact ⟨0, Nat.zero_le _, mem_stdConeSector_smul_left (humono 0 (by omega)).le
            (hunn 0 (by omega)) (hule 1 (by omega)) (hσ01 k hk t ht)⟩
        rw [piecewise_eq_of_mem _ _ _ hmem0]
        exact hray0 k hk t ht
      · intro k hk t ht
        have hmem : ((t * (1 - u (j + 1 + 1)), t * u (j + 1 + 1)) : ℝ × ℝ) ∈
            stdConeSector (u (j + 1)) (u (j + 1 + 1)) :=
          mem_stdConeSector_smul_right (humono (j + 1) hj).le (hunn (j + 1) (by omega))
            (hule (j + 1 + 1) (by omega)) (hσ01 k hk t ht)
        rw [hΦval _ hmem]
        exact hΦleft k hk t ht
      · intro i hi r hr
        rcases Nat.lt_or_ge i (j + 1) with hij | hij
        · have hmem : ((1 - r, r) : ℝ × ℝ) ∈ ⋃ i' ≤ j, stdConeSector (u i') (u (i' + 1)) := by
            simp only [mem_iUnion, exists_prop]
            exact ⟨i, by omega, hmemOuter i (by omega) r hr⟩
          rw [piecewise_eq_of_mem _ _ _ hmem]
          exact houterj i (by omega) r hr
        · have hi1 : i = j + 1 := by omega
          subst hi1
          rw [hΦval _ (hmemOuter (j + 1) hj r hr)]
          exact hΦouter r hr
      · intro z hz
        rw [hUsucc] at hz
        rcases hz with hz | hz
        · obtain ⟨k, hk, i, hi, h1, h2, hsec, hmem⟩ := himgj z hz
          refine ⟨k, hk, i, by omega, h1, h2, hsec, ?_⟩
          rwa [piecewise_eq_of_mem _ _ _ hz]
        · obtain ⟨k, hk, h1, h2, hmem⟩ := hΦimg z hz
          refine ⟨k, hk, j + 1, le_rfl, h1, h2, hz, ?_⟩
          rwa [hΦval _ hz]
  obtain ⟨Ψ, hPA, hapex, hray0, hray, houter, himg⟩ := key M le_rfl
  rw [stdConeSector_union hu0 huM] at hPA himg
  exact ⟨Ψ, hPA, hapex, hray0, hray, houter, himg⟩

theorem exists_isPiecewiseAffineOn_stdCone_fan_mapsTo {M N : ℕ} {u σ : ℕ → ℝ}
    {L : Geometry.SimplicialComplex ℝ F} (w : ℕ → ℕ → F)
    (hu0 : u 0 = 0) (huM : u (M + 1) = 1) (humono : ∀ j ≤ M, u j < u (j + 1))
    (hσ0 : σ 0 = 0) (hσN : σ (N + 1) = 1) (hσmono : ∀ k ≤ N, σ k < σ (k + 1))
    (hw0 : ∀ j, w 0 j = w 0 0)
    (hcell : ∀ k ≤ N, ∀ j ≤ M, ∃ s ∈ L.faces,
      ({w k j, w k (j + 1), w (k + 1) j, w (k + 1) (j + 1)} : Set F) ⊆
        convexHull ℝ (s : Set F)) :
    ∃ Ψ : ℝ × ℝ → F, IsPiecewiseAffineOn Ψ stdCone ∧ MapsTo Ψ stdCone L.space ∧
      Ψ (0, 0) = w 0 0 ∧
      ∀ j ≤ M, ∀ r ∈ Icc (u j) (u (j + 1)),
        Ψ (1 - r, r) =
          AffineMap.lineMap (w (N + 1) j) (w (N + 1) (j + 1)) ((r - u j) / (u (j + 1) - u j)) := by
  obtain ⟨Ψ, hPA, hapex, -, -, houter, himg⟩ :=
    exists_isPiecewiseAffineOn_stdCone_fan w hu0 huM humono hσ0 hσN hσmono hw0
  refine ⟨Ψ, hPA, ?_, hapex, houter⟩
  intro z hz
  obtain ⟨k, hk, j, hj, -, -, -, hmem⟩ := himg z hz
  obtain ⟨s, hs, hsub⟩ := hcell k hk j hj
  exact L.mem_space_iff.mpr ⟨s, hs, convexHull_min hsub (convex_convexHull ℝ _) hmem⟩

theorem exists_pos_forall_exists_isPiecewiseAffineOn_stdCone_dist_le
    (f : ℝ × ℝ → F) (hf : ContinuousOn f stdCone) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (M : ℕ) (u : ℕ → ℝ) (g : ℕ → F), u 0 = 0 → u (M + 1) = 1 →
      (∀ j ≤ M, u j < u (j + 1)) → (∀ j ≤ M, u (j + 1) - u j < δ) →
      (∀ j ≤ M + 1, dist (g j) (f (1 - u j, u j)) ≤ ε) →
      ∃ Ψ : ℝ × ℝ → F, IsPiecewiseAffineOn Ψ stdCone ∧
        (∀ j ≤ M, ∀ r ∈ Icc (u j) (u (j + 1)),
          Ψ (1 - r, r) = AffineMap.lineMap (g j) (g (j + 1)) ((r - u j) / (u (j + 1) - u j))) ∧
        ∀ z ∈ stdCone, dist (Ψ z) (f z) ≤ 2 * ε := by
  classical
  have hcompact : IsCompact stdCone := by
    rw [← stdConeLayer_zero_one]
    exact (isHPolytope_stdConeLayer le_rfl).isCompact
  obtain ⟨δ₀, hδ₀, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    (hcompact.uniformContinuousOn_of_continuous hf) ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ₀ / 4 by linarith)
  refine ⟨δ₀ / 2, by linarith, ?_⟩
  intro M u g hu0 huM humono humesh hgclose
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have huchain := le_of_chain (fun j hj => (humono j hj).le)
  have hunn : ∀ j ≤ M + 1, 0 ≤ u j := by
    intro j hj
    have h := huchain j hj 0 (Nat.zero_le _)
    rwa [hu0] at h
  have hule : ∀ j ≤ M + 1, u j ≤ 1 := by
    intro j hj
    have h := huchain (M + 1) le_rfl j hj
    rwa [huM] at h
  set σ : ℕ → ℝ := fun k => (k : ℝ) / ((N : ℝ) + 1) with hσdef
  have hσ0 : σ 0 = 0 := by
    simp [hσdef]
  have hσN : σ (N + 1) = 1 := by
    simp only [hσdef]
    push_cast
    field_simp
  have hmesh : ∀ k : ℕ, σ (k + 1) - σ k = 1 / ((N : ℝ) + 1) := by
    intro k
    simp only [hσdef]
    push_cast
    rw [← sub_div]
    congr 1
    ring
  have hσmono : ∀ k ≤ N, σ k < σ (k + 1) := by
    intro k _
    have h := hmesh k
    have h2 : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
    linarith
  have hσ01 : ∀ a ≤ N + 1, σ a ∈ Icc (0 : ℝ) 1 := by
    intro a ha
    refine ⟨by positivity, ?_⟩
    simp only [hσdef]
    rw [div_le_one hNpos]
    have : (a : ℝ) ≤ ((N : ℝ) + 1) := by
      have := Nat.cast_le (α := ℝ) |>.mpr ha
      push_cast at this
      linarith
    linarith
  set w : ℕ → ℕ → F := fun k j => if k ≤ N then f (σ k * (1 - u j), σ k * u j) else g j with hwdef
  have hwle : ∀ k ≤ N, ∀ j, w k j = f (σ k * (1 - u j), σ k * u j) := by
    intro k hk j
    simp only [hwdef]
    rw [ite_eq_left hk]
  have hwtop : ∀ j, w (N + 1) j = g j := by
    intro j
    simp only [hwdef]
    rw [ite_eq_right (by omega)]
  have hw0 : ∀ j, w 0 j = w 0 0 := by
    intro j
    rw [hwle 0 (Nat.zero_le N) j, hwle 0 (Nat.zero_le N) 0, hσ0]
    norm_num
  obtain ⟨Ψ, hPA, hapex, -, -, houter, himg⟩ :=
    exists_isPiecewiseAffineOn_stdCone_fan w hu0 huM humono hσ0 hσN hσmono hw0
  refine ⟨Ψ, hPA, ?_, ?_⟩
  · intro j hj r hr
    rw [houter j hj r hr, hwtop j, hwtop (j + 1)]
  · intro z hz
    obtain ⟨k, hk, j, hj, h1, h2, hsec, hmem⟩ := himg z hz
    have hcorner : ∀ a b : ℕ, a ≤ N + 1 → b ≤ M + 1 → σ a ∈ Icc (σ k) (σ (k + 1)) →
        u b ∈ Icc (u j) (u (j + 1)) → dist (w a b) (f z) ≤ 2 * ε := by
      intro a b ha hb hσa hub
      have hp : ((σ a * (1 - u b), σ a * u b) : ℝ × ℝ) ∈ stdCone :=
        stdConeSector_subset_stdCone _ _
          (mem_stdConeSector_smul_left le_rfl (hunn b hb) (hule b hb) (hσ01 a ha))
      have hdcell := dist_cellCorner_le hsec h1 h2 hσa hub (hunn j (by omega))
        (hule (j + 1) (by omega))
      have hdlt : dist ((σ a * (1 - u b), σ a * u b) : ℝ × ℝ) z < δ₀ := by
        have e1 := hmesh k
        have e2 := humesh j hj
        have e3 : 1 / ((N : ℝ) + 1) < δ₀ / 4 := hN
        linarith
      have hfd : dist (f (σ a * (1 - u b), σ a * u b)) (f z) < ε := hunif _ hp _ hz hdlt
      have hwd : dist (w a b) (f (σ a * (1 - u b), σ a * u b)) ≤ ε := by
        by_cases hc : a ≤ N
        · rw [hwle a hc b, dist_self]
          exact hε.le
        · have haN : a = N + 1 := by omega
          subst haN
          rw [hwtop b, hσN, one_mul, one_mul]
          exact hgclose b hb
      calc dist (w a b) (f z)
          ≤ dist (w a b) (f (σ a * (1 - u b), σ a * u b)) +
            dist (f (σ a * (1 - u b), σ a * u b)) (f z) := dist_triangle _ _ _
        _ ≤ 2 * ε := by linarith
    have hball : ({w k j, w k (j + 1), w (k + 1) j, w (k + 1) (j + 1)} : Set F) ⊆
        Metric.closedBall (f z) (2 * ε) := by
      intro x hx
      have hσk : σ k ∈ Icc (σ k) (σ (k + 1)) := ⟨le_rfl, (hσmono k hk).le⟩
      have hσk1 : σ (k + 1) ∈ Icc (σ k) (σ (k + 1)) := ⟨(hσmono k hk).le, le_rfl⟩
      have huj : u j ∈ Icc (u j) (u (j + 1)) := ⟨le_rfl, (humono j hj).le⟩
      have huj1 : u (j + 1) ∈ Icc (u j) (u (j + 1)) := ⟨(humono j hj).le, le_rfl⟩
      simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hcorner k j (by omega) (by omega) hσk huj
      · exact hcorner k (j + 1) (by omega) (by omega) hσk huj1
      · exact hcorner (k + 1) j (by omega) (by omega) hσk1 huj
      · exact hcorner (k + 1) (j + 1) (by omega) (by omega) hσk1 huj1
    exact convexHull_min hball (convex_closedBall (f z) (2 * ε)) hmem

end DifferentialGeometry.Topology.PiecewiseLinear

end ConeFan

section ConeFanCarrier

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_isPiecewiseAffineOn_stdCone_fan_carrierFace {M N : ℕ} {u σ : ℕ → ℝ}
    {L : Geometry.SimplicialComplex ℝ F} (f : ℝ × ℝ → F) (w : ℕ → ℕ → F)
    (hu0 : u 0 = 0) (huM : u (M + 1) = 1) (humono : ∀ j ≤ M, u j < u (j + 1))
    (hσ0 : σ 0 = 0) (hσN : σ (N + 1) = 1) (hσmono : ∀ k ≤ N, σ k < σ (k + 1))
    (hw0 : ∀ j, w 0 j = w 0 0)
    (hstar : ∀ k ≤ N, ∀ j ≤ M, ∀ z ∈ stdCone, σ k ≤ z.1 + z.2 → z.1 + z.2 ≤ σ (k + 1) →
      z ∈ stdConeSector (u j) (u (j + 1)) →
      f z ∈ openStar L (w k j) ∧ f z ∈ openStar L (w k (j + 1)) ∧
        f z ∈ openStar L (w (k + 1) j) ∧ f z ∈ openStar L (w (k + 1) (j + 1))) :
    ∃ Ψ : ℝ × ℝ → F, IsPiecewiseAffineOn Ψ stdCone ∧ Ψ (0, 0) = w 0 0 ∧
      (∀ k ≤ N, ∀ t ∈ Icc (σ k) (σ (k + 1)),
        Ψ (t * (1 - u 0), t * u 0) =
          AffineMap.lineMap (w k 0) (w (k + 1) 0) ((t - σ k) / (σ (k + 1) - σ k))) ∧
      (∀ k ≤ N, ∀ t ∈ Icc (σ k) (σ (k + 1)),
        Ψ (t * (1 - u (M + 1)), t * u (M + 1)) =
          AffineMap.lineMap (w k (M + 1)) (w (k + 1) (M + 1))
            ((t - σ k) / (σ (k + 1) - σ k))) ∧
      (∀ j ≤ M, ∀ r ∈ Icc (u j) (u (j + 1)),
        Ψ (1 - r, r) =
          AffineMap.lineMap (w (N + 1) j) (w (N + 1) (j + 1)) ((r - u j) / (u (j + 1) - u j))) ∧
      (∀ z ∈ stdCone, Ψ z ∈ convexHull ℝ (carrierFace L (f z))) ∧
      MapsTo Ψ stdCone L.space := by
  obtain ⟨Ψ, hPA, hapex, hray₁, hray₂, houter, himg⟩ :=
    exists_isPiecewiseAffineOn_stdCone_fan w hu0 huM humono hσ0 hσN hσmono hw0
  have hcarrier : ∀ z ∈ stdCone, Ψ z ∈ convexHull ℝ (carrierFace L (f z)) := by
    intro z hz
    obtain ⟨k, hk, j, hj, h1, h2, hsec, hmem⟩ := himg z hz
    obtain ⟨s₁, s₂, s₃, s₄⟩ := hstar k hk j hj z hz h1 h2 hsec
    refine convexHull_min ?_ (convex_convexHull ℝ _) hmem
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact subset_convexHull ℝ _ (mem_carrierFace_of_mem_openStar L s₁)
    · exact subset_convexHull ℝ _ (mem_carrierFace_of_mem_openStar L s₂)
    · exact subset_convexHull ℝ _ (mem_carrierFace_of_mem_openStar L s₃)
    · exact subset_convexHull ℝ _ (mem_carrierFace_of_mem_openStar L s₄)
  refine ⟨Ψ, hPA, hapex, hray₁, hray₂, houter, hcarrier, ?_⟩
  intro z hz
  obtain ⟨k, hk, j, hj, h1, h2, hsec, -⟩ := himg z hz
  obtain ⟨s₁, -, -, -⟩ := hstar k hk j hj z hz h1 h2 hsec
  exact L.mem_space_iff.mpr ⟨carrierFace L (f z), carrierFace_mem s₁.1, hcarrier z hz⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end ConeFanCarrier

section DiskRelBoundary

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_pos_forall_exists_isPiecewiseAffineOn_stdCone_eqOn_boundary
    (f : ℝ × ℝ → F) (hf : ContinuousOn f stdCone) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (M N : ℕ) (u σ : ℕ → ℝ) (gHyp gLeg₁ gLeg₂ : ℕ → F),
      u 0 = 0 → u (M + 1) = 1 → (∀ j ≤ M, u j < u (j + 1)) → (∀ j ≤ M, u (j + 1) - u j < δ) →
      σ 0 = 0 → σ (N + 1) = 1 → (∀ k ≤ N, σ k < σ (k + 1)) → (∀ k ≤ N, σ (k + 1) - σ k < δ) →
      (∀ j ≤ M + 1, dist (gHyp j) (f (1 - u j, u j)) ≤ ε) →
      (∀ k ≤ N + 1, dist (gLeg₁ k) (f (σ k, 0)) ≤ ε) →
      (∀ k ≤ N + 1, dist (gLeg₂ k) (f (0, σ k)) ≤ ε) →
      gLeg₁ 0 = gLeg₂ 0 → gHyp 0 = gLeg₁ (N + 1) → gHyp (M + 1) = gLeg₂ (N + 1) →
      ∃ Ψ : ℝ × ℝ → F, IsPiecewiseAffineOn Ψ stdCone ∧
        (∀ k ≤ N, ∀ t ∈ Icc (σ k) (σ (k + 1)),
          Ψ (t, 0) =
            AffineMap.lineMap (gLeg₁ k) (gLeg₁ (k + 1)) ((t - σ k) / (σ (k + 1) - σ k))) ∧
        (∀ k ≤ N, ∀ t ∈ Icc (σ k) (σ (k + 1)),
          Ψ (0, t) =
            AffineMap.lineMap (gLeg₂ k) (gLeg₂ (k + 1)) ((t - σ k) / (σ (k + 1) - σ k))) ∧
        (∀ j ≤ M, ∀ r ∈ Icc (u j) (u (j + 1)),
          Ψ (1 - r, r) =
            AffineMap.lineMap (gHyp j) (gHyp (j + 1)) ((r - u j) / (u (j + 1) - u j))) ∧
        ∀ z ∈ stdCone, dist (Ψ z) (f z) ≤ 2 * ε := by
  classical
  have hcompact : IsCompact stdCone := by
    rw [← stdConeLayer_zero_one]
    exact (isHPolytope_stdConeLayer le_rfl).isCompact
  obtain ⟨δ₀, hδ₀, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    (hcompact.uniformContinuousOn_of_continuous hf) ε hε
  refine ⟨δ₀ / 4, by linarith, ?_⟩
  intro M N u σ gHyp gLeg₁ gLeg₂ hu0 huM humono humesh hσ0 hσN hσmono hσmesh hclH hcl₁ hcl₂
    hcorner₀ hcorner₁ hcorner₂
  have huchain := le_of_chain (fun j hj => (humono j hj).le)
  have hσchain := le_of_chain (fun k hk => (hσmono k hk).le)
  have hunn : ∀ j ≤ M + 1, 0 ≤ u j := by
    intro j hj
    have h := huchain j hj 0 (Nat.zero_le _)
    rwa [hu0] at h
  have hule : ∀ j ≤ M + 1, u j ≤ 1 := by
    intro j hj
    have h := huchain (M + 1) le_rfl j hj
    rwa [huM] at h
  have hσnn : ∀ k ≤ N + 1, 0 ≤ σ k := by
    intro k hk
    have h := hσchain k hk 0 (Nat.zero_le _)
    rwa [hσ0] at h
  have hσle : ∀ k ≤ N + 1, σ k ≤ 1 := by
    intro k hk
    have h := hσchain (N + 1) le_rfl k hk
    rwa [hσN] at h
  set w : ℕ → ℕ → F := fun k j =>
    if k = 0 then gLeg₁ 0
    else if k = N + 1 then gHyp j
    else if j = 0 then gLeg₁ k
    else if j = M + 1 then gLeg₂ k
    else f (σ k * (1 - u j), σ k * u j) with hwdef
  have hw0 : ∀ j, w 0 j = w 0 0 := by
    intro j
    simp only [hwdef, ite_eq_left rfl]
  have hwhyp : ∀ j, w (N + 1) j = gHyp j := by
    intro j
    simp only [hwdef]
    rw [ite_eq_right (by omega)]
    simp
  have hwleg₁ : ∀ k ≤ N + 1, w k 0 = gLeg₁ k := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp only [hwdef, ite_eq_left rfl]
    · rcases eq_or_lt_of_le hk with rfl | hlt
      · rw [hwhyp 0, hcorner₁]
      · simp only [hwdef]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        simp
  have hwleg₂ : ∀ k ≤ N + 1, w k (M + 1) = gLeg₂ k := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp only [hwdef, ite_eq_left rfl]
      exact hcorner₀
    · rcases eq_or_lt_of_le hk with rfl | hlt
      · rw [hwhyp (M + 1), hcorner₂]
      · simp only [hwdef]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        simp
  have hwclose : ∀ a ≤ N + 1, ∀ b ≤ M + 1,
      dist (w a b) (f (σ a * (1 - u b), σ a * u b)) ≤ ε := by
    intro a ha b hb
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · have hpt : ((σ 0 * (1 - u b), σ 0 * u b) : ℝ × ℝ) = (σ 0, 0) := by
        rw [hσ0]
        norm_num
      rw [hpt]
      simp only [hwdef, ite_eq_left rfl]
      exact hcl₁ 0 (by omega)
    · rcases eq_or_lt_of_le ha with rfl | hlt
      · have hpt : ((σ (N + 1) * (1 - u b), σ (N + 1) * u b) : ℝ × ℝ) = (1 - u b, u b) := by
          rw [hσN]
          norm_num
        rw [hpt, hwhyp b]
        exact hclH b hb
      · rcases Nat.eq_zero_or_pos b with rfl | hbpos
        · have hpt : ((σ a * (1 - u 0), σ a * u 0) : ℝ × ℝ) = (σ a, 0) := by
            rw [hu0]
            norm_num
          rw [hpt, hwleg₁ a ha]
          exact hcl₁ a ha
        · rcases eq_or_lt_of_le hb with rfl | hblt
          · have hpt : ((σ a * (1 - u (M + 1)), σ a * u (M + 1)) : ℝ × ℝ) = (0, σ a) := by
              rw [huM]
              norm_num
            rw [hpt, hwleg₂ a ha]
            exact hcl₂ a ha
          · have hval : w a b = f (σ a * (1 - u b), σ a * u b) := by
              simp only [hwdef]
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
            rw [hval, dist_self]
            exact hε.le
  obtain ⟨Ψ, hPA, -, hray₁, hray₂, houter, himg⟩ :=
    exists_isPiecewiseAffineOn_stdCone_fan w hu0 huM humono hσ0 hσN hσmono hw0
  refine ⟨Ψ, hPA, ?_, ?_, ?_, ?_⟩
  · intro k hk t ht
    have hpt : ((t * (1 - u 0), t * u 0) : ℝ × ℝ) = (t, 0) := by
      rw [hu0]
      norm_num
    rw [← hpt, hray₁ k hk t ht, hwleg₁ k (by omega), hwleg₁ (k + 1) (by omega)]
  · intro k hk t ht
    have hpt : ((t * (1 - u (M + 1)), t * u (M + 1)) : ℝ × ℝ) = (0, t) := by
      rw [huM]
      norm_num
    rw [← hpt, hray₂ k hk t ht, hwleg₂ k (by omega), hwleg₂ (k + 1) (by omega)]
  · intro j hj r hr
    rw [houter j hj r hr, hwhyp j, hwhyp (j + 1)]
  · intro z hz
    obtain ⟨k, hk, j, hj, h1, h2, hsec, hmem⟩ := himg z hz
    have hcorner : ∀ a b : ℕ, a ≤ N + 1 → b ≤ M + 1 → σ a ∈ Icc (σ k) (σ (k + 1)) →
        u b ∈ Icc (u j) (u (j + 1)) → dist (w a b) (f z) ≤ 2 * ε := by
      intro a b ha hb hσa hub
      have hp : ((σ a * (1 - u b), σ a * u b) : ℝ × ℝ) ∈ stdCone :=
        stdConeSector_subset_stdCone _ _
          (mem_stdConeSector_smul_left le_rfl (hunn b hb) (hule b hb) ⟨hσnn a ha, hσle a ha⟩)
      have hdcell := dist_cellCorner_le hsec h1 h2 hσa hub (hunn j (by omega))
        (hule (j + 1) (by omega))
      have hdlt : dist ((σ a * (1 - u b), σ a * u b) : ℝ × ℝ) z < δ₀ := by
        have e1 := hσmesh k hk
        have e2 := humesh j hj
        linarith
      have hfd : dist (f (σ a * (1 - u b), σ a * u b)) (f z) < ε := hunif _ hp _ hz hdlt
      calc dist (w a b) (f z)
          ≤ dist (w a b) (f (σ a * (1 - u b), σ a * u b)) +
            dist (f (σ a * (1 - u b), σ a * u b)) (f z) := dist_triangle _ _ _
        _ ≤ 2 * ε := by linarith [hwclose a ha b hb]
    have hball : ({w k j, w k (j + 1), w (k + 1) j, w (k + 1) (j + 1)} : Set F) ⊆
        Metric.closedBall (f z) (2 * ε) := by
      intro x hx
      have hσk : σ k ∈ Icc (σ k) (σ (k + 1)) := ⟨le_rfl, (hσmono k hk).le⟩
      have hσk1 : σ (k + 1) ∈ Icc (σ k) (σ (k + 1)) := ⟨(hσmono k hk).le, le_rfl⟩
      have huj : u j ∈ Icc (u j) (u (j + 1)) := ⟨le_rfl, (humono j hj).le⟩
      have huj1 : u (j + 1) ∈ Icc (u j) (u (j + 1)) := ⟨(humono j hj).le, le_rfl⟩
      simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hcorner k j (by omega) (by omega) hσk huj
      · exact hcorner k (j + 1) (by omega) (by omega) hσk huj1
      · exact hcorner (k + 1) j (by omega) (by omega) hσk1 huj
      · exact hcorner (k + 1) (j + 1) (by omega) (by omega) hσk1 huj1
    exact convexHull_min hball (convex_closedBall (f z) (2 * ε)) hmem

end DifferentialGeometry.Topology.PiecewiseLinear

end DiskRelBoundary

section TriangleRelBoundary

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem isHPolytope_stdCone : IsHPolytope stdCone := by
  rw [← stdConeLayer_zero_one]
  exact isHPolytope_stdConeLayer le_rfl

theorem triangleAffineMap_apply_bottom (v : Fin 3 → E) (t : ℝ) :
    triangleAffineMap v (t, 0) = AffineMap.lineMap (v 0) (v 2) t := by
  rw [triangleAffineMap_apply, AffineMap.lineMap_apply_module]
  module

theorem triangleAffineMap_apply_left (v : Fin 3 → E) (t : ℝ) :
    triangleAffineMap v (0, t) = AffineMap.lineMap (v 0) (v 1) t := by
  rw [triangleAffineMap_apply, AffineMap.lineMap_apply_module]
  module

theorem triangleAffineMap_apply_hypotenuse (v : Fin 3 → E) (r : ℝ) :
    triangleAffineMap v (1 - r, r) = AffineMap.lineMap (v 2) (v 1) r := by
  rw [triangleAffineMap_apply, AffineMap.lineMap_apply_module]
  module

theorem bijOn_triangleAffineMap {v : Fin 3 → E} (hv : AffineIndependent ℝ v) :
    BijOn (triangleAffineMap v) stdCone (convexHull ℝ (range v)) := by
  have himage : triangleAffineMap v '' stdCone = convexHull ℝ (range v) :=
    triangleAffineMap_image v
  exact ⟨fun z hz => himage ▸ mem_image_of_mem _ hz,
    (triangleAffineMap_injective hv).injOn, fun x hx => himage ▸ hx⟩

variable [FiniteDimensional ℝ E]

theorem exists_pos_forall_exists_isPiecewiseAffineOn_triangle_eqOn_boundary
    {v : Fin 3 → E} (hv : AffineIndependent ℝ v) (f : E → F)
    (hf : ContinuousOn f (convexHull ℝ (range v))) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (M N : ℕ) (u σ : ℕ → ℝ) (gHyp gLeg₁ gLeg₂ : ℕ → F),
      u 0 = 0 → u (M + 1) = 1 → (∀ j ≤ M, u j < u (j + 1)) → (∀ j ≤ M, u (j + 1) - u j < δ) →
      σ 0 = 0 → σ (N + 1) = 1 → (∀ k ≤ N, σ k < σ (k + 1)) → (∀ k ≤ N, σ (k + 1) - σ k < δ) →
      (∀ j ≤ M + 1, dist (gHyp j) (f (AffineMap.lineMap (v 2) (v 1) (u j))) ≤ ε) →
      (∀ k ≤ N + 1, dist (gLeg₁ k) (f (AffineMap.lineMap (v 0) (v 2) (σ k))) ≤ ε) →
      (∀ k ≤ N + 1, dist (gLeg₂ k) (f (AffineMap.lineMap (v 0) (v 1) (σ k))) ≤ ε) →
      gLeg₁ 0 = gLeg₂ 0 → gHyp 0 = gLeg₁ (N + 1) → gHyp (M + 1) = gLeg₂ (N + 1) →
      ∃ Ψ : E → F, IsPiecewiseAffineOn Ψ (convexHull ℝ (range v)) ∧
        (∀ k ≤ N, ∀ t ∈ Icc (σ k) (σ (k + 1)),
          Ψ (AffineMap.lineMap (v 0) (v 2) t) =
            AffineMap.lineMap (gLeg₁ k) (gLeg₁ (k + 1)) ((t - σ k) / (σ (k + 1) - σ k))) ∧
        (∀ k ≤ N, ∀ t ∈ Icc (σ k) (σ (k + 1)),
          Ψ (AffineMap.lineMap (v 0) (v 1) t) =
            AffineMap.lineMap (gLeg₂ k) (gLeg₂ (k + 1)) ((t - σ k) / (σ (k + 1) - σ k))) ∧
        (∀ j ≤ M, ∀ r ∈ Icc (u j) (u (j + 1)),
          Ψ (AffineMap.lineMap (v 2) (v 1) r) =
            AffineMap.lineMap (gHyp j) (gHyp (j + 1)) ((r - u j) / (u (j + 1) - u j))) ∧
        ∀ x ∈ convexHull ℝ (range v), dist (Ψ x) (f x) ≤ 2 * ε := by
  classical
  have himage : triangleAffineMap v '' stdCone = convexHull ℝ (range v) :=
    triangleAffineMap_image v
  have hbij := bijOn_triangleAffineMap hv
  have hpl : IsPLHomeomorphOn (triangleAffineMap v) stdCone (convexHull ℝ (range v)) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_stdCone.isPolyhedron
      (isPiecewiseAffineOn_of_affine_of_isHPolytope (triangleAffineMap v) isHPolytope_stdCone)
      hbij
  have hfA : ContinuousOn (f ∘ triangleAffineMap v) stdCone :=
    hf.comp (triangleAffineMap v).continuous_of_finiteDimensional.continuousOn hbij.mapsTo
  obtain ⟨δ, hδ, hmain⟩ :=
    exists_pos_forall_exists_isPiecewiseAffineOn_stdCone_eqOn_boundary
      (f ∘ triangleAffineMap v) hfA hε
  refine ⟨δ, hδ, ?_⟩
  intro M N u σ gHyp gLeg₁ gLeg₂ hu0 huM humono humesh hσ0 hσN hσmono hσmesh hclH hcl₁ hcl₂
    hc₀ hc₁ hc₂
  have hσchain := le_of_chain (fun k hk => (hσmono k hk).le)
  have hσ01 : ∀ k ≤ N, ∀ t ∈ Icc (σ k) (σ (k + 1)), t ∈ Icc (0 : ℝ) 1 := by
    intro k hk t ht
    have h1 := hσchain k (by omega) 0 (Nat.zero_le _)
    have h2 := hσchain (N + 1) le_rfl (k + 1) (by omega)
    rw [hσ0] at h1
    rw [hσN] at h2
    exact ⟨le_trans h1 ht.1, le_trans ht.2 h2⟩
  obtain ⟨Ψ, hPA, hleg₁, hleg₂, hhyp, hdist⟩ :=
    hmain M N u σ gHyp gLeg₁ gLeg₂ hu0 huM humono humesh hσ0 hσN hσmono hσmesh
      (by
        intro j hj
        simp only [Function.comp_apply, triangleAffineMap_apply_hypotenuse]
        exact hclH j hj)
      (by
        intro k hk
        simp only [Function.comp_apply, triangleAffineMap_apply_bottom]
        exact hcl₁ k hk)
      (by
        intro k hk
        simp only [Function.comp_apply, triangleAffineMap_apply_left]
        exact hcl₂ k hk)
      hc₀ hc₁ hc₂
  have hinv : ∀ z ∈ stdCone, Function.invFunOn (triangleAffineMap v) stdCone
      (triangleAffineMap v z) = z :=
    fun z hz => hbij.invOn_invFunOn.1 hz
  refine ⟨Ψ ∘ Function.invFunOn (triangleAffineMap v) stdCone, ?_, ?_, ?_, ?_, ?_⟩
  · have hsub : convexHull ℝ (range v) ⊆
        Function.invFunOn (triangleAffineMap v) stdCone ⁻¹' stdCone :=
      fun x hx => hbij.surjOn.mapsTo_invFunOn hx
    have hcomp := hPA.comp hpl.2.2
    rwa [inter_eq_self_of_subset_left hsub] at hcomp
  · intro k hk t ht
    have hmem : ((t, 0) : ℝ × ℝ) ∈ stdCone :=
      ⟨(hσ01 k hk t ht).1, le_rfl, by simpa using (hσ01 k hk t ht).2⟩
    rw [← triangleAffineMap_apply_bottom, Function.comp_apply, hinv _ hmem]
    exact hleg₁ k hk t ht
  · intro k hk t ht
    have hmem : ((0, t) : ℝ × ℝ) ∈ stdCone :=
      ⟨le_rfl, (hσ01 k hk t ht).1, by simpa using (hσ01 k hk t ht).2⟩
    rw [← triangleAffineMap_apply_left, Function.comp_apply, hinv _ hmem]
    exact hleg₂ k hk t ht
  · intro j hj r hr
    have huchain := le_of_chain (fun i hi => (humono i hi).le)
    have h1 := huchain j (by omega) 0 (Nat.zero_le _)
    have h2 := huchain (M + 1) le_rfl (j + 1) (by omega)
    rw [hu0] at h1
    rw [huM] at h2
    have hmem : ((1 - r, r) : ℝ × ℝ) ∈ stdCone := by
      refine ⟨by linarith [hr.2, h2], by linarith [hr.1], by linarith⟩
    rw [← triangleAffineMap_apply_hypotenuse, Function.comp_apply, hinv _ hmem]
    exact hhyp j hj r hr
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := himage.symm.subset hx
    rw [Function.comp_apply, hinv _ hz]
    exact hdist z hz

end DifferentialGeometry.Topology.PiecewiseLinear

end TriangleRelBoundary

section ConeStarCover

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_pos_forall_exists_vertex_image_subset_openStar
    {L : Geometry.SimplicialComplex ℝ F} [Finite L.faces] {f : ℝ × ℝ → F}
    (hf : ContinuousOn f stdCone) (hmap : MapsTo f stdCone L.space) :
    ∃ d > 0, ∀ p ∈ stdCone, ∃ v : F, {v} ∈ L.faces ∧
      ∀ z ∈ stdCone, dist z p < d → f z ∈ openStar L v := by
  classical
  choose V hVopen hVeq using fun w : {w : F // {w} ∈ L.faces} =>
    continuousOn_iff'.mp hf (avoidingUnion L w.1)ᶜ (isClosed_avoidingUnion L w.1).isOpen_compl
  obtain ⟨d, hd, hdsub⟩ := lebesgue_number_lemma_of_metric isHPolytope_stdCone.isCompact hVopen
    (by
      intro x hx
      obtain ⟨w, hw, hxw⟩ := exists_vertex_mem_openStar L (hmap hx)
      refine mem_iUnion.mpr ⟨⟨w, hw⟩, ?_⟩
      have hx' : x ∈ f ⁻¹' (avoidingUnion L w)ᶜ ∩ stdCone := ⟨hxw.2, hx⟩
      rw [hVeq ⟨w, hw⟩] at hx'
      exact hx'.1)
  refine ⟨d, hd, ?_⟩
  intro p hp
  obtain ⟨⟨w, hw⟩, hball⟩ := hdsub p hp
  refine ⟨w, hw, ?_⟩
  intro z hz hzd
  refine ⟨hmap hz, ?_⟩
  have hzV : z ∈ V ⟨w, hw⟩ ∩ stdCone := ⟨hball (Metric.mem_ball.mpr hzd), hz⟩
  rw [← hVeq ⟨w, hw⟩] at hzV
  exact hzV.1

theorem eq_of_mem_openStar_of_vertex {L : Geometry.SimplicialComplex ℝ F} {v y : F}
    (hy : y ∈ L.vertices) (hv : y ∈ openStar L v) : v = y := by
  have hmem := mem_carrierFace_of_mem_openStar L hv
  rw [carrierFace_eq_singleton hy] at hmem
  exact Finset.mem_singleton.mp hmem

theorem exists_pos_forall_exists_isPiecewiseAffineOn_stdCone_mapsTo_of_vertex_boundary
    {L : Geometry.SimplicialComplex ℝ F} [Finite L.faces] {f : ℝ × ℝ → F}
    (hf : ContinuousOn f stdCone) (hmap : MapsTo f stdCone L.space) :
    ∃ δ > 0, ∀ (M N : ℕ) (u σ : ℕ → ℝ),
      u 0 = 0 → u (M + 1) = 1 → (∀ j ≤ M, u j < u (j + 1)) → (∀ j ≤ M, u (j + 1) - u j < δ) →
      σ 0 = 0 → σ (N + 1) = 1 → (∀ k ≤ N, σ k < σ (k + 1)) → (∀ k ≤ N, σ (k + 1) - σ k < δ) →
      (∀ j ≤ M + 1, f (1 - u j, u j) ∈ L.vertices) →
      (∀ k ≤ N + 1, f (σ k, 0) ∈ L.vertices) →
      (∀ k ≤ N + 1, f (0, σ k) ∈ L.vertices) →
      ∃ Ψ : ℝ × ℝ → F, IsPiecewiseAffineOn Ψ stdCone ∧
        (∀ k ≤ N, ∀ t ∈ Icc (σ k) (σ (k + 1)),
          Ψ (t, 0) = AffineMap.lineMap (f (σ k, 0)) (f (σ (k + 1), 0))
            ((t - σ k) / (σ (k + 1) - σ k))) ∧
        (∀ k ≤ N, ∀ t ∈ Icc (σ k) (σ (k + 1)),
          Ψ (0, t) = AffineMap.lineMap (f (0, σ k)) (f (0, σ (k + 1)))
            ((t - σ k) / (σ (k + 1) - σ k))) ∧
        (∀ j ≤ M, ∀ r ∈ Icc (u j) (u (j + 1)),
          Ψ (1 - r, r) = AffineMap.lineMap (f (1 - u j, u j)) (f (1 - u (j + 1), u (j + 1)))
            ((r - u j) / (u (j + 1) - u j))) ∧
        (∀ z ∈ stdCone, Ψ z ∈ convexHull ℝ (carrierFace L (f z))) ∧
        MapsTo Ψ stdCone L.space := by
  classical
  obtain ⟨d, hd, hcover⟩ := exists_pos_forall_exists_vertex_image_subset_openStar hf hmap
  have hchoice : ∀ p : ℝ × ℝ, ∃ v : F, p ∈ stdCone →
      ∀ z ∈ stdCone, dist z p < d → f z ∈ openStar L v := by
    intro p
    by_cases hp : p ∈ stdCone
    · obtain ⟨v, -, hvz⟩ := hcover p hp
      exact ⟨v, fun _ => hvz⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose g hg using hchoice
  refine ⟨d / 4, by linarith, ?_⟩
  intro M N u σ hu0 huM humono humesh hσ0 hσN hσmono hσmesh hvH hv₁ hv₂
  have huchain := le_of_chain (fun j hj => (humono j hj).le)
  have hσchain := le_of_chain (fun k hk => (hσmono k hk).le)
  have hunn : ∀ j ≤ M + 1, 0 ≤ u j := by
    intro j hj
    have h := huchain j hj 0 (Nat.zero_le _)
    rwa [hu0] at h
  have hule : ∀ j ≤ M + 1, u j ≤ 1 := by
    intro j hj
    have h := huchain (M + 1) le_rfl j hj
    rwa [huM] at h
  have hσnn : ∀ k ≤ N + 1, 0 ≤ σ k := by
    intro k hk
    have h := hσchain k hk 0 (Nat.zero_le _)
    rwa [hσ0] at h
  have hσle : ∀ k ≤ N + 1, σ k ≤ 1 := by
    intro k hk
    have h := hσchain (N + 1) le_rfl k hk
    rwa [hσN] at h
  set p : ℕ → ℕ → ℝ × ℝ := fun a b => (σ a * (1 - u b), σ a * u b) with hpdef
  have hpval : ∀ a b : ℕ, p a b = ((σ a * (1 - u b), σ a * u b) : ℝ × ℝ) := fun _ _ => rfl
  have hpmem : ∀ a ≤ N + 1, ∀ b ≤ M + 1, p a b ∈ stdCone := by
    intro a ha b hb
    exact stdConeSector_subset_stdCone _ _
      (mem_stdConeSector_smul_left le_rfl (hunn b hb) (hule b hb) ⟨hσnn a ha, hσle a ha⟩)
  set w : ℕ → ℕ → F := fun a b => g (p a b) with hwdef
  have hwval : ∀ a b : ℕ, w a b = g (p a b) := fun _ _ => rfl
  have hvertex : ∀ a ≤ N + 1, ∀ b ≤ M + 1, f (p a b) ∈ L.vertices → w a b = f (p a b) := by
    intro a ha b hb hv
    refine eq_of_mem_openStar_of_vertex hv ?_
    rw [hwval]
    refine hg (p a b) (hpmem a ha b hb) _ (hpmem a ha b hb) ?_
    rw [dist_self]
    exact hd
  have hw0 : ∀ j, w 0 j = w 0 0 := by
    intro j
    rw [hwval, hwval, hpval, hpval, hσ0]
    norm_num
  have hstar : ∀ k ≤ N, ∀ j ≤ M, ∀ z ∈ stdCone, σ k ≤ z.1 + z.2 → z.1 + z.2 ≤ σ (k + 1) →
      z ∈ stdConeSector (u j) (u (j + 1)) →
      f z ∈ openStar L (w k j) ∧ f z ∈ openStar L (w k (j + 1)) ∧
        f z ∈ openStar L (w (k + 1) j) ∧ f z ∈ openStar L (w (k + 1) (j + 1)) := by
    intro k hk j hj z hz h1 h2 hsec
    have hcell : ∀ a b : ℕ, a ≤ N + 1 → b ≤ M + 1 → σ a ∈ Icc (σ k) (σ (k + 1)) →
        u b ∈ Icc (u j) (u (j + 1)) → f z ∈ openStar L (w a b) := by
      intro a b ha hb hσa hub
      rw [hwval]
      refine hg (p a b) (hpmem a ha b hb) z hz ?_
      have hdist := dist_cellCorner_le hsec h1 h2 hσa hub (hunn j (by omega))
        (hule (j + 1) (by omega))
      have e1 := hσmesh k hk
      have e2 := humesh j hj
      rw [dist_comm, hpval]
      linarith
    exact ⟨hcell k j (by omega) (by omega) ⟨le_rfl, (hσmono k hk).le⟩
        ⟨le_rfl, (humono j hj).le⟩,
      hcell k (j + 1) (by omega) (by omega) ⟨le_rfl, (hσmono k hk).le⟩
        ⟨(humono j hj).le, le_rfl⟩,
      hcell (k + 1) j (by omega) (by omega) ⟨(hσmono k hk).le, le_rfl⟩
        ⟨le_rfl, (humono j hj).le⟩,
      hcell (k + 1) (j + 1) (by omega) (by omega) ⟨(hσmono k hk).le, le_rfl⟩
        ⟨(humono j hj).le, le_rfl⟩⟩
  obtain ⟨Ψ, hPA, -, hray₁, hray₂, houter, hcarrier, hmapsto⟩ :=
    exists_isPiecewiseAffineOn_stdCone_fan_carrierFace f w hu0 huM humono hσ0 hσN hσmono hw0 hstar
  have hwleg₁ : ∀ k ≤ N + 1, w k 0 = f (σ k, 0) := by
    intro k hk
    have hpt : p k 0 = ((σ k, 0) : ℝ × ℝ) := by
      rw [hpval, hu0]
      norm_num
    have := hvertex k hk 0 (by omega) (by rw [hpt]; exact hv₁ k hk)
    rw [this, hpt]
  have hwleg₂ : ∀ k ≤ N + 1, w k (M + 1) = f (0, σ k) := by
    intro k hk
    have hpt : p k (M + 1) = ((0, σ k) : ℝ × ℝ) := by
      rw [hpval, huM]
      norm_num
    have := hvertex k hk (M + 1) (by omega) (by rw [hpt]; exact hv₂ k hk)
    rw [this, hpt]
  have hwhyp : ∀ j ≤ M + 1, w (N + 1) j = f (1 - u j, u j) := by
    intro j hj
    have hpt : p (N + 1) j = ((1 - u j, u j) : ℝ × ℝ) := by
      rw [hpval, hσN]
      norm_num
    have := hvertex (N + 1) (by omega) j hj (by rw [hpt]; exact hvH j hj)
    rw [this, hpt]
  refine ⟨Ψ, hPA, ?_, ?_, ?_, hcarrier, hmapsto⟩
  · intro k hk t ht
    have hpt : ((t * (1 - u 0), t * u 0) : ℝ × ℝ) = (t, 0) := by
      rw [hu0]
      norm_num
    rw [← hpt, hray₁ k hk t ht, hwleg₁ k (by omega), hwleg₁ (k + 1) (by omega)]
  · intro k hk t ht
    have hpt : ((t * (1 - u (M + 1)), t * u (M + 1)) : ℝ × ℝ) = (0, t) := by
      rw [huM]
      norm_num
    rw [← hpt, hray₂ k hk t ht, hwleg₂ k (by omega), hwleg₂ (k + 1) (by omega)]
  · intro j hj r hr
    rw [houter j hj r hr, hwhyp j (by omega), hwhyp (j + 1) (by omega)]

end DifferentialGeometry.Topology.PiecewiseLinear

end ConeStarCover

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_pos_forall_exists_isPiecewiseAffineOn_triangle_mapsTo_of_vertex_boundary
    {v : Fin 3 → E} (hv : AffineIndependent ℝ v) {L : Geometry.SimplicialComplex ℝ F}
    [Finite L.faces] {f : E → F} (hf : ContinuousOn f (convexHull ℝ (range v)))
    (hmap : MapsTo f (convexHull ℝ (range v)) L.space) :
    ∃ δ > 0, ∀ (M N : ℕ) (u σ : ℕ → ℝ),
      u 0 = 0 → u (M + 1) = 1 → (∀ j ≤ M, u j < u (j + 1)) → (∀ j ≤ M, u (j + 1) - u j < δ) →
      σ 0 = 0 → σ (N + 1) = 1 → (∀ k ≤ N, σ k < σ (k + 1)) → (∀ k ≤ N, σ (k + 1) - σ k < δ) →
      (∀ j ≤ M + 1, f (AffineMap.lineMap (v 2) (v 1) (u j)) ∈ L.vertices) →
      (∀ k ≤ N + 1, f (AffineMap.lineMap (v 0) (v 2) (σ k)) ∈ L.vertices) →
      (∀ k ≤ N + 1, f (AffineMap.lineMap (v 0) (v 1) (σ k)) ∈ L.vertices) →
      ∃ Ψ : E → F, IsPiecewiseAffineOn Ψ (convexHull ℝ (range v)) ∧
        (∀ k ≤ N, ∀ t ∈ Icc (σ k) (σ (k + 1)),
          Ψ (AffineMap.lineMap (v 0) (v 2) t) =
            AffineMap.lineMap (f (AffineMap.lineMap (v 0) (v 2) (σ k)))
              (f (AffineMap.lineMap (v 0) (v 2) (σ (k + 1))))
              ((t - σ k) / (σ (k + 1) - σ k))) ∧
        (∀ k ≤ N, ∀ t ∈ Icc (σ k) (σ (k + 1)),
          Ψ (AffineMap.lineMap (v 0) (v 1) t) =
            AffineMap.lineMap (f (AffineMap.lineMap (v 0) (v 1) (σ k)))
              (f (AffineMap.lineMap (v 0) (v 1) (σ (k + 1))))
              ((t - σ k) / (σ (k + 1) - σ k))) ∧
        (∀ j ≤ M, ∀ r ∈ Icc (u j) (u (j + 1)),
          Ψ (AffineMap.lineMap (v 2) (v 1) r) =
            AffineMap.lineMap (f (AffineMap.lineMap (v 2) (v 1) (u j)))
              (f (AffineMap.lineMap (v 2) (v 1) (u (j + 1))))
              ((r - u j) / (u (j + 1) - u j))) ∧
        (∀ x ∈ convexHull ℝ (range v), Ψ x ∈ convexHull ℝ (carrierFace L (f x))) ∧
        MapsTo Ψ (convexHull ℝ (range v)) L.space := by
  classical
  have himage : triangleAffineMap v '' stdCone = convexHull ℝ (range v) :=
    triangleAffineMap_image v
  have hbij := bijOn_triangleAffineMap hv
  have hpl : IsPLHomeomorphOn (triangleAffineMap v) stdCone (convexHull ℝ (range v)) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_stdCone.isPolyhedron
      (isPiecewiseAffineOn_of_affine_of_isHPolytope (triangleAffineMap v) isHPolytope_stdCone)
      hbij
  have hfA : ContinuousOn (f ∘ triangleAffineMap v) stdCone :=
    hf.comp (triangleAffineMap v).continuous_of_finiteDimensional.continuousOn hbij.mapsTo
  have hmapA : MapsTo (f ∘ triangleAffineMap v) stdCone L.space := fun z hz =>
    hmap (hbij.mapsTo hz)
  obtain ⟨δ, hδ, hmain⟩ :=
    exists_pos_forall_exists_isPiecewiseAffineOn_stdCone_mapsTo_of_vertex_boundary hfA hmapA
  clear hv hf hmap hfA hmapA
  refine ⟨δ, hδ, ?_⟩
  clear hδ
  intro M N u σ hu0 huM humono humesh hσ0 hσN hσmono hσmesh hvH hv₁ hv₂
  have hσchain := le_of_chain (fun k hk => (hσmono k hk).le)
  have hσ01 : ∀ k ≤ N, ∀ t ∈ Icc (σ k) (σ (k + 1)), t ∈ Icc (0 : ℝ) 1 := by
    intro k hk t ht
    have h1 := hσchain k (Nat.le_trans hk (Nat.le_succ N)) 0 (Nat.zero_le _)
    have h2 := hσchain (N + 1) le_rfl (k + 1) (Nat.succ_le_succ hk)
    rw [hσ0] at h1
    rw [hσN] at h2
    exact ⟨le_trans h1 ht.1, le_trans ht.2 h2⟩
  have hhypA : ∀ j ≤ M + 1, (f ∘ triangleAffineMap v) (1 - u j, u j) ∈ L.vertices :=
    fun j hj => by
      simpa only [Function.comp_apply, triangleAffineMap_apply_hypotenuse] using hvH j hj
  have hleg₁A : ∀ k ≤ N + 1, (f ∘ triangleAffineMap v) (σ k, 0) ∈ L.vertices :=
    fun k hk => by
      simpa only [Function.comp_apply, triangleAffineMap_apply_bottom] using hv₁ k hk
  have hleg₂A : ∀ k ≤ N + 1, (f ∘ triangleAffineMap v) (0, σ k) ∈ L.vertices :=
    fun k hk => by
      simpa only [Function.comp_apply, triangleAffineMap_apply_left] using hv₂ k hk
  obtain ⟨Ψ, hPA, hleg₁, hleg₂, hhyp, hcarrier, hmapsto⟩ :=
    hmain M N u σ hu0 huM humono humesh hσ0 hσN hσmono hσmesh hhypA hleg₁A hleg₂A
  clear hmain hvH hv₁ hv₂ humesh hσmesh hσchain hσ0 hσN hσmono
  have hinv : ∀ z ∈ stdCone, Function.invFunOn (triangleAffineMap v) stdCone
      (triangleAffineMap v z) = z :=
    fun z hz => hbij.invOn_invFunOn.1 hz
  refine ⟨Ψ ∘ Function.invFunOn (triangleAffineMap v) stdCone, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hsub : convexHull ℝ (range v) ⊆
        Function.invFunOn (triangleAffineMap v) stdCone ⁻¹' stdCone :=
      fun x hx => hbij.surjOn.mapsTo_invFunOn hx
    have hcomp := hPA.comp hpl.2.2
    rwa [inter_eq_self_of_subset_left hsub] at hcomp
  · intro k hk t ht
    have h01 := hσ01 k hk t ht
    have hmem : ((t, 0) : ℝ × ℝ) ∈ stdCone :=
      ⟨h01.1, le_rfl, by simpa using h01.2⟩
    rw [← triangleAffineMap_apply_bottom, Function.comp_apply, hinv _ hmem]
    have h := hleg₁ k hk t ht
    simp only [Function.comp_apply, triangleAffineMap_apply_bottom] at h
    exact h
  · intro k hk t ht
    have h01 := hσ01 k hk t ht
    have hmem : ((0, t) : ℝ × ℝ) ∈ stdCone :=
      ⟨le_rfl, h01.1, by simpa using h01.2⟩
    rw [← triangleAffineMap_apply_left, Function.comp_apply, hinv _ hmem]
    have h := hleg₂ k hk t ht
    simp only [Function.comp_apply, triangleAffineMap_apply_left] at h
    exact h
  · intro j hj r hr
    have huchain := le_of_chain (fun i hi => (humono i hi).le)
    have h1 := huchain j (Nat.le_trans hj (Nat.le_succ M)) 0 (Nat.zero_le _)
    have h2 := huchain (M + 1) le_rfl (j + 1) (Nat.succ_le_succ hj)
    rw [hu0] at h1
    rw [huM] at h2
    have hmem : ((1 - r, r) : ℝ × ℝ) ∈ stdCone := by
      refine ⟨by linarith only [hr.2, h2], by linarith only [h1, hr.1],
        by linarith only [h1, h2, hr.1, hr.2]⟩
    rw [← triangleAffineMap_apply_hypotenuse, Function.comp_apply, hinv _ hmem]
    have h := hhyp j hj r hr
    simp only [Function.comp_apply, triangleAffineMap_apply_hypotenuse] at h
    exact h
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := himage.symm.subset hx
    rw [Function.comp_apply, hinv _ hz]
    exact hcarrier z hz
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := himage.symm.subset hx
    rw [Function.comp_apply, hinv _ hz]
    exact hmapsto hz

end DifferentialGeometry.Topology.PiecewiseLinear
