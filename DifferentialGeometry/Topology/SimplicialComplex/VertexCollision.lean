import Mathlib.Data.Finset.Powerset
import DifferentialGeometry.Topology.SimplicialComplex.EdgeGraph
import DifferentialGeometry.Topology.PiecewiseLinear.SimplicialMap
import DifferentialGeometry.Topology.PiecewiseLinear.PLImage

open Set Finset

namespace DifferentialGeometry.Topology.SimplicialComplex

open DifferentialGeometry.Topology.PiecewiseLinear

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

open Classical in
noncomputable def collisionPairs (vertices : Finset E) (f : E → F) : Finset (Finset E) :=
  (vertices.powersetCard 2).filter (fun s => ¬ InjOn f (s : Set E))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
@[simp]
theorem mem_collisionPairs {vertices : Finset E} {f : E → F} {s : Finset E} :
    s ∈ collisionPairs vertices f ↔
      s ⊆ vertices ∧ s.card = 2 ∧ ¬ InjOn f (s : Set E) := by
  classical
  rw [collisionPairs, Finset.mem_filter, Finset.mem_powersetCard]
  tauto

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] in
theorem collisionPairs_subset_of_factorsThrough
    (vertices : Finset E) (f : E → F) (g : E → G) (p : G → F)
    (hp : ∀ v ∈ vertices, p (g v) = f v) :
    collisionPairs vertices g ⊆ collisionPairs vertices f := by
  intro s hs
  rw [mem_collisionPairs] at hs ⊢
  refine ⟨hs.1, hs.2.1, ?_⟩
  intro hinj
  apply hs.2.2
  intro v hv w hw hgw
  apply hinj hv hw
  calc
    f v = p (g v) := (hp v (hs.1 hv)).symm
    _ = p (g w) := congrArg p hgw
    _ = f w := hp w (hs.1 hw)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] in
theorem collisionPairs_card_le_of_factorsThrough
    (vertices : Finset E) (f : E → F) (g : E → G) (p : G → F)
    (hp : ∀ v ∈ vertices, p (g v) = f v) :
    collisionPairs vertices g ⊆ collisionPairs vertices f ∧
      (collisionPairs vertices g).card ≤ (collisionPairs vertices f).card :=
  ⟨collisionPairs_subset_of_factorsThrough vertices f g p hp,
    Finset.card_le_card (collisionPairs_subset_of_factorsThrough vertices f g p hp)⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] in
theorem collisionPairs_card_lt_of_factorsThrough_of_separated
    (vertices : Finset E) (f : E → F) (g : E → G) (p : G → F)
    (hp : ∀ v ∈ vertices, p (g v) = f v)
    (hsep : ∃ v ∈ vertices, ∃ w ∈ vertices, v ≠ w ∧ f v = f w ∧ g v ≠ g w) :
    (collisionPairs vertices g).card < (collisionPairs vertices f).card := by
  classical
  have hsub := collisionPairs_subset_of_factorsThrough vertices f g p hp
  obtain ⟨v, hv, w, hw, hvw, hfvw, hgvw⟩ := hsep
  let s : Finset E := {v, w}
  have hsf : s ∈ collisionPairs vertices f := by
    rw [mem_collisionPairs]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      have hx' : x = v ∨ x = w := by simpa [s] using hx
      rcases hx' with rfl | rfl
      · exact hv
      · exact hw
    · change #{v, w} = 2
      exact Finset.card_pair hvw
    · intro hinj
      exact hvw (hinj (by simp [s]) (by simp [s]) hfvw)
  have hsg : s ∉ collisionPairs vertices g := by
    rw [mem_collisionPairs]
    rintro ⟨-, -, hinj⟩
    apply hinj
    intro x hx y hy hxy
    have hx' : x = v ∨ x = w := by simpa [s] using hx
    have hy' : y = v ∨ y = w := by simpa [s] using hy
    rcases hx' with rfl | rfl
    · rcases hy' with rfl | rfl
      · rfl
      · exact (hgvw hxy).elim
    · rcases hy' with rfl | rfl
      · exact (hgvw hxy.symm).elim
      · rfl
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  exact ⟨hsub, fun heq => hsg (heq ▸ hsf)⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] in
theorem eq_of_collisionPairs_card_eq_of_factorsThrough
    (vertices : Finset E) (f : E → F) (g : E → G) (p : G → F)
    (hp : ∀ v ∈ vertices, p (g v) = f v)
    (hc : (collisionPairs vertices g).card = (collisionPairs vertices f).card)
    {v w : E} (hv : v ∈ vertices) (hw : w ∈ vertices) (hvw : f v = f w) :
    g v = g w := by
  by_contra hgvw
  have hne : v ≠ w := fun h => hgvw (by rw [h])
  have hlt := collisionPairs_card_lt_of_factorsThrough_of_separated vertices f g p hp
    ⟨v, hv, w, hw, hne, hvw, hgvw⟩
  rw [hc] at hlt
  exact (lt_irrefl _ hlt)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] in
theorem injOn_iff_of_collisionPairs_card_eq_of_factorsThrough
    (vertices : Finset E) (f : E → F) (g : E → G) (p : G → F)
    (hp : ∀ v ∈ vertices, p (g v) = f v)
    (hc : (collisionPairs vertices g).card = (collisionPairs vertices f).card) :
    InjOn f (vertices : Set E) ↔ InjOn g (vertices : Set E) := by
  classical
  have hsub := collisionPairs_subset_of_factorsThrough vertices f g p hp
  have heq : collisionPairs vertices g = collisionPairs vertices f :=
    Finset.eq_of_subset_of_card_le hsub hc.ge
  constructor
  · intro hf v hv w hw hgvw
    apply hf hv hw
    calc
      f v = p (g v) := (hp v hv).symm
      _ = p (g w) := congrArg p hgvw
      _ = f w := hp w hw
  · intro hg v hv w hw hfvw
    exact hg hv hw (eq_of_collisionPairs_card_eq_of_factorsThrough vertices f g p hp hc hv hw hfvw)

open Classical in
noncomputable def collisionComplexity
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (f : E → F) : ℕ :=
  (collisionPairs (finite_vertices K).toFinset f).card

private theorem affineMap_apply_sum_smul_comp_aux {ι : Type*} (A : F →ᵃ[ℝ] G)
    {σ : Finset ι} {μ : ι → ℝ} (p : ι → F) (hμ : ∑ i ∈ σ, μ i = 1) :
    A (∑ i ∈ σ, μ i • p i) = ∑ i ∈ σ, μ i • A (p i) := by
  have h1 : ∑ i ∈ σ, μ i • p i = σ.affineCombination ℝ p μ :=
    (Finset.affineCombination_eq_linear_combination σ p μ hμ).symm
  have h2 : ∑ i ∈ σ, μ i • A (p i) = σ.affineCombination ℝ (A ∘ p) μ :=
    (Finset.affineCombination_eq_linear_combination σ (A ∘ p) μ hμ).symm
  rw [h1, h2, Finset.map_affineCombination σ p μ hμ A]

open Classical in
theorem exists_isPLHomeomorphOn_image_of_collisionComplexity_eq
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (L : Geometry.SimplicialComplex ℝ F) [Finite L.faces]
    (M : Geometry.SimplicialComplex ℝ G)
    (φ : E → F) (ψ : E → G) (p : G → F)
    (hφ : ∀ s ∈ K.faces, s.image φ ∈ L.faces)
    (hLspace : L.space = simplicialMap K φ '' K.space)
    (hMspace : M.space = simplicialMap K ψ '' K.space)
    (hcomp : Set.EqOn (p ∘ simplicialMap K ψ) (simplicialMap K φ) K.space)
    (hc : collisionComplexity K ψ = collisionComplexity K φ) :
    ∃ s : F → G, IsPLHomeomorphOn s L.space M.space ∧
      (∀ x ∈ L.space, p (s x) = x) ∧
      Set.EqOn (s ∘ simplicialMap K φ) (simplicialMap K ψ) K.space := by
  classical
  have hvertices : ∀ v ∈ (finite_vertices K).toFinset, p (ψ v) = φ v := by
    intro v hv
    have hv' : v ∈ K.vertices := (finite_vertices K).mem_toFinset.mp hv
    have h := hcomp (K.vertices_subset_space hv')
    simpa only [Function.comp_apply, simplicialMap_vertex K ψ hv',
      simplicialMap_vertex K φ hv'] using h
  have hthrough : (fun v : K.vertices => ψ v.1).FactorsThrough
      (fun v : K.vertices => φ v.1) := by
    intro v w hvw
    exact eq_of_collisionPairs_card_eq_of_factorsThrough (finite_vertices K).toFinset
      φ ψ p hvertices hc ((finite_vertices K).mem_toFinset.mpr v.2)
      ((finite_vertices K).mem_toFinset.mpr w.2) hvw
  let χ : F → G := Function.extend (fun v : K.vertices => φ v.1)
    (fun v : K.vertices => ψ v.1) (fun _ => 0)
  have hχ : ∀ v ∈ K.vertices, χ (φ v) = ψ v := by
    intro v hv
    exact hthrough.extend_apply (fun _ => 0) ⟨v, hv⟩
  let s : F → G := simplicialMap L χ
  have hlift : Set.EqOn (s ∘ simplicialMap K φ) (simplicialMap K ψ) K.space := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := K.mem_space_iff.mp hx
    have htimage : t.image φ ∈ L.faces := hφ t ht
    obtain ⟨A, hA⟩ := exists_affineMap_eqOn_simplicialMap L χ htimage
    have hsum : A (simplicialMap K φ x) = ∑ v ∈ t, weights t x v • ψ v := by
      rw [simplicialMap_eq_of_mem K φ ht hxt,
        affineMap_apply_sum_smul_comp_aux A φ (sum_weights hxt)]
      apply Finset.sum_congr rfl
      intro v hv
      have hvK : v ∈ K.vertices :=
        K.down_closed ht (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
      have hvimage : φ v ∈ t.image φ := Finset.mem_image.mpr ⟨v, hv, rfl⟩
      have hvL : {φ v} ∈ L.faces :=
        L.down_closed htimage (Finset.singleton_subset_iff.mpr hvimage)
          (Finset.singleton_nonempty (φ v))
      have hav : A (φ v) = ψ v := by
        rw [← hA (subset_convexHull ℝ _ hvimage),
          simplicialMap_vertex L χ hvL, hχ v hvK]
      rw [hav]
    calc
      s (simplicialMap K φ x) = A (simplicialMap K φ x) :=
        hA (simplicialMap_mem_convexHull_image K φ ht hxt)
      _ = ∑ v ∈ t, weights t x v • ψ v := hsum
      _ = simplicialMap K ψ x := by
        rw [simplicialMap_eq_of_mem K ψ ht hxt]
  have hpl : IsPiecewiseAffineOn s L.space := isPiecewiseAffineOn_simplicialMap L χ
  have hsmap : s '' L.space = M.space := by
    calc
      s '' L.space = s '' (simplicialMap K φ '' K.space) := by rw [hLspace]
      _ = (s ∘ simplicialMap K φ) '' K.space := by rw [← Set.image_comp]
      _ = simplicialMap K ψ '' K.space := by rw [hlift.image_eq]
      _ = M.space := hMspace.symm
  have hsection : ∀ x ∈ L.space, p (s x) = x := by
    intro x hx
    rw [hLspace] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [show s (simplicialMap K φ y) = simplicialMap K ψ y from hlift hy]
    exact hcomp hy
  have hinj : InjOn s L.space := by
    intro x hx y hy hxy
    exact (hsection x hx).symm.trans ((congrArg p hxy).trans (hsection y hy))
  exact ⟨s, isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn (isPolyhedron_space L)
    hpl ⟨fun x hx => hsmap.subset ⟨x, hx, rfl⟩, hinj,
      fun x hx => hsmap.symm.subset hx⟩, hsection, hlift⟩

end DifferentialGeometry.Topology.SimplicialComplex
