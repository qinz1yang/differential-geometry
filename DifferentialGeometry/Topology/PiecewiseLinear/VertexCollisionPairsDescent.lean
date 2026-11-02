import DifferentialGeometry.Topology.PiecewiseLinear.VertexCollisionPairsLift
import DifferentialGeometry.Topology.Covering.DeckMeet
import DifferentialGeometry.Topology.PiecewiseLinear.SimplicialMap

set_option autoImplicit false
noncomputable section

open Set DifferentialGeometry.Geometry DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

section SimplicialComp

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]


end SimplicialComp

section Descent

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']

theorem diskExtension_eq_of_eq {Q : Type*} (g : closedDisk → Q) {q : ℂ} {u : closedDisk}
    (hq : q = u) : diskExtension g q = g u := by
  rw [hq, diskExtension_coe]

theorem mem_vertices_of_mem_face {K : Geometry.SimplicialComplex ℝ ℂ} {s : Finset ℂ}
    (hs : s ∈ K.faces) {v : ℂ} (hv : v ∈ s) : v ∈ K.vertices :=
  K.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)

theorem vertex_image_mem_space {N : ℕ} {T : Geometry.SimplicialComplex ℝ ℂ}
    {A : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))} {φ : ℂ → EuclideanSpace ℝ (Fin N)}
    (hφ : ∀ s ∈ T.faces, s.image φ ∈ A.faces ∧ (s.image φ).card = s.card) {v : ℂ}
    (hv : v ∈ T.vertices) : φ v ∈ A.space := by
  classical
  have h1 : ({v} : Finset ℂ).image φ ∈ A.faces := (hφ {v} hv).1
  rw [Finset.image_singleton] at h1
  exact A.vertices_subset_space h1

theorem vertexCollisionPairs_ssubset_of_separated {N N' : ℕ}
    (T : Geometry.SimplicialComplex ℝ ℂ) [Finite T.faces] (α : ℂ → ℂ)
    (hα : SurjOn α T.space (Metric.closedBall 0 1))
    {f : C(closedDisk, M)} {f' : C(closedDisk, M')} (pr : M' → M)
    (hlift : ∀ z, pr (f' z) = f z)
    {A : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
    {A' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N'))}
    {φ : ℂ → EuclideanSpace ℝ (Fin N)} {φ' : ℂ → EuclideanSpace ℝ (Fin N')}
    {h : EuclideanSpace ℝ (Fin N) → M} {h' : EuclideanSpace ℝ (Fin N') → M'}
    (hφ : ∀ s ∈ T.faces, s.image φ ∈ A.faces ∧ (s.image φ).card = s.card)
    (hφ' : ∀ s ∈ T.faces, s.image φ' ∈ A'.faces ∧ (s.image φ').card = s.card)
    (hinj : InjOn h A.space) (hinj' : InjOn h' A'.space)
    (hfac : ∀ z ∈ T.space, h (simplicialMap T φ z) = diskExtension f (α z))
    (hfac' : ∀ z ∈ T.space, h' (simplicialMap T φ' z) = diskExtension f' (α z))
    (hsep : ∃ x y : closedDisk, f x = f y ∧ f' x ≠ f' y) :
    vertexCollisionPairs T (diskExtension f' ∘ α) ⊂
      vertexCollisionPairs T (diskExtension f ∘ α) := by
  classical
  refine Finset.ssubset_def.mpr ⟨vertexCollisionPairs_lift_subset T α pr hlift, fun hsup => ?_⟩
  have hvert : ∀ v ∈ T.vertices, ∀ w ∈ T.vertices,
      diskExtension f (α v) = diskExtension f (α w) →
        diskExtension f' (α v) = diskExtension f' (α w) := by
    intro v hv w hw hvw
    by_cases hne : v = w
    · rw [hne]
    · have hmem : ({v, w} : Finset ℂ) ∈ vertexCollisionPairs T (diskExtension f ∘ α) := by
        rw [mem_vertexCollisionPairs]
        refine ⟨?_, by simp [hne], fun hi => hne (hi (by simp) (by simp) hvw)⟩
        intro x hx
        simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
          mem_singleton_iff] at hx
        rcases hx with rfl | rfl <;> assumption
      have hmem' := (mem_vertexCollisionPairs T _ _).mp (hsup hmem)
      by_contra hneq
      refine hmem'.2.2 fun a ha b hb hab => ?_
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · rfl
      · exact absurd hab hneq
      · exact absurd hab.symm hneq
      · rfl
  let ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N') := fun a =>
    if hex : ∃ v ∈ T.vertices, φ v = a then φ' (Classical.choose hex) else 0
  have hψ : ∀ v ∈ T.vertices, ψ (φ v) = φ' v := by
    intro v hv
    have hex : ∃ u ∈ T.vertices, φ u = φ v := ⟨v, hv, rfl⟩
    simp only [ψ, hex, ↓reduceDIte]
    obtain ⟨hu, hφu⟩ := Classical.choose_spec hex
    set u := Classical.choose hex
    have hfu : diskExtension f (α u) = diskExtension f (α v) := by
      rw [← hfac u (T.vertices_subset_space hu), ← hfac v (T.vertices_subset_space hv),
        simplicialMap_vertex T φ hu, simplicialMap_vertex T φ hv, hφu]
    have hfu' := hvert u hu v hv hfu
    rw [← hfac' u (T.vertices_subset_space hu), ← hfac' v (T.vertices_subset_space hv),
      simplicialMap_vertex T φ' hu, simplicialMap_vertex T φ' hv] at hfu'
    exact hinj' (vertex_image_mem_space hφ' hu) (vertex_image_mem_space hφ' hv) hfu'
  have hcomp : ∀ z ∈ T.space,
      simplicialMap A ψ (simplicialMap T φ z) = simplicialMap T φ' z := fun z hz =>
    simplicialMap_comp_of_nondegenerate T A φ ψ φ' hφ
      (fun s hs v hv => hψ v (mem_vertices_of_mem_face hs hv)) hz
  obtain ⟨x, y, hxy, hxy'⟩ := hsep
  obtain ⟨z, hz, hzx⟩ := hα x.2
  obtain ⟨w, hw, hwy⟩ := hα y.2
  have hmaps : MapsTo (simplicialMap T φ) T.space A.space :=
    simplicialMap_mapsTo T A φ fun s hs => (hφ s hs).1
  have hmaps' : MapsTo (simplicialMap T φ') T.space A'.space :=
    simplicialMap_mapsTo T A' φ' fun s hs => (hφ' s hs).1
  have heq : simplicialMap T φ z = simplicialMap T φ w := by
    refine hinj (hmaps hz) (hmaps hw) ?_
    rw [hfac z hz, hfac w hw, diskExtension_eq_of_eq f hzx,
      diskExtension_eq_of_eq f hwy]
    exact hxy
  apply hxy'
  have h1 : h' (simplicialMap T φ' z) = f' x := by
    rw [hfac' z hz, diskExtension_eq_of_eq f' hzx]
  have h2 : h' (simplicialMap T φ' w) = f' y := by
    rw [hfac' w hw, diskExtension_eq_of_eq f' hwy]
  rw [← h1, ← h2, ← hcomp z hz, ← hcomp w hw, heq]

theorem exists_meet_of_isConnected_preimage [T2Space M'] {f : C(closedDisk, M)}
    {f' : C(closedDisk, M')} (pr : M' → M) (hlift : ∀ z, pr (f' z) = f z) (τ : M' → M')
    (hτc : Continuous τ) (hτ₁ : ∀ x, pr (τ x) = pr x)
    (hfib : ∀ x y, pr x = pr y → y = x ∨ y = τ x)
    (hconn : IsConnected (pr ⁻¹' Set.range f)) :
    ∃ x y : closedDisk, f' x = τ (f' y) := by
  exact DifferentialGeometry.Topology.exists_meet_of_isConnected_preimage pr f f' f'.continuous hlift τ hτc hτ₁ hfib hconn

theorem exists_separated_of_meet {f : C(closedDisk, M)} {f' : C(closedDisk, M')}
    (pr : M' → M) (hlift : ∀ z, pr (f' z) = f z) (τ : M' → M') (hτ₁ : ∀ x, pr (τ x) = pr x)
    (hτ₃ : ∀ x, τ x ≠ x) (hmeet : ∃ x y : closedDisk, f' x = τ (f' y)) :
    ∃ x y : closedDisk, f x = f y ∧ f' x ≠ f' y := by
  obtain ⟨x, y, hxy⟩ := hmeet
  refine ⟨x, y, ?_, ?_⟩
  · rw [← hlift x, ← hlift y, hxy, hτ₁]
  · rw [hxy]
    exact hτ₃ _

theorem vertexCollisionPairs_ssubset {N N' : ℕ}
    (T : Geometry.SimplicialComplex ℝ ℂ) [Finite T.faces] (α : ℂ → ℂ)
    (hα : SurjOn α T.space (Metric.closedBall 0 1))
    {f : C(closedDisk, M)} {f' : C(closedDisk, M')} (pr : M' → M)
    (hlift : ∀ z, pr (f' z) = f z) (τ : M' → M') (hτ₁ : ∀ x, pr (τ x) = pr x)
    (hτ₃ : ∀ x, τ x ≠ x)
    {A : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
    {A' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N'))}
    {φ : ℂ → EuclideanSpace ℝ (Fin N)} {φ' : ℂ → EuclideanSpace ℝ (Fin N')}
    {h : EuclideanSpace ℝ (Fin N) → M} {h' : EuclideanSpace ℝ (Fin N') → M'}
    (hφ : ∀ s ∈ T.faces, s.image φ ∈ A.faces ∧ (s.image φ).card = s.card)
    (hφ' : ∀ s ∈ T.faces, s.image φ' ∈ A'.faces ∧ (s.image φ').card = s.card)
    (hinj : InjOn h A.space) (hinj' : InjOn h' A'.space)
    (hfac : ∀ z ∈ T.space, h (simplicialMap T φ z) = diskExtension f (α z))
    (hfac' : ∀ z ∈ T.space, h' (simplicialMap T φ' z) = diskExtension f' (α z))
    (hmeet : ∃ x y : closedDisk, f' x = τ (f' y)) :
    vertexCollisionPairs T (diskExtension f' ∘ α) ⊂
      vertexCollisionPairs T (diskExtension f ∘ α) :=
  vertexCollisionPairs_ssubset_of_separated T α hα pr hlift hφ hφ' hinj hinj' hfac hfac'
    (exists_separated_of_meet pr hlift τ hτ₁ hτ₃ hmeet)

theorem vertexCollisionPairs_ssubset_of_isConnected [T2Space M'] {N N' : ℕ}
    (T : Geometry.SimplicialComplex ℝ ℂ) [Finite T.faces] (α : ℂ → ℂ)
    (hα : SurjOn α T.space (Metric.closedBall 0 1))
    {f : C(closedDisk, M)} {f' : C(closedDisk, M')} (pr : M' → M)
    (hlift : ∀ z, pr (f' z) = f z) (τ : M' → M') (hτc : Continuous τ)
    (hτ₁ : ∀ x, pr (τ x) = pr x) (hτ₃ : ∀ x, τ x ≠ x)
    (hfib : ∀ x y, pr x = pr y → y = x ∨ y = τ x)
    (hconn : IsConnected (pr ⁻¹' Set.range f))
    {A : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
    {A' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N'))}
    {φ : ℂ → EuclideanSpace ℝ (Fin N)} {φ' : ℂ → EuclideanSpace ℝ (Fin N')}
    {h : EuclideanSpace ℝ (Fin N) → M} {h' : EuclideanSpace ℝ (Fin N') → M'}
    (hφ : ∀ s ∈ T.faces, s.image φ ∈ A.faces ∧ (s.image φ).card = s.card)
    (hφ' : ∀ s ∈ T.faces, s.image φ' ∈ A'.faces ∧ (s.image φ').card = s.card)
    (hinj : InjOn h A.space) (hinj' : InjOn h' A'.space)
    (hfac : ∀ z ∈ T.space, h (simplicialMap T φ z) = diskExtension f (α z))
    (hfac' : ∀ z ∈ T.space, h' (simplicialMap T φ' z) = diskExtension f' (α z)) :
    vertexCollisionPairs T (diskExtension f' ∘ α) ⊂
      vertexCollisionPairs T (diskExtension f ∘ α) :=
  vertexCollisionPairs_ssubset T α hα pr hlift τ hτ₁ hτ₃ hφ hφ' hinj hinj' hfac hfac'
    (exists_meet_of_isConnected_preimage pr hlift τ hτc hτ₁ hfib hconn)

theorem vertexCollisionPairs_card_lt {N N' : ℕ}
    (T : Geometry.SimplicialComplex ℝ ℂ) [Finite T.faces] (α : ℂ → ℂ)
    (hα : SurjOn α T.space (Metric.closedBall 0 1))
    {f : C(closedDisk, M)} {f' : C(closedDisk, M')} (pr : M' → M)
    (hlift : ∀ z, pr (f' z) = f z)
    {A : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
    {A' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N'))}
    {φ : ℂ → EuclideanSpace ℝ (Fin N)} {φ' : ℂ → EuclideanSpace ℝ (Fin N')}
    {h : EuclideanSpace ℝ (Fin N) → M} {h' : EuclideanSpace ℝ (Fin N') → M'}
    (hφ : ∀ s ∈ T.faces, s.image φ ∈ A.faces ∧ (s.image φ).card = s.card)
    (hφ' : ∀ s ∈ T.faces, s.image φ' ∈ A'.faces ∧ (s.image φ').card = s.card)
    (hinj : InjOn h A.space) (hinj' : InjOn h' A'.space)
    (hfac : ∀ z ∈ T.space, h (simplicialMap T φ z) = diskExtension f (α z))
    (hfac' : ∀ z ∈ T.space, h' (simplicialMap T φ' z) = diskExtension f' (α z))
    (hsep : ∃ x y : closedDisk, f x = f y ∧ f' x ≠ f' y) :
    (vertexCollisionPairs T (diskExtension f' ∘ α)).card <
      (vertexCollisionPairs T (diskExtension f ∘ α)).card :=
  Finset.card_lt_card
    (vertexCollisionPairs_ssubset_of_separated T α hα pr hlift hφ hφ' hinj hinj' hfac hfac'
      hsep)

end Descent

end DifferentialGeometry.Topology.PiecewiseLinear
