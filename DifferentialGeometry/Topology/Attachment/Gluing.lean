module

public import DifferentialGeometry.Topology.Attachment.Basic

@[expose] public section

namespace DifferentialGeometry.Topology

universe u v w t s

variable {A : Type v} {B : Type w} {X : Type u} {Y : Type t} {Z : Type s}

def adjunctionMap (i : A → B) (φ : A → X) (φ' : A → Y) (h : X → Y)
    (hφ : ∀ a, h (φ a) = φ' a) : AdjunctionSpace i φ → AdjunctionSpace i φ' :=
  Quot.lift
    (Sum.elim (fun b : B => adjunctionCell i φ' b)
      (fun x : X => adjunctionLower φ' (h x)))
    (by
      intro a b hab
      rcases hab with ⟨x, hx | hx⟩
      · rcases hx with ⟨rfl, rfl⟩
        change adjunctionCell i φ' (i x) = adjunctionLower φ' (h (φ x))
        rw [adjunction_coherence i φ' x, hφ x]
      · rcases hx with ⟨rfl, rfl⟩
        change adjunctionLower φ' (h (φ x)) = adjunctionCell i φ' (i x)
        rw [adjunction_coherence i φ' x, hφ x])

theorem adjunctionMap_lower (i : A → B) (φ : A → X) (φ' : A → Y) (h : X → Y)
    (hφ : ∀ a, h (φ a) = φ' a) (x : X) :
    adjunctionMap i φ φ' h hφ (adjunctionLower φ x) = adjunctionLower φ' (h x) := by
  rfl

theorem adjunctionMap_cell (i : A → B) (φ : A → X) (φ' : A → Y) (h : X → Y)
    (hφ : ∀ a, h (φ a) = φ' a) (b : B) :
    adjunctionMap i φ φ' h hφ (adjunctionCell i φ b) = adjunctionCell i φ' b := by
  rfl

theorem adjunctionMap_id (i : A → B) (φ : A → X) :
    adjunctionMap i φ φ id (fun _ => rfl) = id := by
  funext z
  rcases Quot.exists_rep z with ⟨s, rfl⟩
  cases s with
  | inl b => rfl
  | inr x => rfl

theorem adjunctionMap_comp (i : A → B) (φ : A → X) (φ' : A → Y) (φ'' : A → Z)
    (h : X → Y) (g : Y → Z) (hφ : ∀ a, h (φ a) = φ' a)
    (hφ' : ∀ a, g (φ' a) = φ'' a) :
    adjunctionMap i φ' φ'' g hφ' ∘ adjunctionMap i φ φ' h hφ =
      adjunctionMap i φ φ'' (g ∘ h) (fun a => by
        change g (h (φ a)) = φ'' a
        rw [hφ a]
        exact hφ' a) := by
  funext z
  rcases Quot.exists_rep z with ⟨s, rfl⟩
  cases s with
  | inl b => rfl
  | inr x => rfl

theorem continuous_adjunctionMap [TopologicalSpace B] [TopologicalSpace X]
    [TopologicalSpace Y] (i : A → B) (φ : A → X) (φ' : A → Y) (h : X → Y)
    (hφ : ∀ a, h (φ a) = φ' a) (hh : Continuous h) :
    Continuous (adjunctionMap i φ φ' h hφ) := by
  have hrel : ∀ a b : B ⊕ X, adjunctionRel i φ a b →
      Sum.elim (fun b : B => adjunctionCell i φ' b)
        (fun x : X => adjunctionLower φ' (h x)) a =
      Sum.elim (fun b : B => adjunctionCell i φ' b)
        (fun x : X => adjunctionLower φ' (h x)) b := by
    intro a b hab
    rcases hab with ⟨x, hx | hx⟩
    · rcases hx with ⟨rfl, rfl⟩
      change adjunctionCell i φ' (i x) = adjunctionLower φ' (h (φ x))
      rw [adjunction_coherence i φ' x, hφ x]
    · rcases hx with ⟨rfl, rfl⟩
      change adjunctionLower φ' (h (φ x)) = adjunctionCell i φ' (i x)
      rw [adjunction_coherence i φ' x, hφ x]
  have hcont : Continuous (Sum.elim (fun b : B => adjunctionCell i φ' b)
      (fun x : X => adjunctionLower φ' (h x))) := by
    rw [continuous_sum_dom]
    constructor
    · exact continuous_adjunctionCell i φ'
    · exact (continuous_adjunctionLower (i := i) φ').comp hh
  exact continuous_adjunction_lift i φ hrel hcont

noncomputable def adjunctionCongr [TopologicalSpace B] [TopologicalSpace X]
    [TopologicalSpace Y] (i : A → B) (φ : A → X) (φ' : A → Y) (h : X ≃ₜ Y)
    (hφ : ∀ a, h (φ a) = φ' a) : AdjunctionSpace i φ ≃ₜ AdjunctionSpace i φ' where
  toFun := adjunctionMap i φ φ' h.toFun hφ
  invFun := adjunctionMap i φ' φ h.symm.toFun (fun a => by
    rw [← hφ a]
    exact h.left_inv (φ a))
  left_inv := by
    intro z
    have hmain : adjunctionMap i φ' φ h.symm.toFun
        (fun a => by
          rw [← hφ a]
          exact h.left_inv (φ a)) ∘
        adjunctionMap i φ φ' h.toFun hφ = id := by
      calc
        adjunctionMap i φ' φ h.symm.toFun
            (fun a => by
              rw [← hφ a]
              exact h.left_inv (φ a)) ∘
            adjunctionMap i φ φ' h.toFun hφ =
            adjunctionMap i φ φ (h.symm.toFun ∘ h.toFun)
              (fun a => by
                change h.symm.toFun (h.toFun (φ a)) = φ a
                exact h.left_inv (φ a)) :=
          adjunctionMap_comp i φ φ' φ h.toFun h.symm.toFun hφ (fun a => by
            rw [← hφ a]
            exact h.left_inv (φ a))
        _ = adjunctionMap i φ φ id (fun a => rfl) := by
          congr 1
          funext x
          exact h.left_inv x
        _ = id := adjunctionMap_id i φ
    exact congrFun hmain z
  right_inv := by
    intro z
    have hmain : adjunctionMap i φ φ' h.toFun hφ ∘
        adjunctionMap i φ' φ h.symm.toFun
          (fun a => by
            rw [← hφ a]
            exact h.left_inv (φ a)) = id := by
      calc
        adjunctionMap i φ φ' h.toFun hφ ∘
            adjunctionMap i φ' φ h.symm.toFun
              (fun a => by
                rw [← hφ a]
                exact h.left_inv (φ a)) =
            adjunctionMap i φ' φ' (h.toFun ∘ h.symm.toFun)
              (fun a => by
                change h.toFun (h.symm.toFun (φ' a)) = φ' a
                exact h.right_inv (φ' a)) :=
          adjunctionMap_comp i φ' φ φ' h.symm.toFun h.toFun (fun a => by
            rw [← hφ a]
            exact h.left_inv (φ a)) hφ
        _ = adjunctionMap i φ' φ' id (fun a => rfl) := by
          congr 1
          funext x
          exact h.right_inv x
        _ = id := adjunctionMap_id i φ'
    exact congrFun hmain z
  continuous_toFun := continuous_adjunctionMap i φ φ' h.toFun hφ h.continuous_toFun
  continuous_invFun := continuous_adjunctionMap i φ' φ h.symm.toFun (fun a => by
    rw [← hφ a]
    exact h.left_inv (φ a)) h.symm.continuous_toFun

theorem adjunctionCongr_lower [TopologicalSpace B] [TopologicalSpace X]
    [TopologicalSpace Y] (i : A → B) (φ : A → X) (φ' : A → Y) (h : X ≃ₜ Y)
    (hφ : ∀ a, h (φ a) = φ' a) (x : X) :
    adjunctionCongr i φ φ' h hφ (adjunctionLower φ x) = adjunctionLower φ' (h.toFun x) := by
  exact adjunctionMap_lower i φ φ' h.toFun hφ x

theorem adjunctionCongr_cell [TopologicalSpace B] [TopologicalSpace X]
    [TopologicalSpace Y] (i : A → B) (φ : A → X) (φ' : A → Y) (h : X ≃ₜ Y)
    (hφ : ∀ a, h (φ a) = φ' a) (b : B) :
    adjunctionCongr i φ φ' h hφ (adjunctionCell i φ b) = adjunctionCell i φ' b := by
  exact adjunctionMap_cell i φ φ' h.toFun hφ b

end DifferentialGeometry.Topology
