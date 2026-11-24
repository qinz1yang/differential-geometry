module

public import DifferentialGeometry.Geometry.Metric.TwoRayConeData
public import DifferentialGeometry.Topology.MetricSpace.IsometryEquiv

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.MetricGeometry

open Set
open scoped NNReal InnerProductSpace

variable {X : Type*} [MetricSpace X]

namespace TwoRayConeData

variable {p : X} (C : TwoRayConeData p)

theorem exists_pair_union_isometry {γ η : ℝ≥0 → X} (hγ : γ ∈ C.rays) (hη : η ∈ C.rays) :
    ∃ u v : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      ∃ e : ↥(Set.range γ ∪ Set.range η) ≃ᵢ
          ↥(Set.range (fun t : ℝ≥0 => (t : ℝ) • u) ∪
            Set.range (fun t : ℝ≥0 => (t : ℝ) • v)),
        (∀ t, (e ⟨γ t, Or.inl ⟨t, rfl⟩⟩).val = (t : ℝ) • u) ∧
        (∀ t, (e ⟨η t, Or.inr ⟨t, rfl⟩⟩).val = (t : ℝ) • v) := by
  obtain ⟨u, v, hu, hv, hpair⟩ := C.pair_distance γ hγ η hη
  let f : (ℝ≥0 ⊕ ℝ≥0) → ↥(Set.range γ ∪ Set.range η) :=
    Sum.elim (fun t => ⟨γ t, Or.inl ⟨t, rfl⟩⟩) (fun t => ⟨η t, Or.inr ⟨t, rfl⟩⟩)
  let g : (ℝ≥0 ⊕ ℝ≥0) →
      ↥(Set.range (fun t : ℝ≥0 => (t : ℝ) • u) ∪
        Set.range (fun t : ℝ≥0 => (t : ℝ) • v)) :=
    Sum.elim (fun t => ⟨(t : ℝ) • u, Or.inl ⟨t, rfl⟩⟩)
      (fun t => ⟨(t : ℝ) • v, Or.inr ⟨t, rfl⟩⟩)
  have hf : Function.Surjective f := by
    intro x
    rcases x.property with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨Sum.inl t, Subtype.ext ht⟩
    · exact ⟨Sum.inr t, Subtype.ext ht⟩
  have hg : Function.Surjective g := by
    intro x
    rcases x.property with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨Sum.inl t, Subtype.ext ht⟩
    · exact ⟨Sum.inr t, Subtype.ext ht⟩
  have hdist : ∀ a b, dist (f a) (f b) = dist (g a) (g b) := by
    intro a b
    rcases a with s | s <;> rcases b with t | t
    · exact ((C.isometry γ hγ).dist_eq s t).trans
        (show dist ((s : ℝ) • u) ((t : ℝ) • u) = dist s t from by
          rw [dist_eq_norm, ← sub_smul, norm_smul, hu, mul_one, Real.norm_eq_abs]
          rfl).symm
    · exact hpair s t
    · exact (dist_comm _ _).trans ((hpair t s).trans (dist_comm _ _))
    · exact ((C.isometry η hη).dist_eq s t).trans
        (show dist ((s : ℝ) • v) ((t : ℝ) • v) = dist s t from by
          rw [dist_eq_norm, ← sub_smul, norm_smul, hv, mul_one, Real.norm_eq_abs]
          rfl).symm
  obtain ⟨e, he⟩ := _root_.Metric.exists_isometryEquiv_of_surjective_dist_eq f g hf hg hdist
  exact ⟨u, v, hu, hv, e, fun t => congrArg Subtype.val (he (Sum.inl t)),
    fun t => congrArg Subtype.val (he (Sum.inr t))⟩

noncomputable def ofPairUnionIsometries (p : X) (rays : Set (ℝ≥0 → X))
    (hiso : ∀ γ ∈ rays, Isometry γ) (hbase : ∀ γ ∈ rays, γ 0 = p)
    (hcover : ∀ x, ∃ γ ∈ rays, ∃ t, γ t = x)
    (hpair : ∀ γ ∈ rays, ∀ η ∈ rays,
      ∃ u v : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
        ∃ e : ↥(Set.range γ ∪ Set.range η) ≃ᵢ
            ↥(Set.range (fun t : ℝ≥0 => (t : ℝ) • u) ∪
              Set.range (fun t : ℝ≥0 => (t : ℝ) • v)),
          (∀ t, (e ⟨γ t, Or.inl ⟨t, rfl⟩⟩).val = (t : ℝ) • u) ∧
          (∀ t, (e ⟨η t, Or.inr ⟨t, rfl⟩⟩).val = (t : ℝ) • v)) : TwoRayConeData p where
  rays := rays
  isometry := hiso
  basepoint := hbase
  coverage := hcover
  pair_distance γ hγ η hη := by
    obtain ⟨u, v, hu, hv, e, heγ, heη⟩ := hpair γ hγ η hη
    refine ⟨u, v, hu, hv, fun s t => ?_⟩
    have hh := e.dist_eq ⟨γ s, Or.inl ⟨s, rfl⟩⟩ ⟨η t, Or.inr ⟨t, rfl⟩⟩
    change dist (e ⟨γ s, Or.inl ⟨s, rfl⟩⟩).val (e ⟨η t, Or.inr ⟨t, rfl⟩⟩).val =
      dist (γ s) (η t) at hh
    rw [heγ, heη] at hh
    exact hh.symm

end TwoRayConeData
end DifferentialGeometry.MetricGeometry
