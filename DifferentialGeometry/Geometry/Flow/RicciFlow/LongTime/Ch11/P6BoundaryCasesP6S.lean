import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalTimeControlPointSelection

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn (SpatialCanonicalWitness)

namespace ObservedHistory

theorem exists_position_P6S (H : ObservedHistory.{u}) (σ : Icc (0 : ℝ) H.horizon) :
    (∃ j : Fin H.eventCount, H.time j.castSucc < (σ : ℝ) ∧ (σ : ℝ) < H.time j.succ) ∨
    (H.time (Fin.last H.eventCount) < (σ : ℝ) ∧ (σ : ℝ) < H.horizon) ∨
    (∃ m : Fin (H.eventCount + 1), (σ : ℝ) = H.time m) ∨ (σ : ℝ) = H.horizon := by
  by_cases hs : H.time (H.activeStage σ) = (σ : ℝ)
  · exact Or.inr (Or.inr (Or.inl ⟨H.activeStage σ, hs.symm⟩))
  have hlt : H.time (H.activeStage σ) < (σ : ℝ) := lt_of_le_of_ne (H.activeStage_time_le σ) hs
  by_cases hk : (H.activeStage σ).val < H.eventCount
  · refine Or.inl ⟨⟨(H.activeStage σ).val, hk⟩, ?_, ?_⟩
    · have hc : (⟨(H.activeStage σ).val, hk⟩ : Fin H.eventCount).castSucc = H.activeStage σ :=
        Fin.ext rfl
      rw [hc]
      exact hlt
    · have hn := H.activeStage_before_next σ hk
      have hc : (⟨(H.activeStage σ).val, hk⟩ : Fin H.eventCount).succ =
          (⟨(H.activeStage σ).val + 1, by omega⟩ : Fin (H.eventCount + 1)) := Fin.ext rfl
      rw [hc]
      exact hn
  · have hlast : H.activeStage σ = Fin.last H.eventCount :=
      Fin.ext (by have := (H.activeStage σ).isLt; simp only [Fin.val_last]; omega)
    rw [hlast] at hlt
    rcases lt_or_eq_of_le σ.2.2 with h | h
    · exact Or.inr (Or.inl ⟨hlt, h⟩)
    · exact Or.inr (Or.inr (Or.inr h))

theorem exists_strictMono_position_P6S {Kh : ℕ → ObservedHistory.{u}}
    (σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ((∀ n, ∃ j : Fin (Kh (ψ n)).eventCount, (Kh (ψ n)).time j.castSucc < (σ (ψ n) : ℝ) ∧
          (σ (ψ n) : ℝ) < (Kh (ψ n)).time j.succ) ∨
        (∀ n, (Kh (ψ n)).time (Fin.last (Kh (ψ n)).eventCount) < (σ (ψ n) : ℝ) ∧
          (σ (ψ n) : ℝ) < (Kh (ψ n)).horizon) ∨
        (∀ n, ∃ m : Fin ((Kh (ψ n)).eventCount + 1), (σ (ψ n) : ℝ) = (Kh (ψ n)).time m) ∨
        (∀ n, (σ (ψ n) : ℝ) = (Kh (ψ n)).horizon)) := by
  let P₁ : ℕ → Prop := fun n => ∃ j : Fin (Kh n).eventCount, (Kh n).time j.castSucc < (σ n : ℝ) ∧
    (σ n : ℝ) < (Kh n).time j.succ
  let P₂ : ℕ → Prop := fun n => (Kh n).time (Fin.last (Kh n).eventCount) < (σ n : ℝ) ∧
    (σ n : ℝ) < (Kh n).horizon
  let P₃ : ℕ → Prop := fun n => ∃ m : Fin ((Kh n).eventCount + 1), (σ n : ℝ) = (Kh n).time m
  let P₄ : ℕ → Prop := fun n => (σ n : ℝ) = (Kh n).horizon
  by_cases h₁ : (Set.ofPred P₁).Infinite
  · exact ⟨Nat.nth P₁, Nat.nth_strictMono h₁, Or.inl fun n => Nat.nth_mem_of_infinite h₁ n⟩
  by_cases h₂ : (Set.ofPred P₂).Infinite
  · exact ⟨Nat.nth P₂, Nat.nth_strictMono h₂, Or.inr (Or.inl fun n => Nat.nth_mem_of_infinite h₂ n)⟩
  by_cases h₃ : (Set.ofPred P₃).Infinite
  · exact ⟨Nat.nth P₃, Nat.nth_strictMono h₃,
      Or.inr (Or.inr (Or.inl fun n => Nat.nth_mem_of_infinite h₃ n))⟩
  by_cases h₄ : (Set.ofPred P₄).Infinite
  · exact ⟨Nat.nth P₄, Nat.nth_strictMono h₄,
      Or.inr (Or.inr (Or.inr fun n => Nat.nth_mem_of_infinite h₄ n))⟩
  exfalso
  have hfin : (Set.ofPred P₁ ∪ Set.ofPred P₂ ∪ Set.ofPred P₃ ∪ Set.ofPred P₄).Finite :=
    (((Set.not_infinite.mp h₁).union (Set.not_infinite.mp h₂)).union
      (Set.not_infinite.mp h₃)).union (Set.not_infinite.mp h₄)
  refine Set.infinite_univ (hfin.subset fun n _ => ?_)
  rcases exists_position_P6S (Kh n) (σ n) with h | h | h | h
  · exact Or.inl (Or.inl (Or.inl h))
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

theorem hasSpatialCanonicalTimeControl_iff_of_boundary_P6S {H : ObservedHistory.{u}}
    {eps C1 C2 : ℝ} {Ctime : ℝ≥0} {v : Icc (0 : ℝ) H.horizon} {z : (H.stageAt v).Carrier}
    (hb : H.time (H.activeStage v) = (v : ℝ) ∨ (v : ℝ) = H.horizon) :
    H.HasSpatialCanonicalTimeControl eps C1 C2 Ctime v z ↔
      ∃ W : SpatialCanonicalWitness (H.stageMetric (H.activeStage v) v) eps C1 C2 z,
        W.capTubeHasNeckChart eps := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun h1 h2 => ?_⟩⟩
  rcases hb with hb | hb
  · exact absurd hb h1.ne
  · exact absurd hb h2.ne

theorem not_hasSpatialCanonicalTimeControl_iff_of_boundary_P6S {H : ObservedHistory.{u}}
    {eps C1 C2 : ℝ} {Ctime : ℝ≥0} {v : Icc (0 : ℝ) H.horizon} {z : (H.stageAt v).Carrier}
    (hb : H.time (H.activeStage v) = (v : ℝ) ∨ (v : ℝ) = H.horizon) :
    ¬ H.HasSpatialCanonicalTimeControl eps C1 C2 Ctime v z ↔
      ¬ ∃ W : SpatialCanonicalWitness (H.stageMetric (H.activeStage v) v) eps C1 C2 z,
        W.capTubeHasNeckChart eps :=
  not_congr (hasSpatialCanonicalTimeControl_iff_of_boundary_P6S hb)

theorem boundary_of_stageTime_P6S (H : ObservedHistory.{u}) (m : Fin (H.eventCount + 1)) :
    H.time (H.activeStage (H.stageTime m)) = ((H.stageTime m : Icc (0 : ℝ) H.horizon) : ℝ) := by
  rw [H.activeStage_stageTime]
  rfl

theorem boundary_of_horizon_P6S (H : ObservedHistory.{u}) :
    (((⟨H.horizon, H.horizon_nonneg, le_rfl⟩ : Icc (0 : ℝ) H.horizon)) : ℝ) = H.horizon := rfl

theorem boundary_of_position_P6S (H : ObservedHistory.{u}) {σ : Icc (0 : ℝ) H.horizon}
    (h : (∃ m : Fin (H.eventCount + 1), (σ : ℝ) = H.time m) ∨ (σ : ℝ) = H.horizon) :
    H.time (H.activeStage σ) = (σ : ℝ) ∨ (σ : ℝ) = H.horizon := by
  rcases h with ⟨m, hm⟩ | h
  · refine Or.inl ?_
    have hσ : σ = H.stageTime m := Subtype.ext hm
    subst hσ
    exact H.boundary_of_stageTime_P6S m
  · exact Or.inr h

theorem not_exists_witness_of_boundary_class_P6S {Kh : ℕ → ObservedHistory.{u}}
    {eps C1 C2 : ℝ} {Ctime : ℝ≥0} {σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon}
    {y : ∀ n, ((Kh n).stageAt (σ n)).Carrier}
    (hpos : ∀ n, (∃ m : Fin ((Kh n).eventCount + 1), (σ n : ℝ) = (Kh n).time m) ∨
      (σ n : ℝ) = (Kh n).horizon)
    (hsel : ∀ n, ¬ (Kh n).HasSpatialCanonicalTimeControl eps C1 C2 Ctime (σ n) (y n)) (n : ℕ) :
    ¬ ∃ W : SpatialCanonicalWitness ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
        eps C1 C2 (y n), W.capTubeHasNeckChart eps :=
  (not_hasSpatialCanonicalTimeControl_iff_of_boundary_P6S
    ((Kh n).boundary_of_position_P6S (hpos n))).mp (hsel n)

theorem exists_strictMono_interior_or_boundary_P6S {Kh : ℕ → ObservedHistory.{u}}
    {eps C1 C2 : ℝ} {Ctime : ℝ≥0} (σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
    (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier)
    (hsel : ∀ n, ¬ (Kh n).HasSpatialCanonicalTimeControl eps C1 C2 Ctime (σ n) (y n)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ((∀ n, ∃ j : Fin (Kh (ψ n)).eventCount, (Kh (ψ n)).time j.castSucc < (σ (ψ n) : ℝ) ∧
          (σ (ψ n) : ℝ) < (Kh (ψ n)).time j.succ) ∨
        (∀ n, (Kh (ψ n)).time (Fin.last (Kh (ψ n)).eventCount) < (σ (ψ n) : ℝ) ∧
          (σ (ψ n) : ℝ) < (Kh (ψ n)).horizon) ∨
        (∀ n, ¬ ∃ W : SpatialCanonicalWitness ((Kh (ψ n)).stageMetric
            ((Kh (ψ n)).activeStage (σ (ψ n))) (σ (ψ n))) eps C1 C2 (y (ψ n)),
          W.capTubeHasNeckChart eps)) := by
  obtain ⟨ψ, hψ, h | h | h | h⟩ := exists_strictMono_position_P6S σ
  · exact ⟨ψ, hψ, Or.inl h⟩
  · exact ⟨ψ, hψ, Or.inr (Or.inl h)⟩
  · exact ⟨ψ, hψ, Or.inr (Or.inr fun n =>
      not_exists_witness_of_boundary_class_P6S (Kh := fun n => Kh (ψ n))
        (σ := fun n => σ (ψ n)) (y := fun n => y (ψ n)) (fun n => Or.inl (h n))
        (fun n => hsel (ψ n)) n)⟩
  · exact ⟨ψ, hψ, Or.inr (Or.inr fun n =>
      not_exists_witness_of_boundary_class_P6S (Kh := fun n => Kh (ψ n))
        (σ := fun n => σ (ψ n)) (y := fun n => y (ψ n)) (fun n => Or.inr (h n))
        (fun n => hsel (ψ n)) n)⟩

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
