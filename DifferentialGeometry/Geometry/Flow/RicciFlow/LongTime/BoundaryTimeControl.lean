module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalTimeControlPointSelection
public import DifferentialGeometry.Analysis.Calculus.Subsequence
public import DifferentialGeometry.Topology.Order.FiniteMonotonePartition

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn (SpatialCanonicalWitness)

namespace ObservedHistory

theorem exists_position (H : ObservedHistory.{u}) (σ : Icc (0 : ℝ) H.horizon) :
    (∃ j : Fin H.eventCount, H.time j.castSucc < (σ : ℝ) ∧ (σ : ℝ) < H.time j.succ) ∨
    (H.time (Fin.last H.eventCount) < (σ : ℝ) ∧ (σ : ℝ) < H.horizon) ∨
    (∃ m : Fin (H.eventCount + 1), (σ : ℝ) = H.time m) ∨ (σ : ℝ) = H.horizon := by
  obtain ⟨h0, hH⟩ := σ.2
  rcases DifferentialGeometry.Topology.exists_mem_Ioo_or_eq_of_strictMono H.time_strictMono
    (by rw [H.time_zero]; exact h0) hH with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h.2))

theorem exists_strictMono_position {Kh : ℕ → ObservedHistory.{u}}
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
  let P : Fin 4 → ℕ → Prop := fun i => match i.val with
    | 0 => P₁
    | 1 => P₂
    | 2 => P₃
    | _ => P₄
  have hcover : ∀ n, ∃ i, P i n := by
    intro n
    rcases exists_position (Kh n) (σ n) with h | h | h | h
    · exact ⟨0, by dsimp only [P]; exact h⟩
    · exact ⟨1, by dsimp only [P]; exact h⟩
    · exact ⟨2, by dsimp only [P]; exact h⟩
    · exact ⟨3, by dsimp only [P]; exact h⟩
  obtain ⟨i, ψ, hψ, hP⟩ :=
    DifferentialGeometry.Analysis.Calculus.exists_strict_mono_forall_of_finite_disjunction hcover
  fin_cases i <;> dsimp only [P] at hP
  · exact ⟨ψ, hψ, Or.inl hP⟩
  · exact ⟨ψ, hψ, Or.inr (Or.inl hP)⟩
  · exact ⟨ψ, hψ, Or.inr (Or.inr (Or.inl hP))⟩
  · exact ⟨ψ, hψ, Or.inr (Or.inr (Or.inr hP))⟩

theorem hasSpatialCanonicalTimeControl_iff_of_boundary {H : ObservedHistory.{u}}
    {eps C1 C2 : ℝ} {Ctime : ℝ≥0} {v : Icc (0 : ℝ) H.horizon} {z : (H.stageAt v).Carrier}
    (hb : H.time (H.activeStage v) = (v : ℝ) ∨ (v : ℝ) = H.horizon) :
    H.HasSpatialCanonicalTimeControl eps C1 C2 Ctime v z ↔
      ∃ W : SpatialCanonicalWitness (H.stageMetric (H.activeStage v) v) eps C1 C2 z,
        W.capTubeHasNeckChart eps := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun h1 h2 => ?_⟩⟩
  rcases hb with hb | hb
  · exact absurd hb h1.ne
  · exact absurd hb h2.ne

theorem not_hasSpatialCanonicalTimeControl_iff_of_boundary {H : ObservedHistory.{u}}
    {eps C1 C2 : ℝ} {Ctime : ℝ≥0} {v : Icc (0 : ℝ) H.horizon} {z : (H.stageAt v).Carrier}
    (hb : H.time (H.activeStage v) = (v : ℝ) ∨ (v : ℝ) = H.horizon) :
    ¬ H.HasSpatialCanonicalTimeControl eps C1 C2 Ctime v z ↔
      ¬ ∃ W : SpatialCanonicalWitness (H.stageMetric (H.activeStage v) v) eps C1 C2 z,
        W.capTubeHasNeckChart eps :=
  not_congr (hasSpatialCanonicalTimeControl_iff_of_boundary hb)

theorem boundary_of_stageTime (H : ObservedHistory.{u}) (m : Fin (H.eventCount + 1)) :
    H.time (H.activeStage (H.stageTime m)) = ((H.stageTime m : Icc (0 : ℝ) H.horizon) : ℝ) := by
  rw [H.activeStage_stageTime]
  rfl

theorem boundary_of_horizon (H : ObservedHistory.{u}) :
    (((⟨H.horizon, H.horizon_nonneg, le_rfl⟩ : Icc (0 : ℝ) H.horizon)) : ℝ) = H.horizon := rfl

theorem boundary_of_position (H : ObservedHistory.{u}) {σ : Icc (0 : ℝ) H.horizon}
    (h : (∃ m : Fin (H.eventCount + 1), (σ : ℝ) = H.time m) ∨ (σ : ℝ) = H.horizon) :
    H.time (H.activeStage σ) = (σ : ℝ) ∨ (σ : ℝ) = H.horizon := by
  rcases h with ⟨m, hm⟩ | h
  · refine Or.inl ?_
    have hσ : σ = H.stageTime m := Subtype.ext hm
    subst hσ
    exact H.boundary_of_stageTime m
  · exact Or.inr h

theorem not_exists_witness_of_boundary_class {Kh : ℕ → ObservedHistory.{u}}
    {eps C1 C2 : ℝ} {Ctime : ℝ≥0} {σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon}
    {y : ∀ n, ((Kh n).stageAt (σ n)).Carrier}
    (hpos : ∀ n, (∃ m : Fin ((Kh n).eventCount + 1), (σ n : ℝ) = (Kh n).time m) ∨
      (σ n : ℝ) = (Kh n).horizon)
    (hsel : ∀ n, ¬ (Kh n).HasSpatialCanonicalTimeControl eps C1 C2 Ctime (σ n) (y n)) (n : ℕ) :
    ¬ ∃ W : SpatialCanonicalWitness ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
        eps C1 C2 (y n), W.capTubeHasNeckChart eps :=
  (not_hasSpatialCanonicalTimeControl_iff_of_boundary
    ((Kh n).boundary_of_position (hpos n))).mp (hsel n)

theorem exists_strictMono_interior_or_boundary {Kh : ℕ → ObservedHistory.{u}}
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
  obtain ⟨ψ, hψ, h | h | h | h⟩ := exists_strictMono_position σ
  · exact ⟨ψ, hψ, Or.inl h⟩
  · exact ⟨ψ, hψ, Or.inr (Or.inl h)⟩
  · exact ⟨ψ, hψ, Or.inr (Or.inr fun n =>
      not_exists_witness_of_boundary_class (Kh := fun n => Kh (ψ n))
        (σ := fun n => σ (ψ n)) (y := fun n => y (ψ n)) (fun n => Or.inl (h n))
        (fun n => hsel (ψ n)) n)⟩
  · exact ⟨ψ, hψ, Or.inr (Or.inr fun n =>
      not_exists_witness_of_boundary_class (Kh := fun n => Kh (ψ n))
        (σ := fun n => σ (ψ n)) (y := fun n => y (ψ n)) (fun n => Or.inr (h n))
        (fun n => hsel (ψ n)) n)⟩

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
