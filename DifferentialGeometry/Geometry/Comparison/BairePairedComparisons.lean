module

public import Mathlib.Topology.Baire.Lemmas
public import DifferentialGeometry.Geometry.Comparison.PairedAngleLocalization
public import DifferentialGeometry.Topology.MetricSpace.BaireSelection

@[expose] public section

set_option autoImplicit false

open Set Metric Real
open scoped Topology

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem exists_dense_isGδ_all_paired_qualities
    {X : Type*} [MetricSpace X] [BaireSpace X] {m : ℕ}
    (hdense : ∀ ε : ℝ, 0 < ε → ∀ O : Set X, IsOpen O → O.Nonempty →
      ∃ q ∈ O, ∃ a b : Fin m → X, PairedAngleComparison ε {q} a b) :
    ∃ S : Set X, IsGδ S ∧ Dense S ∧
      ∀ q ∈ S, ∀ ε : ℝ, 0 < ε →
        ∃ a b : Fin m → X, PairedAngleComparison ε {q} a b := by
  let δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  let P : ℝ → Set X := fun ε =>
    {q | ∃ a b : Fin m → X, PairedAngleComparison ε {q} a b}
  let U : ℕ → Set X := fun k => interior (P (δ k))
  have hδ (k : ℕ) : 0 < δ k := by dsimp [δ]; positivity
  have hδle (k : ℕ) : δ k ≤ 1 := by
    dsimp [δ]
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hδcof : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, δ k < ε :=
    fun ε hε => exists_nat_one_div_lt hε
  have hmono : ∀ {ε η : ℝ}, 0 < ε → ε < η → P ε ⊆ P η := by
    rintro ε η _ hεη q ⟨a, b, hp⟩
    exact ⟨a, b, hp.weaken hεη.le⟩
  have hUopen : ∀ k : ℕ, IsOpen (U k) := fun _ => isOpen_interior
  have hUdense : ∀ k : ℕ, Dense (U k) := by
    intro k
    apply dense_iff_inter_open.mpr
    intro O hO hOne
    obtain ⟨q, hqO, a, b, hp⟩ := hdense (δ k / 2) (half_pos (hδ k)) O hO hOne
    have hsmall : δ k / 2 < Real.pi / 2 := by
      linarith [hδle k, Real.two_le_pi]
    obtain ⟨V, hVo, hqV, _, hpacket, _⟩ :=
      hp.exists_uniform_nhds (hδ k) (hp.not_mem_anchors (mem_singleton q) hsmall)
        (hO.mem_nhds hqO)
    have hVP : V ⊆ P (δ k) := by
      intro z hz
      refine ⟨a, b, ?_⟩
      constructor
      · intro z' hz' i
        rw [mem_singleton_iff] at hz'
        subst z'
        exact hpacket.opposite z hz i
      · intro z' hz' i j hij u hu v hv
        rw [mem_singleton_iff] at hz'
        subst z'
        exact hpacket.cross z hz i j hij u hu v hv
    exact ⟨q, hqO, (interior_maximal hVP hVo) hqV⟩
  have hUP : ∀ k : ℕ, U k ⊆ P (δ k) := fun _ => interior_subset
  exact Metric.exists_dense_isGδ_forall_of_dense_of_open_refinement hδ hδcof hmono hUopen hUdense hUP

end DifferentialGeometry.Geometry.Comparison.Toponogov
