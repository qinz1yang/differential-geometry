module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.MetricSpace.Basic
public import DifferentialGeometry.Topology.Manifold.Isotopy.BallTranslation
public import DifferentialGeometry.Topology.Manifold.EmbeddedBallContraction

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

section Isotopy

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem exists_interiorIsotopy_image_subset_of_ballChart [PreconnectedSpace M]
    (φ₀ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (hφ₀ : closedBall (0 : E) 1 ⊆ φ₀.source)
    (hφ₀I : ∀ y ∈ φ₀.target, I.IsInteriorPoint y) {O : Set M} (hO : IsOpen O)
    (hOI : (O ∩ I.interior M).Nonempty) :
    ∃ Ψ : ℝ → Diffeomorph I I M M ∞,
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Ψ q.1 q.2) ∧
      Ψ 0 = Diffeomorph.refl I M ∞ ∧
      (∃ K : Set M, IsCompact K ∧ K ⊆ I.interior M ∧ ∀ t x, x ∉ K → Ψ t x = x) ∧
      Ψ 1 '' (φ₀ '' closedBall 0 1) ⊆ O := by
  let A : Set M := φ₀ '' closedBall 0 1
  let P : M → Prop := fun p => ∀ O' : Set M, IsOpen O' → p ∈ O' →
    ∃ Ψ : ℝ → Diffeomorph I I M M ∞,
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Ψ q.1 q.2) ∧
      Ψ 0 = Diffeomorph.refl I M ∞ ∧
      (∃ K : Set M, IsCompact K ∧ K ⊆ I.interior M ∧ ∀ t x, x ∉ K → Ψ t x = x) ∧
      Ψ 1 '' A ⊆ O'
  have h0S : (0 : E) ∈ φ₀.source := hφ₀ (mem_closedBall_self zero_le_one)
  have hbase : P (φ₀ 0) := by
    intro O' hO' h0O'
    obtain ⟨ε₀, hε₀, hε₀O⟩ := Metric.isOpen_iff.mp
      (φ₀.toOpenPartialHomeomorph.isOpen_inter_preimage hO') 0 ⟨h0S, h0O'⟩
    let ε := ε₀ / 2
    have hε : 0 < ε := half_pos hε₀
    obtain ⟨J, hJ, -, hJ0, hJrad, K, hK, -, hKt, hJfix⟩ :=
      DifferentialGeometry.Topology.Manifold.exists_diffeomorphs_contracting_embedded_closedBall
        φ₀ zero_lt_one hφ₀ φ₀.open_target
        (by rintro _ ⟨x, hx, rfl⟩; exact φ₀.map_source (hφ₀ hx))
    let T₀ : ℝ := max 0 (-Real.log ε)
    have hT₀ : 0 ≤ T₀ := le_max_left _ _
    have hexp : Real.exp (-T₀) ≤ ε := by
      have h1 : -T₀ ≤ Real.log ε := by
        have := le_max_right 0 (-Real.log ε)
        linarith
      calc Real.exp (-T₀) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr h1
        _ = ε := Real.exp_log hε
    refine ⟨fun s => J (T₀ * s), ?_, ?_, ⟨K, hK, fun y hy => hφ₀I y (hKt hy),
      fun t x hx => (hJfix (T₀ * t) x hx).1⟩, ?_⟩
    · have hlin : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
          (fun q : ℝ × M => (T₀ * q.1, q.2)) :=
        ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
      exact hJ.comp hlin
    · change J (T₀ * 0) = _
      rw [mul_zero, hJ0]
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      change J (T₀ * 1) (φ₀ x) ∈ O'
      rw [mul_one, hJrad T₀ x hT₀ hx]
      have hsmall : Real.exp (-T₀) • x ∈ ball (0 : E) ε₀ := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
        calc Real.exp (-T₀) * ‖x‖ ≤ Real.exp (-T₀) * 1 :=
              mul_le_mul_of_nonneg_left hx1 (Real.exp_pos _).le
          _ ≤ ε := by rw [mul_one]; exact hexp
          _ < ε₀ := half_lt_self hε₀
      exact (hε₀O hsmall).2
  have hmove : ∀ (φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (a b : E) (δ : ℝ), 0 < δ →
      (∀ y ∈ φ.target, I.IsInteriorPoint y) →
      (∀ t ∈ Icc (0 : ℝ) 1, closedBall (a + t • (b - a)) δ ⊆ φ.source) →
      P (φ a) → P (φ b) := by
    intro φ a b δ hδ hφI htube hPa O' hO' hbO'
    have hbS : b ∈ φ.source := htube 1 ⟨zero_le_one, le_rfl⟩
      (by rw [one_smul, add_sub_cancel]; exact mem_closedBall_self hδ.le)
    have haS : a ∈ φ.source := htube 0 ⟨le_rfl, zero_le_one⟩
      (by rw [zero_smul, add_zero]; exact mem_closedBall_self hδ.le)
    obtain ⟨ε₀, hε₀, hε₀O⟩ := Metric.isOpen_iff.mp
      (φ.toOpenPartialHomeomorph.isOpen_inter_preimage hO') b ⟨hbS, hbO'⟩
    let ε := min (ε₀ / 2) (δ / 2)
    have hε : 0 < ε := lt_min (half_pos hε₀) (half_pos hδ)
    have hεδ : ε < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
    have hεε₀ : ε < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
    have haball : ball a ε ⊆ φ.source := fun z hz => htube 0 ⟨le_rfl, zero_le_one⟩
      (by rw [zero_smul, add_zero]; exact ball_subset_closedBall (_root_.Metric.ball_subset_ball hεδ.le hz))
    obtain ⟨Ψ₁, h₁, h₁0, ⟨K₁, hK₁, hK₁I, hfix₁⟩, hA₁⟩ :=
      hPa (φ '' ball a ε) (φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
        isOpen_ball haball) ⟨a, mem_ball_self hε, rfl⟩
    obtain ⟨Ψ₂, h₂, h₂0, ⟨K₂, hK₂, hK₂I, hfix₂⟩, hT⟩ :=
      exists_interiorIsotopy_translate_in_chart φ hφI hε.le hεδ htube
    obtain ⟨hs, h0, hK⟩ := interiorIsotopy_comp h₁ h₂ h₁0 h₂0 hK₁ hK₂ hK₁I hK₂I hfix₁ hfix₂
    refine ⟨fun t => (Ψ₁ t).trans (Ψ₂ t), hs, h0, hK, ?_⟩
    rintro _ ⟨p, hpA, rfl⟩
    obtain ⟨y, hy, hyp⟩ := hA₁ ⟨p, hpA, rfl⟩
    change Ψ₂ 1 (Ψ₁ 1 p) ∈ O'
    rw [← hyp, hT y (ball_subset_closedBall hy)]
    have hyb : y + (b - a) ∈ ball b ε₀ := by
      rw [mem_ball]
      have : dist (y + (b - a)) b = dist y a := by
        rw [dist_eq_norm, dist_eq_norm]
        congr 1
        abel
      rw [this]
      exact (mem_ball.mp hy).trans hεε₀
    exact (hε₀O hyb).2
  obtain ⟨q, hqO, hqI⟩ := hOI
  exact isInteriorPoint_imp_of_chart_moves hmove (hφ₀I _ (φ₀.map_source h0S)) hbase hqI O hO hqO
end Isotopy

end DifferentialGeometry.Topology.Manifold
