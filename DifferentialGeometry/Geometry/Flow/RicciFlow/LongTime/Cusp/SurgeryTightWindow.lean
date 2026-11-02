import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.ExteriorWindowStage
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.SurgeryStaticIdentification
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Topology.Order.FiniteRangeMonotone

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.RicciFlow.Surgery DifferentialGeometry.RicciFlow.LongTime
open DifferentialGeometry.Geometry.Hyperbolic
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem exists_left_const_activeStage (H : ObservedHistory.{u}) {τ : ℝ} (hτ : 0 < τ)
    (h1 : τ ≤ H.horizon) :
    ∃ ρ > 0, ∃ F' : Fin (H.eventCount + 1), ∀ t (h0' : 0 ≤ t) (h1' : t ≤ H.horizon),
      τ - ρ < t → t < τ → H.activeStage ⟨t, h0', h1'⟩ = F' := by
  let f : ℝ → Fin (H.eventCount + 1) := fun t =>
    if h : t ∈ Icc (0 : ℝ) H.horizon then H.activeStage ⟨t, h.1, h.2⟩ else 0
  have hfin : (f '' Set.Iio τ).Finite := Set.finite_univ.subset (Set.subset_univ _)
  have hmono : MonotoneOn f (Set.Iio τ) := by
    intro t ht u hu htu
    by_cases ht0 : 0 ≤ t
    · have hu0 : 0 ≤ u := ht0.trans htu
      have hth : t ≤ H.horizon := ht.le.trans h1
      have huh : u ≤ H.horizon := hu.le.trans h1
      simp only [f, dite_eq_left (show t ∈ Icc (0 : ℝ) H.horizon from ⟨ht0, hth⟩),
        dite_eq_left (show u ∈ Icc (0 : ℝ) H.horizon from ⟨hu0, huh⟩)]
      exact H.activeStage_mono htu
    · have htneg : t < 0 := lt_of_not_ge ht0
      simp only [f, dite_eq_right (show ¬ t ∈ Icc (0 : ℝ) H.horizon from by
        rintro ⟨h, _⟩
        linarith)]
      exact Fin.zero_le _
  obtain ⟨ρ, hρ, c, hc⟩ :=
    DifferentialGeometry.Topology.exists_left_neighborhood_const_of_monotone_finite_range
      hτ hmono hfin
  refine ⟨ρ, hρ, c, ?_⟩
  intro t h0' h1' hlt hτt
  have hft : f t = H.activeStage ⟨t, h0', h1'⟩ := by
    simp only [f, dite_eq_left (show t ∈ Icc (0 : ℝ) H.horizon from ⟨h0', h1'⟩)]
  rw [← hft, hc t hlt hτt]

section Tight

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}

theorem exists_tight_window (cores : PersistentHyperbolicCores F K) {τ₀ : ℝ}
    (hτ₀ : cores.start < τ₀) (S : ∀ i, Set (cores.model i).Carrier)
    (hS : ∀ i, IsCompact (S i)) (hdom : ∀ i, S i ⊆ cores.domain i τ₀) :
    ∃ (N : ℕ) (Fs Ls : Fin ((F.observation.history N).eventCount + 1)) (hFL : Fs ≤ Ls)
      (J : Set ℝ) (U : ∀ i, Set (cores.model i).Carrier)
      (z : ∀ i, ℝ × (cores.model i).Carrier →
        (F.observation.history N).backwardSurvivorDomain Fs Ls hFL)
      (hJh : ∀ t ∈ J, 0 ≤ t ∧ t ≤ (F.observation.history N).horizon)
      (hst : ∀ t (h0 : 0 ≤ t) (h1 : t ≤ (F.observation.history N).horizon), t ∈ J →
        Fs ≤ (F.observation.history N).activeStage ⟨t, h0, h1⟩ ∧
          (F.observation.history N).activeStage ⟨t, h0, h1⟩ ≤ Ls),
      τ₀ ∈ J ∧ IsOpen J ∧ J ⊆ Ioi cores.start ∧
      (∀ i, IsOpen (U i)) ∧ (∀ i, S i ⊆ U i) ∧
      (∀ i, ∀ t ∈ J, cores.start ≤ t → U i ⊆ cores.domain i t) ∧
      (∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (z i) (J ×ˢ U i)) ∧
      (∀ i (t : ℝ) (ht : t ∈ J) (hts : cores.start ≤ t) (y : (cores.model i).Carrier),
        y ∈ U i → windowEmbed F.observation N Fs Ls hFL J hJh hst t ht (z i (t, y)) =
          cores.map i t hts y) ∧
      (∀ t (h0 : 0 ≤ t) (h1 : t ≤ (F.observation.history N).horizon), t ∈ J → t < τ₀ →
        (F.observation.history N).activeStage ⟨t, h0, h1⟩ = Fs) ∧
      (∀ t (h0 : 0 ≤ t) (h1 : t ≤ (F.observation.history N).horizon), t ∈ J → τ₀ ≤ t →
        (F.observation.history N).activeStage ⟨t, h0, h1⟩ = Ls) := by
  obtain ⟨N, Fs, Ls, hFL, J, U, D, hτJ, hJo, hJstart, -, hUo, hSU, hUd, hJh, hst⟩ :=
    exists_smoothWindow cores hτ₀ S hS hdom
  have hτ0 : 0 < τ₀ := cores.start_pos.trans hτ₀
  have h0 := (hJh τ₀ hτJ).1
  have h1 := (hJh τ₀ hτJ).2
  obtain ⟨ρ, hρ, F', hF'⟩ := exists_left_const_activeStage (F.observation.history N) hτ0 h1
  obtain ⟨δR, hδR, hR⟩ := exists_right_const_activeStage (F.observation.history N) h0 h1
  let J' : Set ℝ := J ∩ Ioo (τ₀ - ρ) (τ₀ + δR)
  have hJ'o : IsOpen J' := hJo.inter isOpen_Ioo
  have hτJ' : τ₀ ∈ J' := ⟨hτJ, by constructor <;> linarith⟩
  have hJ'sub : J' ⊆ J := inter_subset_left
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hJ'o τ₀ hτJ'
  have ht₁ : τ₀ - r / 2 ∈ J' := hball (by
    rw [Metric.mem_ball, Real.dist_eq]
    have : |τ₀ - r / 2 - τ₀| = r / 2 := by rw [abs_of_neg (by linarith)]; ring
    rw [this]; linarith)
  have hF'eq : (F.observation.history N).activeStage
      ⟨τ₀ - r / 2, (hJh _ (hJ'sub ht₁)).1, (hJh _ (hJ'sub ht₁)).2⟩ = F' :=
    hF' _ (hJh _ (hJ'sub ht₁)).1 (hJh _ (hJ'sub ht₁)).2 ht₁.2.1 (by linarith)
  have hFs : Fs ≤ F' := by
    have := (hst _ (hJh _ (hJ'sub ht₁)).1 (hJh _ (hJ'sub ht₁)).2 (hJ'sub ht₁)).1
    rwa [hF'eq] at this
  have hLs : (F.observation.history N).activeStage ⟨τ₀, h0, h1⟩ ≤ Ls := (hst τ₀ h0 h1 hτJ).2
  have hF'L : F' ≤ (F.observation.history N).activeStage ⟨τ₀, h0, h1⟩ := by
    rw [← hF'eq]
    exact (F.observation.history N).activeStage_mono
      (show (⟨τ₀ - r / 2, (hJh _ (hJ'sub ht₁)).1, (hJh _ (hJ'sub ht₁)).2⟩ :
        Icc (0 : ℝ) (F.observation.history N).horizon) ≤ ⟨τ₀, h0, h1⟩ from by
          change τ₀ - r / 2 ≤ τ₀
          linarith)
  have hleft : ∀ t (h0' : 0 ≤ t) (h1' : t ≤ (F.observation.history N).horizon), t ∈ J' → t < τ₀ →
      (F.observation.history N).activeStage ⟨t, h0', h1'⟩ = F' :=
    fun t h0' h1' ht hlt => hF' t h0' h1' ht.2.1 hlt
  have hright : ∀ t (h0' : 0 ≤ t) (h1' : t ≤ (F.observation.history N).horizon), t ∈ J' →
      τ₀ ≤ t → (F.observation.history N).activeStage ⟨t, h0', h1'⟩ =
        (F.observation.history N).activeStage ⟨τ₀, h0, h1⟩ :=
    fun t h0' h1' ht hle => hR t h0' h1' hle (by have := ht.2.2; linarith)
  have hst' : ∀ t (h0' : 0 ≤ t) (h1' : t ≤ (F.observation.history N).horizon), t ∈ J' →
      F' ≤ (F.observation.history N).activeStage ⟨t, h0', h1'⟩ ∧
        (F.observation.history N).activeStage ⟨t, h0', h1'⟩ ≤
          (F.observation.history N).activeStage ⟨τ₀, h0, h1⟩ := by
    intro t h0' h1' ht
    rcases lt_or_ge t τ₀ with hlt | hge
    · rw [hleft t h0' h1' ht hlt]; exact ⟨le_rfl, hF'L⟩
    · rw [hright t h0' h1' ht hge]; exact ⟨hF'L, le_rfl⟩
  let D' : ∀ i, SmoothDatum F.observation cores.start (cores.map i) N J' (U i) F'
      ((F.observation.history N).activeStage ⟨τ₀, h0, h1⟩) hF'L := fun i =>
    ((D i).mono hJ'sub hJ'o subset_rfl).restrictRange hF'L hFs hLs
      (fun t ht => hst' t (hJh t (hJ'sub ht)).1 (hJh t (hJ'sub ht)).2 ht)
  have hJh' : ∀ t ∈ J', 0 ≤ t ∧ t ≤ (F.observation.history N).horizon :=
    fun t ht => hJh t (hJ'sub ht)
  refine ⟨N, F', (F.observation.history N).activeStage ⟨τ₀, h0, h1⟩, hF'L, J', U,
    fun i => (D' i).z, hJh', hst', hτJ', hJ'o, fun t ht => hJstart (hJ'sub ht), hUo, hSU,
    fun i t ht hts => hUd i t (hJ'sub ht) hts, fun i => (D' i).smooth, ?_, hleft, hright⟩
  intro i t ht hts y hy
  exact windowEmbed_agrees F.observation N F'
    ((F.observation.history N).activeStage ⟨τ₀, h0, h1⟩) hF'L J' hJh' hst' (cores.map i)
    (D' i).toLocalDatum t ht y hy

end Tight

end DifferentialGeometry.RicciFlow.LongTime
