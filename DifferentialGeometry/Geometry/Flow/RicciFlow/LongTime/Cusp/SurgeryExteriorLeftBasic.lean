import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.CompactPatchDatum
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.SurgeryKernelHistory
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.SurgeryTightWindow
import DifferentialGeometry.Topology.Order.FiniteRangeMonotone

set_option autoImplicit false
noncomputable section
open Set Filter Topology Manifold DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem ker_comp_image {A B X : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace X] (e : A ≃ₜ B) (SA : Set A) (SB : Set B) (h : e '' SA = SB)
    (f : C(X, SA)) (f' : C(X, SB)) (hf : ∀ y, (f' y).1 = e (f y).1) (x : X) :
    (FundamentalGroup.map f' x).ker = (FundamentalGroup.map f x).ker := by
  let k : SA ≃ₜ SB := (e.image SA).trans (Homeomorph.setCongr h)
  have : f' = (k : C(SA, SB)).comp f := by
    ext y
    exact hf y
  rw [this]
  exact kernel_comp_homeomorph k f x

theorem agrees_cast {P : OrientedThreeStage.{u}} {g : P.Metric} (T : ObservationTower P g)
    {Hm : Type*} [TopologicalSpace Hm] {T₀ : ℝ}
    {m : ∀ t : ℝ, T₀ ≤ t → Hm → (postStage T t).Carrier} {N : ℕ} {J : Set ℝ} {U : Set Hm}
    {Fs Ls : Fin ((T.history N).eventCount + 1)} {hFL : Fs ≤ Ls}
    (D : LocalDatum T T₀ m N J U Fs Ls hFL) {u : ℝ} (hu : u ∈ J) {y : Hm} (hy : y ∈ U)
    {j : Fin ((T.history N).eventCount + 1)}
    (hj : (T.history N).activeStage ⟨u, (D.hJ u hu).2.1, (D.hJ u hu).2.2⟩ = j)
    (h1 : Fs ≤ j) (h2 : j ≤ Ls) :
    (T.history N).backwardSurvivorMap Fs Ls hFL j h1 h2 (D.z (u, y)) =
      carrierHomeo ((postStage_eq_stage_active T N ⟨u, (D.hJ u hu).2.1, (D.hJ u hu).2.2⟩).trans
        (congrArg (T.history N).stage hj)) (m u (D.hJ u hu).1 y) := by
  subst hj
  exact (carrierHomeo_eq_of_heq _ _ _ (D.agrees u hu y hy).symm).symm

theorem exists_event_split (H : ObservedHistory.{u}) {τ : ℝ} (hτ0 : 0 < τ) (h0 : 0 ≤ τ)
    (h1 : τ ≤ H.horizon) (k : Fin (H.eventCount + 1)) (hk : H.time k = τ) :
    ∃ j : Fin H.eventCount, H.time j.succ = τ ∧ H.activeStage ⟨τ, h0, h1⟩ = j.succ ∧
      ∀ (t : ℝ) (h0' : 0 ≤ t) (h1' : t ≤ H.horizon), H.time j.castSucc < t → t < τ →
        H.activeStage ⟨t, h0', h1'⟩ = j.castSucc := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [H.time_zero] at hk
    linarith
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hk0
  have hτstage : H.activeStage ⟨τ, h0, h1⟩ = j.succ := by
    apply le_antisymm
    · by_contra hcon
      push Not at hcon
      have h2 := H.activeStage_time_le ⟨τ, h0, h1⟩
      have h3 := H.time_strictMono hcon
      simp only at h2
      linarith
    · exact H.le_activeStage ⟨τ, h0, h1⟩ _ (le_of_eq hk)
  have htime_lt : H.time j.castSucc < τ := by
    rw [← hk]
    exact H.time_strictMono (Fin.castSucc_lt_succ (i := j))
  obtain ⟨ρ, hρ, F', hF'⟩ := DifferentialGeometry.RicciFlow.LongTime.exists_left_const_activeStage H hτ0 h1
  let u₀ : ℝ := (max (H.time j.castSucc) (τ - ρ) + τ) / 2
  have hmax₀ : max (H.time j.castSucc) (τ - ρ) < τ := max_lt htime_lt (by linarith)
  have hu₀_left : H.time j.castSucc < u₀ := by
    have hle : H.time j.castSucc ≤ max (H.time j.castSucc) (τ - ρ) := le_max_left _ _
    dsimp [u₀]
    linarith
  have hu₀_rho : τ - ρ < u₀ := by
    have hle : τ - ρ ≤ max (H.time j.castSucc) (τ - ρ) := le_max_right _ _
    dsimp [u₀]
    linarith
  have hu₀_lt : u₀ < τ := by
    dsimp [u₀]
    linarith
  have hu₀0 : 0 ≤ u₀ := (H.time_nonneg j.castSucc).trans hu₀_left.le
  have hu₀1 : u₀ ≤ H.horizon := hu₀_lt.le.trans h1
  have hF'u₀ : H.activeStage ⟨u₀, hu₀0, hu₀1⟩ = F' :=
    hF' u₀ hu₀0 hu₀1 hu₀_rho hu₀_lt
  have hu₀stage : H.activeStage ⟨u₀, hu₀0, hu₀1⟩ = j.castSucc := by
    apply le_antisymm
    · have h2 := H.activeStage_time_le ⟨u₀, hu₀0, hu₀1⟩
      simp only at h2
      have h3 : H.time (H.activeStage ⟨u₀, hu₀0, hu₀1⟩) < H.time j.succ := by
        rw [hk]
        exact lt_of_le_of_lt h2 hu₀_lt
      exact Fin.le_castSucc_iff.mpr (H.time_strictMono.lt_iff_lt.mp h3)
    · exact H.le_activeStage ⟨u₀, hu₀0, hu₀1⟩ _ hu₀_left.le
  have hF'eq : F' = j.castSucc := by
    rw [← hF'u₀, hu₀stage]
  refine ⟨j, hk, hτstage, ?_⟩
  intro t h0' h1' ht hτt
  let u : ℝ := (max t (τ - ρ) + τ) / 2
  have hmax : max t (τ - ρ) < τ := max_lt hτt (by linarith)
  have htu : t < u := by
    have hle : t ≤ max t (τ - ρ) := le_max_left _ _
    dsimp [u]
    linarith
  have hu_rho : τ - ρ < u := by
    have hle : τ - ρ ≤ max t (τ - ρ) := le_max_right _ _
    dsimp [u]
    linarith
  have hu_lt : u < τ := by
    dsimp [u]
    linarith
  have hu0 : 0 ≤ u := h0'.trans htu.le
  have hu1 : u ≤ H.horizon := hu_lt.le.trans h1
  have hFu : H.activeStage ⟨u, hu0, hu1⟩ = F' := hF' u hu0 hu1 hu_rho hu_lt
  have hle : H.activeStage ⟨t, h0', h1'⟩ ≤ H.activeStage ⟨u, hu0, hu1⟩ :=
    H.activeStage_mono
      (show (⟨t, h0', h1'⟩ : Icc (0 : ℝ) H.horizon) ≤ ⟨u, hu0, hu1⟩ from htu.le)
  rw [hFu, hF'eq] at hle
  exact le_antisymm hle (H.le_activeStage ⟨t, h0', h1'⟩ _ ht.le)

end DifferentialGeometry.RicciFlow.LongTime
