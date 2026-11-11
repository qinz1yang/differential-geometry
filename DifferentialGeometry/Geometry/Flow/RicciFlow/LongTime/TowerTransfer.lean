module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.CompactPatchEmbed

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Manifold DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.RicciFlow.Surgery DifferentialGeometry.RicciFlow.LongTime
open DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem contMDiff_carrierHomeo {A B : OrientedThreeStage.{u}} (h : A = B) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (carrierHomeo h) := by
  subst h
  exact contMDiff_id

theorem contMDiff_domMap {H K : ObservedHistory.{u}} (E : HistEmb H K)
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (E.domMap first last hle) := by
  refine (ContMDiff.subtypeVal_comp_iff _ _).mp ?_
  exact (contMDiff_carrierHomeo (E.stage_eq last)).comp contMDiff_subtype_val

theorem embed_lift_heq {H K : ObservedHistory.{u}} (E : HistEmb H K)
    {first last : Fin (H.eventCount + 1)} (ordered : first ≤ last)
    (j : Fin (H.eventCount + 1)) (hj1 : first ≤ j) (hj2 : j ≤ last)
    (j' : Fin (K.eventCount + 1)) (hj' : j' = embIdx E.le j)
    (h1 : embIdx E.le first ≤ j') (h2 : j' ≤ embIdx E.le last)
    (z : H.backwardSurvivorDomain first last ordered) :
    HEq (K.backwardSurvivorMap (embIdx E.le first) (embIdx E.le last)
      (let h : embIdx E.le first ≤ embIdx E.le last :=
        (Fin.castLE_le_castLE_iff (Nat.succ_le_succ E.le)).mpr ordered; h) j' h1 h2 (E.domMap first last ordered z))
      (H.backwardSurvivorMap first last ordered j hj1 hj2 z) := by
  subst hj'
  exact ((E.survivorMap_domMap first last ordered j hj1 hj2 z).symm ▸
    (carrierHomeo_heq (E.stage_eq j) _))

theorem tower_lift_transfer {P : OrientedThreeStage.{u}} {g : P.Metric}
    (T : ObservationTower P g) {n N : ℕ} (hnN : n ≤ N)
    {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] {S : Set X}
    {first last : Fin ((T.history n).eventCount + 1)} (ordered : first ≤ last)
    (φ : X → (T.history n).backwardSurvivorDomain first last ordered)
    (hφ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ S) :
    ∃ (first' last' : Fin ((T.history N).eventCount + 1)) (ordered' : first' ≤ last')
      (φ' : X → (T.history N).backwardSurvivorDomain first' last' ordered'),
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ' S ∧
      ∀ (r : Icc (0 : ℝ) (T.history n).horizon) (r' : Icc (0 : ℝ) (T.history N).horizon)
        (_hrr : r'.1 = r.1)
        (hr : first ≤ (T.history n).activeStage r ∧ (T.history n).activeStage r ≤ last),
        ∃ hr' : first' ≤ (T.history N).activeStage r' ∧ (T.history N).activeStage r' ≤ last',
          ∀ p : X, HEq ((T.history N).backwardSurvivorMap first' last' ordered'
              ((T.history N).activeStage r') hr'.1 hr'.2 (φ' p))
            ((T.history n).backwardSurvivorMap first last ordered
              ((T.history n).activeStage r) hr.1 hr.2 (φ p)) := by
  let E := HistEmb.tower T n N hnN
  refine ⟨embIdx E.le first, embIdx E.le last,
    (let h : embIdx E.le first ≤ embIdx E.le last :=
      (Fin.castLE_le_castLE_iff (Nat.succ_le_succ E.le)).mpr ordered; h),
    fun x => E.domMap first last ordered (φ x), ?_, ?_⟩
  · exact (contMDiff_domMap E first last ordered).comp_contMDiffOn hφ
  · intro r r' hrr hr
    have hact : (T.history N).activeStage r' = embIdx E.le ((T.history n).activeStage r) := by
      have h := E.activeStage r
      have hr'' : r' = ⟨r.1, r.2.1, r.2.2.trans E.horizon_le⟩ := Subtype.ext hrr
      rw [hr'', ← h]
    have h1 : embIdx E.le first ≤ (T.history N).activeStage r' := by
      rw [hact]; exact (Fin.castLE_le_castLE_iff (Nat.succ_le_succ E.le)).mpr hr.1
    have h2 : (T.history N).activeStage r' ≤ embIdx E.le last := by
      rw [hact]; exact (Fin.castLE_le_castLE_iff (Nat.succ_le_succ E.le)).mpr hr.2
    exact ⟨⟨h1, h2⟩, fun p =>
      embed_lift_heq E ordered _ hr.1 hr.2 _ hact h1 h2 (φ p)⟩

theorem lift_uniform {P : OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] (S : Set X)
    (W : Set ℝ) (B : ℝ → Type u) (w : ∀ r : ℝ, r ∈ W → X → B r) (s : ℝ)
    (h0 : ∃ (n : ℕ) (first last : Fin ((F.tower.history n).eventCount + 1))
      (ordered : first ≤ last) (a b : ℝ) (_ : a < s) (_ : s < b)
      (_ : b ≤ (F.tower.history n).horizon)
      (stages : ∀ r : Icc (0 : ℝ) (F.tower.history n).horizon, (r : ℝ) ∈ Ioo a b →
        first ≤ (F.tower.history n).toHistory.activeStage r ∧
          (F.tower.history n).toHistory.activeStage r ≤ last)
      (φ : X → (F.tower.history n).toHistory.backwardSurvivorDomain first last ordered),
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ S ∧
      ∀ (r : Icc (0 : ℝ) (F.tower.history n).horizon) (hr : (r : ℝ) ∈ Ioo a b)
        (hrW : (r : ℝ) ∈ W), ∀ p ∈ S,
        HEq ((F.tower.history n).toHistory.backwardSurvivorMap first last ordered
          ((F.tower.history n).toHistory.activeStage r) (stages r hr).1 (stages r hr).2 (φ p))
          (w r hrW p)) :
    ∃ (a b : ℝ) (_ : a < s) (_ : s < b) (n₀ : ℕ), b ≤ n₀ ∧ ∀ N : ℕ, n₀ ≤ N →
      ∃ (first last : Fin ((F.tower.history N).eventCount + 1))
        (ordered : first ≤ last)
        (stages : ∀ r : Icc (0 : ℝ) (F.tower.history N).horizon, (r : ℝ) ∈ Ioo a b →
          first ≤ (F.tower.history N).toHistory.activeStage r ∧
            (F.tower.history N).toHistory.activeStage r ≤ last)
        (φ : X → (F.tower.history N).toHistory.backwardSurvivorDomain first last ordered),
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ S ∧
        ∀ (r : Icc (0 : ℝ) (F.tower.history N).horizon) (hr : (r : ℝ) ∈ Ioo a b)
          (hrW : (r : ℝ) ∈ W), ∀ p ∈ S,
          HEq ((F.tower.history N).toHistory.backwardSurvivorMap first last ordered
            ((F.tower.history N).toHistory.activeStage r) (stages r hr).1 (stages r hr).2 (φ p))
            (w r hrW p) := by
  obtain ⟨n, first, last, ordered, a, b, has, hsb, hb, stages, φ, hφ, hheq⟩ := h0
  refine ⟨a, b, has, hsb, n, by simpa [F.tower.horizon_eq n] using hb, ?_⟩
  intro N hnN
  obtain ⟨first', last', ordered', φ', hφ', hT⟩ :=
    tower_lift_transfer F.observation hnN ordered φ hφ
  have hbN : ∀ r : Icc (0 : ℝ) (F.tower.history N).horizon, (r : ℝ) ∈ Ioo a b →
      (r : ℝ) ≤ (F.tower.history n).horizon := fun r hr => by
    have := F.tower.horizon_eq n
    have hb' : b ≤ (n : ℝ) := by simpa [this] using hb
    rw [this]; exact (hr.2.le.trans hb')
  let rr : ∀ r : Icc (0 : ℝ) (F.tower.history N).horizon, (r : ℝ) ∈ Ioo a b →
      Icc (0 : ℝ) (F.tower.history n).horizon := fun r hr => ⟨r.1, r.2.1, hbN r hr⟩
  refine ⟨first', last', ordered', fun r hr => (hT (rr r hr) r rfl (stages (rr r hr) hr)).choose, φ', hφ', ?_⟩
  intro r hr hrW p hp
  obtain ⟨hr', hall⟩ := hT (rr r hr) r rfl (stages (rr r hr) hr)
  exact (hall p).trans (hheq (rr r hr) hr hrW p hp)

end DifferentialGeometry.RicciFlow.LongTime
