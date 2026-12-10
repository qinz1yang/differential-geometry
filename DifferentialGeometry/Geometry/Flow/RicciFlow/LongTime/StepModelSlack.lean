module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StepModel

public section

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology Set
open Manifold DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

theorem exists_new_model_at_level {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ)
    {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (hneg : EventuallyNegativeScalar F)
    (hHG03 : ∀ H : FiniteVolumeHyperbolicModel.{u}, Nonempty (HyperbolicTruncation H))
    (hextract : ∀ w : ℝ, ThickSequenceHasHyperbolicSubsequence Hp hdec hneg w)
    (Kth wstar : ℝ) (hKw : 0 < Kth * wstar) (old : ℕ) (Hold : Fin old → FiniteVolumeHyperbolicModel.{u})
    (sold : Fin old → ℝ)
    (mold : ∀ i (t : ℝ), sold i ≤ t → (Hold i).Carrier → (postStage F.observation t).Carrier)
    (Rold : Fin old → ℝ)
    (honeD : ∀ (H : FiniteVolumeHyperbolicModel.{u}) (S : LatePointSequence F),
        IsWThickSequence S (Kth * wstar) → PointedSmoothConverges S H →
        (∀ (i : Fin old) (R : ℝ), ∃ J : ℕ, ∀ j, J ≤ j → ∀ hj : sold i ≤ (S.slices j).time,
          S.point j ∉ sliceCast (S.slices j) ''
            (mold i _ hj '' riemannianBallOf (Hold i).metric (Hold i).basepoint R)) →
        (∀ (H' : FiniteVolumeHyperbolicModel.{u}) (S' : LatePointSequence F),
          IsWThickSequence S' wstar → PointedSmoothConverges S' H' →
          (∀ (i : Fin old) (R : ℝ), ∃ J : ℕ, ∀ j, J ≤ j → ∀ hj : sold i ≤ (S'.slices j).time,
            S'.point j ∉ sliceCast (S'.slices j) ''
              (mold i _ hj '' riemannianBallOf (Hold i).metric (Hold i).basepoint R)) →
          ∀ Tr' : HyperbolicTruncation H', ∃ Tr : HyperbolicTruncation H, Tr.count ≤ Tr'.count) →
        ∃ (start : ℝ) (hstart : 0 < start) (α : ℝ → ℝ) (Ω : TopologicalSpace.Opens (ℝ × H.Carrier))
          (map : (t : ℝ) → start ≤ t → H.Carrier → (postStage F.observation t).Carrier),
          (∀ t, start ≤ t → 0 < α t) ∧ AntitoneOn α (Ici start) ∧
          (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → α t < ε) ∧
          (∀ t (ht : start ≤ t), ContMDiffOn (𝓡 3) (𝓡 3) ∞ (map t ht) (sourceSlice Ω t)) ∧
          (∀ t (ht : start ≤ t),
            IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : sourceSlice Ω t => map t ht x)) ∧
          (∀ t, start ≤ t →
            riemannianBallOf H.metric H.basepoint (2 * (α t)⁻¹) ⊆ sourceSlice Ω t) ∧
          (∀ t (ht : start ≤ t), ∀ k : ℕ, k ≤ max K ⌈(α t)⁻¹⌉₊ →
            ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * (α t)⁻¹),
              Geometry.Hyperbolic.ckErr H (postMetric F.observation t) t⁻¹ (map t ht) k p < α t) ∧
          (∀ Ω' : TopologicalSpace.Opens (ℝ × H.Carrier), Ω' ≤ Ω →
            ∀ t (_ht : start ≤ t), ∀ x ∈ sourceSlice Ω' t,
              Nonempty (PersistentModelPatch F H start α (sourceSlice Ω') map t x)) ∧
          (∀ t (ht : start ≤ t), ∀ y ∈ riemannianBallOf H.metric H.basepoint 1, ∃ r : ℝ, 0 < r ∧
            CurvatureRadius.curvatureRadius (scaleMetric t⁻¹ (inv_pos.mpr (hstart.trans_le ht))
              (postMetric F.observation t)) (map t ht y) = ENNReal.ofReal r ∧
            ENNReal.ofReal (wstar * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric t⁻¹
              (inv_pos.mpr (hstart.trans_le ht)) (postMetric F.observation t)) (map t ht y) r) ∧
          (∀ i : Fin old, ∃ T : ℝ, ∀ t (hn : start ≤ t) (hi : sold i ≤ t), T ≤ t →
            map t hn H.basepoint ∉
              mold i t hi '' riemannianBallOf (Hold i).metric (Hold i).basepoint (Rold i)))
    (hnd : ∃ S : LatePointSequence F, IsWThickSequence S (Kth * wstar) ∧
      ∀ (i : Fin old) (R : ℝ), ∃ J : ℕ, ∀ j, J ≤ j → ∀ hj : sold i ≤ (S.slices j).time,
        S.point j ∉ sliceCast (S.slices j) ''
          (mold i _ hj '' riemannianBallOf (Hold i).metric (Hold i).basepoint R))
    (hstab : ∀ n : ℕ, (∃ (H' : FiniteVolumeHyperbolicModel.{u}) (S' : LatePointSequence F),
        IsWThickSequence S' wstar ∧ PointedSmoothConverges S' H' ∧
        (∀ (i : Fin old) (R : ℝ), ∃ J : ℕ, ∀ j, J ≤ j → ∀ hj : sold i ≤ (S'.slices j).time,
          S'.point j ∉ sliceCast (S'.slices j) ''
            (mold i _ hj '' riemannianBallOf (Hold i).metric (Hold i).basepoint R)) ∧
        ∃ Tr : HyperbolicTruncation H', Tr.count = n) →
      ∃ m ≤ n, ∃ (H' : FiniteVolumeHyperbolicModel.{u}) (S' : LatePointSequence F),
        IsWThickSequence S' (Kth * wstar) ∧ PointedSmoothConverges S' H' ∧
        (∀ (i : Fin old) (R : ℝ), ∃ J : ℕ, ∀ j, J ≤ j → ∀ hj : sold i ≤ (S'.slices j).time,
          S'.point j ∉ sliceCast (S'.slices j) ''
            (mold i _ hj '' riemannianBallOf (Hold i).metric (Hold i).basepoint R)) ∧
        ∃ Tr : HyperbolicTruncation H', Tr.count = m) :
    ∃ H : FiniteVolumeHyperbolicModel.{u},
      ∃ (start : ℝ) (hstart : 0 < start) (α : ℝ → ℝ) (Ω : TopologicalSpace.Opens (ℝ × H.Carrier))
        (map : (t : ℝ) → start ≤ t → H.Carrier → (postStage F.observation t).Carrier),
        (∀ t, start ≤ t → 0 < α t) ∧ AntitoneOn α (Ici start) ∧
        (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → α t < ε) ∧
        (∀ t (ht : start ≤ t), ContMDiffOn (𝓡 3) (𝓡 3) ∞ (map t ht) (sourceSlice Ω t)) ∧
        (∀ t (ht : start ≤ t),
          IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : sourceSlice Ω t => map t ht x)) ∧
        (∀ t, start ≤ t →
          riemannianBallOf H.metric H.basepoint (2 * (α t)⁻¹) ⊆ sourceSlice Ω t) ∧
        (∀ t (ht : start ≤ t), ∀ k : ℕ, k ≤ max K ⌈(α t)⁻¹⌉₊ →
          ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * (α t)⁻¹),
            Geometry.Hyperbolic.ckErr H (postMetric F.observation t) t⁻¹ (map t ht) k p < α t) ∧
        (∀ Ω' : TopologicalSpace.Opens (ℝ × H.Carrier), Ω' ≤ Ω →
          ∀ t (_ht : start ≤ t), ∀ x ∈ sourceSlice Ω' t,
            Nonempty (PersistentModelPatch F H start α (sourceSlice Ω') map t x)) ∧
        (∀ t (ht : start ≤ t), ∀ y ∈ riemannianBallOf H.metric H.basepoint 1, ∃ r : ℝ, 0 < r ∧
          CurvatureRadius.curvatureRadius (scaleMetric t⁻¹ (inv_pos.mpr (hstart.trans_le ht))
            (postMetric F.observation t)) (map t ht y) = ENNReal.ofReal r ∧
          ENNReal.ofReal (wstar * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric t⁻¹
            (inv_pos.mpr (hstart.trans_le ht)) (postMetric F.observation t)) (map t ht y) r) ∧
        (∀ i : Fin old, ∃ T : ℝ, ∀ t (hn : start ≤ t) (hi : sold i ≤ t), T ≤ t →
          map t hn H.basepoint ∉
            mold i t hi '' riemannianBallOf (Hold i).metric (Hold i).basepoint (Rold i)) := by
  classical
  have hex : ∃ n : ℕ, ∃ (H' : FiniteVolumeHyperbolicModel.{u}) (S' : LatePointSequence F),
      IsWThickSequence S' (Kth * wstar) ∧ PointedSmoothConverges S' H' ∧
      (∀ (i : Fin old) (R : ℝ), ∃ J : ℕ, ∀ j, J ≤ j → ∀ hj : sold i ≤ (S'.slices j).time,
        S'.point j ∉ sliceCast (S'.slices j) ''
          (mold i _ hj '' riemannianBallOf (Hold i).metric (Hold i).basepoint R)) ∧
      ∃ Tr : HyperbolicTruncation H', Tr.count = n := by
    obtain ⟨S, hS, hesc⟩ := hnd
    obtain ⟨σ, hσ, M, hM⟩ := hextract (Kth * wstar) hKw S hS
    obtain ⟨Tr⟩ := hHG03 M
    exact ⟨Tr.count, M, S.subsequence σ hσ, thick_subsequence hS σ hσ, hM,
      esc_subsequence S σ hσ hesc, Tr, rfl⟩
  obtain ⟨H, S, hS, hconv, hesc, Tr0, hTr0⟩ := Nat.find_spec hex
  refine ⟨H, honeD H S hS hconv hesc ?_⟩
  intro H' S' hS' hconv' hesc' Tr'
  obtain ⟨m, hm, hPm⟩ := hstab Tr'.count ⟨H', S', hS', hconv', hesc', Tr', rfl⟩
  exact ⟨Tr0, hTr0 ▸ (Nat.find_min' hex hPm).trans hm⟩

end DifferentialGeometry.RicciFlow.LongTime
