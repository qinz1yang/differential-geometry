module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HEvtLate
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitSequentialCompactness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HPRrev
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Hold
public import DifferentialGeometry.Geometry.Hyperbolic.NearIsometryRigidity
public import DifferentialGeometry.Analysis.Calculus.DyadicSmoothing

public section

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology Set
open Manifold DifferentialGeometry.RicciFlow.LongTime DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence
open TopologicalSpace Filter
open scoped Manifold ContDiff ENNReal Topology

universe u

namespace DifferentialGeometry.RicciFlow.LongTime

theorem eventually_image_ball_subset_ball_add_one_of_sliceApproximationFamily {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (hRRF : ∀ (H₀ : FiniteVolumeHyperbolicModel.{u}) (s₀ : ℝ) (K : ℕ) (α : ℝ → ℝ)
      (Ω : TopologicalSpace.Opens (ℝ × H₀.Carrier))
      (m₀ : ∀ t : ℝ, s₀ ≤ t → H₀.Carrier → (postStage F.observation t).Carrier),
      ((∀ t, s₀ ≤ t → 0 < α t) ∧ AntitoneOn α (Ici s₀) ∧
      (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → α t < ε) ∧
      (∀ t (ht : s₀ ≤ t), ContMDiffOn (𝓡 3) (𝓡 3) ∞ (m₀ t ht) (sourceSlice Ω t)) ∧
      (∀ t (ht : s₀ ≤ t),
        IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : sourceSlice Ω t => m₀ t ht x)) ∧
      (∀ t, s₀ ≤ t →
        riemannianBallOf H₀.metric H₀.basepoint (2 * (α t)⁻¹) ⊆ sourceSlice Ω t) ∧
      (∀ t (ht : s₀ ≤ t), ∀ k : ℕ, k ≤ max K ⌈(α t)⁻¹⌉₊ →
        ∀ p ∈ riemannianBallOf H₀.metric H₀.basepoint (2 * (α t)⁻¹),
          Geometry.Hyperbolic.ckErr H₀ (postMetric F.observation t) t⁻¹ (m₀ t ht) k p < α t) ∧
      (∀ t (_ht : s₀ ≤ t), ∀ x ∈ sourceSlice Ω t,
        Nonempty (PersistentModelPatch F H₀ s₀ α (sourceSlice Ω) m₀ t x))) →
      ∀ ρ : ℝ, ∃ T : ℝ, ∀ (t : ℝ) (hi : s₀ ≤ t), T ≤ t → ∃ δ : ℝ, 0 < δ ∧
        ∀ (s : ℝ) (hs : s₀ ≤ s), t ≤ s → s < t + δ →
        postStage F.observation t = postStage F.observation s →
        ∀ (x : (postStage F.observation t).Carrier) (y : (postStage F.observation s).Carrier),
          HEq x y →
          y ∈ m₀ s hs '' riemannianBallOf H₀.metric H₀.basepoint ρ →
          x ∈ m₀ t hi '' riemannianBallOf H₀.metric H₀.basepoint (ρ + 1))
    (old : ℕ) (Hold : Fin old → FiniteVolumeHyperbolicModel.{u}) (sold : Fin old → ℝ)
    (mold : ∀ i (t : ℝ), sold i ≤ t → (Hold i).Carrier → (postStage F.observation t).Carrier)
    (K : ℕ) (α : Fin old → ℝ → ℝ) (Ω : ∀ i, TopologicalSpace.Opens (ℝ × (Hold i).Carrier))
    (hb : ∀ i, ((∀ t, sold i ≤ t → 0 < α i t) ∧ AntitoneOn (α i) (Ici (sold i)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → α i t < ε) ∧
      (∀ t (ht : sold i ≤ t), ContMDiffOn (𝓡 3) (𝓡 3) ∞ (mold i t ht) (sourceSlice (Ω i) t)) ∧
      (∀ t (ht : sold i ≤ t),
        IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : sourceSlice (Ω i) t => mold i t ht x)) ∧
      (∀ t, sold i ≤ t →
        riemannianBallOf (Hold i).metric (Hold i).basepoint (2 * (α i t)⁻¹) ⊆ sourceSlice (Ω i) t) ∧
      (∀ t (ht : sold i ≤ t), ∀ k : ℕ, k ≤ max K ⌈(α i t)⁻¹⌉₊ →
        ∀ p ∈ riemannianBallOf (Hold i).metric (Hold i).basepoint (2 * (α i t)⁻¹),
          Geometry.Hyperbolic.ckErr (Hold i) (postMetric F.observation t) t⁻¹ (mold i t ht) k p < α i t) ∧
      (∀ t (_ht : sold i ≤ t), ∀ x ∈ sourceSlice (Ω i) t,
        Nonempty (PersistentModelPatch F (Hold i) (sold i) (α i) (sourceSlice (Ω i)) (mold i) t x)))) :
    (∀ (i : Fin old) (ρ : ℝ), ∃ T : ℝ, ∀ (t : ℝ) (hi : sold i ≤ t), T ≤ t → ∃ δ : ℝ, 0 < δ ∧
          ∀ (s : ℝ) (hs : sold i ≤ s), t ≤ s → s < t + δ →
          postStage F.observation t = postStage F.observation s →
          ∀ (x : (postStage F.observation t).Carrier) (y : (postStage F.observation s).Carrier),
            HEq x y →
            y ∈ mold i s hs '' riemannianBallOf (Hold i).metric (Hold i).basepoint ρ →
            x ∈ mold i t hi '' riemannianBallOf (Hold i).metric (Hold i).basepoint (ρ + 1)) :=
  fun i ρ => hRRF (Hold i) (sold i) K (α i) (Ω i) (mold i) (hb i) ρ

theorem exists_slice_approximation_family_of_compactness {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (hHG03 : ∀ H : FiniteVolumeHyperbolicModel.{u}, Nonempty (HyperbolicTruncation H))
    (hHG06 : ∀ (H : FiniteVolumeHyperbolicModel.{u}) (o : H.Carrier) (η : ℝ), 0 < η →
      ∃ ξ : ℝ, 0 < ξ ∧ ∃ n : ℕ, ξ = 1 / ((n : ℝ) + 1) ∧ η⁻¹ < ξ⁻¹ ∧
        ∀ (H' : FiniteVolumeHyperbolicModel.{u}) (Tr : HyperbolicTruncation H)
          (Tr' : HyperbolicTruncation H'), Tr.count ≤ Tr'.count →
        ∀ (U : TopologicalSpace.Opens H.Carrier) (f : H.Carrier → H'.Carrier),
          riemannianClosedBallOf H.metric o ξ⁻¹ ⊆ U →
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U →
          IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => f x) →
          (∀ k : ℕ, k ≤ n + 1 → ∀ p ∈ riemannianClosedBallOf H.metric o ξ⁻¹,
            Geometry.Hyperbolic.ckErr H H'.metric 1 f k p < ξ / 3) →
          ∃ e : H.Carrier ≃ H'.Carrier, ContMDiff (𝓡 3) (𝓡 3) ∞ e ∧
            ContMDiff (𝓡 3) (𝓡 3) ∞ e.symm ∧
            (∀ p, localPullInner H'.metric e p = H.metric.inner p) ∧
            ∀ p ∈ riemannianClosedBallOf H.metric o η⁻¹,
              riemannianEDistOf H'.metric (e p) (f p) < ENNReal.ofReal η)
    (hthickWF : ∀ wstar : ℝ, 0 < wstar → ∀ H : FiniteVolumeHyperbolicModel.{u},
      ∃ (ε₀ R₀ T₀ : ℝ) (k₀ : ℕ), 0 < ε₀ ∧ ∃ hT₀ : 0 < T₀,
        ∀ (s : ℝ) (hs : T₀ ≤ s) (q : H.Carrier → (postStage F.observation s).Carrier) (R'' : ℝ),
          R₀ ≤ R'' →
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ q (riemannianBallOf H.metric H.basepoint (4 * R'')) →
          (∀ k'' : ℕ, k'' ≤ k₀ → ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * R''),
            Geometry.Hyperbolic.ckErr H (postMetric F.observation s) s⁻¹ q k'' p < ε₀) →
          ∀ y ∈ riemannianBallOf H.metric H.basepoint (4 * R''), ∃ r : ℝ, 0 < r ∧
            CurvatureRadius.curvatureRadius (scaleMetric s⁻¹ (inv_pos.mpr (lt_of_lt_of_le hT₀ hs))
              (postMetric F.observation s)) (q y) = ENNReal.ofReal r ∧
            ENNReal.ofReal (wstar * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric s⁻¹
              (inv_pos.mpr (lt_of_lt_of_le hT₀ hs)) (postMetric F.observation s)) (q y) r)
    (hcptF : ∀ wstar : ℝ, 0 < wstar → ∀ S : LatePointSequence F, IsWThickSequence S wstar →
      ∃ σ : ℕ → ℕ, ∃ hσ : StrictMono σ, ∃ M : FiniteVolumeHyperbolicModel.{u},
        PointedSmoothConverges (S.subsequence σ hσ) M) :
    ∀ wstar : ℝ, 0 < wstar → ∀ (old : ℕ) (Hold : Fin old → FiniteVolumeHyperbolicModel.{u}) (sold : Fin old → ℝ)
      (mold : ∀ i (t : ℝ), sold i ≤ t → (Hold i).Carrier → (postStage F.observation t).Carrier)
      (H : FiniteVolumeHyperbolicModel.{u}) (S : LatePointSequence F)
      (Φ : PointedRiemannianConvergenceMaps S.pointedSeq (modelPointed H) id)
      (C : MetricConvergenceData Φ)
      (_hcan : ∀ k, C.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData Φ k),
      (∃ α : Fin old → ℝ → ℝ, (∀ i t, 0 < α i t) ∧
      (∀ i, Filter.Tendsto (α i) Filter.atTop (nhds 0)) ∧
      (∀ i t (hi : sold i ≤ t), ∃ U : TopologicalSpace.Opens (Hold i).Carrier,
        riemannianBallOf (Hold i).metric (Hold i).basepoint (2 * (α i t)⁻¹) ⊆ U ∧
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ (mold i t hi) U ∧
        IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => mold i t hi x) ∧
        ∀ k : ℕ, k ≤ ⌈(α i t)⁻¹⌉₊ →
          ∀ p ∈ riemannianBallOf (Hold i).metric (Hold i).basepoint (2 * (α i t)⁻¹),
          Geometry.Hyperbolic.ckErr (Hold i) (postMetric F.observation t) t⁻¹ (mold i t hi) k p < α i t)) →
      (∀ (i : Fin old) (ρ : ℝ), ∃ T : ℝ, ∀ (t : ℝ) (hi : sold i ≤ t), T ≤ t → ∃ δ : ℝ, 0 < δ ∧
          ∀ (s : ℝ) (hs : sold i ≤ s), t ≤ s → s < t + δ →
          postStage F.observation t = postStage F.observation s →
          ∀ (x : (postStage F.observation t).Carrier) (y : (postStage F.observation s).Carrier),
            HEq x y →
            y ∈ mold i s hs '' riemannianBallOf (Hold i).metric (Hold i).basepoint ρ →
            x ∈ mold i t hi '' riemannianBallOf (Hold i).metric (Hold i).basepoint (ρ + 1)) →
      (∀ (i : Fin old) (R : ℝ), ∃ J : ℕ, ∀ j, J ≤ j → ∀ hj : sold i ≤ (S.slices j).time,
        S.point j ∉ sliceCast (S.slices j) ''
          (mold i _ hj '' riemannianBallOf (Hold i).metric (Hold i).basepoint R)) → (∀ (H' : FiniteVolumeHyperbolicModel.{u}) (S' : LatePointSequence F),
        IsWThickSequence S' wstar → PointedSmoothConverges S' H' →
        (∀ (i : Fin old) (R : ℝ), ∃ J : ℕ, ∀ j, J ≤ j → ∀ hj : sold i ≤ (S'.slices j).time,
        S'.point j ∉ sliceCast (S'.slices j) ''
          (mold i _ hj '' riemannianBallOf (Hold i).metric (Hold i).basepoint R)) →
        ∀ Tr' : HyperbolicTruncation H', ∃ Tr : HyperbolicTruncation H, Tr.count ≤ Tr'.count) →
      ∃ β : ℝ → ℝ, (∀ t, 0 < β t) ∧ Filter.Tendsto β Filter.atTop (nhds 0) ∧
      (∃ I : ℕ, ∀ i : ℕ, I ≤ i →
        ∃ U : TopologicalSpace.Opens H.Carrier,
          riemannianBallOf H.metric H.basepoint (2 * (β (S.slices i).time)⁻¹) ⊆ U ∧
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ (sliceApprox S H Φ i) U ∧
          IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => sliceApprox S H Φ i x) ∧
          ∀ k : ℕ, k ≤ ⌈(β (S.slices i).time)⁻¹⌉₊ →
            ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * (β (S.slices i).time)⁻¹),
            Geometry.Hyperbolic.ckErr H (postMetric F.observation (S.slices i).time) (S.slices i).time⁻¹
              (sliceApprox S H Φ i) k p < β (S.slices i).time) ∧
      ∀ (ε R : ℝ) (k : ℕ), 0 < ε → 0 < R → ∃ (ε' R' : ℝ) (k' : ℕ), 0 < ε' ∧ 0 < R' ∧
        ε' ≤ ε ∧ R ≤ R' ∧ k ≤ k' ∧ ∃ Te : ℝ,
        ∀ (t t₂ : ℝ) (ht : 0 < t), Te ≤ t → t₂ = 2 * t →
        ∀ g₁ : H.Carrier → (postStage F.observation t).Carrier,
        (∃ U : TopologicalSpace.Opens H.Carrier,
          riemannianBallOf H.metric H.basepoint (2 * (β t)⁻¹) ⊆ U ∧
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ g₁ U ∧
          IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => g₁ x) ∧
          ∀ k : ℕ, k ≤ ⌈(β t)⁻¹⌉₊ → ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * (β t)⁻¹),
            Geometry.Hyperbolic.ckErr H (postMetric F.observation t) t⁻¹ g₁ k p < β t) →
        ∀ f : (s : ℝ) → s ∈ Icc t t₂ → H.Carrier → (postStage F.observation s).Carrier,
          (∀ (h0 : t ∈ Icc t t₂), ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * R'), f t h0 p = g₁ p) →
          (∀ s (hs : s ∈ Icc t t₂),
            ContMDiffOn (𝓡 3) (𝓡 3) ∞ (f s hs) (riemannianBallOf H.metric H.basepoint (4 * R')) ∧
            Set.InjOn (f s hs) (riemannianBallOf H.metric H.basepoint (4 * R')) ∧
            ∀ k'' : ℕ, k'' ≤ k' → ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * R'),
              Geometry.Hyperbolic.ckErr H (postMetric F.observation s) s⁻¹ (f s hs) k'' p < ε') →
        ∃ (E : ℝ × H.Carrier → H.Carrier)
          (g₂ : H.Carrier → (postStage F.observation t₂).Carrier),
          (∃ U : TopologicalSpace.Opens H.Carrier,
            riemannianBallOf H.metric H.basepoint (2 * (β t₂)⁻¹) ⊆ U ∧
            ContMDiffOn (𝓡 3) (𝓡 3) ∞ g₂ U ∧
            IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => g₂ x) ∧
            ∀ k : ℕ, k ≤ ⌈(β t₂)⁻¹⌉₊ → ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * (β t₂)⁻¹),
              Geometry.Hyperbolic.ckErr H (postMetric F.observation t₂) t₂⁻¹ g₂ k p < β t₂) ∧
          ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ E ∧
          (∀ μ, ContMDiff (𝓡 3) (𝓡 3) ∞ (fun p => E (μ, p)) ∧
            Function.Bijective (fun p => E (μ, p))) ∧
          (∀ p, E (0, p) = p) ∧
          (∀ μ p, p ∉ riemannianBallOf H.metric H.basepoint (4 * R) → E (μ, p) = p) ∧
          (∀ μ ∈ Icc (0 : ℝ) 1, ∀ p : H.Carrier,
            let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun r => E (r, p)) μ
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) μ).symm (1 : ℝ));
            H.metric.inner (E (μ, p)) v v ≤ ε ^ 2) ∧
          (∀ μ ∈ Icc (0 : ℝ) 1, ∀ i : ℕ, i ≤ k → ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * R),
            Geometry.Hyperbolic.ckErr H H.metric 1 (fun x => E (μ, x)) i p ≤ ε) ∧
          (∀ (h1 : t₂ ∈ Icc t t₂), ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * R), f t₂ h1 (E (1, p)) = g₂ p) ∧
          (∀ s (hs : s ∈ Icc t t₂) (μ : ℝ), ∀ y ∈ riemannianBallOf H.metric H.basepoint 1, ∃ r : ℝ, 0 < r ∧
            CurvatureRadius.curvatureRadius (scaleMetric s⁻¹ (inv_pos.mpr (lt_of_lt_of_le ht hs.1))
              (postMetric F.observation s)) (f s hs (E (μ, y))) = ENNReal.ofReal r ∧
            ENNReal.ofReal (wstar * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric s⁻¹
              (inv_pos.mpr (lt_of_lt_of_le ht hs.1)) (postMetric F.observation s))
              (f s hs (E (μ, y))) r) := by
  intro wstar hw old Hold sold mold H S Φ C hcan hgo hRR hW hMIN
  exact hEnd F H wstar 1 S Φ C hcan hHG06 exists_near_isometry_inverse (hHG03 H).some (hthickWF wstar hw H)
    (hanchor F H wstar old Hold sold mold hHG03 hHG06 hMIN
      (hold F H old Hold sold mold hHG06 (hPRrev hHG03 hHG06) hgo)
      (exists_thick_limit_with_ck_close_embedding_of_sequential_compactness F H wstar old Hold sold mold hw (hcptF wstar) (hthickWF wstar hw H)
        (hEvtLate F H wstar old Hold sold mold hRR)))

end DifferentialGeometry.RicciFlow.LongTime
