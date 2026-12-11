module

public import DifferentialGeometry.Topology.Sequences.RatioRegime
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBadSequence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ForwardRegularSeed

public section

section

set_option autoImplicit false
noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_prepared_scalar_bad_regimes
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {pBase : CutoffParameters} {C : ClosedBirthConstants}
    (S : History.PreparedSpatialChain pBase C P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (hTower : F.tower = S.tower) (q : CutoffParameters) {delta : ℝ → ℝ} {alpha : ℝ → ℝ → ℝ}
    {A : ℝ} (hA : 0 < A) (hnot : ¬ LargerBallScalarAt F delta alpha A) :
    ∃ (idx : ℕ → ℕ)
      (t : ∀ i, Icc (0 : ℝ) (F.tower.history (idx i)).horizon)
      (p x : ∀ i, ((F.tower.history (idx i)).toHistory.stageAt (t i)).Carrier)
      (r : ℕ → ℝ),
      let R := fun i => metricScalarAt
        ((F.tower.history (idx i)).toHistory.stageMetric
          ((F.tower.history (idx i)).toHistory.activeStage (t i)) (t i)) (x i)
      (∀ i, 0 < r i) ∧ (∀ i, 0 < (t i : ℝ)) ∧
      (∀ i, 2 * r i ^ 2 < (t i : ℝ)) ∧
      (∀ i, ∀ s ∈ Icc ((t i : ℝ) / 2) (t i), delta s < alpha A s) ∧
      (∀ i, hasSmallParabolicCurvature (F.tower.history (idx i)).toHistory
        (t i) (p i) (r i)) ∧
      (∀ i, ENNReal.ofReal (A⁻¹ * r i ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume
        ((F.tower.history (idx i)).toHistory.stageMetric
          ((F.tower.history (idx i)).toHistory.activeStage (t i)) (t i)) (p i) (r i)) ∧
      (∀ i, r i ≤ Real.sqrt (t i : ℝ) / ((i : ℝ) + 1)) ∧
      (∀ i, x i ∈ riemannianBallOf
        ((F.tower.history (idx i)).toHistory.stageMetric
          ((F.tower.history (idx i)).toHistory.activeStage (t i)) (t i)) (p i) (A * r i)) ∧
      (∀ i : ℕ, (i : ℝ) + 1 < R i * r i ^ 2) ∧
      Tendsto (fun i => r i / Real.sqrt (t i : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun i => R i * r i ^ 2) atTop atTop ∧
      Tendsto (fun i => (t i : ℝ)) atTop atTop ∧
      ((∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ i, r i ≤ Λ * q.neckRadius (t i)) ∨
        ((∀ i, q.neckRadius (t i) ≤ r i) ∧
          Tendsto (fun i => r i / q.neckRadius (t i)) atTop atTop)) := by
  obtain ⟨idx, t, p, x, r, hr, ht, htime, hacc, hsmall, hvol, hscale,
    hx, hbad, hratio, hescape, hlate⟩ :=
    exists_prepared_scalar_bad_sequence S F hTower hA hnot
  obtain ⟨φ, hφ, hregime⟩ := DifferentialGeometry.Topology.Sequences.exists_ratio_bdd_or_reverse
    (r := r) (nr := fun i => q.neckRadius (t i))
    (fun i => q.neckRadius_pos _ (t i).2.1)
  refine ⟨idx ∘ φ, (fun i => t (φ i)), (fun i => p (φ i)),
    (fun i => x (φ i)), r ∘ φ, (fun i => hr (φ i)), (fun i => ht (φ i)),
    (fun i => htime (φ i)), (fun i => hacc (φ i)), (fun i => hsmall (φ i)),
    (fun i => hvol (φ i)), ?_, (fun i => hx (φ i)), ?_,
    hratio.comp hφ.tendsto_atTop, hescape.comp hφ.tendsto_atTop,
    hlate.comp hφ.tendsto_atTop, hregime⟩
  · intro i
    exact (hscale (φ i)).trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
      (by positivity) (by exact_mod_cast Nat.add_le_add_right (hφ.id_le i) 1))
  · intro i
    have hle : (i : ℝ) + 1 ≤ (φ i : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (hφ.id_le i) 1
    exact hle.trans_lt (hbad (φ i))

end DifferentialGeometry.RicciFlow.LongTime

end
end

section

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_regularized_scalar_bad_sequence
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) {A : ℝ} (hA : 0 < A)
    (idx : ℕ → ℕ)
    (t : ∀ i, Icc (0 : ℝ) (F.tower.history (idx i)).horizon)
    (p x : ∀ i, ((F.tower.history (idx i)).toHistory.stageAt (t i)).Carrier)
    (r : ℕ → ℝ) (htime : ∀ i, 2 * r i ^ 2 < (t i : ℝ))
    (hsmall : ∀ i, hasSmallParabolicCurvature (F.tower.history (idx i)).toHistory
      (t i) (p i) (r i))
    (hvol : ∀ i, ENNReal.ofReal (A⁻¹ * r i ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume
      ((F.tower.history (idx i)).toHistory.stageMetric
        ((F.tower.history (idx i)).toHistory.activeStage (t i)) (t i)) (p i) (r i))
    (hx : ∀ i, x i ∈ riemannianBallOf
      ((F.tower.history (idx i)).toHistory.stageMetric
        ((F.tower.history (idx i)).toHistory.activeStage (t i)) (t i)) (p i) (A * r i))
    (hbad : ∀ i : ℕ, (i : ℝ) + 1 < metricScalarAt
      ((F.tower.history (idx i)).toHistory.stageMetric
        ((F.tower.history (idx i)).toHistory.activeStage (t i)) (t i)) (x i) * r i ^ 2)
    (hratio : Tendsto (fun i => r i / Real.sqrt (t i : ℝ)) atTop (𝓝 0))
    (hescape : Tendsto (fun i => metricScalarAt
      ((F.tower.history (idx i)).toHistory.stageMetric
        ((F.tower.history (idx i)).toHistory.activeStage (t i)) (t i)) (x i) * r i ^ 2)
      atTop atTop)
    (hlate : Tendsto (fun i => (t i : ℝ)) atTop atTop) :
    let Anew := 32768 * Real.exp 3 * A
    let Rold := fun i => metricScalarAt
      ((F.tower.history (idx i)).toHistory.stageMetric
        ((F.tower.history (idx i)).toHistory.activeStage (t i)) (t i)) (x i)
    ∃ (N : ℕ → ℕ)
      (τ : ∀ i, Icc (0 : ℝ) (F.tower.history (N i)).horizon)
      (s : ℕ → RegularSlice F.observation)
      (p' x' : ∀ i, ((F.tower.history (N i)).toHistory.stageAt (τ i)).Carrier)
      (ρ : ℕ → ℝ),
      let Rnew := fun i => metricScalarAt
        ((F.tower.history (N i)).toHistory.stageMetric
          ((F.tower.history (N i)).toHistory.activeStage (τ i)) (τ i)) (x' i)
      (∀ i, idx i < N i) ∧ (∀ i, (t i : ℝ) < τ i) ∧
      (∀ i, (τ i : ℝ) - (t i : ℝ) < 1 / ((i : ℝ) + 1)) ∧
      (∀ i, (τ i : ℝ) ≤ 2 * (t i : ℝ)) ∧ (∀ i, (s i).time = (τ i : ℝ)) ∧
      (∀ i, (F.tower.history (idx i)).toHistory.stageAt (t i) =
        (F.tower.history (N i)).toHistory.stageAt (τ i)) ∧
      (∀ i, HEq (p' i) (p i)) ∧ (∀ i, HEq (x' i) (x i)) ∧
      (∀ i, ρ i = r i / 2) ∧ (∀ i, 0 < ρ i) ∧ (∀ i, 0 < (τ i : ℝ)) ∧
      (∀ i, 2 * ρ i ^ 2 < (τ i : ℝ)) ∧
      (∀ i, hasSmallParabolicCurvature (F.tower.history (N i)).toHistory
        (τ i) (p' i) (ρ i)) ∧
      (∀ i, ENNReal.ofReal (Anew⁻¹ * ρ i ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume
        ((F.tower.history (N i)).toHistory.stageMetric
          ((F.tower.history (N i)).toHistory.activeStage (τ i)) (τ i)) (p' i) (ρ i)) ∧
      (∀ i, x' i ∈ riemannianBallOf
        ((F.tower.history (N i)).toHistory.stageMetric
          ((F.tower.history (N i)).toHistory.activeStage (τ i)) (τ i))
        (p' i) (Anew * ρ i)) ∧
      (∀ i, Rold i / 2 ≤ Rnew i) ∧ (∀ i, 0 < Rnew i) ∧
      (∀ i, Rold i * r i ^ 2 / 8 ≤ Rnew i * ρ i ^ 2) ∧
      Tendsto (fun i => Rnew i * ρ i ^ 2) atTop atTop ∧
      Tendsto (fun i => ρ i / Real.sqrt (τ i : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun i => (τ i : ℝ)) atTop atTop ∧
      Tendsto (fun i => (τ i : ℝ) - (t i : ℝ)) atTop (𝓝 0) ∧
      ∀ q : CutoffParameters, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ((∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ i, ρ (φ i) ≤ Λ * q.neckRadius (τ (φ i))) ∨
          ((∀ i, q.neckRadius (τ (φ i)) ≤ ρ (φ i)) ∧
            Tendsto (fun i => ρ (φ i) / q.neckRadius (τ (φ i))) atTop atTop)) := by
  classical
  let Rold := fun i => metricScalarAt
    ((F.tower.history (idx i)).toHistory.stageMetric
      ((F.tower.history (idx i)).toHistory.activeStage (t i)) (t i)) (x i)
  have hr (i : ℕ) : 0 < r i := (hsmall i).1
  have ht (i : ℕ) : 0 < (t i : ℝ) :=
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg (r i))).trans_lt (htime i)
  have hRold (i : ℕ) : 0 < Rold i := by
    by_contra hnot
    have hnonpos : Rold i * r i ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hnot) (sq_nonneg (r i))
    have hhigh : (i : ℝ) + 1 < Rold i * r i ^ 2 := hbad i
    have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
    linarith
  have hsingle (i : ℕ) := exists_forward_regular_seed_same_flow F (idx i)
    (t i) (p i) (x i) (η := 1 / ((i : ℝ) + 1)) hA (ht i) (htime i)
    (hsmall i) (hvol i) (hx i) (hRold i) (by positivity)
  choose N hN τ htτ hshift hupper s hs hstage p' x' hp' hx' htime' hsmall' hvol' hball' hR'
    using hsingle
  let ρ : ℕ → ℝ := fun i => r i / 2
  let Rnew := fun i => metricScalarAt
    ((F.tower.history (N i)).toHistory.stageMetric
      ((F.tower.history (N i)).toHistory.activeStage (τ i)) (τ i)) (x' i)
  have hρ (i : ℕ) : 0 < ρ i := half_pos (hr i)
  have hτpos (i : ℕ) : 0 < (τ i : ℝ) := (ht i).trans (htτ i)
  have hRnew (i : ℕ) : 0 < Rnew i := (half_pos (hRold i)).trans_le (hR' i)
  have hproduct (i : ℕ) : Rold i * r i ^ 2 / 8 ≤ Rnew i * ρ i ^ 2 := by
    calc
      _ = (Rold i / 2) * ρ i ^ 2 := by dsimp only [ρ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hR' i) (sq_nonneg (ρ i))
  have hescape' : Tendsto (fun i => Rnew i * ρ i ^ 2) atTop atTop :=
    tendsto_atTop_mono hproduct (hescape.atTop_div_const (by norm_num : (0 : ℝ) < 8))
  have hratio' : Tendsto (fun i => ρ i / Real.sqrt (τ i : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero (fun i => div_nonneg (hρ i).le (Real.sqrt_nonneg _)) ?_ hratio
    intro i
    calc
      _ ≤ r i / Real.sqrt (τ i : ℝ) :=
        div_le_div_of_nonneg_right (by dsimp only [ρ]; linarith [hr i])
          (Real.sqrt_nonneg _)
      _ ≤ r i / Real.sqrt (t i : ℝ) :=
        div_le_div_of_nonneg_left (hr i).le (Real.sqrt_pos.mpr (ht i))
          (Real.sqrt_le_sqrt (htτ i).le)
  have hlate' : Tendsto (fun i => (τ i : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun i => (htτ i).le) hlate
  have hnat : Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hnat
  have hshift' : Tendsto (fun i => (τ i : ℝ) - (t i : ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun i => sub_nonneg.mpr (htτ i).le) (fun i => (hshift i).le) hinv
  refine ⟨N, τ, s, p', x', ρ, hN, htτ, hshift, hupper, hs, hstage, hp', hx',
    (fun _ => rfl), hρ, hτpos, htime', hsmall', hvol', hball', hR', hRnew, hproduct,
    hescape', hratio', hlate', hshift', ?_⟩
  intro q
  exact DifferentialGeometry.Topology.Sequences.exists_ratio_bdd_or_reverse
    (r := ρ) (nr := fun i => q.neckRadius (τ i))
    (fun i => q.neckRadius_pos _ (τ i).2.1)

end DifferentialGeometry.RicciFlow.LongTime
end

end

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem native_forward_split
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (A : ℝ) (hA : 0 < A)
    (idx : ℕ → ℕ) :
    let H : ℕ → EventData.ObservedHistory.{u} := fun i => (F.tower.history (idx i)).toHistory
    ∀ (t : ∀ i, Icc (0 : ℝ) (H i).horizon)
      (p x : ∀ i, ((H i).stageAt (t i)).Carrier) (r : ℕ → ℝ),
      (∀ i, 2 * r i ^ 2 < (t i : ℝ)) →
      (∀ i, hasSmallParabolicCurvature (H i) (t i) (p i) (r i)) →
      (∀ i, ENNReal.ofReal (A⁻¹ * r i ^ 3) ≤
        DifferentialGeometry.Geometry.Measure.ballVolume ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (p i) (r i)) →
      (∀ i, x i ∈ riemannianBallOf
        ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (p i) (A * r i)) →
      Tendsto (fun i => (t i : ℝ)) atTop atTop →
      Tendsto (fun i => metricScalarAt
        ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (x i) * r i ^ 2) atTop atTop →
      Tendsto (fun i => r i / Real.sqrt (t i : ℝ)) atTop (𝓝 0) →
    ∃ N : ℕ → ℕ,
    let H' : ℕ → EventData.ObservedHistory.{u} := fun i => (F.tower.history (N i)).toHistory
    ∃ (τ : ∀ i, Icc (0 : ℝ) (H' i).horizon) (s : ℕ → RegularSlice F.observation)
      (p' x' : ∀ i, ((H' i).stageAt (τ i)).Carrier) (ρ : ℕ → ℝ),
      (∀ i, (s i).time = (τ i : ℝ)) ∧
      (∀ i, 2 * ρ i ^ 2 < (τ i : ℝ)) ∧
      (∀ i, hasSmallParabolicCurvature (H' i) (τ i) (p' i) (ρ i)) ∧
      (∀ i, ENNReal.ofReal ((32768 * Real.exp 3 * A)⁻¹ * ρ i ^ 3) ≤
        DifferentialGeometry.Geometry.Measure.ballVolume ((H' i).stageMetric ((H' i).activeStage (τ i)) (τ i)) (p' i) (ρ i)) ∧
      (∀ i, x' i ∈ riemannianBallOf
        ((H' i).stageMetric ((H' i).activeStage (τ i)) (τ i)) (p' i)
          ((32768 * Real.exp 3 * A) * ρ i)) ∧
      Tendsto (fun i => (τ i : ℝ)) atTop atTop ∧
      Tendsto (fun i => metricScalarAt
        ((H' i).stageMetric ((H' i).activeStage (τ i)) (τ i)) (x' i) * ρ i ^ 2)
          atTop atTop ∧
      Tendsto (fun i => ρ i / Real.sqrt (τ i : ℝ)) atTop (𝓝 0) ∧
      ((∀ i, q.neckRadius (τ i) ≤ ρ i) ∨ (∀ i, ρ i < q.neckRadius (τ i))) := by
  intro H t p x r htime hsmall hvol hx hlate hescape hratio
  obtain ⟨φ, hφ, hbad⟩ := Filter.extraction_forall_of_eventually
    (fun n : ℕ => hescape.eventually_gt_atTop ((n : ℝ) + 1))
  have hφt := hφ.tendsto_atTop
  obtain ⟨N, τ, s, p', x', ρ, -, -, -, -, hs, -, -, -, -, -, -, htime', hsmall', hvol', hx',
      -, -, -, hRlim, hρlim, hτlim, -, -⟩ :=
    exists_regularized_scalar_bad_sequence F hA (fun i => idx (φ i))
      (fun i => t (φ i)) (fun i => p (φ i)) (fun i => x (φ i)) (fun i => r (φ i))
      (fun i => htime (φ i)) (fun i => hsmall (φ i)) (fun i => hvol (φ i))
      (fun i => hx (φ i)) hbad (hratio.comp hφt) (hescape.comp hφt) (hlate.comp hφt)
  have hor : (∃ᶠ i in atTop, q.neckRadius (τ i) ≤ ρ i) ∨
      (∃ᶠ i in atTop, ρ i < q.neckRadius (τ i)) :=
    Filter.frequently_or_distrib.mp
      (Filter.Eventually.frequently (Filter.Eventually.of_forall fun i => le_or_gt _ _))
  have key : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ((∀ i, q.neckRadius (τ (ψ i)) ≤ ρ (ψ i)) ∨
        (∀ i, ρ (ψ i) < q.neckRadius (τ (ψ i)))) := by
    rcases hor with h | h
    · obtain ⟨ψ, hψ, hP⟩ := Filter.extraction_of_frequently_atTop h
      exact ⟨ψ, hψ, Or.inl hP⟩
    · obtain ⟨ψ, hψ, hP⟩ := Filter.extraction_of_frequently_atTop h
      exact ⟨ψ, hψ, Or.inr hP⟩
  obtain ⟨ψ, hψ, hsplit⟩ := key
  have hψt := hψ.tendsto_atTop
  exact ⟨fun i => N (ψ i), fun i => τ (ψ i), fun i => s (ψ i), fun i => p' (ψ i),
    fun i => x' (ψ i), fun i => ρ (ψ i), fun i => hs (ψ i), fun i => htime' (ψ i),
    fun i => hsmall' (ψ i), fun i => hvol' (ψ i), fun i => hx' (ψ i), hτlim.comp hψt,
    hRlim.comp hψt, hρlim.comp hψt, hsplit⟩

end DifferentialGeometry.RicciFlow.LongTime
