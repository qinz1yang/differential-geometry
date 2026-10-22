import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6ScalarBadSequenceCXSP
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6SpineInterfacesC11SP
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6OuterTwoLevelC11G7B

set_option autoImplicit false
noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow.Surgery
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_guard_or_native_subsequence_C11SP
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    {pBase : CutoffParameters} {Γf : ClosedBirthConstants}
    (S : PreparedSpatialChain pBase Γf P g) (q : CutoffParameters)
    (hdiag : ∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal_C11A S).delta t ∧
      q.neckRadius t = (chainDiagonal_C11A S).neckRadius t)
    {t r : ℕ → ℝ} (ht : ∀ n, 0 ≤ t n)
    (hsmall : ∀ n, r n ≤ Real.sqrt (t n) / ((n : ℝ) + 1)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∀ i, q.neckRadius (t (φ i)) ≤ r (φ i)) ∨ (∀ i, r (φ i) < q.neckRadius (t (φ i)))) := by
  rcases seed_guard_late_or_native_of_chainDiagonal_C11SP S q hdiag ht hsmall with
    hguard | hnative
  · obtain ⟨φ, hφ, hguard, _hlate⟩ := hguard
    exact ⟨φ, hφ, Or.inl hguard⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.mp hnative
    refine ⟨fun i => i + N, fun i j hij => Nat.add_lt_add_right hij N, Or.inr fun i => ?_⟩
    exact hN (i + N) (Nat.le_add_left N i)

theorem exists_prepared_guard_or_native_bad_sequence_C11SP
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    {pBase : CutoffParameters} {Γf : ClosedBirthConstants}
    (S : PreparedSpatialChain pBase Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (q : CutoffParameters) (hTower : F.tower = S.tower)
    (hdiag : ∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal_C11A S).delta t ∧
      q.neckRadius t = (chainDiagonal_C11A S).neckRadius t)
    {A : ℝ} (hA : 0 < A)
    (hnot : ¬ LargerBallScalarAt_C11S F q.delta (diagonalAccuracy_C11S q.delta) A) :
    ∃ (idx : ℕ → ℕ)
      (t : ∀ i, Icc (0 : ℝ) (F.tower.history (idx i)).horizon)
      (p x : ∀ i, ((F.tower.history (idx i)).toHistory.stageAt (t i)).Carrier)
      (r : ℕ → ℝ),
      let R := fun i => metricScalarAt
        ((F.tower.history (idx i)).toHistory.stageMetric
          ((F.tower.history (idx i)).toHistory.activeStage (t i)) (t i)) (x i)
      (∀ i, 0 < r i) ∧ (∀ i, 0 < (t i : ℝ)) ∧
      (∀ i, 2 * r i ^ 2 < (t i : ℝ)) ∧
      (∀ i, ∀ s ∈ Icc ((t i : ℝ) / 2) (t i),
        q.delta s < diagonalAccuracy_C11S q.delta A s) ∧
      (∀ i, hasSmallParabolicCurvature (F.tower.history (idx i)).toHistory
        (t i) (p i) (r i)) ∧
      (∀ i, ENNReal.ofReal (A⁻¹ * r i ^ 3) ≤ ballVolume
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
      ((∀ i, q.neckRadius (t i) ≤ r i) ∨ (∀ i, r i < q.neckRadius (t i))) := by
  obtain ⟨idx, t, p, x, r, hr, ht, htime, hacc, hsmall, hvol, hscale,
    hx, hbad, hratio, hescape, hlate⟩ :=
    exists_prepared_scalar_bad_sequence_CXSP S F hTower hA hnot
  obtain ⟨φ, hφ, hregime⟩ := exists_guard_or_native_subsequence_C11SP S q hdiag
    (t := fun i => (t i : ℝ)) (r := r) (fun i => (ht i).le) hscale
  have hle (i : ℕ) : (i : ℝ) + 1 ≤ (φ i : ℝ) + 1 := by
    have hi : i ≤ φ i := hφ.id_le i
    exact_mod_cast Nat.add_le_add_right hi 1
  refine ⟨idx ∘ φ, (fun i => t (φ i)), (fun i => p (φ i)), (fun i => x (φ i)),
    r ∘ φ, (fun i => hr (φ i)), (fun i => ht (φ i)), (fun i => htime (φ i)),
    (fun i => hacc (φ i)), (fun i => hsmall (φ i)), (fun i => hvol (φ i)), ?_,
    (fun i => hx (φ i)), ?_, hratio.comp hφ.tendsto_atTop,
    hescape.comp hφ.tendsto_atTop, hlate.comp hφ.tendsto_atTop, hregime⟩
  · intro i
    exact (hscale (φ i)).trans
      (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) (hle i))
  · intro i
    exact (hle i).trans_lt (hbad (φ i))

theorem regime_glue_C11SP {P : OrientedThreeStage.{u}} {g : P.Metric}
    {pB : CutoffParameters} {Γf : ClosedBirthConstants}
    (S : PreparedSpatialChain pB Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (q : CutoffParameters) (hTower : F.tower = S.tower)
    (hdiag : ∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal_C11A S).delta t ∧
      q.neckRadius t = (chainDiagonal_C11A S).neckRadius t)
    (A : ℝ) (hA : 0 < A)
    (hnot : ¬ LargerBallScalarAt_C11S F q.delta (diagonalAccuracy_C11S q.delta) A) :
    ∃ idx : ℕ → ℕ,
      let H : ℕ → ObservedHistory.{u} := fun i => (F.tower.history (idx i)).toHistory
      ∃ (t : ∀ i, Icc (0 : ℝ) (H i).horizon)
        (p x : ∀ i, ((H i).stageAt (t i)).Carrier) (r : ℕ → ℝ),
        (∀ i, 2 * r i ^ 2 < (t i : ℝ)) ∧
        (∀ i, hasSmallParabolicCurvature (H i) (t i) (p i) (r i)) ∧
        (∀ i, ENNReal.ofReal (A⁻¹ * r i ^ 3) ≤
          ballVolume ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (p i) (r i)) ∧
        (∀ i, x i ∈ riemannianBallOf
          ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (p i) (A * r i)) ∧
        Tendsto (fun i => (t i : ℝ)) atTop atTop ∧
        Tendsto (fun i => metricScalarAt
          ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (x i) * r i ^ 2) atTop atTop ∧
        ((∀ i, q.neckRadius (t i) ≤ r i) ∨ (∀ i, r i < q.neckRadius (t i))) ∧
        Tendsto (fun i => r i / Real.sqrt (t i : ℝ)) atTop (𝓝 0) := by
  obtain ⟨idx, t, p, x, r, -, -, htime, -, hsmall, hvol, -, hx, -, hratio, hescape,
    hlate, hsplit⟩ :=
    exists_prepared_guard_or_native_bad_sequence_C11SP S F q hTower hdiag hA hnot
  refine ⟨idx, ?_⟩
  exact ⟨t, p, x, r, htime, hsmall, hvol, hx, hlate, hescape, hsplit, hratio⟩

theorem fine_constants_for_spine_C11SP {Γ Γf : ClosedBirthConstants}
    (hfine : FineOf_C11G2.{u} Γf Γ) :
    C1ceil_C11SC.{u} Γf ≤ C1P6_C11GT6.{u} p6X1std_C11GT6.{u} Γ ∧
      C2ceil_C11SC.{u} Γf ≤ C2P6_C11GT6.{u} p6X2std_C11GT6.{u} Γ ∧
      Γf.Ctime ≤ p6Ctime_C11G7B.{u} Γ ∧ Γ.epsilon ≤ coneAccuracy :=
  ⟨hfine.2.1.trans (C1ceil_le_C1P6_C11GT6 p6X1std_C11GT6.{u} Γ),
    hfine.2.2.1.trans (C2ceil_le_C2P6_C11GT6 p6X2std_C11GT6.{u} Γ),
    hfine.2.2.2.trans (Ctime_le_p6Ctime_C11G7B Γ), Γ.epsilon_cone⟩

end DifferentialGeometry.RicciFlow.LongTime
