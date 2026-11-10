module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DuhamelWindow

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.LongTime

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

def nablaRicField (g h : SmoothRiemannianMetric I M) (p : ℕ) :
    Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (p + 2) :=
  Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (acEquiv p) (ricCovTower (I := I) g h p)

def defectJetField (g h : SmoothRiemannianMetric I M) (j : ℕ) (r : ℝ) :
    Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (j + 2) :=
  metricCovDeriv (I := I) g h j + (2 * r) • nablaRicField g h j

omit [CompleteSpace E] in
theorem nablaRicField_apply (gSeq : ℕ → ℝ → SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric I M) (p i : ℕ) (s : ℝ) (x : M) :
    nablaRicReal (I := I) gSeq h p i s x = nablaRicField (gSeq i s) h p x := by
  rw [nablaRicField, Tensor0SField.domDomCongr_apply]
  rfl

theorem defectJet_eq_field {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (h : SmoothRiemannianMetric I M) (j : ℕ) (r : ℝ) (x : M) :
    defectJet S h j r x = defectJetField (S.base.metric r) h j r x := by
  have := nablaRicField_apply (I := I) (fun _ s => S.base.metric s) h j 0 r x
  simp only [defectJet, defectJetField, this]
  rfl

theorem metricCovDeriv_succ_apply [IsManifold I 2 M]
    (g h : SmoothRiemannianMetric I M) (j : ℕ) (x : M) :
    metricCovDeriv (I := I) g h (j + 1) x =
      totalNabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (j + 2)
        (leviCivitaConnection (I := I) h) (metricCovDeriv (I := I) g h j) x := by
  have : metricCovDeriv (I := I) g h (j + 1) x =
      metricCovDerivStep (I := I) h j (metricCovDeriv (I := I) g h j) x := rfl
  rw [this, metricCovDerivStep_apply]

theorem nablaRicField_succ_apply [IsManifold I 1 M] [IsManifold I 2 M]
    (g h : SmoothRiemannianMetric I M) (p : ℕ) (x : M) :
    nablaRicField g h (p + 1) x =
      totalNabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (p + 2)
        (leviCivitaConnection (I := I) h) (nablaRicField g h p) x := by
  unfold nablaRicField
  rw [Tensor0SField.domDomCongr_apply, totalNabla0SFun_domDomCongr]
  have h1 : ricCovTower (I := I) g h (p + 1) x =
      covStep (I := I) h (2 + p) (ricCovTower (I := I) g h p) x := rfl
  rw [h1, covStep_apply]
  rfl

theorem defectJetField_succ_apply [IsManifold I 1 M] [IsManifold I 2 M]
    (g h : SmoothRiemannianMetric I M) (j : ℕ) (r : ℝ) (x : M) :
    defectJetField g h (j + 1) r x =
      totalNabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (j + 2)
        (leviCivitaConnection (I := I) h) (defectJetField g h j r) x := by
  have e1 : defectJetField g h (j + 1) r x =
      metricCovDeriv (I := I) g h (j + 1) x + (2 * r) • nablaRicField g h (j + 1) x := rfl
  rw [e1, metricCovDeriv_succ_apply, nablaRicField_succ_apply]
  unfold defectJetField
  rw [totalNabla0SFun_add, totalNabla0SFun_smul]

theorem defectJet_succ_eq_totalNabla [IsManifold I 1 M] [IsManifold I 2 M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (h : SmoothRiemannianMetric I M) (j : ℕ) (r : ℝ) (x : M) :
    defectJet S h (j + 1) r x =
      totalNabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (j + 2)
        (leviCivitaConnection (I := I) h) (defectJetField (S.base.metric r) h j r) x := by
  rw [defectJet_eq_field, defectJetField_succ_apply]

end DifferentialGeometry.RicciFlow.LongTime
