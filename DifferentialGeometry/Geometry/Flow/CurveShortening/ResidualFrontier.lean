module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolutionReduction
public import DifferentialGeometry.Geometry.Submanifold.CalculusGeometryFrontier
public import DifferentialGeometry.Geometry.Flow.CurveShortening.ContinuationReduction
public import DifferentialGeometry.Geometry.Flow.CurveShortening.GenericCurves

public section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [hBoundary : I.Boundaryless] [hT2 : T2Space M] [hCompact : CompactSpace M]
  [hNonempty : Nonempty M] [SigmaCompactSpace M]
  {D : RealTimeInterval} {a b : ℝ}

omit hBoundary hT2 hCompact hNonempty [SigmaCompactSpace M] in
theorem not_loopFamilyEmbeddedOffFinset_of_constantLoop
    (p : M) (hab : a < b) :
    ¬ LoopFamilyEmbeddedOffFinset (M := M) (fun _ : ℝ => constantLoops p) (Icc a b) := by
  rintro ⟨exceptional, hexc⟩
  have hdiff : (Icc a b \ (↑exceptional : Set ℝ)).Nonempty :=
    ((Set.Icc_infinite hab).sdiff (Finset.finite_toSet exceptional)).nonempty
  obtain ⟨t, ht, htne⟩ := hdiff
  have hinj := (hexc t ht htne).injective
  have hconst : (constantLoops p) (0 : Surgery.Topology.Circle) =
      (constantLoops p) ((1 / 2 : ℝ) : Surgery.Topology.Circle) := by
    simp [constantLoops]
  have hne : (0 : Surgery.Topology.Circle) ≠ ((1 / 2 : ℝ) : Surgery.Topology.Circle) := by
    intro h
    have h' : ((1 / 2 : ℝ) : Surgery.Topology.Circle) = 0 := h.symm
    rw [AddCircle.coe_eq_zero_of_pos_iff (p := (1 : ℝ)) one_pos (by norm_num)] at h'
    obtain ⟨n, hn⟩ := h'
    have hn' : (n : ℝ) = 1 / 2 := by simpa using hn
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0] at hn'
      norm_num at hn'
    · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpos
      linarith
  exact hne (hinj hconst)

omit [CompleteSpace E] [SigmaCompactSpace M] hT2 hCompact hNonempty hBoundary in
theorem curveShorteningUniformLocalDependence_iff_familyExtension
    (B : SmoothMetricWindow (I := I) (M := M) D a b) {d : ℝ} (had : a < d)
    (hex : ∀ c₀ : SmoothImmersion (I := I) (M := M), ∃ c : CurveMap M,
      c.IsSolutionOn B.family.metric (Icc a d) ∧ ∀ z, c z a = c₀.map z) :
    (∀ (N : ℕ) (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N),
        curveShorteningLoopFamilyExtension (I := I) (M := M) B d had e) ↔
      CurveShorteningUniformLocalDependence (I := I) (M := M) B d := by
  constructor
  · intro H
    exact curveShorteningUniformLocalDependence_of_familyExtension B had H hex
  · intro hdep N e
    exact curveShorteningLoopFamilyExtension_of_uniformLocalDependence B had e hdep

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
