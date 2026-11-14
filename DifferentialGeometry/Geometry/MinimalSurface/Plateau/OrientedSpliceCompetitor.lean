module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Restriction.OrientedForwardPhaseDiskSplice
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.TracePhaseAnnulus.Relative

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Analysis
open scoped Topology ContDiff Manifold NNReal ENNReal

open DifferentialGeometry.RicciFlow.LongTime

namespace DifferentialGeometry.Geometry.MinimalSurface.Plateau

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem forwardPhase_pastedDisk_trace_area
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) M) (q a : C(closedDisk, M))
    {Lq La : ℝ≥0}
    (hqLip : ∀ z w : closedDisk, riemannianEDistOf G (q z) (q w) ≤
      (Lq : ℝ≥0∞) * edist z w)
    (haLip : ∀ z w : closedDisk, riemannianEDistOf G (a z) (a w) ≤
      (La : ℝ≥0∞) * edist z w)
    (hqSmooth : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension q)
      (Metric.ball (0 : ℂ) 1))
    {r b : ℝ} (hr : 0 < r) (hrb : r < b) (hb : b < 1)
    (φ : ℝ ≃ₜ ℝ) (hφ : ContDiff ℝ ∞ (fun t : ℝ => φ t))
    (hm : StrictMono φ) (hp : ∀ t : ℝ, φ (t + 1) = φ t + 1)
    (htrace : ∀ t : ℝ, diskTrace a (t : loopCircle) =
      diskExtension q (r • (AddCircle.toCircle (φ t : loopCircle) : ℂ))) :
    ∃ F : C(closedDisk, M), diskTrace F = diskTrace q ∧
      riemannianDiskArea G F = riemannianDiskArea G q -
        riemannianArea G (diskExtension q) (Metric.closedBall (0 : ℂ) r) +
        riemannianDiskArea G a := by
  obtain ⟨F, _, -, -, -, -, -, htr, -, -, harea⟩ :=
    exists_forwardPhase_pastedDisk G q a hqLip haLip hqSmooth hr hrb hb φ hφ hm hp htrace
  exact ⟨F, htr, harea⟩

theorem relative_phase_correction_trace_area
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {v : C(closedDisk, M)} {γ : freeLoop M} {Ku : ℝ≥0}
    (hu : ∀ z w : closedDisk, riemannianEDistOf g (v z) (v w) ≤ (Ku : ℝ≥0∞) * edist z w)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => γ (t : loopCircle)))
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hm : Monotone ρ)
    (hp : ∀ t, ρ (t + 1) = ρ t + 1)
    (htrace : ∀ t : ℝ, diskTrace v (t : loopCircle) = γ (ρ t : loopCircle))
    {s ε : ℝ} (hε : 0 < ε) (hlocal : ∀ t : ℝ, |t - s| < ε → ρ t = t) :
    ∃ dFill : C(closedDisk, M), diskTrace dFill = γ ∧
      riemannianDiskArea g dFill = riemannianDiskArea g v := by
  obtain ⟨dFill, _, _, _, _, htr, harea, -, -, -⟩ :=
    exists_relative_phase_correction g hu hγ hρ hm hp htrace hε hlocal
  exact ⟨dFill, htr, harea⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem morrey_oriented_splice_competitor
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {γ : freeLoop M} {q : C(closedDisk, M)} (hq : IsMorreyDisk G γ q)
    (aOrig : C(closedDisk, M)) {Lq La : ℝ≥0}
    (hqLip : ∀ z w : closedDisk, riemannianEDistOf G (q z) (q w) ≤
      (Lq : ℝ≥0∞) * edist z w)
    (haOrigLip : ∀ z w : closedDisk, riemannianEDistOf G (aOrig z) (aOrig w) ≤
      (La : ℝ≥0∞) * edist z w)
    {r2 b : ℝ} (hr2 : 0 < r2) (hr2b : r2 < b) (hb : b < 1)
    (haOrig : IsMorreyDisk G (diskTrace (affineSubdisk q 0 r2)) aOrig)
    (hΓ : IsSmoothEmbeddedLoop (E := E) (diskTrace (affineSubdisk q 0 r2)))
    {A : ℂ → M} (hA : SmoothDiskExtension (E := E) aOrig A)
    {W : Set M} (hqW : Set.range q ⊆ W) (haOrigW : Set.range aOrig ⊆ W) :
    ∃ F : C(closedDisk, M), diskTrace F = diskTrace q ∧
      riemannianDiskArea G F = riemannianDiskArea G q ∧
      Set.range F ⊆ W ∧ DiskWeakJordanTrace γ F := by
  obtain ⟨-, -, -, -, -, -, aForward, φ, hφ, hp, -, -, -, -, -, -, F, KF, hF⟩ :=
    Embeddedness.morrey_oriented_forward_phase_splice
      G hq aOrig hqLip haOrigLip hr2 hr2b hb haOrig hΓ hA hqW haOrigW
  obtain ⟨-, -, -, -, -, htr, -, -, -, hW, hJ, -, -, -, harea⟩ := hF
  exact ⟨F, htr, harea, hW, hJ⟩

end DifferentialGeometry.Geometry.MinimalSurface.Plateau
