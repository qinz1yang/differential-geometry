module

public import DifferentialGeometry.Analysis.Calculus.LocalExtr.SmoothTest
public import DifferentialGeometry.Analysis.Calculus.Rademacher

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace DifferentialGeometry.Analysis.Viscosity

theorem subsolution_le_zero_of_differentiableAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {u : E → ℝ} {Ω : Set E} (hOmega : IsOpen Ω) (hu : UpperSemicontinuousOn u Ω)
    {H : E → ℝ → (E →L[ℝ] ℝ) → ℝ}
    (hsub : ∀ y ∈ Ω, ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      IsLocalMax (fun z => u z - φ z) y → H y (u y) (fderiv ℝ φ y) ≤ 0)
    {x : E} (hx : x ∈ Ω) (hd : DifferentiableAt ℝ u x)
    (hH : LowerSemicontinuousAt (fun q : E × ℝ × (E →L[ℝ] ℝ) => H q.1 q.2.1 q.2.2)
      (x, u x, fderiv ℝ u x)) :
    H x (u x) (fderiv ℝ u x) ≤ 0 := by
  by_contra hn
  have hpos : 0 < H x (u x) (fderiv ℝ u x) := lt_of_not_ge hn
  have hJ : ContinuousAt
      (fun q : E × (E →L[ℝ] ℝ) => (q.1, u q.1, q.2)) (x, fderiv ℝ u x) :=
    continuousAt_fst.prodMk ((hd.continuousAt.comp continuousAt_fst).prodMk continuousAt_snd)
  have hn : ∀ᶠ q : E × (E →L[ℝ] ℝ) in 𝓝 (x, fderiv ℝ u x),
      0 < H q.1 (u q.1) q.2 := hJ (hH 0 hpos)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hn
  obtain ⟨y, hy, φ, hφ, hm, hp⟩ :=
    Calculus.exists_contDiff_isLocalMax_fderiv_near hOmega hu hx hd hr
  have hj : (y, fderiv ℝ φ y) ∈ Metric.ball (x, fderiv ℝ u x) r := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hy.1, by simpa only [dist_eq_norm] using hp⟩
  exact (not_lt_of_ge (hsub y hy.2 φ hφ hm)) (hball hj)

theorem ae_subsolution_le_zero_of_locallyLipschitzOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {u : E → ℝ} {Ω : Set E} (hOmega : IsOpen Ω) (hu : LocallyLipschitzOn Ω u)
    {H : E → ℝ → (E →L[ℝ] ℝ) → ℝ}
    (hsub : ∀ y ∈ Ω, ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      IsLocalMax (fun z => u z - φ z) y → H y (u y) (fderiv ℝ φ y) ≤ 0)
    (hH : LowerSemicontinuousOn (fun q : E × ℝ × (E →L[ℝ] ℝ) => H q.1 q.2.1 q.2.2)
      (Ω ×ˢ univ)) :
    ∀ᵐ x ∂μ.restrict Ω, H x (u x) (fderiv ℝ u x) ≤ 0 := by
  filter_upwards [hu.ae_differentiableAt hOmega, ae_restrict_mem hOmega.measurableSet]
    with x hd hx
  apply DifferentialGeometry.Analysis.Viscosity.subsolution_le_zero_of_differentiableAt hOmega
    hu.continuousOn.upperSemicontinuousOn hsub hx hd
  intro a ha
  have h := hH (x, u x, fderiv ℝ u x) ⟨hx, mem_univ _⟩ a ha
  rwa [(hOmega.prod isOpen_univ).nhdsWithin_eq ⟨hx, mem_univ _⟩] at h

end DifferentialGeometry.Analysis.Viscosity
