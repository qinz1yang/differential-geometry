module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedSurgeryProfileFullOfFineSpineAndCore

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Neck.SpatialCanonicalWitness

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold

open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric ThreeSpaceModel M}

theorem _root_.DifferentialGeometry.Geometry.Neck.SpatialCanonicalWitness.alternative_monoEps_neck {eps eps' C1 C2 : ℝ} {x : M}
    (W : SpatialCanonicalWitness g eps C1 C2 x) (heps : eps ≤ eps') (hsmall : eps' < 1 / 11)
    {nk' : SpatialLocalNeck g eps' x W.domain.carrier}
    (h : (W.monoEps heps hsmall).alternative = SpatialCanonicalAlternative.neck nk') :
    ∃ nk : SpatialLocalNeck g eps x W.domain.carrier,
      W.alternative = SpatialCanonicalAlternative.neck nk ∧ nk' = nk.monoEps heps hsmall := by
  change W.alternative.monoEps W.eps_pos heps hsmall = SpatialCanonicalAlternative.neck nk' at h
  cases halt : W.alternative with
  | neck data =>
    rw [halt] at h
    change SpatialCanonicalAlternative.neck (data.monoEps heps hsmall) =
      SpatialCanonicalAlternative.neck nk' at h
    cases h
    exact ⟨data, rfl, rfl⟩
  | cap data deep =>
    rw [halt] at h
    cases h
  | positive whole data sec =>
    rw [halt] at h
    cases h
  | round whole data =>
    rw [halt] at h
    cases h

end DifferentialGeometry.Geometry.Neck.SpatialCanonicalWitness

open Filter DifferentialGeometry MeasureTheory DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal Topology ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem strongCanonicalSupply_monoEps_and_constants {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ρ : ℝ → ℝ} {ε ε' C1 C2 C1' C2' : ℝ}
    (h : strongCanonicalSupply F ρ ε C1 C2) (hε : ε ≤ ε') (hsmall : ε' < 1 / 11)
    (h1 : C1 ≤ C1') (h2 : C2 ≤ C2') :
    strongCanonicalSupply F ρ ε' C1' C2' := by
  refine strongCanonicalSupply_mono ?_ h1 h2
  obtain ⟨T, hT⟩ := h
  refine ⟨T, fun s hs x hR => ?_⟩
  obtain ⟨W, hWc, hWn⟩ := hT s hs x hR
  refine ⟨W.monoEps hε hsmall, hWc.mono_eps hε hsmall hε hsmall, fun nk' heq => ?_⟩
  obtain ⟨nk, hnk, -⟩ := Geometry.Neck.SpatialCanonicalWitness.alternative_monoEps_neck W hε hsmall heq
  obtain ⟨U, hxU, a, E, S, ha, hS, hpull, hrestr, ⟨nkS⟩⟩ := hWn nk hnk
  exact ⟨U, hxU, a, E, S, ha, hS, hpull, hrestr, ⟨nkS.mono hε hsmall⟩⟩

theorem fineRatio_mem {Γ Γf : ClosedBirthConstants} (hfine : FineOf.{u} Γf Γ) :
    0 < Γf.epsilon / Γ.epsilon ∧ Γf.epsilon / Γ.epsilon ≤ 1 / 2 := by
  have h0 := Γ.epsilon_pos
  refine ⟨div_pos Γf.epsilon_pos h0, ?_⟩
  rw [div_le_iff₀ h0]
  have h1 := p6FineEta_le Γ.epsilon
  linarith [hfine.1]

theorem noncollapsed_coarsen_a3 {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {Γ Γf : ClosedBirthConstants}
    (hfine : FineOf.{u} Γf Γ) {κ : ℝ → ℝ} (hκ : ∀ t, 0 < κ t) (hκanti : Antitone κ)
    (hnc : ∀ (n : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) (n : ℝ) →
      (F.tower.history n).NoncollapsedBefore (κ t) Γf.epsilon t) :
    (∀ t, 0 < κ t * (Γf.epsilon / Γ.epsilon) ^ 3) ∧
      Antitone (fun t => κ t * (Γf.epsilon / Γ.epsilon) ^ 3) ∧
      ∀ (n : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) (n : ℝ) →
        (F.tower.history n).NoncollapsedBefore (κ t * (Γf.epsilon / Γ.epsilon) ^ 3)
          Γ.epsilon t := by
  have hc3 : 0 < (Γf.epsilon / Γ.epsilon) ^ 3 := pow_pos (fineRatio_mem hfine).1 3
  exact ⟨fun t => mul_pos (hκ t) hc3,
    fun a b hab => mul_le_mul_of_nonneg_right (hκanti hab) hc3.le,
    fun n t ht => noncollapsedBefore_coarsen _ (hκ t).le Γf.epsilon_pos
      hfine.epsilon_le (hnc n t ht)⟩

end DifferentialGeometry.RicciFlow.LongTime
