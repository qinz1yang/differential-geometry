module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPairData
public import DifferentialGeometry.Geometry.Metric.Covering.SupportPacking
public import DifferentialGeometry.Geometry.Metric.SupportComparisonLists
public import DifferentialGeometry.Geometry.Metric.Approximation.StrongEdgeSelection
public import DifferentialGeometry.Geometry.Collapse.InducedVolumeComparison

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric MeasureTheory Bundle Manifold
open scoped ENNReal Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Integral.Measure DifferentialGeometry.MetricGeometry

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Metric

variable {X : Type*} [MetricSpace X]

variable [MeasurableSpace X] [BorelSpace X]

end Metric

section Proper

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space (TangentBundle I M)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [ConnectedSpace M] [ProperSpace M] [SigmaCompactSpace M]

theorem exists_simultaneous_support_cover_proper (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) g) (hdim : Module.finrank ℝ E = 3)
    {K : Set M} (hK : IsCompact K) (S : Set M) (hSK : S ⊆ K) {r : M → ℝ} {Λ : NNReal}
    (hr : LipschitzWith Λ r) (hrpos : ∀ p, 0 < r p)
    (hsmall : (Λ : ℝ) * 2000000 ≤ 1 / 100)
    (hsec : ∀ p ∈ S, ∀ y ∈ ball p ((3 * 2000000 + 2 / 3) * r p),
      SectionalBoundedBelowAt g y (-((2000000 * r p) ^ 2)⁻¹)) :
    ∃ J : Set M, J ⊆ S ∧ J.Finite ∧ J.PairwiseDisjoint (fun p => ball p (r p / 3)) ∧
      (∀ p ∈ S, ∃ i ∈ J, ball p (r p) ⊆ ball i (2 * r i)) ∧
      ∀ x : M, ((J ∩ {i | x ∈ ball i (2000000 * r i)}).ncard : ℝ) ≤
        modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (3 * 2000000 + 2 / 3) /
          modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (1 / 3) := by
  have hRic : ∀ p ∈ S, ricciBoundedBelowOn g
      (ball p ((3 * 2000000 + 2 * (1 / 3)) * r p))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(((1 / 2000000) / r p) ^ 2))) := by
    intro p hp
    rw [hdim]
    norm_num only [Nat.reduceSub, Nat.cast_ofNat]
    apply ricciBoundedBelowOn_of_sectional_three g hdim
    intro y hy
    have h := hsec p hp y (by convert hy using 1; norm_num)
    have he : -((2000000 * r p) ^ 2)⁻¹ = -(((1 / 2000000) / r p) ^ 2) := by
      field_simp
    simpa only [hdim, Nat.reduceSub, Nat.cast_ofNat, he] using h
  have hselection : (Λ : ℝ) * 1 ≤ 1 / 100 := by
    have hn : (0 : ℝ) ≤ Λ := Λ.property
    nlinarith
  have hoverlap : (Λ : ℝ) * 2000000 ≤ 1 / 4 := by linarith
  obtain ⟨J, hJS, hfin, hdisj, hcover, hmulti⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_finite_scale_cover_of_ricci_bound_proper g hEnorm hK S hSK hr hrpos
      (Δ := 1) (C := 2000000) (q := 1 / 2000000)
      zero_lt_one (by norm_num) (by norm_num) hselection hoverlap hRic
  refine ⟨J, hJS, hfin, ?_, ?_, ?_⟩
  · simpa only [one_mul] using hdisj
  · simpa only [one_mul, mul_one] using hcover
  · convert hmulti using 1; norm_num [hdim]

theorem ncard_disjoint_family_balls_le_proper (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) g) (hdim : Module.finrank ℝ E = 3)
    {ρ : M → ℝ} {Λ : NNReal} (hρ : LipschitzWith Λ ρ) (hρpos : ∀ x, 0 < ρ x) {Δ : ℝ}
    (hΔ : 0 < Δ) (hbudget : (Λ : ℝ) * (2000000 * Δ) ≤ 1 / 4) {Je : Set M} (hfin : Je.Finite)
    (hdisj : Je.PairwiseDisjoint fun j => ball j (Δ * ρ j / 3))
    (hsec : ∀ j ∈ Je, ∀ y ∈ ball j (4 * (1 + 2 * 2000000 + 1 / 3) * Δ * ρ j),
      SectionalBoundedBelowAt g y (-((4 * (1 + 2 * 2000000 + 1 / 3) * Δ * ρ j) ^ 2)⁻¹))
    (x : M) :
    ((Je ∩ {j | x ∈ ball j (2000000 * (Δ * ρ j))}).ncard : ℝ) ≤
      modelVolume (-((1 / (4 * (1 + 2 * 2000000 + 1 / 3)) : ℝ) ^ 2)) 3
          (4 * (1 + 2 * 2000000 + 1 / 3)) /
        modelVolume (-((1 / (4 * (1 + 2 * 2000000 + 1 / 3)) : ℝ) ^ 2)) 3 (1 / 3) := by
  have hdisj' : ((hfin.toFinset : Set M)).PairwiseDisjoint
      fun j => ball (id j) (1 / 3 * Δ * ρ (id j)) := by
    rw [Set.Finite.coe_toFinset]
    convert hdisj using 2 with j
    simp only [id]
    ring_nf
  have h := DifferentialGeometry.Geometry.Metric.ncard_supports_meeting_ball_le_of_scaled_ricci_bound_proper g hEnorm
    hfin.toFinset id
    (fun j => ball j (2000000 * (Δ * ρ j))) hρ hρpos (Δ := Δ) (R := 1) (C := 2000000)
    (a := 1 / 3) (q := 1 / (4 * (1 + 2 * 2000000 + 1 / 3))) hΔ zero_le_one (by norm_num)
    (by norm_num) (by positivity) (by
      rw [max_eq_right (by nlinarith)]
      linarith) (fun j _ y hy => by
      simp only [id, mem_closedBall, mem_ball] at hy ⊢
      linarith) hdisj' x (fun j hj _ => by
      have h2 : ((3 - 1 : ℕ) : ℝ) = 2 := by norm_num
      rw [hdim, h2]
      apply ricciBoundedBelowOn_of_sectional_three g hdim
      intro y hy
      have hj' : j ∈ Je := hfin.mem_toFinset.mp hj
      have h := hsec j hj' y (by simpa only [id] using hy)
      have hρj := hρpos j
      have he : -((4 * (1 + 2 * 2000000 + 1 / 3) * Δ * ρ j) ^ 2)⁻¹ =
          -((1 / (4 * (1 + 2 * 2000000 + 1 / 3)) / (Δ * ρ (id j))) ^ 2) := by
        simp only [id]
        field_simp
      rwa [he] at h)
  rw [hdim] at h
  refine le_trans ?_ h
  have hsub : Je ∩ {j | x ∈ ball j (2000000 * (Δ * ρ j))} ⊆
      {j | j ∈ hfin.toFinset ∧ ((fun j => ball j (2000000 * (Δ * ρ j))) j ∩
        ball x (1 * Δ * ρ x)).Nonempty} := by
    intro j hj
    exact ⟨hfin.mem_toFinset.mpr hj.1, x, hj.2, mem_ball_self (by
      have := hρpos x
      positivity)⟩
  exact_mod_cast Set.ncard_le_ncard hsub
    (hfin.toFinset.finite_toSet.subset fun j hj => hj.1)

end Proper

attribute [local instance] interiorCharted interiorManifold

theorem exists_support_cover_completion (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
    (g : SmoothRiemannianMetric W.model W.Carrier)
    (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤))
    (hcomp : DifferentialGeometry.RiemannianMetricComplete (I := 𝓡 3) ĝ) :
    letI := inducedMetricSpace ĝ
    ∀ (S : Set (W.pieceInterior ⊤)), S ⊆ {x | ENNReal.ofReal 10 < distanceToBoundary W g x} →
    ∀ {r : W.pieceInterior ⊤ → ℝ} {Λ : NNReal}, LipschitzWith Λ r → (∀ p, 0 < r p) →
      (Λ : ℝ) * 2000000 ≤ 1 / 100 →
      (∀ p ∈ S, ∀ y ∈ ball p ((3 * 2000000 + 2 / 3) * r p),
        SectionalBoundedBelowAt ĝ y (-((2000000 * r p) ^ 2)⁻¹)) →
    ∃ J : Set (W.pieceInterior ⊤), J ⊆ S ∧ J.Finite ∧
      J.PairwiseDisjoint (fun p => ball p (r p / 3)) ∧
      (∀ p ∈ S, ∃ i ∈ J, ball p (r p) ⊆ ball i (2 * r i)) ∧
      ∀ x : W.pieceInterior ⊤, ((J ∩ {i | x ∈ ball i (2000000 * r i)}).ncard : ℝ) ≤
        modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (3 * 2000000 + 2 / 3) /
          modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (1 / 3) := by
  let instM_BDRY3 : MetricSpace (W.pieceInterior ⊤) := inducedMetricSpace ĝ
  intro S hS r Λ hr hrpos hsmall hsec
  have instNZ_BDRY3 : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; norm_num⟩
  let instRB_BDRY3 : RiemannianBundle
      (fun x : W.pieceInterior ⊤ ↦ TangentSpace (𝓡 3) x) := ⟨ĝ.toRiemannianMetric⟩
  obtain ⟨hRM, hEnorm, hcont⟩ := inducedMetricSpace_riemannian ĝ
  have instP_BDRY3 : ProperSpace (W.pieceInterior ⊤) :=
    inducedMetricSpace_properSpace_of_riemannianMetricComplete hcomp
  have hK := DifferentialGeometry.Geometry.Boundary.isCompact_le_distanceToBoundary W g (by norm_num : (0 : ℝ) < 10)
  exact exists_simultaneous_support_cover_proper ĝ hEnorm finrank_euclideanSpace_fin hK S
    (fun x hx => show ENNReal.ofReal 10 ≤ distanceToBoundary W g x from (hS hx).le) hr hrpos
    hsmall hsec

end DifferentialGeometry.Geometry.Collapse
