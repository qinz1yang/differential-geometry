module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedInteriorKernels
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeBCutoff
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimCutoffOn

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

section GlobalMap

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ vs : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

abbrev BlockTag (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂) : Type :=
  L.circle.finite_centres.toFinset ⊕ L.slim.finite_centres.toFinset ⊕
    L.edgeB.finite_centres.toFinset ⊕ Z.finite_centres.toFinset ⊕ Bool

def edgeHeight (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (x : X) : ℝ :=
  L.edgeB.smoothing x / ρ x

def edgeCutoffSum (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (x : X) : ℝ :=
  ∑ j : L.edgeB.finite_centres.toFinset, L.edgeB.cutoff j x

def edgeMarker (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (x : X) : ℝ :=
  cgpEdgeH (edgeHeight L x / Δ) * cfsRamp edgeTransition (1 / 2) 1 (edgeCutoffSum L x)

def blockRadius (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂) : BlockTag L Z → X → ℝ
  | .inl j => fun _ => ρ j
  | .inr (.inl j) => fun _ => ρ j
  | .inr (.inr (.inl j)) => fun _ => ρ j
  | .inr (.inr (.inr (.inl i))) => fun _ =>
      (Z.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius
  | .inr (.inr (.inr (.inr _))) => ρ

def blockCutoff (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂) : BlockTag L Z → X → ℝ
  | .inl j => L.circle.cutoff j
  | .inr (.inl j) => L.slim.cutoff j
  | .inr (.inr (.inl j)) => L.edgeB.cutoff j
  | .inr (.inr (.inr (.inl i))) => fun x =>
      Calculus.annularCutoff Calculus.cutoffProfile ((Z.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radial x)
  | .inr (.inr (.inr (.inr false))) => fun _ => 1
  | .inr (.inr (.inr (.inr true))) => edgeMarker L

def blockCoord (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂) : BlockTag L Z → X → ℝ²
  | .inl j =>
      let c := L.circle.chart j.1 ((Set.Finite.mem_toFinset _).mp j.2)
      letI := mX.rescale (ρ j.1)⁻¹ (inv_pos.mpr (hρ j.1))
      c.coord
  | .inr (.inl j) => fun x =>
      planeAxis ((L.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord x)
  | .inr (.inr (.inl j)) => fun x => planeAxis (L.edgeB.coord j x)
  | .inr (.inr (.inr (.inl i))) => fun x =>
      planeAxis ((Z.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radial x)
  | .inr (.inr (.inr (.inr false))) => fun _ => 0
  | .inr (.inr (.inr (.inr true))) => fun x => planeAxis (edgeHeight L x)

def globalBlockMap (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂) :
    X → BlockSpace (fun _ : BlockTag L Z => ℝ²) :=
  blockMap (blockRadius L Z) (blockCutoff L Z) (blockCoord L Z)

section Domains

variable (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
  (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂)

def edgeSmoothDomain : Set X :=
  {x | ∃ j ∈ L.edgeB.centres, x ∈ ball j (100 * Δ * ρ j) ∧ |L.edgeB.coord j x| < 10 * Δ ∧
    Δ / 10 < edgeHeight L x ∧ edgeHeight L x < 10 * Δ}

def blockDomain : BlockTag L Z → Set X
  | .inl j => ball j.1 (200 * ρ j.1)
  | .inr (.inl j) => ball j.1 (10 ^ 6 * Δ * ρ j.1)
  | .inr (.inr (.inl j)) => ball j.1 (100 * Δ * ρ j.1)
  | .inr (.inr (.inr (.inl i))) =>
      Classical.choose (Z.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radial_spec.2.1
  | .inr (.inr (.inr (.inr false))) => univ
  | .inr (.inr (.inr (.inr true))) => edgeSmoothDomain L

theorem continuous_edgeHeight : Continuous (edgeHeight L) :=
  L.edgeB.lipschitz_smoothing.continuous.div L.contMDiff_scale.continuous fun x => (hρ x).ne'

theorem isOpen_edgeSmoothDomain : IsOpen (edgeSmoothDomain L) := by
  have h : edgeSmoothDomain L = ⋃ j ∈ L.edgeB.centres, (ball j (100 * Δ * ρ j) ∩
      L.edgeB.coord j ⁻¹' Ioo (-(10 * Δ)) (10 * Δ)) ∩
      edgeHeight L ⁻¹' Ioo (Δ / 10) (10 * Δ) := by
    ext x
    simp only [edgeSmoothDomain, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_Ioo,
      abs_lt, exists_prop]
    constructor
    · rintro ⟨j, hj, hx, ⟨h1, h2⟩, h3, h4⟩
      exact ⟨j, hj, ⟨hx, h1, h2⟩, h3, h4⟩
    · rintro ⟨j, hj, ⟨hx, h1, h2⟩, h3, h4⟩
      exact ⟨j, hj, hx, ⟨h1, h2⟩, h3, h4⟩
  rw [h]
  refine isOpen_biUnion fun j hj => IsOpen.inter ?_ (isOpen_Ioo.preimage (continuous_edgeHeight L))
  exact (L.edgeB.contMDiffOn_coord hj).continuousOn.isOpen_inter_preimage isOpen_ball isOpen_Ioo

end Domains

section Pieces

variable (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
  (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂)

theorem continuous_edgeCutoffSum (hΔ : 0 < Δ)
    (hmargin : ∀ j ∈ L.edgeB.centres, tsupport (L.edgeB.cutoff j) ⊆ ball j (100 * Δ * ρ j)) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (edgeCutoffSum L) := by
  unfold edgeCutoffSum
  refine contMDiff_finsetSum fun j _ => ?_
  exact L.edgeB.contMDiff_cutoff_of_margin hΔ L.contMDiff_scale.continuous
    (hmargin j.1 ((Set.Finite.mem_toFinset _).mp j.2))

theorem exists_edgeCutoff_ne_zero_of_half_le_sum {x : X} (hx : 1 / 2 ≤ edgeCutoffSum L x) :
    ∃ j ∈ L.edgeB.centres, L.edgeB.cutoff j x ≠ 0 := by
  have hne : edgeCutoffSum L x ≠ 0 := by linarith only [hx]
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨j.1, (Set.Finite.mem_toFinset _).mp j.2, hj⟩

theorem mem_edgeSmoothDomain_of_cutoff_ne_zero (hΔ : 0 < Δ) {j x : X} (hjx : L.edgeB.cutoff j x ≠ 0)
    (h1 : Δ / 5 ≤ edgeHeight L x) (h2 : edgeHeight L x ≤ 9 * Δ) : x ∈ edgeSmoothDomain L := by
  obtain ⟨hj, hball, hcoord, -⟩ := L.edgeB.mem_of_cutoff_ne_zero hΔ hjx
  have hrj := hρ j
  refine ⟨j, hj, ?_, by linarith only [hcoord, hΔ],
    by linarith only [h1, hΔ], by linarith only [h2, hΔ]⟩
  have h := (inv_mul_lt_iff₀ hrj).mp hball
  rw [mem_ball]
  linarith only [h]

theorem contMDiff_edgeMarker (hΔ : 0 < Δ)
    (hmargin : ∀ j ∈ L.edgeB.centres, tsupport (L.edgeB.cutoff j) ⊆ ball j (100 * Δ * ρ j)) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (edgeMarker L) := by
  have hsum : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (edgeCutoffSum L) :=
    continuous_edgeCutoffSum L hΔ hmargin
  have hht := continuous_edgeHeight L
  intro x
  by_cases hx : edgeCutoffSum L x < 1 / 2
  · have h0 : edgeMarker L =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hsum.continuous.continuousAt.eventually (gt_mem_nhds hx)] with y hy
      rw [edgeMarker, cfsRamp_eq_zero (fun y hy => edgeTransition_eq_zero hy)
        (by norm_num) hy.le, mul_zero]
    exact contMDiffAt_const.congr_of_eventuallyEq h0
  rw [not_lt] at hx
  obtain ⟨j, -, hjx⟩ := exists_edgeCutoff_ne_zero_of_half_le_sum L hx
  have hcont : Continuous fun y => edgeHeight L y / Δ := hht.div_const Δ
  by_cases hlow : edgeHeight L x / Δ < 1 / 5
  · have h0 : edgeMarker L =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds hlow)] with y hy
      rw [edgeMarker, cgpEdgeH_eq_zero_of_le hy.le, zero_mul]
    exact contMDiffAt_const.congr_of_eventuallyEq h0
  by_cases hhigh : 9 < edgeHeight L x / Δ
  · have h0 : edgeMarker L =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hhigh)] with y hy
      rw [edgeMarker, cgpEdgeH_eq_zero_of_ge hy.le, zero_mul]
    exact contMDiffAt_const.congr_of_eventuallyEq h0
  rw [not_lt] at hlow hhigh
  have h1 : Δ / 5 ≤ edgeHeight L x := by
    rw [le_div_iff₀ hΔ] at hlow
    linarith only [hlow]
  have h2 : edgeHeight L x ≤ 9 * Δ := by
    rw [div_le_iff₀ hΔ] at hhigh
    exact hhigh
  obtain ⟨k, hk, hxk, hck, hk1, hk2⟩ := mem_edgeSmoothDomain_of_cutoff_ne_zero L hΔ hjx h1 h2
  have hH : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (edgeHeight L) x :=
    L.edgeB.contMDiffAt_height_of_collar hk hxk hck.le hk1.le hk2.le
  have hA : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (fun y => cgpEdgeH (edgeHeight L y / Δ)) x :=
    (cgpEdgeH_contDiff.comp (contDiff_id.div_const Δ)).contMDiff.contMDiffAt.comp x hH
  have hB : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞
      (fun y => cfsRamp edgeTransition (1 / 2) 1 (edgeCutoffSum L y)) x :=
    (contDiff_cfsRamp edgeTransition_contDiff _ _).contMDiff.contMDiffAt.comp x (hsum x)
  exact hA.mul hB

theorem tsupport_edgeMarker_subset_edgeSmoothDomain (hΔ : 0 < Δ)
    (hmargin : ∀ j ∈ L.edgeB.centres, tsupport (L.edgeB.cutoff j) ⊆ ball j (100 * Δ * ρ j)) :
    tsupport (edgeMarker L) ⊆ edgeSmoothDomain L := by
  have hsum : Continuous (edgeCutoffSum L) :=
    (continuous_edgeCutoffSum L hΔ hmargin).continuous
  have hht := continuous_edgeHeight L
  let S : Set X := {x | Δ / 5 ≤ edgeHeight L x ∧ edgeHeight L x ≤ 9 * Δ ∧ 1 / 2 ≤ edgeCutoffSum L x}
  have hS : IsClosed S :=
    (isClosed_le continuous_const hht).inter ((isClosed_le hht continuous_const).inter
      (isClosed_le continuous_const hsum))
  have hsupp : Function.support (edgeMarker L) ⊆ S := by
    intro x hx
    have hx' : edgeMarker L x ≠ 0 := hx
    rw [edgeMarker] at hx'
    have hH : cgpEdgeH (edgeHeight L x / Δ) ≠ 0 := left_ne_zero_of_mul hx'
    have hR : cfsRamp edgeTransition (1 / 2) 1 (edgeCutoffSum L x) ≠ 0 :=
      right_ne_zero_of_mul hx'
    refine ⟨?_, ?_, ?_⟩
    · by_contra hlt
      apply hH
      refine cgpEdgeH_eq_zero_of_le ?_
      rw [div_le_iff₀ hΔ]
      linarith only [not_le.mp hlt]
    · by_contra hlt
      apply hH
      refine cgpEdgeH_eq_zero_of_ge ?_
      rw [le_div_iff₀ hΔ]
      linarith only [not_le.mp hlt]
    · by_contra hlt
      exact hR (cfsRamp_eq_zero (fun y hy => edgeTransition_eq_zero hy) (by norm_num)
        (not_le.mp hlt).le)
  intro x hx
  obtain ⟨h1, h2, h3⟩ := closure_minimal hsupp hS hx
  obtain ⟨j, -, hjx⟩ := exists_edgeCutoff_ne_zero_of_half_le_sum L h3
  exact mem_edgeSmoothDomain_of_cutoff_ne_zero L hΔ hjx h1 h2

end Pieces

private theorem cgpBlockConditions_BAUGP
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂) (hΔ : 0 < Δ) (he : e ≤ 1 / 8)
    (hmargin : ∀ j ∈ L.edgeB.centres, tsupport (L.edgeB.cutoff j) ⊆ ball j (100 * Δ * ρ j)) :
    ∀ i : BlockTag L Z,
      IsOpen (blockDomain L Z i) ∧
      ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) ∞ (blockCoord L Z i) (blockDomain L Z i) ∧
      ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (blockCutoff L Z i) ∧
      ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (blockRadius L Z i) ∧
      tsupport (blockCutoff L Z i) ⊆ blockDomain L Z i := by
  have hplane : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ²) ∞ planeAxis := planeAxis.contMDiff
  intro i
  rcases i with j | j | j | i | bb
  · have hj := (Set.Finite.mem_toFinset _).mp j.2
    refine ⟨isOpen_ball, ?_, L.circle.contMDiff_cutoff j.1 hj,
      contMDiff_const, L.circle.tsupport_subset_ball j.1 hj⟩
    have hc := L.circle.chart_center j.1 hj
    have hrj := hρ j.1
    let c := L.circle.chart j.1 hj
    let mR : MetricSpace X := mX.rescale (ρ j.1)⁻¹ (inv_pos.mpr (hρ j.1))
    have hc' : c.center = j.1 := hc
    change ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) ∞ c.coord (@ball X mX.toPseudoMetricSpace j.1
      (200 * ρ j.1))
    refine c.contMDiffOn_coord.mono fun x hx => ?_
    have hd := @inv_mul_dist_lt_of_mem_ball X mX ρ j.1 x 200 hrj hx
    change (ρ j.1)⁻¹ * @dist X mX.toDist x c.center < 200
    rw [hc']
    exact hd
  · have hj := (Set.Finite.mem_toFinset _).mp j.2
    refine ⟨isOpen_ball,
      hplane.comp_contMDiffOn (L.slim.centre j.1 hj).contMDiffOn_coord,
      L.slim.contMDiff_cutoff j.1, contMDiff_const, ?_⟩
    exact (L.slim.tsupport_cutoff_subset j.1).trans
      (closedBall_subset_ball (by
        have h10 : (0 : ℝ) < 10 ^ 6 := by norm_num
        have hΔ6 : (0 : ℝ) < 10 ^ 6 * Δ := mul_pos h10 hΔ
        have hX : (0 : ℝ) < 10 ^ 6 * Δ * ρ j.1 := mul_pos hΔ6 (hρ j.1)
        calc 91 / 100 * (10 ^ 6 * Δ) * ρ j.1
            = 91 / 100 * (10 ^ 6 * Δ * ρ j.1) := by ring
          _ < 1 * (10 ^ 6 * Δ * ρ j.1) := mul_lt_mul_of_pos_right (by norm_num) hX
          _ = 10 ^ 6 * Δ * ρ j.1 := one_mul _))
  · have hj := (Set.Finite.mem_toFinset _).mp j.2
    exact ⟨isOpen_ball, hplane.comp_contMDiffOn (L.edgeB.contMDiffOn_coord hj),
      L.edgeB.contMDiff_cutoff_of_margin hΔ L.contMDiff_scale.continuous (hmargin j.1 hj),
      contMDiff_const, hmargin j.1 hj⟩
  · let z := Z.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)
    have hO := Classical.choose_spec z.radial_spec.2.1
    have hspec := z.radial_spec.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨hO.1, hplane.comp_contMDiffOn hO.2.2,
      hspec.choose_spec.2.2.1, contMDiff_const, ?_⟩
    have hts := hspec.choose_spec.2.2.2.2.2.1
    refine hts.trans (fun x hx => hO.2.1 ⟨?_, ?_⟩)
    · linarith only [hx.1, he]
    · linarith only [hx.2, he]
  · cases bb
    · exact ⟨isOpen_univ, contMDiffOn_const, contMDiff_const,
        L.contMDiff_scale, subset_univ _⟩
    · refine ⟨isOpen_edgeSmoothDomain L, ?_,
        contMDiff_edgeMarker L hΔ hmargin, L.contMDiff_scale,
        tsupport_edgeMarker_subset_edgeSmoothDomain L hΔ hmargin⟩
      refine hplane.comp_contMDiffOn fun x hx => ?_
      obtain ⟨k, hk, hxk, hck, h1, h2⟩ := hx
      exact (L.edgeB.contMDiffAt_height_of_collar hk hxk hck.le h1.le h2.le).contMDiffWithinAt

theorem contMDiff_globalBlockMap_of_edge_cutoff_tsupport_subset_ball
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂) (hΔ : 0 < Δ) (he : e ≤ 1 / 8)
    (hmargin : ∀ j ∈ L.edgeB.centres, tsupport (L.edgeB.cutoff j) ⊆ ball j (100 * Δ * ρ j)) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, BlockSpace (fun _ : BlockTag L Z => ℝ²)) ∞ (globalBlockMap L Z) := by
  have h := cgpBlockConditions_BAUGP L Z hΔ he hmargin
  exact contMDiff_blockMap (U := blockDomain L Z)
    (fun i => (h i).1) (fun i => (h i).2.1) (fun i => (h i).2.2.1)
    (fun i => (h i).2.2.2.1) (fun i => (h i).2.2.2.2)

section Identities

variable (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
  (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂)

abbrev scaleBlockTag : BlockTag L Z := .inr (.inr (.inr (.inr false)))

abbrev edgeMarkerBlockTag : BlockTag L Z := .inr (.inr (.inr (.inr true)))

abbrev edgeBlockTag (j : L.edgeB.finite_centres.toFinset) : BlockTag L Z := .inr (.inr (.inl j))

theorem globalBlockMap_scaleBlockTag_snd (p : X) : (globalBlockMap L Z p (scaleBlockTag L Z)).snd = ρ p := by
  change ρ p * 1 = ρ p
  rw [mul_one]

theorem globalBlockMap_edgeMarkerBlockTag_snd (p : X) :
    (globalBlockMap L Z p (edgeMarkerBlockTag L Z)).snd = ρ p * edgeMarker L p :=
  rfl

theorem globalBlockMap_edgeMarkerBlockTag_fst (p : X) :
    (globalBlockMap L Z p (edgeMarkerBlockTag L Z)).fst =
      (ρ p * edgeMarker L p) • planeAxis (edgeHeight L p) :=
  rfl

theorem globalBlockMap_edgeBlockTag (j : L.edgeB.finite_centres.toFinset) (p : X) :
    (globalBlockMap L Z p (edgeBlockTag L Z j)).fst =
        (ρ j * L.edgeB.cutoff j p) • planeAxis (L.edgeB.coord j p) ∧
      (globalBlockMap L Z p (edgeBlockTag L Z j)).snd = ρ j * L.edgeB.cutoff j p :=
  ⟨rfl, rfl⟩

theorem edgeHeight_nonneg (p : X) : 0 ≤ edgeHeight L p :=
  div_nonneg (L.edgeB.smoothing_nonneg p) (hρ p).le

theorem edgeCutoff_mem_Icc (hΔ : 0 < Δ) (j x : X) : L.edgeB.cutoff j x ∈ Icc (0 : ℝ) 1 := by
  by_cases h : L.edgeB.cutoff j x = 0
  · rw [h]
    exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨hj, hball, -, -⟩ := L.edgeB.mem_of_cutoff_ne_zero hΔ h
  have hx : x ∈ ball j (100 * Δ * ρ j) := by
    have hh := (inv_mul_lt_iff₀ (hρ j)).mp hball
    rw [mem_ball]
    linarith only [hh]
  rw [L.edgeB.cutoff_eq_formula hj hx]
  have h1 := intervalPlateauProfile_mem_Icc (-9) (-8) 8 9 (L.edgeB.coord j x / Δ)
  have h2 := descendingIntervalProfile_mem_Icc 8 9 (L.edgeB.smoothing x / ρ x / Δ)
  change intervalPlateauProfile (-9) (-8) 8 9 (L.edgeB.coord j x / Δ) *
    descendingIntervalProfile 8 9 (L.edgeB.smoothing x / ρ x / Δ) ∈ Icc (0 : ℝ) 1
  exact ⟨mul_nonneg h1.1 h2.1,
    (mul_le_mul_of_nonneg_right h1.2 h2.1).trans (by
      simpa only [one_mul] using h2.2)⟩

theorem edgeMarker_mem_Icc (p : X) : edgeMarker L p ∈ Icc (0 : ℝ) 1 := by
  have h1 := cgpEdgeH_mem_Icc (edgeHeight L p / Δ)
  have h2 := cfsRamp_mem_Icc edgeTransition_mem_Icc (1 / 2) 1 (edgeCutoffSum L p)
  rw [edgeMarker]
  exact ⟨mul_nonneg h1.1 h2.1,
    (mul_le_mul_of_nonneg_right h1.2 h2.1).trans (by
      simpa only [one_mul] using h2.2)⟩

theorem norm_globalBlockMap_edgeMarkerBlockTag_fst (p : X) :
    ‖(globalBlockMap L Z p (edgeMarkerBlockTag L Z)).fst‖ = ρ p * edgeHeight L p * edgeMarker L p := by
  rw [globalBlockMap_edgeMarkerBlockTag_fst, norm_smul, norm_planeAxis, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (hρ p).le (edgeMarker_mem_Icc L p).1),
    abs_of_nonneg (edgeHeight_nonneg L p)]
  exact mul_right_comm _ _ _

theorem edgeCutoff_eq_one_sub_ramp {j : X} (hj : j ∈ L.edgeB.centres) {p : X}
    (hp : p ∈ ball j (100 * Δ * ρ j)) (hη : |L.edgeB.coord j p| < 8 * Δ) (hΔ : 0 < Δ) :
    L.edgeB.cutoff j p = 1 - cfsRamp edgeTransition 8 9 (edgeHeight L p / Δ) := by
  rw [L.edgeB.cutoff_eq_formula hj hp, edgeCoordinateProfile_eq_one_sub_cfsRamp_abs,
    edgeHeightProfile_eq_one_sub_cfsRamp]
  have h0 : cfsRamp edgeTransition 8 9 |L.edgeB.coord j p / Δ| = 0 := by
    refine cfsRamp_eq_zero (fun y hy => edgeTransition_eq_zero hy) (by norm_num) ?_
    rw [abs_div, abs_of_pos hΔ, div_le_iff₀ hΔ]
    exact hη.le
  rw [h0, sub_zero, one_mul]
  rfl

theorem edgeCutoff_eq_zero_of_not_mem_ball (hΔ : 0 < Δ) {j p : X}
    (hp : p ∉ ball j (100 * Δ * ρ j)) : L.edgeB.cutoff j p = 0 := by
  by_contra h
  obtain ⟨-, hball, -, -⟩ := L.edgeB.mem_of_cutoff_ne_zero hΔ h
  apply hp
  have hh := (inv_mul_lt_iff₀ (hρ j)).mp hball
  rw [mem_ball]
  linarith only [hh]

end Identities

theorem globalBlockMap_contMDiff_and_edge_rows (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂) (hΔ : 0 < Δ) (he : e ≤ 1 / 8)
    (hmargin : ∀ j ∈ L.edgeB.centres, tsupport (L.edgeB.cutoff j) ⊆ ball j (100 * Δ * ρ j)) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, BlockSpace (fun _ : BlockTag L Z => ℝ²)) ∞ (globalBlockMap L Z) ∧
      (∀ p, (globalBlockMap L Z p (scaleBlockTag L Z)).snd = ρ p) ∧
      (∀ p, ‖(globalBlockMap L Z p (edgeMarkerBlockTag L Z)).fst‖ =
          ρ p * edgeHeight L p * edgeMarker L p ∧
        (globalBlockMap L Z p (edgeMarkerBlockTag L Z)).snd = ρ p * edgeMarker L p) ∧
      (∀ p, 0 ≤ edgeHeight L p) ∧
      (∀ p, edgeMarker L p = cgpEdgeH (edgeHeight L p / Δ) *
        cfsRamp edgeTransition (1 / 2) 1
          (∑ j : L.edgeB.finite_centres.toFinset, L.edgeB.cutoff j p)) ∧
      (∀ u, cgpEdgeH u ∈ Icc (0 : ℝ) 1) ∧
      (∀ u, 3 / 10 ≤ u → cgpEdgeH u = 1 - cfsRamp edgeTransition 8 9 u) ∧
      (∀ (j : L.edgeB.finite_centres.toFinset) p,
        (globalBlockMap L Z p (edgeBlockTag L Z j)).fst =
            (ρ j * L.edgeB.cutoff j p) • planeAxis (L.edgeB.coord j p) ∧
          (globalBlockMap L Z p (edgeBlockTag L Z j)).snd = ρ j * L.edgeB.cutoff j p) ∧
      (∀ j p, L.edgeB.cutoff j p ∈ Icc (0 : ℝ) 1) ∧
      (∀ j p, p ∉ ball j (100 * Δ * ρ j) → L.edgeB.cutoff j p = 0) ∧
      (∀ j ∈ L.edgeB.centres, ∀ p ∈ ball j (100 * Δ * ρ j), |L.edgeB.coord j p| < 8 * Δ →
        L.edgeB.cutoff j p = 1 - cfsRamp edgeTransition 8 9 (edgeHeight L p / Δ)) :=
  ⟨contMDiff_globalBlockMap_of_edge_cutoff_tsupport_subset_ball L Z hΔ he hmargin, globalBlockMap_scaleBlockTag_snd L Z,
    fun p => ⟨norm_globalBlockMap_edgeMarkerBlockTag_fst L Z p, globalBlockMap_edgeMarkerBlockTag_snd L Z p⟩,
    edgeHeight_nonneg L, fun _ => rfl, cgpEdgeH_mem_Icc, fun _ hu => cgpEdgeH_eq_of_le hu,
    globalBlockMap_edgeBlockTag L Z, fun j p => edgeCutoff_mem_Icc L hΔ j p,
    fun _ _ hp => edgeCutoff_eq_zero_of_not_mem_ball L hΔ hp,
    fun _ hj _ hp hη => edgeCutoff_eq_one_sub_ramp L hj hp hη hΔ⟩

end GlobalMap

section Wrapper

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

local instance instMetricN_C14KA_BAUGP
    (W : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (a : X) : MetricSpace (W.N a) :=
  W.instMetricN a

local instance instChartedN_C14KA_BAUGP
    (W : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (a : X) : ChartedSpace E3 (W.N a) :=
  W.instChartedN a

local instance instMetricC_C14KA_BAUGP
    (W : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (a : X) : MetricSpace (W.C a) :=
  W.instMetricC a

abbrev zeroModelGlobalBlockMap
    (W : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂) :
    X → BlockSpace (fun _ : BlockTag W W.zero => ℝ²) :=
  globalBlockMap W W.zero

theorem contMDiff_zeroModelGlobalBlockMap
    (W : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (hΔ : 0 < Δ) (he : e ≤ 1 / 8)
    (hmargin : ∀ j ∈ W.edgeB.centres, tsupport (W.edgeB.cutoff j) ⊆ ball j (100 * Δ * ρ j)) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, BlockSpace (fun _ : BlockTag W W.zero => ℝ²)) ∞
      (zeroModelGlobalBlockMap W) :=
  contMDiff_globalBlockMap_of_edge_cutoff_tsupport_subset_ball W W.zero hΔ he hmargin

end Wrapper

end DifferentialGeometry.Geometry.Collapse
