module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import DifferentialGeometry.Topology.Ehresmann.WholeDiskTransport
public import DifferentialGeometry.Topology.Maps.SaturatedFaces

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Collapse.EdgeDisk

open DifferentialGeometry.Topology

variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace Y] [ChartedSpace H Y]
  {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]

omit [ChartedSpace H Y] [TopologicalSpace B] [ChartedSpace HB B] in
theorem edgePiece_saturated (O : Set Y) (proj : O → B) (height : O → ℝ) (L : ℝ)
    (M₂ : Set Y)
    (hconn : ∀ c, IsPreconnected (Subtype.val '' {x : O | proj x = c ∧ height x ≤ L}))
    (hface : ∀ c, (Subtype.val '' {x : O | proj x = c ∧ height x ≤ L} ∩ frontier M₂).Nonempty →
      Subtype.val '' {x : O | proj x = c ∧ height x ≤ L} ⊆ M₂) :
    M₂ ∩ Subtype.val '' {x : O | height x ≤ L} =
      Subtype.val '' {x : O | proj x ∈ proj '' {x : O | (x : Y) ∈ M₂ ∧ height x ≤ L} ∧
        height x ≤ L} := by
  apply Subset.antisymm
  · rintro _ ⟨hM, x, hx, rfl⟩
    exact ⟨x, ⟨⟨x, ⟨hM, hx⟩, rfl⟩, hx⟩, rfl⟩
  · rintro _ ⟨x, ⟨⟨x', ⟨hM', hx'⟩, hpx⟩, hx⟩, rfl⟩
    refine ⟨?_, x, hx, rfl⟩
    have hxD : (x : Y) ∈ Subtype.val '' {z : O | proj z = proj x ∧ height z ≤ L} :=
      ⟨x, ⟨rfl, hx⟩, rfl⟩
    have hx'D : (x' : Y) ∈ Subtype.val '' {z : O | proj z = proj x ∧ height z ≤ L} :=
      ⟨x', ⟨hpx, hx'⟩, rfl⟩
    by_cases hmeet : (Subtype.val '' {z : O | proj z = proj x ∧ height z ≤ L} ∩
        frontier M₂).Nonempty
    · exact hface (proj x) hmeet hxD
    · have hdisj : Disjoint (Subtype.val '' {z : O | proj z = proj x ∧ height z ≤ L})
          (frontier M₂) := disjoint_left.mpr fun z hz hzF => hmeet ⟨z, hz, hzF⟩
      rcases isPreconnected_subset_interior_or_subset_compl_closure (hconn (proj x)) hdisj
        with h | h
      · exact interior_subset (h hxD)
      · exact absurd (subset_closure hM') (h hx'D)

omit [ChartedSpace H Y] [ChartedSpace HB B] in
theorem isCompact_edgeBase (O : Set Y) {proj : O → B} (hproj : Continuous proj)
    (height : O → ℝ) (L : ℝ) (M₂ : Set Y)
    (hcpt : IsCompact (M₂ ∩ Subtype.val '' {x : O | height x ≤ L})) :
    IsCompact (proj '' {x : O | (x : Y) ∈ M₂ ∧ height x ≤ L}) := by
  have hsub : M₂ ∩ Subtype.val '' {x : O | height x ≤ L} ⊆ range (Subtype.val : O → Y) :=
    fun _ ⟨_, x, _, hx⟩ => ⟨x, hx⟩
  have hpre : IsCompact (Subtype.val ⁻¹' (M₂ ∩ Subtype.val '' {x : O | height x ≤ L}) : Set O) :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage_iff hsub).mpr hcpt
  have heq : (Subtype.val ⁻¹' (M₂ ∩ Subtype.val '' {x : O | height x ≤ L}) : Set O) =
      {x : O | (x : Y) ∈ M₂ ∧ height x ≤ L} := by
    ext x
    constructor
    · rintro ⟨hM, z, hz, hzx⟩
      exact ⟨hM, (Subtype.ext hzx : z = x) ▸ hz⟩
    · rintro ⟨hM, hx⟩
      exact ⟨hM, x, hx, rfl⟩
  rw [← heq]
  exact hpre.image hproj

omit [TopologicalSpace Y] [ChartedSpace H Y] [TopologicalSpace B] [ChartedSpace HB B] in
theorem edgeBase_inter_eq_of_descent (O : Set Y) (proj : O → B) (height : O → ℝ) (L : ℝ)
    (M₂ : Set Y) (U : Set B) (b : B → ℝ)
    (hne : ∀ c ∈ U, 0 ≤ b c → (Subtype.val '' {x : O | proj x = c ∧ height x ≤ L}).Nonempty)
    (hdef : ∀ x : O, proj x ∈ U → height x ≤ L → ((x : Y) ∈ M₂ ↔ 0 ≤ b (proj x))) :
    proj '' {x : O | (x : Y) ∈ M₂ ∧ height x ≤ L} ∩ U = {c | c ∈ U ∧ 0 ≤ b c} := by
  apply Subset.antisymm
  · rintro _ ⟨⟨x, ⟨hM, hx⟩, rfl⟩, hU⟩
    exact ⟨hU, (hdef x hU hx).mp hM⟩
  · rintro c ⟨hU, hb⟩
    obtain ⟨_, ⟨x, ⟨hxc, hx⟩, rfl⟩⟩ := hne c hU hb
    refine ⟨⟨x, ⟨(hdef x (hxc ▸ hU) hx).mpr (hxc ▸ hb), hx⟩, hxc⟩, hU⟩

omit [ChartedSpace H Y] in
theorem descent_zero_of_mem_frontier {C₂ : Set B} {U : Set B} (hU : IsOpen U) {b : B → ℝ}
    (hb : ContinuousOn b U) (heq : C₂ ∩ U = {c | c ∈ U ∧ 0 ≤ b c}) {c₀ : B} (hc₀U : c₀ ∈ U)
    (hc₀ : c₀ ∈ frontier C₂) : b c₀ = 0 := by
  have hcont : ContinuousAt b c₀ := hb.continuousAt (hU.mem_nhds hc₀U)
  apply le_antisymm
  · by_contra hpos
    push Not at hpos
    have hU' : ∀ᶠ c in 𝓝 c₀, c ∈ U := hU.mem_nhds hc₀U
    have hev : ∀ᶠ c in 𝓝 c₀, c ∈ U ∧ 0 < b c := hU'.and (hcont.eventually (lt_mem_nhds hpos))
    have hint : c₀ ∈ interior C₂ := by
      rw [mem_interior_iff_mem_nhds]
      filter_upwards [hev] with c hc
      have : c ∈ C₂ ∩ U := by rw [heq]; exact ⟨hc.1, hc.2.le⟩
      exact this.1
    exact hc₀.2 hint
  · by_contra hneg
    push Not at hneg
    have hU' : ∀ᶠ c in 𝓝 c₀, c ∈ U := hU.mem_nhds hc₀U
    have hev : ∀ᶠ c in 𝓝 c₀, c ∈ U ∧ b c < 0 := hU'.and (hcont.eventually (gt_mem_nhds hneg))
    have hcl := hc₀.1
    rw [mem_closure_iff_nhds] at hcl
    obtain ⟨c, hc, hcC⟩ := hcl _ hev
    have : c ∈ C₂ ∩ U := ⟨hcC, hc.1⟩
    rw [heq] at this
    exact absurd this.2 (not_le.mpr hc.2)

theorem mfderiv_ne_zero_of_descent (O : TopologicalSpace.Opens Y)
    {proj : O → B} (x : O) (hp : MDifferentiableAt I IB proj x) {b : B → ℝ}
    (hb : MDifferentiableAt IB 𝓘(ℝ) b (proj x)) {F : Y → ℝ}
    (hF : MDifferentiableAt I 𝓘(ℝ) F x) (hFne : mfderiv I 𝓘(ℝ) F x ≠ 0)
    (heq : (fun z : O => F z) =ᶠ[𝓝 x] b ∘ proj) :
    mfderiv IB 𝓘(ℝ) b (proj x) ≠ 0 := by
  intro hzero
  apply hFne
  rw [← DifferentialGeometry.Topology.Ehresmann.mfderiv_restrict_opens O F x hF,
    heq.mfderiv_eq, mfderiv_comp x hb hp, hzero, ContinuousLinearMap.zero_comp]
  ext v
  rfl

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc

theorem edgeCompactDomain_of_faces74 (O : TopologicalSpace.Opens Y)
    (proj : O → B) (hproj : ContMDiff I IB ∞ proj) (height : O → ℝ) (L : ℝ) (M₂ : Set Y)
    (hdisk : ∀ c, ∃ φ : ClosedCell 2 → Y, Continuous φ ∧
      range φ = Subtype.val '' {x : O | proj x = c ∧ height x ≤ L})
    (hface : ∀ c, (Subtype.val '' {x : O | proj x = c ∧ height x ≤ L} ∩ frontier M₂).Nonempty →
      Subtype.val '' {x : O | proj x = c ∧ height x ≤ L} ⊆ M₂)
    (hcpt : IsCompact (M₂ ∩ Subtype.val '' {x : O | height x ≤ L}))
    (hdesc : ∀ c₀ ∈ frontier (proj '' {x : O | (x : Y) ∈ M₂ ∧ height x ≤ L}),
      ∃ U : TopologicalSpace.Opens B, c₀ ∈ U ∧ ∃ b : B → ℝ, ContMDiffOn IB 𝓘(ℝ) ∞ b U ∧
        (∀ x : O, proj x ∈ U → height x ≤ L → ((x : Y) ∈ M₂ ↔ 0 ≤ b (proj x))) ∧
        ∃ x : O, proj x = c₀ ∧ ∃ F : Y → ℝ, MDifferentiableAt I 𝓘(ℝ) F x ∧
          mfderiv I 𝓘(ℝ) F x ≠ 0 ∧ (fun z : O => F z) =ᶠ[𝓝 x] b ∘ proj) :
    IsCompact (proj '' {x : O | (x : Y) ∈ M₂ ∧ height x ≤ L}) ∧
      M₂ ∩ Subtype.val '' {x : O | height x ≤ L} =
        Subtype.val '' {x : O | proj x ∈ proj '' {x : O | (x : Y) ∈ M₂ ∧ height x ≤ L} ∧
          height x ≤ L} ∧
      ∀ c₀ ∈ frontier (proj '' {x : O | (x : Y) ∈ M₂ ∧ height x ≤ L}),
        ∃ U : TopologicalSpace.Opens B, c₀ ∈ U ∧ ∃ φ : B → ℝ, ContMDiffOn IB 𝓘(ℝ) ∞ φ U ∧
          φ c₀ = 0 ∧ mfderiv IB 𝓘(ℝ) φ c₀ ≠ 0 ∧
          proj '' {x : O | (x : Y) ∈ M₂ ∧ height x ≤ L} ∩ U = {c | c ∈ U ∧ 0 ≤ φ c} := by
  have hconn : ∀ c, IsPreconnected (Subtype.val '' {x : O | proj x = c ∧ height x ≤ L}) := by
    intro c
    obtain ⟨φ, hφ, hr⟩ := hdisk c
    have hconv : Convex ℝ ({x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ≤ 1} : Set _) := by
      simpa only [Metric.closedBall, dist_zero_right] using
        (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ))
    let _ : PreconnectedSpace (ClosedCell 2) := Subtype.preconnectedSpace hconv.isPreconnected
    rw [← hr]
    exact isPreconnected_range hφ
  have hne : ∀ c, (Subtype.val '' {x : O | proj x = c ∧ height x ≤ L}).Nonempty := by
    intro c
    obtain ⟨φ, -, hr⟩ := hdisk c
    rw [← hr]
    exact ⟨φ ⟨0, by simp⟩, mem_range_self _⟩
  refine ⟨isCompact_edgeBase (O : Set Y) hproj.continuous height L M₂ hcpt,
    edgePiece_saturated (O : Set Y) proj height L M₂ hconn hface, ?_⟩
  intro c₀ hc₀
  obtain ⟨U, hc₀U, b, hb, hdef, x, hx, F, hF, hFne, heq⟩ := hdesc c₀ hc₀
  have hinter := edgeBase_inter_eq_of_descent (O : Set Y) proj height L M₂ U b
    (fun c _ _ => hne c) hdef
  have hbd : MDifferentiableAt IB 𝓘(ℝ) b (proj x) := by
    rw [hx]
    exact ((hb c₀ hc₀U).contMDiffAt (U.isOpen.mem_nhds hc₀U)).mdifferentiableAt (by simp)
  have hpd : MDifferentiableAt I IB proj x := (hproj x).mdifferentiableAt (by simp)
  have hdb := mfderiv_ne_zero_of_descent O x hpd hbd hF hFne heq
  rw [hx] at hdb
  exact ⟨U, hc₀U, b, hb,
    descent_zero_of_mem_frontier U.isOpen hb.continuousOn hinter hc₀U hc₀, hdb, hinter⟩

end DifferentialGeometry.Geometry.Collapse.EdgeDisk
