module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Topology.MetricSpace.ProperSpace
public import DifferentialGeometry.Analysis.Calculus.Cutoff.EdgeSublevelProfile
public import DifferentialGeometry.Analysis.Calculus.Cutoff.EnclosedSublevel
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Metric.Path.Composition
public import DifferentialGeometry.Geometry.Metric.UnitTangentBundle
public import DifferentialGeometry.Geometry.TensorField.Defs
public import DifferentialGeometry.Topology.Handle.Manifold
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Topology.Surface.Recognition.SublevelSmoothDisk
public import DifferentialGeometry.Topology.UniformSpace.Periodic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Analysis

section Algebra

variable {Z : Type*}

def edgeCoreSublevel (r F : Z → ℝ) (s : ℝ) : Set Z := {x | r x < 9 ∧ edgeModelCore F x ≤ s}

variable {r F : Z → ℝ} {μ : ℝ}

theorem lt_one_of_lt_three_quarters (hμ : μ ≤ 1 / 100) (hFr : ∀ x, |F x - r x| < μ) {x : Z}
    (hx : r x < 3 / 4) : F x < 1 := by
  have := (abs_lt.mp (hFr x)).2
  linarith

theorem two_lt_of_le_twentyOne (hμ : μ ≤ 1 / 100) (hFr : ∀ x, |F x - r x| < μ) {x : Z}
    (hx : 21 / 10 ≤ r x) : 2 < F x := by
  have := (abs_lt.mp (hFr x)).1
  linarith

theorem edgeModelCore_mem_Icc (hμ : μ ≤ 1 / 100) (hFr : ∀ x, |F x - r x| < μ) {x : Z}
    (hx : r x ≤ 1) : edgeModelCore F x ∈ Icc 0 2 := by
  have := (abs_lt.mp (hFr x)).2
  exact ⟨edgeSublevelProfile_nonneg _, edgeSublevelProfile_le_two (by linarith)⟩

theorem abs_edgeModelCore_sub_lt (hμ : μ ≤ 1 / 100) (hFr : ∀ x, |F x - r x| < μ) {x : Z}
    (hx : 21 / 10 ≤ r x) : |edgeModelCore F x - r x| < μ := by
  have h2 := two_lt_of_le_twentyOne hμ hFr hx
  simpa only [edgeModelCore, edgeSublevelProfile_eq_self (le_of_lt h2)] using hFr x

theorem edgeCoreSublevel_eq (hμ : μ ≤ 1 / 100) (hFr : ∀ x, |F x - r x| < μ) {s : ℝ}
    (hs : s ∈ Icc (3 : ℝ) 6) : edgeCoreSublevel r F s = {x | F x ≤ s} := by
  have h := sublevel_comp_of_monotone (Z := Z) (ψ := edgeSublevelProfile)
    monotone_edgeSublevelProfile (fun t ht => edgeSublevelProfile_le_two ht)
    (fun t ht => edgeSublevelProfile_eq_self ht) F (by linarith [hs.1] : (2 : ℝ) ≤ s)
  ext x
  simp only [edgeCoreSublevel, mem_ofPred_eq, edgeModelCore]
  exact ⟨fun hx => (Set.ext_iff.mp h x).mp hx.2,
    fun hx => ⟨by linarith [(abs_lt.mp (hFr x)).1, hs.2], (Set.ext_iff.mp h x).mpr hx⟩⟩

theorem edgeCoreLevel_eq (hμ : μ ≤ 1 / 100) (hFr : ∀ x, |F x - r x| < μ) {s : ℝ}
    (hs : s ∈ Icc (3 : ℝ) 6) : {x | r x < 9 ∧ edgeModelCore F x = s} = {x | F x = s} := by
  have h := level_comp_of_monotone (Z := Z) (ψ := edgeSublevelProfile)
    monotone_edgeSublevelProfile (fun t ht => edgeSublevelProfile_le_two ht)
    (fun t ht => edgeSublevelProfile_eq_self ht) F (by linarith [hs.1] : (2 : ℝ) < s)
  ext x
  simp only [mem_ofPred_eq, edgeModelCore]
  exact ⟨fun hx => (Set.ext_iff.mp h x).mp hx.2,
    fun hx => ⟨by linarith [(abs_lt.mp (hFr x)).1, hs.2], (Set.ext_iff.mp h x).mpr hx⟩⟩

theorem subset_edgeCoreSublevel (hμ : μ ≤ 1 / 100) (hFr : ∀ x, |F x - r x| < μ) {s : ℝ}
    (hs : s ∈ Icc (3 : ℝ) 6) : {x | r x ≤ s - μ} ⊆ edgeCoreSublevel r F s := by
  rw [edgeCoreSublevel_eq hμ hFr hs]
  intro x hx
  have := (abs_lt.mp (hFr x)).2
  simp only [mem_ofPred_eq] at hx ⊢
  linarith

theorem edgeCoreSublevel_subset (hμ : μ ≤ 1 / 100) (hFr : ∀ x, |F x - r x| < μ) {s : ℝ}
    (hs : s ∈ Icc (3 : ℝ) 6) : edgeCoreSublevel r F s ⊆ {x | r x < s + μ} := by
  rw [edgeCoreSublevel_eq hμ hFr hs]
  intro x hx
  have := (abs_lt.mp (hFr x)).1
  simp only [mem_ofPred_eq] at hx ⊢
  linarith

end Algebra

section Topology

variable {Z : Type*} [TopologicalSpace Z] {r F : Z → ℝ} {μ : ℝ}

theorem edgeModelCore_eqOn_zero (hF : Continuous F) (hμ : μ ≤ 1 / 100)
    (hFr : ∀ x, |F x - r x| < μ) :
    ∃ O : Set Z, IsOpen O ∧ {x | r x ≤ 1 / 2} ⊆ O ∧ EqOn (edgeModelCore F) 0 O := by
  refine ⟨{x | F x < 1}, isOpen_lt hF continuous_const, fun x hx => ?_, fun x hx => ?_⟩
  · exact lt_one_of_lt_three_quarters hμ hFr (lt_of_le_of_lt hx (by norm_num))
  · exact edgeSublevelProfile_eq_zero (le_of_lt hx)

theorem edgeModelCore_eventuallyEq (hF : Continuous F) (hμ : μ ≤ 1 / 100)
    (hFr : ∀ x, |F x - r x| < μ) {x : Z} (hx : 21 / 10 ≤ r x) : edgeModelCore F =ᶠ[𝓝 x] F :=
  edgeModelCore_eventuallyEq_self hF (two_lt_of_le_twentyOne hμ hFr hx)

theorem isClosed_edgeCoreSublevel (hF : Continuous F) (hμ : μ ≤ 1 / 100)
    (hFr : ∀ x, |F x - r x| < μ) {s : ℝ} (hs : s ∈ Icc (3 : ℝ) 6) :
    IsClosed (edgeCoreSublevel r F s) := by
  rw [edgeCoreSublevel_eq hμ hFr hs]
  exact isClosed_le hF continuous_const

theorem edgeModelCore_product_enclosure {Δ : ℝ} (hΔ : 0 < Δ) (hr : Continuous r)
    (hμ : μ ≤ 1 / 100) (hFr : ∀ x, |F x - r x| < μ) :
    {p : ℝ × Z | p.1 ∈ Ioo (-(6 * Δ)) (6 * Δ) ∧ r p.2 < 9 ∧
        (p.1, Δ * edgeModelCore F p.2) ∈ Icc (-(4 * Δ)) (4 * Δ) ×ˢ Iic (4 * Δ)} =
      Icc (-(4 * Δ)) (4 * Δ) ×ˢ edgeCoreSublevel r F 4 ∧
    Icc (-(4 * Δ)) (4 * Δ) ×ˢ edgeCoreSublevel r F 4 ⊆
      interior (Icc (-(9 / 2 * Δ)) (9 / 2 * Δ) ×ˢ {z | r z ≤ 5}) := by
  have h4 : (4 : ℝ) ∈ Icc (3 : ℝ) 6 := ⟨by norm_num, by norm_num⟩
  constructor
  · ext ⟨t, z⟩
    simp only [mem_ofPred_eq, mem_prod, mem_Icc, mem_Ioo, mem_Iic, edgeCoreSublevel]
    have hmul : Δ * edgeModelCore F z ≤ 4 * Δ ↔ edgeModelCore F z ≤ 4 := by
      rw [mul_comm Δ]
      exact mul_le_mul_iff_left₀ hΔ
    rw [hmul]
    constructor
    · rintro ⟨-, hr9, ht, hh⟩
      exact ⟨ht, hr9, hh⟩
    · rintro ⟨ht, hr9, hh⟩
      exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hr9, ht, hh⟩
  · rw [interior_prod_eq, interior_Icc]
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    have hlt : z ∈ {z | r z < 5} := by
      have := edgeCoreSublevel_subset hμ hFr h4 hz
      simp only [mem_ofPred_eq] at this ⊢
      linarith
    exact interior_maximal (fun y hy => le_of_lt hy) (isOpen_lt hr continuous_const) hlt

end Topology

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace H Z] {r F : Z → ℝ} {μ : ℝ}

theorem contMDiffOn_edgeModelCore {U : Set Z} (hF : Continuous F) (hU : IsOpen U)
    (hFU : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F U) (hA : ∀ x, 3 / 4 ≤ r x → r x ≤ 9 → x ∈ U)
    (hμ : μ ≤ 1 / 100) (hFr : ∀ x, |F x - r x| < μ) :
    ∃ W : Set Z, IsOpen W ∧ {x | r x ≤ 9} ⊆ W ∧ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (edgeModelCore F) W := by
  refine ⟨U ∪ {x | F x < 1}, hU.union (isOpen_lt hF continuous_const), ?_, ?_⟩
  · intro x hx
    by_cases h34 : 3 / 4 ≤ r x
    · exact Or.inl (hA x h34 hx)
    · exact Or.inr (lt_one_of_lt_three_quarters hμ hFr (not_le.mp h34))
  · intro x hx
    apply ContMDiffAt.contMDiffWithinAt
    rcases hx with hxU | hxF
    · exact ((contDiff_edgeSublevelProfile.contMDiff.comp_contMDiffOn hFU).contMDiffAt
        (hU.mem_nhds hxU))
    · exact contMDiffAt_const.congr_of_eventuallyEq (edgeModelCore_eventuallyEq_zero hF hxF)

theorem mvfderiv_edgeModelCore_eq (hF : Continuous F) (hμ : μ ≤ 1 / 100)
    (hFr : ∀ x, |F x - r x| < μ) {x : Z} (hx : 21 / 10 ≤ r x) :
    mvfderiv I (edgeModelCore F) x = mvfderiv I F x := by
  have hev := edgeModelCore_eventuallyEq hF hμ hFr hx
  ext v
  simp only [mvfderiv, hev.mfderiv_eq]
  rfl

theorem edgeModelCore_field (hF : Continuous F) (hμ : μ ≤ 1 / 100)
    (hFr : ∀ x, |F x - r x| < μ) (V : (x : Z) → TangentSpace I x)
    (hV : ∀ x, 21 / 10 ≤ r x → r x ≤ 8 → 1 / 2 < mvfderiv I F x (V x)) {x : Z}
    (hx₁ : 21 / 10 ≤ r x) (hx₂ : r x ≤ 8) : 1 / 2 < mvfderiv I (edgeModelCore F) x (V x) := by
  rw [mvfderiv_edgeModelCore_eq hF hμ hFr hx₁]
  exact hV x hx₁ hx₂

theorem mvfderiv_edgeModelCore_ne_zero (hF : Continuous F) (hμ : μ ≤ 1 / 100)
    (hFr : ∀ x, |F x - r x| < μ) (V : (x : Z) → TangentSpace I x)
    (hV : ∀ x, 21 / 10 ≤ r x → r x ≤ 8 → 1 / 2 < mvfderiv I F x (V x)) {s : ℝ}
    (hs : s ∈ Icc (3 : ℝ) 6) {x : Z} (hx : r x < 9) (hxs : edgeModelCore F x = s) :
    mvfderiv I (edgeModelCore F) x ≠ 0 := by
  have hFx : F x = s := (edgeCoreLevel_eq hμ hFr hs).subset (show x ∈ {x | r x < 9 ∧
    edgeModelCore F x = s} from ⟨hx, hxs⟩)
  have habs := abs_lt.mp (hFr x)
  have hx₁ : 21 / 10 ≤ r x := by linarith [hs.1, habs.2]
  have hx₂ : r x ≤ 8 := by linarith [hs.2, habs.1]
  intro h0
  have := edgeModelCore_field hF hμ hFr V hV hx₁ hx₂
  rw [h0] at this
  simp only [zero_apply] at this
  linarith

end Manifold

section Metric

variable {Z : Type*} [MetricSpace Z] [ProperSpace Z]

theorem edgeModelCore_dist_isCompact {z₀ : Z} {F : Z → ℝ} {μ Δ s : ℝ} (hΔ : 0 < Δ)
    (hF : Continuous F) (hμ : μ ≤ 1 / 100) (hFr : ∀ x, |F x - dist x z₀ / Δ| < μ)
    (hs : s ∈ Icc (3 : ℝ) 6) :
    IsCompact (edgeCoreSublevel (fun x => dist x z₀ / Δ) F s) ∧
      Metric.closedBall z₀ ((s - μ) * Δ) ⊆ edgeCoreSublevel (fun x => dist x z₀ / Δ) F s ∧
      edgeCoreSublevel (fun x => dist x z₀ / Δ) F s ⊆ Metric.ball z₀ ((s + μ) * Δ) := by
  refine ⟨?_, ?_, ?_⟩
  · refine (isCompact_closedBall z₀ ((s + μ) * Δ)).of_isClosed_subset
      (isClosed_edgeCoreSublevel hF hμ hFr hs) (fun x hx => ?_)
    have := edgeCoreSublevel_subset hμ hFr hs hx
    simp only [mem_ofPred_eq] at this
    rw [Metric.mem_closedBall]
    exact le_of_lt ((div_lt_iff₀ hΔ).mp this)
  · intro x hx
    apply subset_edgeCoreSublevel hμ hFr hs
    rw [Metric.mem_closedBall] at hx
    exact (div_le_iff₀ hΔ).mpr hx
  · intro x hx
    have := edgeCoreSublevel_subset hμ hFr hs hx
    simp only [mem_ofPred_eq] at this
    exact Metric.mem_ball.mpr ((div_lt_iff₀ hΔ).mp this)

end Metric

end DifferentialGeometry.Geometry.Collapse

section EdgeRowModelSurface

open Bundle Set Function Filter Metric Manifold
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Analysis DifferentialGeometry.Topology

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

theorem le_of_le_edgeModelCore {Z : Type*} {F : Z → ℝ} {x : Z} {c : ℝ} (hc : 2 < c)
    (hx : c ≤ edgeModelCore F x) : c ≤ F x := by
  by_cases hF : F x ≤ 2
  · have h2 := edgeSublevelProfile_le_two hF
    change c ≤ edgeSublevelProfile (F x) at hx
    linarith
  · push Not at hF
    have h1 := edgeSublevelProfile_eq_self hF.le
    change c ≤ edgeSublevelProfile (F x) at hx
    linarith

end DifferentialGeometry.Geometry.Collapse

end EdgeRowModelSurface

section EdgeCoreSmoothDisk

open Set Function
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Surface DifferentialGeometry.Analysis

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I ∞ Z]
  [T2Space Z] [SigmaCompactSpace Z]

theorem edgeCoreSublevel_smooth_disk (hE : Module.finrank ℝ E = 2) {r F : Z → ℝ} {μ : ℝ}
    (hF : Continuous F) {U : Set Z} (hU : IsOpen U) (hFU : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F U)
    (hA : ∀ x, 3 / 4 ≤ r x → r x ≤ 9 → x ∈ U) (hμ : μ ≤ 1 / 100) (hFr : ∀ x, |F x - r x| < μ)
    (hcpt : IsCompact {x | r x ≤ 7}) (V : (x : Z) → TangentSpace I x)
    (hVs : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, V x⟩ : TangentBundle I Z)) U)
    (hV : ∀ x, 21 / 10 ≤ r x → r x ≤ 8 → 1 / 2 < mvfderiv (I := I) F x (V x))
    {s : ℝ} (hs : s ∈ Icc (3 : ℝ) 6) {φ : Disk 2 → Z} (hφ : Continuous φ) (hφ' : Injective φ)
    (hrange : range φ = edgeCoreSublevel r F s) (hbd : φ '' diskSphere 2 = {x | F x = s}) :
    ∃ b : ClosedCell 2 → Z, Manifold.IsSmoothEmbedding (𝓡∂ 2) I ∞ b ∧
      range b = edgeCoreSublevel r F s ∧ range (b ∘ cellBoundaryInclusion 2) = {x | F x = s} := by
  obtain ⟨W, hWo, hW9, hhW⟩ := contMDiffOn_edgeModelCore (I := I) hF hU hFU hA hμ hFr
  have hh : Continuous (edgeModelCore F) := contDiff_edgeSublevelProfile.continuous.comp hF
  have hs2 : (2 : ℝ) < s := by linarith [hs.1]
  have hle : ∀ t : ℝ, 2 ≤ t → {x | edgeModelCore F x ≤ t} = {x | F x ≤ t} := fun t ht => by
    ext x
    exact edgeModelCore_le_iff ht
  have heq : {x | edgeModelCore F x = s} = {x | F x = s} := by
    ext x
    exact edgeModelCore_eq_iff hs2
  have hband : ∀ x, F x ∈ Icc s (s + 1 / 10) → 21 / 10 ≤ r x ∧ r x ≤ 8 := fun x hx => by
    have h := abs_lt.mp (hFr x)
    constructor <;> linarith [hx.1, hx.2, hs.1, hs.2]
  have hbandh : ∀ x, edgeModelCore F x ∈ Icc s (s + 1 / 10) → F x ∈ Icc s (s + 1 / 10) := by
    intro x hx
    refine ⟨?_, (edgeModelCore_le_iff (by linarith)).mp hx.2⟩
    by_contra hcon
    have hlt : F x < s := lt_of_not_ge hcon
    have h2 : edgeModelCore F x ≤ s := (edgeModelCore_le_iff hs2.le).mpr hlt.le
    have h4 : F x = s := (edgeModelCore_eq_iff hs2).mp (le_antisymm h2 hx.1)
    linarith
  have hsub : {x | edgeModelCore F x ≤ s + 1 / 10} ⊆ W := by
    rw [hle _ (by linarith)]
    intro x hx
    have h := abs_lt.mp (hFr x)
    exact hW9 (show r x ≤ 9 by change F x ≤ s + 1 / 10 at hx; linarith [hs.2])
  have hcpt' : IsCompact {x | edgeModelCore F x ≤ s + 1 / 10} := by
    rw [hle _ (by linarith)]
    refine hcpt.of_isClosed_subset (isClosed_le hF continuous_const) fun x hx => ?_
    have h := abs_lt.mp (hFr x)
    change F x ≤ s + 1 / 10 at hx
    change r x ≤ 7
    linarith [hs.2]
  have hKU : edgeModelCore F ⁻¹' Icc s (s + 1 / 10) ⊆ U := fun x hx => by
    obtain ⟨h1, h2⟩ := hband x (hbandh x hx)
    exact hA x (by linarith) (by linarith)
  have hpos : ∀ x ∈ edgeModelCore F ⁻¹' Icc s (s + 1 / 10),
      0 < mvfderiv (I := I) (edgeModelCore F) x (V x) := fun x hx => by
    obtain ⟨h1, h2⟩ := hband x (hbandh x hx)
    have := edgeModelCore_field hF hμ hFr V hV h1 h2
    linarith
  have hrange' : range φ = {x | edgeModelCore F x ≤ s} := by
    rw [hrange, edgeCoreSublevel_eq hμ hFr hs, hle s hs2.le]
  have hbd' : φ '' diskSphere 2 = {x | edgeModelCore F x = s} := by rw [hbd, heq]
  obtain ⟨b, hb, hbr, hbb⟩ := exists_smooth_disk_of_sublevel hE hh hWo hhW
    (by linarith : s < s + 1 / 10) hcpt' hsub hU hKU V hVs hpos hφ hφ' hrange' hbd'
  refine ⟨b, hb, ?_, ?_⟩
  · rw [hbr, ← hrange', hrange]
  · rw [hbb, heq]

end DifferentialGeometry.Geometry.Collapse

end EdgeCoreSmoothDisk
