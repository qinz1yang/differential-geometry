module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Ring
public import DifferentialGeometry.Analysis.Calculus.ContDiff.LocallyFiniteJetSum
public import DifferentialGeometry.Analysis.Calculus.ContDiff.Support
public import DifferentialGeometry.Analysis.Calculus.MapConvergence.FiniteComposition
public import DifferentialGeometry.Analysis.Calculus.SmoothApproximation.ChartUnion
public import DifferentialGeometry.Analysis.Calculus.SmoothApproximation.FiniteSupported

@[expose] public section

section

set_option autoImplicit false
noncomputable section
open Set Function Filter
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis

private theorem tsupport_indicator_comp_subset_image
    {E F G : Type*} [TopologicalSpace E] [T2Space E]
    [TopologicalSpace F] [Zero G]
    (e : OpenPartialHomeomorph E F) {K : Set F}
    (hK : IsCompact K) (hKt : K ⊆ e.target)
    {f : F → G} (hfs : tsupport f ⊆ K) :
    tsupport (e.source.indicator (f ∘ e)) ⊆ e.symm '' K := by
  apply closure_minimal _
    (hK.image_of_continuousOn (e.continuousOn_invFun.mono hKt)).isClosed
  intro x hx
  by_cases hxs : x ∈ e.source
  · have hx' : f (e x) ≠ 0 := by
      simpa only [mem_support, indicator_of_mem hxs, comp_apply] using hx
    exact ⟨e x, hfs (subset_tsupport f hx'), e.left_inv hxs⟩
  · exact (hx (indicator_of_notMem hxs _)).elim

theorem finite_jets_zero_extended_comp_converge_uniformly
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : OpenPartialHomeomorph E F) (p : ℕ)
    (he : ContDiffOn ℝ (p : ℕ∞) e e.source)
    {K : Set F} (hK : IsCompact K) (hKt : K ⊆ e.target)
    {f : ℕ → F → G} {f₀ : F → G}
    (hf : ∀ n, ContDiffOn ℝ (p : ℕ∞) (f n) e.target)
    (hf₀ : ContDiffOn ℝ (p : ℕ∞) f₀ e.target)
    (hfs : ∀ n, tsupport (f n) ⊆ K) (hf₀s : tsupport f₀ ⊆ K)
    (hconv : ∀ S : Set F, IsCompact S → S ⊆ e.target →
      CheegerGromovCompactness.MapCPConvergenceOn S p f f₀) :
    (∀ n, ContDiff ℝ (p : ℕ∞) (e.source.indicator (f n ∘ e))) ∧
      ContDiff ℝ (p : ℕ∞) (e.source.indicator (f₀ ∘ e)) ∧
      (∀ n, tsupport (e.source.indicator (f n ∘ e)) ⊆ e.symm '' K) ∧
      tsupport (e.source.indicator (f₀ ∘ e)) ⊆ e.symm '' K ∧
      ∀ j, j ≤ p → TendstoUniformly
        (fun n => iteratedFDeriv ℝ j (e.source.indicator (f n ∘ e)))
        (iteratedFDeriv ℝ j (e.source.indicator (f₀ ∘ e))) atTop := by
  classical
  let L : Set E := e.symm '' K
  have hL : IsCompact L :=
    hK.image_of_continuousOn (e.continuousOn_invFun.mono hKt)
  have hLs : L ⊆ e.source := by
    rintro x ⟨y, hy, rfl⟩
    exact e.map_target (hKt hy)
  have hsupport (n : ℕ) : tsupport (e.source.indicator (f n ∘ e)) ⊆ L :=
    tsupport_indicator_comp_subset_image e hK hKt (hfs n)
  have hsupport₀ : tsupport (e.source.indicator (f₀ ∘ e)) ⊆ L :=
    tsupport_indicator_comp_subset_image e hK hKt hf₀s
  have hcomp (n : ℕ) : ContDiffOn ℝ (p : ℕ∞) (f n ∘ e) e.source :=
    (hf n).comp he e.mapsTo
  have hcomp₀ : ContDiffOn ℝ (p : ℕ∞) (f₀ ∘ e) e.source :=
    hf₀.comp he e.mapsTo
  have hregular {a : F → G}
      (ha : ContDiffOn ℝ (p : ℕ∞) (a ∘ e) e.source)
      (hs : tsupport (e.source.indicator (a ∘ e)) ⊆ L) :
      ContDiff ℝ (p : ℕ∞) (e.source.indicator (a ∘ e)) :=
    (ha.congr (fun x hx => indicator_of_mem hx _)).contDiff_of_tsupport_subset
      e.open_source (hs.trans hLs)
  refine ⟨fun n => hregular (hcomp n) (hsupport n),
    hregular hcomp₀ hsupport₀, hsupport, hsupport₀, ?_⟩
  have hfixed : CheegerGromovCompactness.MapCPConvergenceOn L p
      (fun _ : ℕ => (e : E → F)) e :=
    CheegerGromovCompactness.mapCInfConvergence_const (U := e.source) (e : E → F) L hL hLs p
  have hcompose := hfixed.comp_finite e.open_source e.open_target hL hLs
    hconv (fun _ => he) he hf hf₀ e.mapsTo (fun _ => e.mapsTo)
  have hjet_eq (a : F → G) (j : ℕ) {x : E} (hx : x ∈ e.source) :
      iteratedFDeriv ℝ j (e.source.indicator (a ∘ e)) x =
        iteratedFDeriv ℝ j (a ∘ e) x := by
    have hh : e.source.indicator (a ∘ e) =ᶠ[𝓝 x] a ∘ e := by
      filter_upwards [e.open_source.mem_nhds hx] with y hy
      exact indicator_of_mem hy _
    exact (hh.iteratedFDeriv ℝ j).eq_of_nhds
  intro j hj
  have hlocal := hcompose.tendstoUniformlyOn_iteratedFDeriv e.open_source hLs
    hcomp hcomp₀ hj
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlocal ε hε] with n hn x
  by_cases hx : x ∈ L
  · rw [hjet_eq f₀ j (hLs hx), hjet_eq (f n) j (hLs hx)]
    exact hn x hx
  · have hz : iteratedFDeriv ℝ j (e.source.indicator (f n ∘ e)) x = 0 := by
      by_contra h
      exact hx (hsupport n (support_iteratedFDeriv_subset j h))
    have hz₀ : iteratedFDeriv ℝ j (e.source.indicator (f₀ ∘ e)) x = 0 := by
      by_contra h
      exact hx (hsupport₀ (support_iteratedFDeriv_subset j h))
    simpa only [hz, hz₀, dist_self] using hε

end DifferentialGeometry.Analysis
end
end

section

set_option autoImplicit false
noncomputable section
open Set Function Filter
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis

theorem exists_smooth_chart_approx_with_original_finite_jets
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (e : OpenPartialHomeomorph E F) (k : ℕ)
    (he : ContDiffOn ℝ k e e.source)
    {f : F → G} (hf : ContDiff ℝ k f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ e.target) :
    ∃ K : Set F, IsCompact K ∧ K ⊆ e.target ∧ tsupport f ⊆ K ∧
      ∃ g : ℕ → F → G, (∀ n, ContDiff ℝ ∞ (g n)) ∧
        (∀ n, tsupport (g n) ⊆ K) ∧
        (∀ n, ContDiff ℝ k (e.source.indicator (g n ∘ e))) ∧
        ContDiff ℝ k (e.source.indicator (f ∘ e)) ∧
        (∀ n, tsupport (e.source.indicator (g n ∘ e)) ⊆ e.symm '' K) ∧
        tsupport (e.source.indicator (f ∘ e)) ⊆ e.symm '' K ∧
        ∀ j, j ≤ k → TendstoUniformly
          (fun n => iteratedFDeriv ℝ j (e.source.indicator (g n ∘ e)))
          (iteratedFDeriv ℝ j (e.source.indicator (f ∘ e))) atTop := by
  obtain ⟨K, hK, hKt, hfK, g, hg, hgK, hconv⟩ :=
    exists_smooth_approx_supported_in_open_of_contDiff k hf hfc e.open_target hfs
  have hgk (n : ℕ) : ContDiff ℝ k (g n) := (hg n).of_le (by exact_mod_cast le_top)
  have hmapconv (S : Set F) :
      CheegerGromovCompactness.MapCPConvergenceOn S k g f :=
    CheegerGromovCompactness.mapCPConvergenceOn_of_tendstoUniformly (p := k) hgk hf
      (fun j hj => (hconv j hj).tendstoUniformlyOn)
  exact ⟨K, hK, hKt, hfK, g, hg, hgK,
    finite_jets_zero_extended_comp_converge_uniformly e k he hK hKt
      (fun n => (hgk n).contDiffOn) hf.contDiffOn hgK hfK
      (fun S _ _ => hmapconv S)⟩

theorem exists_smooth_chart_approx_with_original_pointwise_finite_jets
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (e : OpenPartialHomeomorph E F) (k : ℕ)
    (he : ContDiffOn ℝ k e e.source)
    {f : F → G} (hf : ContDiff ℝ k f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ e.target)
    {ε : E → ℝ} (hε : ContinuousOn ε e.source)
    (hεpos : ∀ x ∈ e.source, 0 < ε x) :
    ∃ g : F → G, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ e.target ∧
      ContDiff ℝ k (e.source.indicator (g ∘ e)) ∧
      HasCompactSupport (e.source.indicator (g ∘ e)) ∧
      tsupport (e.source.indicator (g ∘ e)) ⊆ e.source ∧
      ∀ j, j ≤ k → ∀ x ∈ e.source,
        ‖iteratedFDeriv ℝ j (e.source.indicator (g ∘ e)) x -
          iteratedFDeriv ℝ j (e.source.indicator (f ∘ e)) x‖ < ε x := by
  obtain ⟨K, hK, hKt, _, g, hg, hgK, hgreg, _, hgs, hfs', hconv⟩ :=
    exists_smooth_chart_approx_with_original_finite_jets e k he hf hfc hfs
  let L : Set E := e.symm '' K
  have hL : IsCompact L :=
    hK.image_of_continuousOn (e.continuousOn_invFun.mono hKt)
  have hLs : L ⊆ e.source := by
    rintro x ⟨y, hy, rfl⟩
    exact e.map_target (hKt hy)
  obtain ⟨δ, hδ, hδε⟩ :=
    hL.exists_forall_le' (hε.mono hLs) (fun x hx => hεpos x (hLs hx))
  have hall : ∀ᶠ n in atTop, ∀ j : Fin (k + 1), ∀ x : E,
      dist (iteratedFDeriv ℝ j.val (e.source.indicator (f ∘ e)) x)
        (iteratedFDeriv ℝ j.val (e.source.indicator (g n ∘ e)) x) < δ := by
    apply Filter.eventually_all.mpr
    intro j
    exact Metric.tendstoUniformly_iff.mp (hconv j.val (Nat.le_of_lt_succ j.isLt)) δ hδ
  obtain ⟨n, hn⟩ := hall.exists
  refine ⟨g n, hg n, hK.of_isClosed_subset (isClosed_tsupport _) (hgK n),
    (hgK n).trans hKt, hgreg n,
    hL.of_isClosed_subset (isClosed_tsupport _) (hgs n), (hgs n).trans hLs, ?_⟩
  intro j hj x hxs
  by_cases hx : x ∈ L
  · have hjx := hn ⟨j, Nat.lt_succ_of_le hj⟩ x
    have hlt : ‖iteratedFDeriv ℝ j (e.source.indicator (g n ∘ e)) x -
        iteratedFDeriv ℝ j (e.source.indicator (f ∘ e)) x‖ < δ := by
      rw [← dist_eq_norm_sub, dist_comm]
      exact hjx
    exact hlt.trans_le (hδε x hx)
  · have hz : iteratedFDeriv ℝ j (e.source.indicator (g n ∘ e)) x = 0 := by
      by_contra h
      exact hx (hgs n (support_iteratedFDeriv_subset j h))
    have hz₀ : iteratedFDeriv ℝ j (e.source.indicator (f ∘ e)) x = 0 := by
      by_contra h
      exact hx (hfs' (support_iteratedFDeriv_subset j h))
    simpa only [hz, hz₀, sub_self, norm_zero] using hεpos x hxs

end DifferentialGeometry.Analysis
end
end

section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

private theorem support_chart_piece_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph E E) {σ : E → ℝ} {K : Set E}
    (hσK : ∀ y ∈ e.target, e.symm y ∉ K → σ y = 0) :
    support (e.target.indicator (fun y => σ y • e.symm y)) ⊆ e '' K := by
  intro y hy
  by_cases hyt : y ∈ e.target
  · have hσy : σ y ≠ 0 := by
      intro h0
      apply hy
      rw [indicator_of_mem hyt, h0, zero_smul]
    by_cases hyK : e.symm y ∈ K
    · exact ⟨e.symm y, hyK, e.right_inv hyt⟩
    · exact absurd (hσK y hyt hyK) hσy
  · exact absurd (indicator_of_notMem hyt (fun y => σ y • e.symm y)) hy

private theorem support_chart_piece_comp_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph E E) {σ : E → ℝ} {K : Set E}
    (hσK : ∀ y ∈ e.target, e.symm y ∉ K → σ y = 0) :
    support (e.source.indicator (fun z => σ (e z) • z)) ⊆ K := by
  intro x hx
  by_cases hxs : x ∈ e.source
  · by_contra hxK
    apply hx
    rw [indicator_of_mem hxs]
    have hnot : e.symm (e x) ∉ K := by
      rw [e.left_inv hxs]
      exact hxK
    rw [hσK (e x) (e.map_source hxs) hnot, zero_smul]
  · exact absurd (indicator_of_notMem hxs (fun z => σ (e z) • z)) hx

private theorem chart_piece_indicator_comp_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph E E) (σ : E → ℝ) :
    e.source.indicator (e.target.indicator (fun y => σ y • e.symm y) ∘ e) =
      e.source.indicator (fun z => σ (e z) • z) := by
  funext x
  by_cases hx : x ∈ e.source
  · rw [indicator_of_mem hx, indicator_of_mem hx]
    change e.target.indicator (fun y => σ y • e.symm y) (e x) = σ (e x) • x
    rw [indicator_of_mem (e.map_source hx), e.left_inv hx]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]

theorem exists_chart_piece_approximation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (e : OpenPartialHomeomorph E E) (r : ℕ)
    (he : ContDiffOn ℝ r e e.source) (hesymm : ContDiffOn ℝ r e.symm e.target)
    {σ : E → ℝ} (hσ : ContDiffOn ℝ r σ e.target)
    {K : Set E} (hK : IsCompact K) (hKs : K ⊆ e.source)
    (hσK : ∀ y ∈ e.target, e.symm y ∉ K → σ y = 0)
    {ε : E → ℝ} (hε : ContinuousOn ε e.source) (hεpos : ∀ x ∈ e.source, 0 < ε x) :
    ∃ g : E → E, ContDiff ℝ ∞ g ∧
      ContDiff ℝ r (e.source.indicator (g ∘ e)) ∧
      tsupport (e.source.indicator (g ∘ e)) ⊆ e.source ∧
      ContDiff ℝ r (e.source.indicator (fun z => σ (e z) • z)) ∧
      tsupport (e.source.indicator (fun z => σ (e z) • z)) ⊆ e.source ∧
      ∀ j, j ≤ r → ∀ x ∈ e.source,
        ‖iteratedFDeriv ℝ j (e.source.indicator (g ∘ e)) x -
          iteratedFDeriv ℝ j (e.source.indicator (fun z => σ (e z) • z)) x‖ < ε x := by
  have hKe : IsCompact (e '' K) := hK.image_of_continuousOn (e.continuousOn.mono hKs)
  have hKet : e '' K ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hKs hx)
  have htsf : tsupport (e.target.indicator (fun y => σ y • e.symm y)) ⊆ e '' K :=
    closure_minimal (support_chart_piece_subset e hσK) hKe.isClosed
  have hfon : ContDiffOn ℝ r (e.target.indicator (fun y => σ y • e.symm y)) e.target :=
    (hσ.smul hesymm).congr fun y hy => indicator_of_mem hy (fun y => σ y • e.symm y)
  have hf : ContDiff ℝ r (e.target.indicator (fun y => σ y • e.symm y)) :=
    hfon.contDiff_of_tsupport_subset e.open_target (htsf.trans hKet)
  have hfc : HasCompactSupport (e.target.indicator (fun y => σ y • e.symm y)) :=
    hKe.of_isClosed_subset (isClosed_tsupport _) htsf
  obtain ⟨g, hg, _, _, hgreg, _, hgs, hgbound⟩ :=
    exists_smooth_chart_approx_with_original_pointwise_finite_jets e r he hf hfc
      (htsf.trans hKet) hε hεpos
  have hqts : tsupport (e.source.indicator (fun z => σ (e z) • z)) ⊆ K :=
    closure_minimal (support_chart_piece_comp_subset e hσK) hK.isClosed
  have hqon : ContDiffOn ℝ r (e.source.indicator (fun z => σ (e z) • z)) e.source :=
    ((hσ.comp he e.mapsTo).smul contDiffOn_id).congr fun x hx =>
      indicator_of_mem hx (fun z => σ (e z) • z)
  have hqreg : ContDiff ℝ r (e.source.indicator (fun z => σ (e z) • z)) :=
    hqon.contDiff_of_tsupport_subset e.open_source (hqts.trans hKs)
  refine ⟨g, hg, hgreg, hgs, hqreg, hqts.trans hKs, ?_⟩
  intro j hj x hx
  rw [← chart_piece_indicator_comp_eq e σ]
  exact hgbound j hj x hx

end DifferentialGeometry.Analysis
end
end

set_option autoImplicit false

noncomputable section

open Set Function Filter
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Analysis

private theorem norm_iteratedFDeriv_sub_le_of_tsupport {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {P Q : E → F} {S : Set E}
    {k : ℕ} {x : E} {c : ℝ} (hP : ContDiffAt ℝ k P x) (hQ : ContDiffAt ℝ k Q x)
    (hPS : tsupport P ⊆ S) (hQS : tsupport Q ⊆ S) (hc : 0 ≤ c)
    (hin : x ∈ S → ‖iteratedFDeriv ℝ k P x - iteratedFDeriv ℝ k Q x‖ ≤ c) :
    ‖iteratedFDeriv ℝ k (fun y => P y - Q y) x‖ ≤ c := by
  rw [fun_iteratedFDeriv_sub_apply hP hQ]
  by_cases hx : x ∈ S
  · exact hin hx
  · have h1 : x ∉ tsupport (iteratedFDeriv ℝ k P) := fun hmem =>
      hx (hPS (tsupport_iteratedFDeriv_subset k hmem))
    have h2 : x ∉ tsupport (iteratedFDeriv ℝ k Q) := fun hmem =>
      hx (hQS (tsupport_iteratedFDeriv_subset k hmem))
    rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2, sub_self,
      norm_zero]
    exact hc

private theorem exists_chartUnion_piece {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} {r : ℕ} (χ : ι → OpenPartialHomeomorph E E)
    (hχ : ∀ a, ContDiffOn ℝ r (χ a) (χ a).source)
    (hχsymm : ∀ a, ContDiffOn ℝ r (χ a).symm (χ a).target)
    (htrans : ∀ a b,
      ContDiffOn ℝ ∞ ((χ a).symm.trans (χ b)) ((χ a).symm.trans (χ b)).source)
    (hne : Nonempty (chartUnionOpens χ)) (a : ι) (U : Set (chartUnionOpens χ))
    (hU : IsOpen U) (hUa : U ⊆ Subtype.val ⁻¹' (χ a).source) (ρ : chartUnionOpens χ → ℝ)
    (hρ : letI := chartUnionChartedSpace χ hne; ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ)
    (hρU : tsupport ρ ⊆ U) (hρc : HasCompactSupport ρ) {ε : E → ℝ}
    (hε : ContinuousOn ε (chartUnionOpens χ)) (hεpos : ∀ x ∈ chartUnionOpens χ, 0 < ε x) :
    ∃ p q : E → E, ContDiff ℝ r p ∧ ContDiff ℝ r q ∧
      (∀ x, x ∉ Subtype.val '' U → p x = 0 ∧ q x = 0) ∧
      (∀ z : chartUnionOpens χ, q z = ρ z • (z : E)) ∧
      (∀ k, k ≤ r → ∀ x ∈ chartUnionOpens χ,
        ‖iteratedFDeriv ℝ k (fun y => p y - q y) x‖ ≤ ε x) ∧
      (letI := chartUnionChartedSpace χ hne
       ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun z : chartUnionOpens χ => p z)) := by
  have hV : IsOpen (Subtype.val '' U) := (chartUnionOpens χ).isOpenEmbedding'.isOpenMap U hU
  obtain ⟨e, hes, het, hecoe, hesymmcoe⟩ : ∃ e : OpenPartialHomeomorph E E,
      e.source = (χ a).source ∩ Subtype.val '' U ∧ e.target ⊆ (χ a).target ∧
        (∀ x, e x = χ a x) ∧ ∀ y, e.symm y = (χ a).symm y :=
    ⟨(χ a).restrOpen (Subtype.val '' U) hV, (χ a).restrOpen_source _ hV, inter_subset_left,
      fun _ => rfl, fun _ => rfl⟩
  have hsrc : e.source ⊆ (χ a).source := by
    rw [hes]
    exact inter_subset_left
  have hsrcV : e.source ⊆ Subtype.val '' U := by
    rw [hes]
    exact inter_subset_right
  have he : ContDiffOn ℝ r e e.source := ((hχ a).mono hsrc).congr fun x _ => hecoe x
  have hesymm : ContDiffOn ℝ r e.symm e.target :=
    ((hχsymm a).mono het).congr fun y _ => hesymmcoe y
  have hK : IsCompact (Subtype.val '' tsupport ρ) := hρc.isCompact.image continuous_subtype_val
  have hKs : Subtype.val '' tsupport ρ ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hes]
    exact ⟨hUa (hρU hz), mem_image_of_mem Subtype.val (hρU hz)⟩
  have hσ : ContDiffOn ℝ r (fun y => ρ (((χ a).subtypeRestr hne).symm y)) e.target :=
    ((contDiffOn_comp_chartUnion_symm χ hne htrans ρ hρ a).of_le ENat.LEInfty.out).mono het
  have hσK : ∀ y ∈ e.target, e.symm y ∉ Subtype.val '' tsupport ρ →
      ρ (((χ a).subtypeRestr hne).symm y) = 0 := by
    intro y hy hyK
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    apply hyK
    have hss : (((χ a).subtypeRestr hne).symm y : E) = (χ a).symm y := by
      have hy' : y ∈ ((χ a).subtypeRestr hne).target := by
        rw [OpenPartialHomeomorph.subtypeRestr_def, OpenPartialHomeomorph.trans_target,
          TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
        exact ⟨het hy, mem_chartUnionOpens.mpr ⟨a, (χ a).map_target (het hy)⟩⟩
      exact (χ a).subtypeRestr_symm_apply hne hy'
    have hval : (((χ a).subtypeRestr hne).symm y : E) = e.symm y := by
      rw [hesymmcoe y]
      exact hss
    rw [← hval]
    exact mem_image_of_mem Subtype.val hmem
  have hεe : ContinuousOn ε e.source :=
    hε.mono fun x hx => mem_chartUnionOpens.mpr ⟨a, hsrc hx⟩
  have hεepos : ∀ x ∈ e.source, 0 < ε x :=
    fun x hx => hεpos x (mem_chartUnionOpens.mpr ⟨a, hsrc hx⟩)
  obtain ⟨g, hg, hpreg, hpts, hqreg, hqts, hbd⟩ :=
    exists_chart_piece_approximation e r he hesymm hσ hK hKs hσK hεe hεepos
  refine ⟨e.source.indicator (g ∘ e),
    e.source.indicator (fun z => ρ (((χ a).subtypeRestr hne).symm (e z)) • z),
    hpreg, hqreg, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hxs : x ∉ e.source := fun h => hx (hsrcV h)
    exact ⟨indicator_of_notMem hxs _, indicator_of_notMem hxs _⟩
  · intro z
    by_cases hz : (z : E) ∈ e.source
    · have hzs : (z : E) ∈ (χ a).source := hsrc hz
      have hss : (((χ a).subtypeRestr hne).symm (χ a z) : E) = (χ a).symm (χ a z) := by
        have hz' : χ a z ∈ ((χ a).subtypeRestr hne).target := by
          rw [OpenPartialHomeomorph.subtypeRestr_def, OpenPartialHomeomorph.trans_target,
            TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
          exact ⟨(χ a).map_source hzs,
            mem_chartUnionOpens.mpr ⟨a, (χ a).map_target ((χ a).map_source hzs)⟩⟩
        exact (χ a).subtypeRestr_symm_apply hne hz'
      have hleft : ((χ a).subtypeRestr hne).symm (χ a z) = z :=
        Subtype.ext (hss.trans ((χ a).left_inv hzs))
      rw [indicator_of_mem hz, hecoe, hleft]
    · have hρz : ρ z = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem => hz (hKs (mem_image_of_mem Subtype.val hmem))
      rw [indicator_of_notMem hz, hρz, zero_smul]
  · intro k hk x hx
    have hk' : (k : ℕ∞ω) ≤ r := Nat.cast_le.mpr hk
    exact norm_iteratedFDeriv_sub_le_of_tsupport (hpreg.contDiffAt.of_le hk')
      (hqreg.contDiffAt.of_le hk') hpts hqts (hεpos x hx).le fun hxs => (hbd k hk x hxs).le
  · let _ : ChartedSpace E (chartUnionOpens χ) := chartUnionChartedSpace χ hne
    refine contMDiff_of_tsupport fun z hz => ?_
    have hzs : (z : E) ∈ e.source :=
      hpts (tsupport_comp_subset_preimage (e.source.indicator (g ∘ e)) continuous_subtype_val hz)
    have hzs' : z ∈ Subtype.val ⁻¹' e.source := hzs
    have heq : (fun w : chartUnionOpens χ => e.source.indicator (g ∘ e) w) =ᶠ[𝓝 z]
        (fun w : chartUnionOpens χ => g (χ a w)) := by
      filter_upwards [(e.open_source.preimage continuous_subtype_val).mem_nhds hzs'] with w hw
      have hw' : (w : E) ∈ e.source := hw
      rw [indicator_of_mem hw']
      exact congrArg g (hecoe w)
    exact (contMDiffAt_comp_chartUnion χ hne htrans g hg a z (hsrc hzs)).congr_of_eventuallyEq heq

private theorem exists_chart_smooth_fine_approximation_of_not_nonempty {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} {r : ℕ}
    (χ : ι → OpenPartialHomeomorph E E) {ε : E → ℝ} (hem : ¬Nonempty (chartUnionOpens χ)) :
    ∃ h : E → E,
      (∀ a, ContDiffOn ℝ ∞ (h ∘ (χ a).symm) (χ a).target) ∧
      ContDiffOn ℝ r h (⋃ a, (χ a).source) ∧
      ∀ x ∈ ⋃ a, (χ a).source, ∀ k, k ≤ r →
        ‖iteratedFDeriv ℝ k (fun y => h y - y) x‖ ≤ ε x := by
  have hfalse : ∀ x, x ∈ ⋃ a, (χ a).source → False := fun x hx =>
    hem ⟨⟨x, mem_chartUnionOpens.mpr (mem_iUnion.mp hx)⟩⟩
  refine ⟨id, fun a y hy => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · exact (hfalse _ (mem_iUnion_of_mem a ((χ a).map_target hy))).elim
  · exact (hfalse x hx).elim
  · exact (hfalse x hx).elim

private theorem tsum_geometric_two_encode_le_two {κ : Type*} [Encodable κ] :
    ∑' i : κ, (1 / 2 : ℝ) ^ (Encodable.encode i) ≤ 2 :=
  (Summable.tsum_le_tsum_of_inj (f := fun i : κ => (1 / 2 : ℝ) ^ (Encodable.encode i))
    (g := fun n : ℕ => (1 / 2 : ℝ) ^ n) Encodable.encode Encodable.encode_injective
    (fun c _ => pow_nonneg (by norm_num) c) (fun _ => le_rfl)
    summable_geometric_two_encode summable_geometric_two).trans_eq tsum_geometric_two

theorem exists_chart_smooth_fine_approximation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} {r : ℕ}
    (χ : ι → OpenPartialHomeomorph E E)
    (hχ : ∀ a, ContDiffOn ℝ r (χ a) (χ a).source)
    (hχsymm : ∀ a, ContDiffOn ℝ r (χ a).symm (χ a).target)
    (htrans : ∀ a b,
      ContDiffOn ℝ ∞ ((χ a).symm.trans (χ b)) ((χ a).symm.trans (χ b)).source)
    {ε : E → ℝ} (hε : ContinuousOn ε (⋃ a, (χ a).source))
    (hεpos : ∀ x ∈ ⋃ a, (χ a).source, 0 < ε x) :
    ∃ h : E → E,
      (∀ a, ContDiffOn ℝ ∞ (h ∘ (χ a).symm) (χ a).target) ∧
      ContDiffOn ℝ r h (⋃ a, (χ a).source) ∧
      ∀ x ∈ ⋃ a, (χ a).source, ∀ k, k ≤ r →
        ‖iteratedFDeriv ℝ k (fun y => h y - y) x‖ ≤ ε x := by
  by_cases hne : Nonempty (chartUnionOpens χ)
  · let _ : ChartedSpace E (chartUnionOpens χ) := chartUnionChartedSpace χ hne
    have hWo : IsOpen (chartUnionOpens χ : Set E) := (chartUnionOpens χ).isOpen
    have hεW : ContinuousOn ε (chartUnionOpens χ : Set E) := hε
    have hmemW : ∀ x ∈ ⋃ a, (χ a).source, x ∈ chartUnionOpens χ :=
      fun x hx => mem_chartUnionOpens.mpr (mem_iUnion.mp hx)
    have hmemU : ∀ x ∈ chartUnionOpens χ, x ∈ ⋃ a, (χ a).source :=
      fun x hx => mem_iUnion.mpr (mem_chartUnionOpens.mp hx)
    obtain ⟨κ, ⟨hκ⟩, a, U, ρ, hUo, hUlf, hρU, hρc, hUa⟩ :=
      exists_chartUnion_partition χ hne htrans
    choose p q hp hq hvan hqρ hbd hpm using fun i : κ =>
      exists_chartUnion_piece χ hχ hχsymm htrans hne (a i) (U i) (hUo i) (hUa i) (ρ i)
        (ρ i).contMDiff (hρU i) (hρc i)
        (ε := fun x => (1 / 2 : ℝ) ^ (Encodable.encode i) * (ε x / 2))
        (continuousOn_const.fun_mul (hεW.div_const 2))
        (fun x hx => mul_pos (pow_pos (by norm_num) _) (half_pos (hεpos x (hmemU x hx))))
    have hnotimg : ∀ i (z : chartUnionOpens χ), z ∉ U i → (z : E) ∉ Subtype.val '' U i := by
      rintro i z hzU ⟨w, hw, hwz⟩
      have hwz' : w = z := Subtype.ext hwz
      rw [hwz'] at hw
      exact hzU hw
    have hsuppP : ∀ i, support (fun z : chartUnionOpens χ => p i z) ⊆ U i := by
      intro i z hz
      by_contra hzU
      exact (Function.mem_support.mp hz) (hvan i z (hnotimg i z hzU)).1
    have hsuppQ : ∀ i, support (fun z : chartUnionOpens χ => q i z) ⊆ U i := by
      intro i z hz
      by_contra hzU
      exact (Function.mem_support.mp hz) (hvan i z (hnotimg i z hzU)).2
    have hsuppPQ : ∀ i, support (fun z : chartUnionOpens χ => p i z - q i z) ⊆ U i := by
      intro i z hz
      by_contra hzU
      have hne0 : p i z - q i z ≠ 0 := Function.mem_support.mp hz
      rw [(hvan i z (hnotimg i z hzU)).1, (hvan i z (hnotimg i z hzU)).2, sub_self] at hne0
      exact hne0 rfl
    have hlocP : LocallyFinite fun i => support (fun z : chartUnionOpens χ => p i z) :=
      hUlf.subset hsuppP
    have hlocQ : LocallyFinite fun i => support (fun z : chartUnionOpens χ => q i z) :=
      hUlf.subset hsuppQ
    have hlocPQ : LocallyFinite fun i => support (fun z : chartUnionOpens χ => p i z - q i z) :=
      hUlf.subset hsuppPQ
    have hsumq : ∀ z : chartUnionOpens χ, ∑ᶠ i, q i z = (z : E) := by
      intro z
      have hfin : Function.HasFiniteSupport fun i => ρ i z := ρ.locallyFinite.point_finite z
      calc ∑ᶠ i, q i z = ∑ᶠ i, ρ i z • (z : E) := finsum_congr fun i => hqρ i z
        _ = (∑ᶠ i, ρ i z) • (z : E) := (finsum_smul' hfin (z : E)).symm
        _ = (z : E) := by rw [ρ.sum_eq_one (mem_univ z), one_smul]
    refine ⟨fun x => ∑ᶠ i, p i x, fun b => ?_, ?_, fun x hx k hk => ?_⟩
    · have hH : letI := chartUnionChartedSpace χ hne
          ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun z : chartUnionOpens χ => ∑ᶠ i, p i z) := by
        have hpm' : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun z : chartUnionOpens χ => p i z) := hpm
        exact contMDiff_finsum hpm' hlocP
      refine (contDiffOn_comp_chartUnion_symm χ hne htrans _ hH b).congr fun y hy => ?_
      have hss : (((χ b).subtypeRestr hne).symm y : E) = (χ b).symm y := by
        have hy' : y ∈ ((χ b).subtypeRestr hne).target := by
          rw [OpenPartialHomeomorph.subtypeRestr_def, OpenPartialHomeomorph.trans_target,
            TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
          exact ⟨hy, mem_chartUnionOpens.mpr ⟨b, (χ b).map_target hy⟩⟩
        exact (χ b).subtypeRestr_symm_apply hne hy'
      change ∑ᶠ i, p i ((χ b).symm y) = ∑ᶠ i, p i (((χ b).subtypeRestr hne).symm y : E)
      rw [hss]
    · have hc : ContDiffOn ℝ r (fun x => ∑ᶠ i, p i x) (chartUnionOpens χ : Set E) :=
        contDiffOn_finsum_of_locallyFinite_restrict (f := p) hWo hlocP (r : ℕ∞ω)
          fun i => (hp i).contDiffOn
      exact hc
    · have hxW : x ∈ (chartUnionOpens χ : Set E) := hmemW x hx
      have hev : (fun y => ∑ᶠ i, p i y - y) =ᶠ[𝓝 x] (fun y => ∑ᶠ i, (p i y - q i y)) := by
        filter_upwards [hWo.mem_nhds hxW] with y hy
        have hfp : Function.HasFiniteSupport fun i => p i y := hlocP.point_finite ⟨y, hy⟩
        have hfq : Function.HasFiniteSupport fun i => q i y := hlocQ.point_finite ⟨y, hy⟩
        have hq' : ∑ᶠ i, q i y = y := hsumq ⟨y, hy⟩
        rw [finsum_sub_distrib hfp hfq, hq']
      have hjet : iteratedFDeriv ℝ k (fun y => ∑ᶠ i, p i y - y) x =
          iteratedFDeriv ℝ k (fun y => ∑ᶠ i, (p i y - q i y)) x :=
        (hev.iteratedFDeriv ℝ k).eq_of_nhds
      have hk' : (k : ℕ∞ω) ≤ r := Nat.cast_le.mpr hk
      have hbound := norm_iteratedFDeriv_finsum_le_of_locallyFinite_restrict
        (f := fun i y => p i y - q i y) hWo hlocPQ k hxW
        (fun i => ((hp i).sub (hq i)).contDiffAt.of_le hk')
        (summable_geometric_two_encode.mul_right (ε x / 2))
        (fun i => hbd i k hk x hxW)
      have hfinal : ‖iteratedFDeriv ℝ k (fun y => ∑ᶠ i, (p i y - q i y)) x‖ ≤ ε x := by
        refine hbound.trans ?_
        rw [Summable.tsum_mul_right _ summable_geometric_two_encode]
        calc (∑' i : κ, (1 / 2 : ℝ) ^ (Encodable.encode i)) * (ε x / 2) ≤ 2 * (ε x / 2) :=
              mul_le_mul_of_nonneg_right tsum_geometric_two_encode_le_two
                (half_pos (hεpos x hx)).le
          _ = ε x := by ring
      rw [← hjet] at hfinal
      exact hfinal
  · exact exists_chart_smooth_fine_approximation_of_not_nonempty χ hne

theorem exists_chart_smooth_fine_approximation_of_nonempty {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} {r : ℕ}
    (χ : ι → OpenPartialHomeomorph E E)
    (hχ : ∀ a, ContDiffOn ℝ r (χ a) (χ a).source)
    (hχsymm : ∀ a, ContDiffOn ℝ r (χ a).symm (χ a).target)
    (htrans : ∀ a b,
      ContDiffOn ℝ ∞ ((χ a).symm.trans (χ b)) ((χ a).symm.trans (χ b)).source)
    {ε : E → ℝ} (hε : ContinuousOn ε (⋃ a, (χ a).source))
    (hεpos : ∀ x ∈ ⋃ a, (χ a).source, 0 < ε x) (hne : Nonempty (chartUnionOpens χ)) :
    ∃ h : E → E,
      (∀ a, ContDiffOn ℝ ∞ (h ∘ (χ a).symm) (χ a).target) ∧
      ContDiffOn ℝ r h (⋃ a, (χ a).source) ∧
      ∀ x ∈ ⋃ a, (χ a).source, ∀ k, k ≤ r →
        ‖iteratedFDeriv ℝ k (fun y => h y - y) x‖ ≤ ε x :=
  let _ : ChartedSpace E (chartUnionOpens χ) := chartUnionChartedSpace χ hne
  exists_chart_smooth_fine_approximation χ hχ hχsymm htrans hε hεpos

end DifferentialGeometry.Analysis
