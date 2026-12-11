module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Analysis.Calculus.MapConvergence.Composition
public import DifferentialGeometry.Analysis.Calculus.MapConvergence.EventualCongruence
public import DifferentialGeometry.Analysis.Calculus.MapConvergence.SmoothInverseOn
public import DifferentialGeometry.Topology.UniformConvergence

public section

set_option autoImplicit false
namespace DifferentialGeometry.Analysis.Calculus.MapConvergence
open Analysis Filter _root_.Topology
open scoped ContDiff
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem tendstoUniformlyOn_iteratedFDeriv_comp_moving_finite
    {K : Set E} {V K' : Set F} {p : ℕ}
    {A : ℕ → F → G} {Ainf : F → G} {B : ℕ → E → F} {Binf : E → F}
    (hV : IsOpen V) (hK' : IsCompact K') (hK'V : K' ⊆ V)
    (hA : MapCPConvergenceOn K' p A Ainf)
    (hAc : ∀ k, ContDiffOn ℝ (p : ℕ∞) (A k) V)
    (hAinfc : ContDiffOn ℝ (p : ℕ∞) Ainf V)
    (hB : TendstoUniformlyOn B Binf atTop K)
    (hBK' : ∀ᶠ k in atTop, Set.MapsTo (B k) K K')
    (hBinfK' : Set.MapsTo Binf K K') (r : ℕ) (hr : r ≤ p) :
    TendstoUniformlyOn
      (fun k x => iteratedFDeriv ℝ r (A k) (B k x))
      (fun x => iteratedFDeriv ℝ r Ainf (Binf x)) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hAder :
      TendstoUniformlyOn
        (fun k y => iteratedFDeriv ℝ r (A k) y)
        (fun y => iteratedFDeriv ℝ r Ainf y) atTop K' :=
    hA.tendstoUniformlyOn_iteratedFDeriv hV hK'V hAc hAinfc hr
  have hDcont : ContinuousOn (fun y => iteratedFDeriv ℝ r Ainf y) K' :=
    ((ContinuousOn.continuousOn_iteratedFDeriv hAinfc hV
      (by exact_mod_cast hr)).mono hK'V)
  have hDuc : UniformContinuousOn (fun y => iteratedFDeriv ℝ r Ainf y) K' :=
    hK'.uniformContinuousOn_of_continuous hDcont
  have hDcomp :
      TendstoUniformlyOn
        (fun k x => iteratedFDeriv ℝ r Ainf (B k x))
        (fun x => iteratedFDeriv ℝ r Ainf (Binf x)) atTop K :=
    UniformContinuousOn.comp_tendstoUniformlyOn_eventually hBK' hBinfK' hDuc hB
  rw [Metric.tendstoUniformlyOn_iff] at hAder hDcomp
  obtain ⟨NA, hNA⟩ := eventually_atTop.mp (hAder (ε / 2) (by positivity))
  obtain ⟨NB, hNB⟩ := eventually_atTop.mp (hDcomp (ε / 2) (by positivity))
  obtain ⟨NM, hNM⟩ := eventually_atTop.mp hBK'
  rw [eventually_atTop]
  refine ⟨max (max NA NB) NM, fun k hk x hx => ?_⟩
  have hkA : NA ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk)
  have hkB : NB ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk)
  have hkM : NM ≤ k := le_trans (le_max_right _ _) hk
  have hBxK' : B k x ∈ K' := hNM k hkM hx
  calc
    dist (iteratedFDeriv ℝ r Ainf (Binf x))
        (iteratedFDeriv ℝ r (A k) (B k x))
        ≤ dist (iteratedFDeriv ℝ r Ainf (Binf x))
              (iteratedFDeriv ℝ r Ainf (B k x))
          + dist (iteratedFDeriv ℝ r Ainf (B k x))
              (iteratedFDeriv ℝ r (A k) (B k x)) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
        exact add_lt_add (hNB k hkB x hx) (hNA k hkA (B k x) hBxK')
    _ = ε := by ring

theorem MapCPConvergenceOn.comp_finite
    {U K : Set E} {V : Set F} {p : ℕ} (hU : IsOpen U) (hV : IsOpen V)
    [ProperSpace F]
    {B : ℕ → E → F} {Binf : E → F} {A : ℕ → F → G} {Ainf : F → G}
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hB : MapCPConvergenceOn K p B Binf)
    (hA : ∀ S : Set F, IsCompact S → S ⊆ V → MapCPConvergenceOn S p A Ainf)
    (hBc : ∀ k, ContDiffOn ℝ (p : ℕ∞) (B k) U)
    (hBinfc : ContDiffOn ℝ (p : ℕ∞) Binf U)
    (hAc : ∀ k, ContDiffOn ℝ (p : ℕ∞) (A k) V)
    (hAinfc : ContDiffOn ℝ (p : ℕ∞) Ainf V)
    (hmap : Set.MapsTo Binf U V) (hmapk : ∀ k, Set.MapsTo (B k) U V) :
    MapCPConvergenceOn K p (fun k x => A k (B k x)) (fun x => Ainf (Binf x)) := by
  have hBinf_cont : ContinuousOn Binf U := hBinfc.continuousOn
  have hBKcpt : IsCompact (Binf '' K) := hK.image_of_continuousOn (hBinf_cont.mono hKU)
  have hBKV : Binf '' K ⊆ V := by
    rintro y ⟨x, hx, rfl⟩
    exact hmap (hKU hx)
  obtain ⟨δ₀, hδ₀pos, hδ₀V⟩ := hBKcpt.exists_cthickening_subset_open hV hBKV
  set K' : Set F := Metric.cthickening δ₀ (Binf '' K) with hK'def
  have hK'compact : IsCompact K' := hBKcpt.cthickening
  have hK'V : K' ⊆ V := hδ₀V
  have hB0 : TendstoUniformlyOn B Binf atTop K :=
    tendstoUniformlyOn_of_cPConvergence (hB.mono_order (Nat.zero_le p))
  rw [Metric.tendstoUniformlyOn_iff] at hB0
  obtain ⟨NB, hNB⟩ := eventually_atTop.mp (hB0 δ₀ hδ₀pos)
  have hBK' : ∀ᶠ k in atTop, Set.MapsTo (B k) K K' := by
    rw [eventually_atTop]
    refine ⟨NB, fun k hk x hx => ?_⟩
    have hclose : dist (Binf x) (B k x) < δ₀ := hNB k hk x hx
    exact Metric.mem_cthickening_of_dist_le (B k x) (Binf x) δ₀ (Binf '' K)
      ⟨x, hx, rfl⟩ (by rw [dist_comm]; exact le_of_lt hclose)
  have hBinfK' : Set.MapsTo Binf K K' := by
    intro x hx
    exact Metric.self_subset_cthickening _ ⟨x, hx, rfl⟩
  refine mapCPConvergenceOn_of_tendstoUniformlyOn hU hKU
    (fun k => ContDiffOn.comp (hAc k)
      (hBc k) (hmapk k))
    (ContDiffOn.comp hAinfc
      hBinfc hmap) ?_
  intro r hr
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let l : Filter (ℕ × E) := atTop ×ˢ Filter.principal K
  let p₁ : ℕ × E → FormalMultilinearSeries ℝ F G :=
    fun q => ftaylorSeries ℝ (A q.1) (B q.1 q.2)
  let p₂ : ℕ × E → FormalMultilinearSeries ℝ F G :=
    fun q => ftaylorSeries ℝ Ainf (Binf q.2)
  let q₁ : ℕ × E → FormalMultilinearSeries ℝ E F :=
    fun q => ftaylorSeries ℝ (B q.1) q.2
  let q₂ : ℕ × E → FormalMultilinearSeries ℝ E F :=
    fun q => ftaylorSeries ℝ Binf q.2
  have hAeval : ∀ i : ℕ, i ≤ p →
      TendstoUniformlyOn
        (fun k x => iteratedFDeriv ℝ i (A k) (B k x))
        (fun x => iteratedFDeriv ℝ i Ainf (Binf x)) atTop K :=
    fun i hi => tendstoUniformlyOn_iteratedFDeriv_comp_moving_finite hV hK'compact hK'V
      (hA K' hK'compact hK'V) hAc hAinfc (tendstoUniformlyOn_of_cPConvergence (hB.mono_order (Nat.zero_le p)))
      hBK' hBinfK' i hi
  have hBder : ∀ i : ℕ, i ≤ p →
      TendstoUniformlyOn
        (fun k x => iteratedFDeriv ℝ i (B k) x)
        (fun x => iteratedFDeriv ℝ i Binf x) atTop K :=
    fun i hi => hB.tendstoUniformlyOn_iteratedFDeriv hU hKU
      hBc
      hBinfc hi
  have hcompLittle :
      (fun q : ℕ × E =>
        iteratedFDeriv ℝ r (fun x => A q.1 (B q.1 x)) q.2 -
          iteratedFDeriv ℝ r (fun x => Ainf (Binf x)) q.2)
        =o[l] (fun _ : ℕ × E => (1 : ℝ)) := by
    have htaylor :
        (fun q : ℕ × E =>
          iteratedFDeriv ℝ r (fun x => A q.1 (B q.1 x)) q.2 -
            iteratedFDeriv ℝ r (fun x => Ainf (Binf x)) q.2)
          =ᶠ[l] fun q =>
            (p₁ q).taylorComp (q₁ q) r - (p₂ q).taylorComp (q₂ q) r := by
      change ∀ᶠ q in atTop ×ˢ Filter.principal K,
        (fun q : ℕ × E =>
          iteratedFDeriv ℝ r (fun x => A q.1 (B q.1 x)) q.2 -
            iteratedFDeriv ℝ r (fun x => Ainf (Binf x)) q.2)
          q = ((p₁ q).taylorComp (q₁ q) r - (p₂ q).taylorComp (q₂ q) r)
      rw [eventually_prod_principal_iff]
      refine Eventually.of_forall fun k x hx => ?_
      have hxU : x ∈ U := hKU hx
      have hBkV : B k x ∈ V := hmapk k hxU
      have hBinfV : Binf x ∈ V := hmap hxU
      dsimp [p₁, p₂, q₁, q₂]
      have hcur :
          iteratedFDeriv ℝ r (fun x => A k (B k x)) x =
            (ftaylorSeries ℝ (A k) (B k x)).taylorComp (ftaylorSeries ℝ (B k) x) r := by
        simpa [Function.comp_def] using
          (iteratedFDeriv_comp
          ((hAc k).contDiffAt (hV.mem_nhds hBkV))
          ((hBc k).contDiffAt (hU.mem_nhds hxU))
          (by exact_mod_cast hr : (r : WithTop ℕ∞) ≤ (p : ℕ∞)))
      have hlim :
          iteratedFDeriv ℝ r (fun x => Ainf (Binf x)) x =
            (ftaylorSeries ℝ Ainf (Binf x)).taylorComp (ftaylorSeries ℝ Binf x) r := by
        simpa [Function.comp_def] using
          (iteratedFDeriv_comp
          (hAinfc.contDiffAt (hV.mem_nhds hBinfV))
          (hBinfc.contDiffAt (hU.mem_nhds hxU))
          (by exact_mod_cast hr : (r : WithTop ℕ∞) ≤ (p : ℕ∞)))
      rw [hcur, hlim]
    refine htaylor.trans_isLittleO ?_
    refine FormalMultilinearSeries.taylorComp_sub_taylorComp_isLittleO ?hp ?hpf ?hq1 ?hq2 ?hqf
    · intro i hi
      obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ y ∈ K', ‖iteratedFDeriv ℝ i Ainf y‖ ≤ C := by
        obtain ⟨C, hC⟩ := hK'compact.bddAbove_image
          ((ContinuousOn.continuousOn_iteratedFDeriv hAinfc hV
            (by exact_mod_cast hi.trans hr)).norm.mono hK'V)
        exact ⟨C, fun y hy => hC ⟨y, hy, rfl⟩⟩
      exact isBoundedUnder_prod_principal_of_eventually_forall_le
        ⟨C + 1, TendstoUniformlyOn.eventually_norm_le (hAeval i (hi.trans hr))
          (fun x hx => hC (Binf x) (hBinfK' hx))⟩
    · intro i hi
      exact TendstoUniformlyOn.isLittleO_sub_const (hAeval i (hi.trans hr))
    · intro i hi
      obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ i Binf x‖ ≤ C := by
        obtain ⟨C, hC⟩ := hK.bddAbove_image
          ((ContinuousOn.continuousOn_iteratedFDeriv hBinfc hU
            (by exact_mod_cast hi.trans hr)).norm.mono hKU)
        exact ⟨C, fun x hx => hC ⟨x, hx, rfl⟩⟩
      exact isBoundedUnder_prod_principal_of_eventually_forall_le
        ⟨C + 1, TendstoUniformlyOn.eventually_norm_le (hBder i (hi.trans hr)) hC⟩
    · intro i hi
      obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ i Binf x‖ ≤ C := by
        obtain ⟨C, hC⟩ := hK.bddAbove_image
          ((ContinuousOn.continuousOn_iteratedFDeriv hBinfc hU
            (by exact_mod_cast hi.trans hr)).norm.mono hKU)
        exact ⟨C, fun x hx => hC ⟨x, hx, rfl⟩⟩
      exact isBoundedUnder_prod_principal_of_forall_le
        ⟨C, fun _ x hx => hC x hx⟩
    · intro i hi
      exact TendstoUniformlyOn.isLittleO_sub_const (hBder i (hi.trans hr))
  have htend : Tendsto
      (fun q : ℕ × E =>
        iteratedFDeriv ℝ r (fun x => A q.1 (B q.1 x)) q.2 -
          iteratedFDeriv ℝ r (fun x => Ainf (Binf x)) q.2)
      l (𝓝 0) := (Asymptotics.isLittleO_one_iff ℝ).mp hcompLittle
  rw [Metric.tendsto_nhds] at htend
  have htail : ∀ᶠ (x : ℕ × E) in atTop ×ˢ Filter.principal K,
      dist
        (iteratedFDeriv ℝ r (fun x_1 => A x.1 (B x.1 x_1)) x.2 -
          iteratedFDeriv ℝ r (fun x => Ainf (Binf x)) x.2) 0 < ε :=
    htend ε hε
  rw [eventually_prod_principal_iff] at htail
  exact htail.mono fun k hk x hx => by
    simpa [dist_eq_norm, norm_sub_rev] using hk x hx

theorem mapCPConvergenceOn_comp_of_eventually_contDiffOn
    [LocallyCompactSpace E] [ProperSpace F]
    {U : Set E} {V : Set F} {p : ℕ}
    {B : ℕ → E → F} {Binf : E → F} {A : ℕ → F → G} {Ainf : F → G}
    (hU : IsOpen U) (hV : IsOpen V)
    (hB : ∀ L : Set E, IsCompact L → L ⊆ U → MapCPConvergenceOn L p B Binf)
    (hA : ∀ S : Set F, IsCompact S → S ⊆ V → MapCPConvergenceOn S p A Ainf)
    (hBc : ∀ L : Set E, IsCompact L → L ⊆ U →
      ∀ᶠ i in atTop, ContDiffOn ℝ (p : ℕ∞) (B i) L)
    (hBinfc : ContDiffOn ℝ (p : ℕ∞) Binf U)
    (hAc : ∀ S : Set F, IsCompact S → S ⊆ V →
      ∀ᶠ i in atTop, ContDiffOn ℝ (p : ℕ∞) (A i) S)
    (hAinfc : ContDiffOn ℝ (p : ℕ∞) Ainf V)
    (hmap : Set.MapsTo Binf U V)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) :
    MapCPConvergenceOn K p (fun i x => A i (B i x)) (fun x => Ainf (Binf x)) := by
  obtain ⟨W, hW, hKW, hWU, hWc⟩ :=
    exists_open_between_and_isCompact_closure hK hU hKU
  have hWsub : W ⊆ U := subset_closure.trans hWU
  have himage : IsCompact (Binf '' closure W) :=
    hWc.image_of_continuousOn (hBinfc.continuousOn.mono hWU)
  have himageV : Binf '' closure W ⊆ V := by
    rintro y ⟨x, hx, rfl⟩
    exact hmap (hWU hx)
  obtain ⟨T, hT, hBT, hTV, hTc⟩ :=
    exists_open_between_and_isCompact_closure himage hV himageV
  have hTsub : T ⊆ V := subset_closure.trans hTV
  obtain ⟨δ, hδ, hδT⟩ := himage.exists_thickening_subset_open hT hBT
  have hBzero := tendstoUniformlyOn_of_cPConvergence
    ((hB (closure W) hWc hWU).mono_order (Nat.zero_le p))
  have hmaps : ∀ᶠ i in atTop, Set.MapsTo (B i) (closure W) T := by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hBzero) δ hδ] with i hi
    intro x hx
    apply hδT
    rw [Metric.mem_thickening_iff]
    exact ⟨Binf x, ⟨x, hx, rfl⟩, by simpa only [dist_comm] using hi x hx⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (((hBc (closure W) hWc hWU).and (hAc (closure T) hTc hTV)).and hmaps)
  have hshift : StrictMono (fun i : ℕ => i + N) :=
    fun _ _ hij => Nat.add_lt_add_right hij N
  have hshifted : MapCPConvergenceOn K p
      (fun i x => A (i + N) (B (i + N) x)) (fun x => Ainf (Binf x)) := by
    apply MapCPConvergenceOn.comp_finite hW hT hK hKW
      ((hB K hK hKU).comp_subseq hshift)
    · intro S hS hST
      exact (hA S hS (hST.trans hTsub)).comp_subseq hshift
    · intro i
      exact ((hN (i + N) (Nat.le_add_left N i)).1.1).mono subset_closure
    · exact hBinfc.mono hWsub
    · intro i
      exact ((hN (i + N) (Nat.le_add_left N i)).1.2).mono subset_closure
    · exact hAinfc.mono hTsub
    · intro x hx
      exact hBT ⟨x, subset_closure hx, rfl⟩
    · intro i x hx
      exact (hN (i + N) (Nat.le_add_left N i)).2 (subset_closure hx)
  intro ε hε
  obtain ⟨M, hM⟩ := hshifted ε hε
  refine ⟨M + N, fun i hi r hr x hx => ?_⟩
  have hNi : N ≤ i := by omega
  have hMi : M ≤ i - N := by omega
  simpa only [Nat.sub_add_cancel hNi] using hM (i - N) hMi r hr x hx

end DifferentialGeometry.Analysis.Calculus.MapConvergence

section ChartTransition


set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold

namespace DifferentialGeometry.Analysis.Calculus.MapConvergence

theorem mapCPConvergenceOn_chart_inverse_comp_of_transition_convergence
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    {Y : ℕ → Type*} [∀ i, TopologicalSpace (Y i)]
    {U K : Set E} {p : ℕ}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {e : ∀ i, OpenPartialHomeomorph F (Y i)}
    {d : ∀ i, OpenPartialHomeomorph E (Y i)}
    {g : ∀ i, E → Y i} (q : OpenPartialHomeomorph E F) (hUq : U ⊆ q.source)
    (himage : ∀ L : Set E, IsCompact L → L ⊆ U →
      ∀ᶠ i in atTop, MapsTo (g i) L (e i).target)
    (hg : ∀ L : Set E, IsCompact L → L ⊆ U →
      MapCPConvergenceOn L p (fun i x => (e i).symm (g i x)) q)
    (hτ : ∀ S : Set F, IsCompact S → S ⊆ q.target →
      MapCPConvergenceOn S p (fun i x => (d i).symm (e i x)) q.symm)
    (hgc : ∀ L : Set E, IsCompact L → L ⊆ U →
      ∀ᶠ i in atTop, ContDiffOn ℝ (p : ℕ∞) (fun x => (e i).symm (g i x)) L)
    (hqc : ContDiffOn ℝ (p : ℕ∞) q U)
    (hτc : ∀ S : Set F, IsCompact S → S ⊆ q.target →
      ∀ᶠ i in atTop, ContDiffOn ℝ (p : ℕ∞) (fun x => (d i).symm (e i x)) S)
    (hτinf : ContDiffOn ℝ (p : ℕ∞) q.symm q.target)
    (hτimage : ∀ S : Set F, IsCompact S → S ⊆ q.target →
      ∀ᶠ i in atTop, MapsTo (e i) S (d i).target) :
    (∀ᶠ i in atTop, MapsTo (g i) K (d i).target) ∧
      MapCPConvergenceOn K p (fun i x => (d i).symm (g i x)) id := by
  have hzero := tendstoUniformlyOn_of_cPConvergence
    ((hg K hK hKU).mono_order (Nat.zero_le p))
  obtain ⟨S, hS, hSq, _, hSimage⟩ :=
    hzero.exists_isCompact_eventually_mapsTo_of_isCompact hK
      (hqc.continuousOn.mono hKU) q.open_target
      (fun _ hx => q.map_source (hUq (hKU hx)))
  constructor
  · filter_upwards [hSimage, hτimage S hS hSq, himage K hK hKU] with i hi hτi hgi
    intro x hx
    have hmem := hτi (hi hx)
    rwa [(e i).right_inv (hgi hx)] at hmem
  · have hcomp := mapCPConvergenceOn_comp_of_eventually_contDiffOn
      hU q.open_target hg hτ hgc hqc hτc hτinf
      (fun _ hx => q.map_source (hUq hx)) hK hKU
    obtain ⟨W, hW, hKW, hWU, hWc⟩ :=
      exists_open_between_and_isCompact_closure hK hU hKU
    have hWU' : W ⊆ U := subset_closure.trans hWU
    apply hcomp.congr_eventually hW hKW ?_
      (fun _ hx => (q.left_inv (hUq (hWU' hx))).symm)
    filter_upwards [himage (closure W) hWc hWU] with i hi x hx
    dsimp only
    rw [(e i).right_inv (hi (subset_closure hx))]

theorem mapCPConvergenceOn_chart_inverse_comp_of_partialDiffeomorph_transitions
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    {Y : ℕ → Type*} [∀ i, TopologicalSpace (Y i)] [∀ i, ChartedSpace E (Y i)]
    {p : ℕ} {W : Set X} {K : Set E} (hW : IsOpen W) (hK : IsCompact K)
    (σ ψ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E X p)
    (hKdomain : K ⊆ σ.source ∩ σ ⁻¹' (W ∩ ψ.target))
    (e d : ∀ i, PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E (Y i) p)
    (g : ∀ i, X → Y i)
    (hgc : ∀ i, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) p (g i) W)
    (himage : ∀ L : Set E, IsCompact L → L ⊆ σ.source ∩ σ ⁻¹' (W ∩ ψ.target) →
      ∀ᶠ i in atTop, MapsTo (g i ∘ σ) L (e i).target)
    (hg : ∀ L : Set E, IsCompact L → L ⊆ σ.source ∩ σ ⁻¹' (W ∩ ψ.target) →
      MapCPConvergenceOn L p (fun i x => (e i).symm (g i (σ x))) (σ.trans ψ.symm))
    (hτ : ∀ S : Set E, IsCompact S → S ⊆ (σ.trans ψ.symm).target →
      MapCPConvergenceOn S p (fun i x => (d i).symm (e i x)) (σ.trans ψ.symm).symm)
    (hτsource : ∀ S : Set E, IsCompact S → S ⊆ (σ.trans ψ.symm).target →
      ∀ᶠ i in atTop, S ⊆ ((e i).trans (d i).symm).source) :
    (∀ᶠ i in atTop, MapsTo (g i ∘ σ) K (d i).target) ∧
      MapCPConvergenceOn K p (fun i x => (d i).symm (g i (σ x))) id := by
  let U : Set E := σ.source ∩ σ ⁻¹' (W ∩ ψ.target)
  have hU : IsOpen U :=
    σ.toOpenPartialHomeomorph.isOpen_inter_preimage (hW.inter ψ.open_target)
  have hUq : U ⊆ (σ.trans ψ.symm).source := fun _ hx => ⟨hx.1, hx.2.2⟩
  have hσ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) p σ U :=
    σ.contMDiffOn_toFun.mono inter_subset_left
  have hσW : MapsTo σ U W := fun _ hx => hx.2.1
  apply mapCPConvergenceOn_chart_inverse_comp_of_transition_convergence
    (E := E) (F := E) (Y := Y) (U := U) (K := K) (p := p)
    (e := fun i => (e i).toOpenPartialHomeomorph)
    (d := fun i => (d i).toOpenPartialHomeomorph)
    (g := fun i => g i ∘ σ)
    hU hK hKdomain (σ.trans ψ.symm).toOpenPartialHomeomorph hUq himage hg hτ
  · intro L hL hLU
    filter_upwards [himage L hL hLU] with i hi
    have hcomp := (e i).contMDiffOn_invFun.comp
      (((hgc i).comp hσ hσW).mono hLU) hi
    exact hcomp.contDiffOn
  · exact (σ.trans ψ.symm).contMDiffOn_toFun.contDiffOn.mono hUq
  · intro S hS hSq
    filter_upwards [hτsource S hS hSq] with i hi
    exact (((e i).trans (d i).symm).contMDiffOn_toFun.contDiffOn).mono hi
  · exact (σ.trans ψ.symm).contMDiffOn_invFun.contDiffOn
  · intro S hS hSq
    filter_upwards [hτsource S hS hSq] with i hi x hx
    exact (hi hx).2

theorem mapCPConvergenceOn_chart_inverse_comp_of_source_chart_convergence
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E H'}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    {Y : ℕ → Type*} [∀ i, TopologicalSpace (Y i)] [∀ i, ChartedSpace H' (Y i)]
    {p : ℕ} {V : Set X} {K : Set E} (hV : IsOpen V) (hK : IsCompact K)
    (σ ψ : PartialDiffeomorph 𝓘(ℝ, E) I E X p)
    (hKdomain : K ⊆ σ.source ∩ σ ⁻¹' (V ∩ ψ.target))
    (Φ : ∀ i, PartialDiffeomorph 𝓘(ℝ, E) J E (Y i) p)
    (F : ∀ i, X → Y i)
    (hF : ∀ᶠ i in atTop, ContMDiffOn I J p (F i) V)
    (himage : ∀ L : Set E, IsCompact L → L ⊆ ψ.source ∩ ψ ⁻¹' V →
      ∀ᶠ i in atTop, MapsTo (F i ∘ ψ) L (Φ i).target)
    (hconv : ∀ L : Set E, IsCompact L → L ⊆ ψ.source ∩ ψ ⁻¹' V →
      MapCPConvergenceOn L p (fun i x => (Φ i).symm (F i (ψ x))) id) :
    (∀ᶠ i in atTop, MapsTo (F i ∘ σ) K (Φ i).target) ∧
      MapCPConvergenceOn K p (fun i x => (Φ i).symm (F i (σ x))) (σ.trans ψ.symm) := by
  let U : Set E := σ.source ∩ σ ⁻¹' (V ∩ ψ.target)
  let D : Set E := ψ.source ∩ ψ ⁻¹' V
  let q : E → E := σ.trans ψ.symm
  have hU : IsOpen U :=
    σ.toOpenPartialHomeomorph.isOpen_inter_preimage (hV.inter ψ.open_target)
  have hD : IsOpen D := ψ.toOpenPartialHomeomorph.isOpen_inter_preimage hV
  have hUq : U ⊆ (σ.trans ψ.symm).source := fun _ hx => ⟨hx.1, hx.2.2⟩
  have hqc : ContDiffOn ℝ (p : ℕ∞) q U :=
    (σ.trans ψ.symm).contMDiffOn_toFun.contDiffOn.mono hUq
  have hψinv (x : X) (hx : x ∈ ψ.target) : ψ (ψ.symm x) = x :=
    ψ.toPartialEquiv.right_inv hx
  have hmap : MapsTo q U D := by
    intro x hx
    refine ⟨ψ.toOpenPartialHomeomorph.map_target hx.2.2, ?_⟩
    change ψ (ψ.symm (σ x)) ∈ V
    rw [hψinv (σ x) hx.2.2]
    exact hx.2.1
  have hψc : ContMDiffOn 𝓘(ℝ, E) I p ψ D :=
    ψ.contMDiffOn_toFun.mono inter_subset_left
  have hψV : MapsTo ψ D V := fun _ hx => hx.2
  have hAc : ∀ S : Set E, IsCompact S → S ⊆ D →
      ∀ᶠ i in atTop, ContDiffOn ℝ (p : ℕ∞)
        (fun x => (Φ i).symm (F i (ψ x))) S := by
    intro S hS hSD
    filter_upwards [hF, himage S hS hSD] with i hi hiimage
    have hcomp := (Φ i).contMDiffOn_invFun.comp
      ((hi.comp hψc hψV).mono hSD) hiimage
    exact hcomp.contDiffOn
  have hqconv : ∀ L : Set E, IsCompact L → L ⊆ U →
      MapCPConvergenceOn L p (fun _ : ℕ => q) q :=
    fun L hL hLU => mapCInfConvergence_const q L hL hLU p
  have hcomp := mapCPConvergenceOn_comp_of_eventually_contDiffOn
    (E := E) (F := E) (G := E) (U := U) (V := D) (p := p)
    hU hD hqconv hconv
    (fun L _ hLU => Eventually.of_forall fun _ => hqc.mono hLU)
    hqc hAc contDiffOn_id hmap hK hKdomain
  constructor
  · have hqK : IsCompact (q '' K) :=
      hK.image_of_continuousOn (hqc.continuousOn.mono hKdomain)
    have hqKD : q '' K ⊆ D := by
      rintro _ ⟨x, hx, rfl⟩
      exact hmap (hKdomain hx)
    filter_upwards [himage (q '' K) hqK hqKD] with i hi x hx
    have hmem := hi ⟨x, hx, rfl⟩
    change F i (ψ (ψ.symm (σ x))) ∈ (Φ i).target at hmem
    rwa [hψinv (σ x) (hKdomain hx).2.2] at hmem
  · apply hcomp.congr_eventually hU hKdomain ?_ (Set.eqOn_refl _ _)
    apply Eventually.of_forall
    intro i x hx
    change (Φ i).symm (F i (σ x)) = (Φ i).symm (F i (ψ (ψ.symm (σ x))))
    rw [hψinv (σ x) hx.2.2]

end DifferentialGeometry.Analysis.Calculus.MapConvergence
end

end ChartTransition

section FiniteInverse


section

set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.Analysis.Calculus.MapConvergence

open Filter _root_.Topology

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_finite_smooth_inverse_limit_subsequence_on
    {ι : Type*} [Finite ι]
    (U : ι → Set E) (V : ι → Set F)
    (Φ : ι → ℕ → E → F) (Ψ : ι → ℕ → F → E)
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i))
    (hΦ : ∀ i k, ContDiffOn ℝ (⊤ : ℕ∞) (Φ i k) (U i))
    (hΨ : ∀ i k, ContDiffOn ℝ (⊤ : ℕ∞) (Ψ i k) (V i))
    (hbΦ : ∀ i, iteratedFDerivBoundsOnCompactsWithin (U i) (Φ i))
    (hbΨ : ∀ i, iteratedFDerivBoundsOnCompactsWithin (V i) (Ψ i))
    (hLeft : ∀ i k, ∀ x ∈ U i, Ψ i k (Φ i k x) = x)
    (hRight : ∀ i k, ∀ y ∈ V i, Φ i k (Ψ i k y) = y) :
    ∃ (φ : ℕ → ℕ) (Φinf : ι → E → F) (Ψinf : ι → F → E),
      StrictMono φ ∧
      (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (Φinf i) (U i) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (Ψinf i) (V i) ∧
        MapCInfConvergenceOnCompacts (U i) (fun k => Φ i (φ k)) (Φinf i) ∧
        MapCInfConvergenceOnCompacts (V i) (fun k => Ψ i (φ k)) (Ψinf i) ∧
        (∀ x ∈ U i, Φinf i x ∈ V i → Ψinf i (Φinf i x) = x) ∧
        (∀ y ∈ V i, Ψinf i y ∈ U i → Φinf i (Ψinf i y) = y)) := by
  classical
  let QΦ : (i : ι) → (E → F) → Prop :=
    fun i f => ContDiffOn ℝ (⊤ : ℕ∞) f (U i)
  have hstepΦ : ∀ i (τ : ℕ → ℕ), StrictMono τ →
      ∃ (σ : ℕ → ℕ) (f : E → F), StrictMono σ ∧
        MapCInfConvergenceOnCompacts (U i)
          (fun n => Φ i (τ (σ n))) f ∧ QΦ i f := by
    intro i τ _
    obtain ⟨σ, f, hσ, hf, hconv⟩ :=
      exists_c_inf_convergent_subsequence_on (hU i) (fun n => Φ i (τ n))
        (fun n => hΦ i (τ n)) ((hbΦ i).comp_subseq τ)
    exact ⟨σ, f, hσ, hconv, hf⟩
  obtain ⟨φ, hφ, hΦall⟩ := exists_cInf_finite U Φ QΦ hstepΦ
  let Φinf : ι → E → F := fun i => Classical.choose (hΦall i)
  have hΦspec (i : ι) :
      MapCInfConvergenceOnCompacts (U i) (fun k => Φ i (φ k)) (Φinf i) ∧
      QΦ i (Φinf i) := Classical.choose_spec (hΦall i)
  let QΨ : (i : ι) → (F → E) → Prop :=
    fun i f => ContDiffOn ℝ (⊤ : ℕ∞) f (V i)
  have hstepΨ : ∀ i (τ : ℕ → ℕ), StrictMono τ →
      ∃ (σ : ℕ → ℕ) (f : F → E), StrictMono σ ∧
        MapCInfConvergenceOnCompacts (V i)
          (fun n => Ψ i (φ (τ (σ n)))) f ∧ QΨ i f := by
    intro i τ _
    obtain ⟨σ, f, hσ, hf, hconv⟩ :=
      exists_c_inf_convergent_subsequence_on (hV i)
        (fun n => Ψ i (φ (τ n)))
        (fun n => hΨ i (φ (τ n)))
        ((hbΨ i).comp_subseq (φ ∘ τ))
    exact ⟨σ, f, hσ, hconv, hf⟩
  obtain ⟨ρ, hρ, hΨall⟩ := exists_cInf_finite V (fun i n => Ψ i (φ n)) QΨ hstepΨ
  let ψ : ℕ → ℕ := φ ∘ ρ
  let Ψinf : ι → F → E := fun i => Classical.choose (hΨall i)
  have hΨspec (i : ι) :
      MapCInfConvergenceOnCompacts (V i) (fun k => Ψ i (φ (ρ k))) (Ψinf i) ∧
      QΨ i (Ψinf i) := Classical.choose_spec (hΨall i)
  refine ⟨ψ, Φinf, Ψinf, hφ.comp hρ, ?_⟩
  intro i
  have hFconv : MapCInfConvergenceOnCompacts (U i)
      (fun k => Φ i (ψ k)) (Φinf i) := by
    simpa only [ψ, Function.comp_apply] using (hΦspec i).1.comp_subseq hρ
  have hRconv : MapCInfConvergenceOnCompacts (V i)
      (fun k => Ψ i (ψ k)) (Ψinf i) := by
    simpa only [ψ, Function.comp_apply] using (hΨspec i).1
  refine ⟨(hΦspec i).2, (hΨspec i).2, hFconv, hRconv, ?_, ?_⟩
  · intro x hx hxV
    exact comp_eq_id_of_mapCInfConvergenceOnCompacts_on (hV i) hRconv
      (hΨspec i).2.continuousOn hFconv (fun k x' hx' => hLeft i (ψ k) x' hx') hx hxV
  · intro y hy hyU
    exact comp_eq_id_of_mapCInfConvergenceOnCompacts_on (hU i) hFconv
      (hΦspec i).2.continuousOn hRconv (fun k y' hy' => hRight i (ψ k) y' hy') hy hyU


end DifferentialGeometry.Analysis.Calculus.MapConvergence

end

end

end FiniteInverse
