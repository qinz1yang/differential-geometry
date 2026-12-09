module

public import Mathlib.Topology.MetricSpace.Thickening
public import DifferentialGeometry.Topology.PiecewiseLinear.IsAnnulusOnCompact
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOnBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellBoundaryLocal
public import DifferentialGeometry.Topology.PiecewiseLinear.GraphCores
public import DifferentialGeometry.Topology.MetricSpace.SeparationMargins

public section

section LocalMargins

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem exists_image_separation_radius {X Y : Type*} [TopologicalSpace X]
    [MetricSpace Y] {U A B : Set X} {h : X → Y}
    (hh : Topology.IsEmbedding (U.domRestrict h)) (hA : IsCompact A) (hB : IsCompact B)
    (hAU : A ⊆ U) (hBU : B ⊆ U) (hd : Disjoint A B) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ A, ∀ y ∈ B, r < dist (h x) (h y) := by
  have hc : ContinuousOn h U := continuousOn_iff_continuous_domRestrict.mpr hh.continuous
  have hi : InjOn h U := fun x hx y hy hxy =>
    congrArg Subtype.val (@hh.injective ⟨x, hx⟩ ⟨y, hy⟩ hxy)
  have hdisj : Disjoint (h '' A) (h '' B) := by
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨x, hx, hxz⟩ ⟨y, hy, hyz⟩
    have hxy := hi (hAU hx) (hBU hy) (hxz.trans hyz.symm)
    exact Set.disjoint_left.mp hd hx (hxy.symm ▸ hy)
  obtain ⟨r, hr, hdist⟩ := Metric.exists_pos_forall_lt_edist
    (hA.image_of_continuousOn (hc.mono hAU))
    (hB.image_of_continuousOn (hc.mono hBU)).isClosed hdisj
  refine ⟨r, by exact_mod_cast hr, fun x hx y hy => ?_⟩
  have hd := hdist (h x) (mem_image_of_mem h hx) (h y) (mem_image_of_mem h hy)
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hd
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg r.coe_nonneg).mp hd

private theorem isCompact_of_solid_torus {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsTopologicalSolidTorus S) : IsCompact S := by
  obtain ⟨φ⟩ := hS
  have : CompactSpace S := φ.symm.compactSpace
  exact isCompact_iff_compactSpace.mpr inferInstance

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [T2Space M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [MetricSpace M₂]
  {U : Set M₁} {h : M₁ → M₂} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {Q : VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd : VertexIndex 𝒦 𝒦' → Set M₁}
  {ends : EdgeIndex 𝒦 𝒦' →
    VertexIndex 𝒦 𝒦' × VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : EdgeIndex 𝒦 𝒦' → Set M₁}

theorem exists_local_margins
    (hh : Topology.IsEmbedding (U.domRestrict h))
    (hcc : ∀ w, IsPLCellOn 3 (Cc w) (CcBd w))
    (hcp : ∀ w, IsPLCellOn 3 (Cp w) (CpBd w)) (hCcU : ∀ w, Cc w ⊆ U)
    (hCpCc : ∀ w, Cp w ⊆ interior (Cc w))
    (hvertex : ∀ w, simplexBody 𝒦' w.1 ⊆ interior (Cp w))
    (hQ : ∀ w, h '' Cc w ⊆ interior (Q w))
    (hSn : ∀ e, IsTopologicalSolidTorus (Sn e))
    (hTn : ∀ e, IsTopologicalSolidTorus (Tn e))
    (hTS : ∀ e, Tn e ⊆ interior (Sn e))
    (hincident : ∀ e w, w = (ends e).1 ∨ w = (ends e).2 → Sn e ⊆ Cc w)
    (haa : ∀ e, Aa e = CpBd (ends e).1 ∩ Tn e ∧ IsAnnulusOn (Aa e) (Ab₀ e) (Ab₁ e))
    (hbb : ∀ e, Bb e ⊆ CpBd (ends e).2 ∧ IsAnnulusOn (Bb e) (Bb₀ e) (Bb₁ e))
    (htb : ∀ e, Tn e ∩ CpBd (ends e).2 ⊆ Bb e \ (Bb₀ e ∪ Bb₁ e))
    (hbs : ∀ e, Bb e ⊆ interior (Sn e) ∧ Bb₀ e ∪ Bb₁ e ⊆ Sn e \ Tn e)
    (hbc : ∀ e, IsAnnulusOn (Bc e) (Bc₀ e) (Bc₁ e) ∧
      Bc e ⊆ Bb e ∩ interior (Tn e))
    (hcircle : ∀ e, CpBd (ends e).1 ∩ CpBd (ends e).2 ⊆ Bc e \ (Bc₀ e ∪ Bc₁ e))
    (hab : ∀ e, Ab₀ e ⊆ interior (Cp (ends e).2) ∧ Ab₁ e ∩ Cp (ends e).2 = ∅) :
    ∃ (cap : VertexIndex 𝒦 𝒦' → ℝ)
      (margin : EdgeIndex 𝒦 𝒦' → ℝ),
      (∀ w, 0 < cap w) ∧ (∀ e, 0 < margin e) ∧
      (∀ w, ∀ x ∈ Cc w, Metric.ball (h x) (cap w) ⊆ interior (Q w)) ∧
      (∀ e, ∀ x ∈ Sn e, Metric.ball (h x) (margin e) ⊆
        interior (Q (ends e).1) ∩ interior (Q (ends e).2)) ∧
      (∀ w, ∀ x ∈ CcBd w, ∀ y ∈ h '' simplexBody 𝒦' w.1, cap w < dist (h x) y) ∧
      (∀ w, ∀ x ∈ CpBd w, ∀ y ∈ h '' simplexBody 𝒦' w.1, cap w < dist (h x) y) ∧
      (∀ e, ∀ x ∈ Bb₀ e ∪ Bb₁ e, ∀ y ∈ Tn e, margin e < dist (h x) (h y)) ∧
      (∀ e, ∀ x ∈ CpBd (ends e).1 \ (Aa e \ (Ab₀ e ∪ Ab₁ e)),
        ∀ y ∈ CpBd (ends e).2, margin e < dist (h x) (h y)) ∧
      (∀ e, ∀ x ∈ CpBd (ends e).1,
        ∀ y ∈ CpBd (ends e).2 \ (Bb e \ (Bb₀ e ∪ Bb₁ e)),
        margin e < dist (h x) (h y)) ∧
      (∀ e, ∀ x ∈ Ab₁ e, ∀ y ∈ Cp (ends e).2, margin e < dist (h x) (h y)) ∧
      (∀ e, ∀ x ∈ Bb e, ∀ y ∈ Cc (ends e).1 \ interior (Sn e),
        margin e < dist (h x) (h y)) ∧
      ∀ e, ∀ x ∈ Bc₀ e ∪ Bc₁ e, ∀ y ∈ Sn e \ interior (Tn e),
        margin e < dist (h x) (h y) := by
  have hCpU (w) : Cp w ⊆ U := (hCpCc w).trans (interior_subset.trans (hCcU w))
  have hBdU (w) : CpBd w ⊆ U := (hcp w).boundary_subset.trans (hCpU w)
  have hCBdU (w) : CcBd w ⊆ U := (hcc w).boundary_subset.trans (hCcU w)
  have hSU (e) : Sn e ⊆ U := (hincident e _ (Or.inl rfl)).trans (hCcU _)
  have hTU (e) : Tn e ⊆ U := (hTS e).trans (interior_subset.trans (hSU e))
  have hAaU (e) : Aa e ⊆ U := by
    rw [(haa e).1]
    exact inter_subset_left.trans (hBdU _)
  have hBbU (e) : Bb e ⊆ U := (hbb e).1.trans (hBdU _)
  have hBcU (e) : Bc e ⊆ U := (hbc e).2.trans (inter_subset_left.trans (hBbU e))
  have hBdc (w) : IsCompact (CpBd w) := by
    rw [(hcp w).boundary_eq_frontier]
    exact (hcp w).isCompact.of_isClosed_subset isClosed_frontier
      (frontier_subset_closure.trans (hcp w).isCompact.isClosed.closure_subset)
  have hCBdc (w) : IsCompact (CcBd w) := by
    rw [(hcc w).boundary_eq_frontier]
    exact (hcc w).isCompact.of_isClosed_subset isClosed_frontier
      (frontier_subset_closure.trans (hcc w).isCompact.isClosed.closure_subset)
  have hPc (w : VertexIndex 𝒦 𝒦') : IsCompact (simplexBody 𝒦' w.1) :=
    (w.1.finite_toSet.isCompact_convexHull ℝ).image_of_continuousOn
      (𝒦'.continuousOn.mono (𝒦'.complex.convexHull_subset_space w.2.1))
  have hPU (w : VertexIndex 𝒦 𝒦') : simplexBody 𝒦' w.1 ⊆ U :=
    (hvertex w).trans (interior_subset.trans (hCpU w))
  have hboundary (w) : Disjoint (CcBd w ∪ CpBd w) (simplexBody 𝒦' w.1) := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    rcases hx with hx | hx
    · have hi := hCpCc w (interior_subset (hvertex w hy))
      rw [(hcc w).boundary_eq_frontier] at hx
      exact Set.disjoint_left.mp disjoint_interior_frontier hi hx
    · rw [(hcp w).boundary_eq_frontier] at hx
      exact Set.disjoint_left.mp disjoint_interior_frontier (hvertex w hy) hx
  have hv := fun w => exists_image_separation_radius hh ((hCBdc w).union (hBdc w))
    (hPc w) (union_subset (hCBdU w) (hBdU w)) (hPU w) (hboundary w)
  choose v hv hvdist using hv
  have hc : ContinuousOn h U := continuousOn_iff_continuous_domRestrict.mpr hh.continuous
  have hq (w : VertexIndex 𝒦 𝒦') :
      ∃ q : ℝ, 0 < q ∧ ∀ x ∈ Cc w, Metric.ball (h x) q ⊆ interior (Q w) := by
    obtain ⟨q, hq, hqQ⟩ := ((hcc w).isCompact.image_of_continuousOn
      (hc.mono (hCcU w))).exists_thickening_subset_open isOpen_interior (hQ w)
    exact ⟨q, hq, fun x hx =>
      (Metric.ball_subset_thickening (mem_image_of_mem h hx) q).trans hqQ⟩
  choose q hq hqQ using hq
  let A (e : EdgeIndex 𝒦 𝒦') : Fin 6 → Set M₁ :=
    ![Bb₀ e ∪ Bb₁ e, (CpBd (ends e).1 \ interior (Tn e)) ∪ (Ab₀ e ∪ Ab₁ e),
      CpBd (ends e).1, Ab₁ e, Bb e, Bc₀ e ∪ Bc₁ e]
  let B (e : EdgeIndex 𝒦 𝒦') : Fin 6 → Set M₁ :=
    ![Tn e, CpBd (ends e).2, CpBd (ends e).2 \ interior (Tn e), Cp (ends e).2,
      Cc (ends e).1 \ interior (Sn e), Sn e \ interior (Tn e)]
  have hAc (e) (i : Fin 6) : IsCompact (A e i) := by
    fin_cases i <;> dsimp [A]
    · exact (hbb e).2.isCompact_first.union (hbb e).2.isCompact_second
    · exact ((hBdc _).diff isOpen_interior).union
        ((haa e).2.isCompact_first.union (haa e).2.isCompact_second)
    · exact hBdc _
    · exact (haa e).2.isCompact_second
    · exact (hbb e).2.isCompact
    · exact (hbc e).1.isCompact_first.union (hbc e).1.isCompact_second
  have hBc (e) (i : Fin 6) : IsCompact (B e i) := by
    fin_cases i <;> dsimp [B]
    · exact isCompact_of_solid_torus (hTn e)
    · exact hBdc _
    · exact (hBdc _).diff isOpen_interior
    · exact (hcp _).isCompact
    · exact (hcc _).isCompact.diff isOpen_interior
    · exact (isCompact_of_solid_torus (hSn e)).diff isOpen_interior
  have hAU (e) (i : Fin 6) : A e i ⊆ U := by
    fin_cases i <;> dsimp [A]
    · exact union_subset ((hbb e).2.first_subset.trans (hBbU e))
        ((hbb e).2.second_subset.trans (hBbU e))
    · exact union_subset (sdiff_subset.trans (hBdU _))
        (union_subset ((haa e).2.first_subset.trans (hAaU e))
          ((haa e).2.second_subset.trans (hAaU e)))
    · exact hBdU _
    · exact (haa e).2.second_subset.trans (hAaU e)
    · exact hBbU e
    · exact union_subset ((hbc e).1.first_subset.trans (hBcU e))
        ((hbc e).1.second_subset.trans (hBcU e))
  have hBU (e) (i : Fin 6) : B e i ⊆ U := by
    fin_cases i <;> dsimp [B]
    · exact hTU e
    · exact hBdU _
    · exact sdiff_subset.trans (hBdU _)
    · exact hCpU _
    · exact sdiff_subset.trans (hCcU _)
    · exact sdiff_subset.trans (hSU e)
  have hcircleT (e) : CpBd (ends e).1 ∩ CpBd (ends e).2 ⊆ interior (Tn e) :=
    (hcircle e).trans (sdiff_subset.trans ((hbc e).2.trans inter_subset_right))
  have hdisj (e) (i : Fin 6) : Disjoint (A e i) (B e i) := by
    fin_cases i <;> dsimp [A, B] <;> apply Set.disjoint_left.mpr
    · exact fun x hx hy => (hbs e).2 hx |>.2 hy
    · intro x hx hy
      rcases hx with hx | hx | hx
      · exact hx.2 (hcircleT e ⟨hx.1, hy⟩)
      · rw [(hcp _).boundary_eq_frontier] at hy
        exact Set.disjoint_left.mp disjoint_interior_frontier ((hab e).1 hx) hy
      · have hmem : x ∈ Ab₁ e ∩ Cp (ends e).2 := ⟨hx, (hcp _).boundary_subset hy⟩
        rw [(hab e).2] at hmem
        exact hmem
    · exact fun x hx hy => hy.2 (hcircleT e ⟨hx, hy.1⟩)
    · intro x hx hy
      have hmem : x ∈ Ab₁ e ∩ Cp (ends e).2 := ⟨hx, hy⟩
      rw [(hab e).2] at hmem
      exact hmem
    · exact fun x hx hy => hy.2 ((hbs e).1 hx)
    · intro x hx hy
      have hxBc : x ∈ Bc e := hx.elim
        (fun hx => (hbc e).1.first_subset hx) (fun hx => (hbc e).1.second_subset hx)
      exact hy.2 ((hbc e).2 hxBc).2
  have hedge := fun e i => exists_image_separation_radius hh (hAc e i) (hBc e i)
    (hAU e i) (hBU e i) (hdisj e i)
  choose d hd hdist using hedge
  have hm (e) : ∃ m : ℝ, 0 < m ∧ ∀ i, m ≤ d e i := by
    obtain ⟨i, hi⟩ := Finite.exists_min (d e)
    exact ⟨d e i, hd e i, hi⟩
  choose m hm hmd using hm
  let cap (w : VertexIndex 𝒦 𝒦') := min (q w) (v w)
  let margin (e : EdgeIndex 𝒦 𝒦') := min (q (ends e).1) (min (q (ends e).2) (m e))
  have hmargin (e) : margin e ≤ m e :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hbound (e) (i : Fin 6) {x y : M₁} (hx : x ∈ A e i) (hy : y ∈ B e i) :
      margin e < dist (h x) (h y) :=
    ((hmargin e).trans (hmd e i)).trans_lt (hdist e i x hx y hy)
  refine ⟨cap, margin, fun w => lt_min (hq w) (hv w),
    fun e => lt_min (hq _) (lt_min (hq _) (hm e)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w x hx
    exact (Metric.ball_subset_ball (min_le_left _ _)).trans (hqQ w x hx)
  · intro e x hx y hy
    exact ⟨hqQ _ x (hincident e _ (Or.inl rfl) hx)
        (Metric.ball_subset_ball (min_le_left _ _) hy),
      hqQ _ x (hincident e _ (Or.inr rfl) hx)
        (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hy)⟩
  · rintro w x hx y ⟨z, hz, rfl⟩
    exact (min_le_right _ _).trans_lt (hvdist w x (Or.inl hx) z hz)
  · rintro w x hx y ⟨z, hz, rfl⟩
    exact (min_le_right _ _).trans_lt (hvdist w x (Or.inr hx) z hz)
  · intro e x hx y hy
    exact hbound e 0 hx hy
  · intro e x hx y hy
    apply hbound e 1 ?_ hy
    by_cases hxT : x ∈ Tn e
    · apply Or.inr
      by_contra hxAb
      apply hx.2
      refine ⟨?_, hxAb⟩
      rw [(haa e).1]
      exact ⟨hx.1, hxT⟩
    · exact Or.inl ⟨hx.1, fun hi => hxT (interior_subset hi)⟩
  · intro e x hx y hy
    exact hbound e 2 hx ⟨hy.1, fun hi => hy.2 (htb e ⟨interior_subset hi, hy.1⟩)⟩
  · intro e x hx y hy
    exact hbound e 3 hx hy
  · intro e x hx y hy
    exact hbound e 4 hx hy
  · intro e x hx y hy
    exact hbound e 5 hx hy

end DifferentialGeometry.Topology.PiecewiseLinear

end LocalMargins

section PLCellOnStabilityScales

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_core_stability_scales_lt {M₁ M₂ ι : Type*} [TopologicalSpace M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [MetricSpace M₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁} {h : M₁ → M₂}
    (hh : Topology.IsEmbedding (U.domRestrict h)) {C B K : ι → Set M₁}
    (hC : ∀ i, IsPLCellOn 3 (C i) (B i)) (hCU : ∀ i, C i ⊆ U)
    (hK : ∀ i, IsCompact (K i)) (hKC : ∀ i, K i ⊆ C i \ B i)
    {cap : ι → ℝ} (hcap : ∀ i, 0 < cap i) :
    ∃ ε : ι → ℝ, (∀ i, 0 < ε i) ∧ (∀ i, ε i < cap i) ∧
      ∀ i, ∀ F : M₁ → M₂, IsPLHomeomorphInto 3 F (C i) →
        (∀ x ∈ C i, dist (h x) (F x) < ε i) → h '' K i ⊆ interior (F '' C i) := by
  have hc : ContinuousOn h U :=
    continuousOn_iff_continuous_domRestrict.mpr hh.continuous
  have hi : InjOn h U := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (hh.injective (show U.domRestrict h ⟨x, hx⟩ =
      U.domRestrict h ⟨y, hy⟩ from hxy))
  have hscale := fun i => exists_dist_lt_image_interior_stable_of_isPLCellOn
    (hC i) (hc.mono (hCU i)) (hi.mono (hCU i)) (hK i) (hKC i)
  choose δ hδ hstable using hscale
  refine ⟨fun i => min (cap i / 2) (δ i), fun i =>
    lt_min (half_pos (hcap i)) (hδ i), fun i => ?_, ?_⟩
  · exact (min_le_left _ _).trans_lt (half_lt_self (hcap i))
  · intro i F hF hdist
    exact hstable i F hF fun x hx => (hdist x hx).trans_le (min_le_right _ _)

end DifferentialGeometry.Topology.PiecewiseLinear

end PLCellOnStabilityScales

section PiercingCircleNeighborhoods

open Set Topology Function

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem lens_disjoint_nonincident {X V E : Type*} (C : V → Set X) (ends : E → V × V)
    (hnonadj : ∀ w w', w ≠ w' → (¬ ∃ e,
      (w = (ends e).1 ∧ w' = (ends e).2) ∨ (w = (ends e).2 ∧ w' = (ends e).1)) →
      Disjoint (C w) (C w'))
    (hdisj : Pairwise (Disjoint on fun e => C (ends e).1 ∩ C (ends e).2))
    (e : E) (w : V) (hw₀ : w ≠ (ends e).1) (hw₁ : w ≠ (ends e).2) :
    Disjoint (C (ends e).1 ∩ C (ends e).2) (C w) := by
  classical
  apply Set.disjoint_left.mpr
  intro x hx hxw
  have hadj : ∃ d, ((ends e).1 = (ends d).1 ∧ w = (ends d).2) ∨
      ((ends e).1 = (ends d).2 ∧ w = (ends d).1) := by
    by_contra hn
    exact Set.disjoint_left.mp (hnonadj _ w hw₀.symm hn) hx.1 hxw
  obtain ⟨d, hd⟩ := hadj
  have hde : d ≠ e := by
    intro he
    subst d
    exact hd.elim (fun h => hw₁ h.2) (fun h => hw₀ h.2)
  have hxd : x ∈ C (ends d).1 ∩ C (ends d).2 := by
    rcases hd with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨ha ▸ hx.1, hb ▸ hxw⟩
    · exact ⟨hb ▸ hxw, ha ▸ hx.1⟩
  exact Set.disjoint_left.mp (hdisj hde) hxd hx

theorem exists_piercing_circle_neighborhoods
    {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {U : Set M} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}
    (hU : IsOpen U)
    (ends : EdgeIndex 𝒦 𝒦' →
      VertexIndex 𝒦 𝒦' × VertexIndex 𝒦 𝒦')
    (Cp CpBd Cc Kcore : VertexIndex 𝒦 𝒦' → Set M)
    (hCp : ∀ w, IsPLCellOn 3 (Cp w) (CpBd w)) (hCpU : ∀ w, Cp w ⊆ U)
    (hCc : ∀ w, Cp w ⊆ interior (Cc w))
    (hcover : graphSkeletonSpace 𝒦 ⊆ ⋃ w, interior (Cp w))
    (hLF : LocallyFinite fun w => {x : U | (x : M) ∈ Cp w})
    (hcore : ∀ w, IsCompact (Kcore w) ∧ Kcore w ⊆ interior (Cp w))
    (hnonadj : ∀ w w', w ≠ w' → (¬ ∃ e : EdgeIndex 𝒦 𝒦',
      (w = (ends e).1 ∧ w' = (ends e).2) ∨ (w = (ends e).2 ∧ w' = (ends e).1)) →
      Disjoint (Cp w) (Cp w'))
    (O : EdgeIndex 𝒦 𝒦' → Set M) (hO : ∀ e, IsOpen (O e))
    (hOLF : LocallyFinite fun e => {x : U | (x : M) ∈ O e})
    (hdisj : Pairwise (Disjoint on O))
    (hlens : ∀ e, Cp (ends e).1 ∩ Cp (ends e).2 ⊆ O e) :
    ∃ V : EdgeIndex 𝒦 𝒦' → Set M,
      (∀ e, IsOpen (V e)) ∧ (∀ e, CpBd (ends e).1 ∩ CpBd (ends e).2 ⊆ V e) ∧
      (∀ e, V e ⊆ O e ∩ (interior (Cc (ends e).1) ∩ interior (Cc (ends e).2))) ∧
      (∀ e, V e ⊆ U) ∧ (LocallyFinite fun e => {x : U | (x : M) ∈ V e}) ∧
      Pairwise (Disjoint on V) ∧ (∀ e, Disjoint (V e) (graphSkeletonSpace 𝒦)) ∧
      (∀ e w, Disjoint (V e) (Kcore w)) ∧
      ∀ e w, w ≠ (ends e).1 → w ≠ (ends e).2 → Disjoint (V e) (Cp w) := by
  have hCpClosed (w) := (hCp w).isCompact.isClosed
  have hBd (w) : CpBd w = frontier (Cp w) := (hCp w).boundary_eq_frontier
  let J := fun e => CpBd (ends e).1 ∩ CpBd (ends e).2
  have hJL (e) : J e ⊆ Cp (ends e).1 ∩ Cp (ends e).2 := by
    dsimp only [J]
    rw [hBd, hBd]
    exact inter_subset_inter (hCpClosed _).frontier_subset (hCpClosed _).frontier_subset
  have hpair : Pairwise (Disjoint on fun e => Cp (ends e).1 ∩ Cp (ends e).2) :=
    fun e d hed => (hdisj hed).mono (hlens e) (hlens d)
  have hforeign (e w) (hw₀ : w ≠ (ends e).1) (hw₁ : w ≠ (ends e).2) :
      Disjoint (J e) (Cp w) :=
    (lens_disjoint_nonincident Cp ends hnonadj hpair e w hw₀ hw₁).mono_left (hJL e)
  have hJI (e w) : Disjoint (J e) (interior (Cp w)) := by
    apply Set.disjoint_left.mpr
    intro x hx hxi
    by_cases hw₀ : w = (ends e).1
    · exact ((hBd _).subset hx.1).2 (hw₀ ▸ hxi)
    · by_cases hw₁ : w = (ends e).2
      · exact ((hBd _).subset hx.2).2 (hw₁ ▸ hxi)
      · exact Set.disjoint_left.mp (hforeign e w hw₀ hw₁) hx (interior_subset hxi)
  have hJG (e) : Disjoint (J e) (graphSkeletonSpace 𝒦) := by
    apply Set.disjoint_left.mpr
    intro x hx hxg
    obtain ⟨w, hw⟩ := mem_iUnion.mp (hcover hxg)
    exact Set.disjoint_left.mp (hJI e w) hx hw
  let F : Set U := ⋃ w, (Subtype.val : U → M) ⁻¹' Kcore w
  have hF : IsClosed F :=
    (hLF.subset (fun w _ hx =>
      (interior_subset : interior (Cp w) ⊆ Cp w) ((hcore w).2 hx))).isClosed_iUnion
      (fun w => (hcore w).1.isClosed.preimage continuous_subtype_val)
  let B := fun e => ⋃ w : {w // w ≠ (ends e).1 ∧ w ≠ (ends e).2},
    (Subtype.val : U → M) ⁻¹' Cp w.1
  have hB (e) : IsClosed (B e) :=
    (hLF.comp_injective Subtype.val_injective).isClosed_iUnion
      (fun w => (hCpClosed w.1).preimage continuous_subtype_val)
  let W := fun e => Subtype.val ''
    ({x : U | (x : M) ∈ graphSkeletonSpace 𝒦} ∪ F ∪ B e)ᶜ
  have hW (e) : IsOpen (W e) := hU.isOpenMap_subtype_val _
    (((isClosed_graphSkeletonSpace_in_domain 𝒦).union hF).union (hB e)).isOpen_compl
  let V := fun e => W e ∩ (O e ∩ (interior (Cc (ends e).1) ∩ interior (Cc (ends e).2)))
  have hVO (e) : V e ⊆ O e := fun _ hx => hx.2.1
  refine ⟨V, fun e => (hW e).inter ((hO e).inter (isOpen_interior.inter isOpen_interior)),
    ?_, fun _ => inter_subset_right, ?_, hOLF.subset (fun e _ hx => hVO e hx),
    fun e d hed => (hdisj hed).mono (hVO e) (hVO d), ?_, ?_, ?_⟩
  · intro e x hx
    refine ⟨⟨⟨x, hCpU _ (hJL e hx).1⟩, ?_, rfl⟩,
      hlens e (hJL e hx), hCc _ (hJL e hx).1, hCc _ (hJL e hx).2⟩
    rintro ((hxG | hxF) | hxB)
    · exact Set.disjoint_left.mp (hJG e) hx hxG
    · obtain ⟨w, hw⟩ := mem_iUnion.mp hxF
      exact Set.disjoint_left.mp (hJI e w) hx ((hcore w).2 hw)
    · obtain ⟨w, hw⟩ := mem_iUnion.mp hxB
      exact Set.disjoint_left.mp (hforeign e w.1 w.2.1 w.2.2) hx hw
  · rintro e x ⟨⟨y, -, rfl⟩, -⟩
    exact y.2
  · intro e
    apply Set.disjoint_left.mpr
    rintro x ⟨⟨y, hy, rfl⟩, -⟩ hxG
    exact hy (Or.inl (Or.inl hxG))
  · intro e w
    apply Set.disjoint_left.mpr
    rintro x ⟨⟨y, hy, rfl⟩, -⟩ hxK
    exact hy (Or.inl (Or.inr (mem_iUnion.mpr ⟨w, hxK⟩)))
  · intro e w hw₀ hw₁
    apply Set.disjoint_left.mpr
    rintro x ⟨⟨y, hy, rfl⟩, -⟩ hxC
    exact hy (Or.inr (mem_iUnion.mpr ⟨⟨w, hw₀, hw₁⟩, hxC⟩))

end DifferentialGeometry.Topology.PiecewiseLinear

end PiercingCircleNeighborhoods

section SeparationMargins

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [T2Space M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [MetricSpace M₂]
  {U : Set M₁} {h : M₁ → M₂} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {Cp CpBd Kcore : VertexIndex 𝒦 𝒦' → Set M₁}
  {ends : EdgeIndex 𝒦 𝒦' →
    VertexIndex 𝒦 𝒦' × VertexIndex 𝒦 𝒦'}
  {Sn : EdgeIndex 𝒦 𝒦' → Set M₁}

theorem exists_separation_margins
    (hh : Topology.IsEmbedding (U.domRestrict h))
    (hends : ∀ e, (e.1 : Set Ea) =
      ((ends e).1.1 : Set Ea) ∪ ((ends e).2.1 : Set Ea))
    (hcp : ∀ w, IsPLCellOn 3 (Cp w) (CpBd w)) (hCpU : ∀ w, Cp w ⊆ U)
    (hCpLF : LocallyFinite fun w => {x : U | (x : M₁) ∈ Cp w})
    (hSn : ∀ e, IsCompact (Sn e)) (hSnU : ∀ e, Sn e ⊆ U)
    (hSnLF : LocallyFinite fun e => {x : U | (x : M₁) ∈ Sn e})
    (hcore : ∀ w, IsCompact (Kcore w) ∧ simplexBody 𝒦' w.1 ⊆ Kcore w ∧
      Kcore w ⊆ Cp w \ CpBd w)
    (hcover : graphSkeletonSpace 𝒦 ⊆ ⋃ w, Kcore w)
    (hSnK : ∀ e w, Disjoint (Sn e) (Kcore w))
    (hSnBd : ∀ e w, w ≠ (ends e).1 → w ≠ (ends e).2 → Disjoint (Sn e) (CpBd w))
    (hSnSn : ∀ e d, e ≠ d → Disjoint (Sn e) (Sn d))
    (hforeign : ∀ w w', w ≠ w' → Disjoint (Cp w') (simplexBody 𝒦' w.1))
    (cap : VertexIndex 𝒦 𝒦' → ℝ) (hcap : ∀ w, 0 < cap w)
    (margin : EdgeIndex 𝒦 𝒦' → ℝ) (hmargin : ∀ e, 0 < margin e) :
    ∃ ε : VertexIndex 𝒦 𝒦' → ℝ,
      (∀ w, 0 < ε w) ∧ (∀ w, ε w < cap w) ∧
      (∀ e, ε (ends e).1 + ε (ends e).2 < margin e) ∧
      (∀ e w, w = (ends e).1 ∨ w = (ends e).2 → ∀ x ∈ Sn e,
        ∀ y ∈ graphSkeletonSpace 𝒦, ε w < dist (h x) (h y)) ∧
      (∀ e w, ∀ x ∈ Sn e, ∀ y ∈ simplexBody 𝒦' w.1,
        ε (ends e).1 + ε w < dist (h x) (h y)) ∧
      (∀ e w, w ≠ (ends e).1 → w ≠ (ends e).2 → ∀ x ∈ Sn e, ∀ y ∈ CpBd w,
        ε (ends e).1 + ε w < dist (h x) (h y)) ∧
      (∀ w w', Disjoint (Cp w) (Cp w') → ∀ x ∈ Cp w, ∀ y ∈ Cp w',
        ε w + ε w' < dist (h x) (h y)) ∧
      (∀ e d, e ≠ d → ∀ x ∈ Sn e, ∀ y ∈ Sn d,
        ε (ends e).1 + ε (ends d).1 < dist (h x) (h y)) ∧
      (∀ e w, ∀ x ∈ Sn e, ∀ y ∈ Kcore w,
        ε (ends e).1 + ε w < dist (h x) (h y)) ∧
      ∀ w w', w ≠ w' → ∀ x ∈ Cp w', ∀ y ∈ simplexBody 𝒦' w.1,
        ε w' < dist (h x) (h y) := by
  let P (w : VertexIndex 𝒦 𝒦') := simplexBody 𝒦' w.1
  let J := VertexIndex 𝒦 𝒦' ⊕ VertexIndex 𝒦 𝒦' ⊕
    VertexIndex 𝒦 𝒦' ⊕ VertexIndex 𝒦 𝒦' ⊕ EdgeIndex 𝒦 𝒦'
  let F : J → Set M₁ := Sum.elim Cp (Sum.elim CpBd (Sum.elim Kcore (Sum.elim P Sn)))
  let iCp (w : VertexIndex 𝒦 𝒦') : J := .inl w
  let iBd (w : VertexIndex 𝒦 𝒦') : J := .inr (.inl w)
  let iK (w : VertexIndex 𝒦 𝒦') : J := .inr (.inr (.inl w))
  let iP (w : VertexIndex 𝒦 𝒦') : J := .inr (.inr (.inr (.inl w)))
  let iSn (e : EdgeIndex 𝒦 𝒦') : J := .inr (.inr (.inr (.inr e)))
  have hBdCp (w : VertexIndex 𝒦 𝒦') : CpBd w ⊆ Cp w := (hcp w).boundary_subset
  have hKCp (w : VertexIndex 𝒦 𝒦') : Kcore w ⊆ Cp w :=
    (hcore w).2.2.trans sdiff_subset
  have hPCp (w : VertexIndex 𝒦 𝒦') : P w ⊆ Cp w :=
    (hcore w).2.1.trans (hKCp w)
  have hFC : ∀ i, IsCompact (F i) := by
    rintro (w | w | w | w | e)
    · exact (hcp w).isCompact
    · change IsCompact (CpBd w)
      rw [(hcp w).boundary_eq_frontier]
      exact (hcp w).isCompact.of_isClosed_subset isClosed_frontier
        (frontier_subset_closure.trans (hcp w).isCompact.isClosed.closure_subset)
    · exact (hcore w).1
    · exact (w.1.finite_toSet.isCompact_convexHull ℝ).image_of_continuousOn
        (𝒦'.continuousOn.mono (𝒦'.complex.convexHull_subset_space w.2.1))
    · exact hSn e
  have hFU : ∀ i, F i ⊆ U := by
    rintro (w | w | w | w | e)
    · exact hCpU w
    · exact (hBdCp w).trans (hCpU w)
    · exact (hKCp w).trans (hCpU w)
    · exact (hPCp w).trans (hCpU w)
    · exact hSnU e
  have hFLF : LocallyFinite fun i => {x : U | (x : M₁) ∈ F i} := by
    convert hCpLF.sumElim ((hCpLF.subset (g := fun w => {x : U | (x : M₁) ∈ CpBd w})
      fun w _ hx => hBdCp w hx).sumElim
      ((hCpLF.subset (g := fun w => {x : U | (x : M₁) ∈ Kcore w})
        fun w _ hx => hKCp w hx).sumElim
        ((hCpLF.subset (g := fun w => {x : U | (x : M₁) ∈ P w})
          fun w _ hx => hPCp w hx).sumElim hSnLF))) using 1
    funext i
    rcases i with (w | w | w | w | e) <;> rfl
  obtain ⟨r, hr, -, hsep⟩ :=
    DifferentialGeometry.Topology.exists_positive_separation_margins
      hh (F := F) hFC hFU hFLF
      (R := fun i j => Disjoint (F i) (F j)) (fun _ _ h => h)
      (cap := fun _ => 1) (hmargin := fun _ _ => 1) (c := 1)
      zero_lt_one (fun _ => zero_lt_one) (fun _ _ _ => le_rfl)
  have hdist (i j : J) (hd : Disjoint (F i) (F j)) {x y : M₁}
      (hx : x ∈ F i) (hy : y ∈ F j) : r i + r j < dist (h x) (h y) := by
    exact (hsep i j hd).2 x hx y hy
  let c (w : VertexIndex 𝒦 𝒦') :=
    min (cap w) (min (r (iCp w)) (min (r (iBd w)) (min (r (iK w)) (r (iP w)))))
  have hc : ∀ w, 0 < c w := fun w =>
    lt_min (hcap w) (lt_min (hr _) (lt_min (hr _) (lt_min (hr _) (hr _))))
  obtain ⟨ε, hε, hεc, hsum⟩ := exists_vertex_scales_of_edge_carrier_eq_endpoints hends c hc
    (fun e => min (margin e) (r (iSn e))) (fun e => lt_min (hmargin e) (hr _))
  have hεcap (w) : ε w < cap w := (hεc w).trans_le (min_le_left _ _)
  have hεCp (w) : ε w ≤ r (iCp w) :=
    (hεc w).le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεBd (w) : ε w ≤ r (iBd w) :=
    (hεc w).le.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hεK (w) : ε w ≤ r (iK w) :=
    (hεc w).le.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hεP (w) : ε w ≤ r (iP w) :=
    (hεc w).le.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hεSn (e w) (hw : w = (ends e).1 ∨ w = (ends e).2) : ε w ≤ r (iSn e) := by
    have he := (hsum e).trans_le (min_le_right _ _)
    rcases hw with rfl | rfl
    · linarith [hε (ends e).2]
    · linarith [hε (ends e).1]
  refine ⟨ε, hε, hεcap, fun e => (hsum e).trans_le (min_le_left _ _),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e w hw x hx y hy
    obtain ⟨v, hv⟩ := mem_iUnion.mp (hcover hy)
    have hd := hdist (iSn e) (iK v) (hSnK e v) hx hv
    linarith [hεSn e w hw, hr (iK v)]
  · intro e w x hx y hy
    exact (add_le_add (hεSn e _ (Or.inl rfl)) (hεP w)).trans_lt
      (hdist (iSn e) (iP w) ((hSnK e w).mono_right (hcore w).2.1) hx hy)
  · intro e w hwa hwb x hx y hy
    exact (add_le_add (hεSn e _ (Or.inl rfl)) (hεBd w)).trans_lt
      (hdist (iSn e) (iBd w) (hSnBd e w hwa hwb) hx hy)
  · intro w w' hd x hx y hy
    exact (add_le_add (hεCp w) (hεCp w')).trans_lt (hdist (iCp w) (iCp w') hd hx hy)
  · intro e d hed x hx y hy
    exact (add_le_add (hεSn e _ (Or.inl rfl)) (hεSn d _ (Or.inl rfl))).trans_lt
      (hdist (iSn e) (iSn d) (hSnSn e d hed) hx hy)
  · intro e w x hx y hy
    exact (add_le_add (hεSn e _ (Or.inl rfl)) (hεK w)).trans_lt
      (hdist (iSn e) (iK w) (hSnK e w) hx hy)
  · intro w w' hww x hx y hy
    have hd := hdist (iCp w') (iP w) (hforeign w w' hww) hx hy
    linarith [hεCp w', hr (iP w)]

end DifferentialGeometry.Topology.PiecewiseLinear

end SeparationMargins
