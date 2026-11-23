module

public import DifferentialGeometry.Topology.PiecewiseLinear.LocalLinePolyhedron
public import DifferentialGeometry.Topology.PiecewiseLinear.ChartImagePLCell
public import DifferentialGeometry.Topology.PiecewiseLinear.LabelledCell
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOn
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCompactModelEmbedding

@[expose] public section

section ModelLineCharts

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open Classical in
theorem IsPLHomeomorphInto.exists_model_circles_of_image_lineCharts
    {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
    {u : E3 → M} {P S : Set E3} (hu : IsPLHomeomorphInto 3 u P)
    (hS : IsPolyhedron S) (hSP : S ⊆ P)
    (hcharts : ∀ y ∈ u '' S, ∃ e : OpenPartialHomeomorph M (ℝ × ℝ × ℝ),
      y ∈ e.source ∧ e y = 0 ∧
        ∀ z ∈ e.source, z ∈ u '' S ↔ (e z).2 = 0) :
    ∃ (ι : Type) (_ : Finite ι) (J : ι → Set E3), (∀ i, IsPLSphere 1 (J i)) ∧
      (Pairwise fun i j => Disjoint (J i) (J j)) ∧ S = ⋃ i, J i := by
  apply exists_iUnion_isPLSphere_one_of_local_real_embeddings hS
  · intro x hx
    obtain ⟨e, hxe, -, hline⟩ := hcharts (u x) ⟨x, hx, rfl⟩
    have hpre : u ⁻¹' e.source ∈ 𝓝[P] x :=
      (hu.continuousOn x (hSP hx)).preimage_mem_nhdsWithin
        (e.open_source.mem_nhds hxe)
    obtain ⟨O, hO, hxO, hOsub⟩ := mem_nhdsWithin.mp hpre
    have hmap : MapsTo u (O ∩ S) e.source := fun z hz => hOsub ⟨hz.1, hSP hz.2⟩
    refine ⟨O, fun z => (e (u z)).1, hO, hxO, ?_, ?_⟩
    · exact (e.continuousOn.comp (hu.continuousOn.mono
        (inter_subset_right.trans hSP)) hmap).fst
    · intro z hz w hw hzw
      apply hu.injOn (hSP hz.2) (hSP hw.2)
      apply e.injOn (hmap hz) (hmap hw)
      apply Prod.ext hzw
      rw [(hline _ (hmap hz)).mp ⟨z, hz.2, rfl⟩,
        (hline _ (hmap hw)).mp ⟨w, hw.2, rfl⟩]
  · intro x hx
    obtain ⟨e, hxe, hex, hline⟩ := hcharts (u x) ⟨x, hx, rfl⟩
    let l : ℝ → ℝ × ℝ × ℝ := fun t => (t, 0, 0)
    have hl : Continuous l := by fun_prop
    have hzero : (0 : ℝ × ℝ × ℝ) ∈ e.target := hex ▸ e.map_source hxe
    have hnear : l ⁻¹' e.target ∈ 𝓝 (0 : ℝ) :=
      hl.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hzero)
    obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp hnear
    have hltarget : MapsTo l (Ioo (-r) r) e.target := by
      intro t ht
      apply hrsub
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using abs_lt.mpr ht
    have himage : MapsTo (e.symm ∘ l) (Ioo (-r) r) (u '' S) := by
      intro t ht
      apply (hline _ (e.map_target (hltarget ht))).mpr
      rw [e.right_inv (hltarget ht)]
      rfl
    let g := Function.invFunOn u P
    let γ : ℝ → E3 := g ∘ e.symm ∘ l
    have hgleft : LeftInvOn g u P := hu.injOn.leftInvOn_invFunOn
    have hgright : RightInvOn g u (u '' P) := hu.injOn.bijOn_image.invOn_invFunOn.2
    have hγS : MapsTo γ (Ioo (-r) r) S := by
      intro t ht
      obtain ⟨z, hz, hzt⟩ := himage ht
      change u z = e.symm (l t) at hzt
      change g (e.symm (l t)) ∈ S
      rw [← hzt, hgleft (hSP hz)]
      exact hz
    have hγval : ∀ t ∈ Ioo (-r) r, e (u (γ t)) = l t := by
      intro t ht
      change e (u (g (e.symm (l t)))) = l t
      have htimage : e.symm (l t) ∈ u '' P := image_mono hSP (himage ht)
      rw [hgright htimage, e.right_inv (hltarget ht)]
    have hgcont : ContinuousOn g (u '' P) :=
      fun z hz => (hu.isPLOn_inverse hgleft z hz).continuousWithinAt
    refine ⟨r, hr, γ, ?_, ?_, hγS, ?_⟩
    · exact hgcont.comp
        (e.continuousOn_symm.comp hl.continuousOn hltarget)
        (fun t ht => image_mono hSP (himage ht))
    · intro t ht t' ht' htt'
      have heq := congrArg (fun z => (e (u z)).1) htt'
      simpa only [hγval t ht, hγval t' ht', l] using heq
    · change g (e.symm (l 0)) = x
      have hl0 : l 0 = e (u x) := hex.symm
      rw [hl0, e.left_inv hxe, hgleft (hSP hx)]

end DifferentialGeometry.Topology.PiecewiseLinear

end ModelLineCharts

section PolyhedralSphereImage

open Set Topology
open scoped Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem exists_maximalAtlas_chart_eventuallyEq_of_mem_atlas
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {e c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    (hc : c ∈ (plGroupoid n).maximalAtlas M) {y : M}
    (hye : y ∈ e.source) (hyc : y ∈ c.source) :
    ∃ d : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)),
      d ∈ (plGroupoid n).maximalAtlas M ∧ y ∈ d.source ∧ d y = e y ∧
      (⇑d =ᶠ[𝓝 y] e) ∧ (⇑d.symm =ᶠ[𝓝 (e y)] e.symm) := by
  let τ := c.symm ≫ₕ e
  have hτ : τ ∈ plGroupoid n := (hc e he).1
  let d := c ≫ₕ τ
  refine ⟨d, ?_, ?_, ?_, ?_, ?_⟩
  · intro e' he'
    constructor
    · simpa only [d, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.trans_assoc] using
        (plGroupoid n).trans ((plGroupoid n).symm hτ) (hc e' he').1
    · simpa only [d, OpenPartialHomeomorph.trans_assoc] using
        (plGroupoid n).trans (hc e' he').2 hτ
  · change y ∈ c.source ∩ c ⁻¹' τ.source
    refine ⟨hyc, ?_⟩
    change c y ∈ c.target ∩ c.symm ⁻¹' e.source
    exact ⟨c.map_source hyc, by rw [mem_preimage, c.left_inv hyc]; exact hye⟩
  · change e (c.symm (c y)) = e y
    rw [c.left_inv hyc]
  · filter_upwards [c.eventually_left_inverse hyc] with z hz
    change e (c.symm (c z)) = e z
    rw [hz]
  · have hcN : c.source ∈ 𝓝 (e.symm (e y)) := by
      rw [e.left_inv hye]
      exact c.open_source.mem_nhds hyc
    have hN := (e.continuousAt_symm (e.map_source hye)).preimage_mem_nhds hcN
    filter_upwards [hN] with z hz
    change c.symm (c (e.symm z)) = e.symm z
    exact c.left_inv hz

private theorem isPiecewiseAffineWithinAt_chart_symm_of_maximalAtlas
    {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
    {g : M → E3} {S : Set M} {y : M} (hg : IsPLWithinAt 3 3 g S y)
    {e c : OpenPartialHomeomorph M E3} (he : e ∈ atlas E3 M)
    (hc : c ∈ (plGroupoid 3).maximalAtlas M) (hye : y ∈ e.source)
    (hyc : y ∈ c.source) :
    IsPiecewiseAffineWithinAt (g ∘ e.symm) (e.target ∩ e.symm ⁻¹' S) (e y) := by
  obtain ⟨d, hd, hyd, hdy, -, hinv⟩ :=
    exists_maximalAtlas_chart_eventuallyEq_of_mem_atlas he hc hye hyc
  have hgcoord := hg.prop
  change IsPiecewiseAffineWithinAt (g ∘ (chartAt E3 y).symm)
    ((chartAt E3 y).symm ⁻¹' S) (chartAt E3 y y) at hgcoord
  have hcoord : IsPiecewiseAffineWithinAt (g ∘ d.symm) (d.symm ⁻¹' S) (d y) :=
    (piecewiseAffineProperty_localInvariantProp.liftPropWithinAt_indep_chart_source_aux
      g hd hyd).mp hgcoord
  rw [hdy] at hcoord
  have hsets : (d.symm ⁻¹' S : Set E3) =ᶠ[𝓝 (e y)]
      (e.target ∩ e.symm ⁻¹' S : Set E3) := by
    filter_upwards [hinv, e.open_target.mem_nhds (e.map_source hye)] with z hz hzt
    change (d.symm z ∈ S) = (z ∈ e.target ∧ e.symm z ∈ S)
    apply propext
    rw [hz]
    exact ⟨fun h => ⟨hzt, h⟩, fun h => h.2⟩
  have hfun : (g ∘ d.symm) =ᶠ[𝓝 (e y)] (g ∘ e.symm) := by
    filter_upwards [hinv] with z hz
    exact congrArg g hz
  exact (piecewiseAffineProperty_localInvariantProp.congr_set_fun hsets hfun).mp hcoord

theorem IsPLSphere.isPolyhedralSphere_image_of_maximalAtlas_cover
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
    {m : ℕ} {J P : Set E3} {u : E3 → M} (hJ : IsPLSphere m J)
    (hu : IsPLHomeomorphInto 3 u P) (hJP : J ⊆ P)
    (hcharts : ∀ y ∈ u '' J, ∃ c : OpenPartialHomeomorph M E3,
      c ∈ (plGroupoid 3).maximalAtlas M ∧ y ∈ c.source) :
    IsPolyhedralSphere (n := 3) m (u '' J) := by
  classical
  have huPL : IsPLOn 3 3 u J := hu.isPLOn.mono_of_isPolyhedron hJ.isPolyhedron hJP
  have huJ : IsPLHomeomorphInto 3 u J :=
    huPL.isPLHomeomorphInto_of_isCompact hJ.isPolyhedron.isCompact (hu.injOn.mono hJP)
  have hinv := huJ.isPLOn_inverse huJ.injOn.leftInvOn_invFunOn
  obtain ⟨K, hKfin, hKJ⟩ := hJ.isPolyhedron.exists_simplicialComplex
  let T : PLPieceIn E3 3 M (u '' J) :=
    { complex := K
      finite_faces := hKfin
      map := u
      bijOn := by rw [hKJ]; exact huJ.injOn.bijOn_image
      continuousOn := hKJ.symm ▸ huJ.continuousOn
      isPiecewiseAffineOn_chart := fun e he => by
        rw [hKJ]
        apply isPLOn_iff_isPiecewiseAffineOn.mp
        intro x hx
        obtain ⟨c, hc, huc⟩ := hcharts (u x) ⟨x, hx.1, rfl⟩
        obtain ⟨d, hd, hud, -, hde, -⟩ :=
          exists_maximalAtlas_chart_eventuallyEq_of_mem_atlas he hc hx.2 huc
        have hePL : IsPLAt 3 3 e (u x) :=
          piecewiseAffineProperty_localInvariantProp.liftPropAt_congr_of_eventuallyEq
            (isPLAt_of_mem_maximalAtlas hd hud) hde.symm
        have hN : J ∩ u ⁻¹' e.source ∈ 𝓝[J] x :=
          Filter.inter_mem self_mem_nhdsWithin
            ((huJ.continuousOn x hx.1).preimage_mem_nhdsWithin (e.open_source.mem_nhds hx.2))
        exact hePL.comp_isPLWithinAt
          (IsPLWithinAt.mono_of_mem_nhdsWithin (huPL x hx.1) inter_subset_left hN)
      isPiecewiseAffineOn_chart_symm := fun e he => by
        rw [hKJ]
        intro z hz
        obtain ⟨c, hc, hyc⟩ := hcharts (e.symm z) hz.2
        have hcoord := isPiecewiseAffineWithinAt_chart_symm_of_maximalAtlas
          (hinv (e.symm z) hz.2) he hc (e.map_target hz.1) hyc
        rwa [e.right_inv hz.1] at hcoord }
  exact isPolyhedralSphere_of_pieceIn T (hKJ.symm ▸ hJ)

end DifferentialGeometry.Topology.PiecewiseLinear

end PolyhedralSphereImage
