module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Connected.Clopen
public import DifferentialGeometry.Topology.Embedding.Diffeomorph
public import DifferentialGeometry.Topology.Embedding.GraphChartNeighborhood

@[expose] public section

open Set Manifold Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

theorem exists_cthickening_height_cap_graph_neighborhood
    {E P H M : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ P H} [I.Boundaryless] [IsManifold I ∞ M]
    {e : M → E × ℝ} (he : IsSmoothEmbedding I 𝓘(ℝ, E × ℝ) ∞ e)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ P)
    (D : (E × ℝ) ≃ₘ[ℝ] (E × ℝ)) {a c d : ℝ} (had : a < d)
    (hcap : (D '' {z | a ≤ z.2 ∧ z.2 ≤ c - ‖z.1‖ ^ 2 / 2}) ∩ range e =
      D '' {z | a ≤ z.2 ∧ z.2 = c - ‖z.1‖ ^ 2 / 2}) :
    ∃ V : Set (E × ℝ), IsOpen V ∧
      D '' {z | a < z.2 ∧ z.2 ≤ c - ‖z.1‖ ^ 2 / 2} ⊆ V ∧
      (∀ z ∈ V, (D.symm z).1 ∈ ball (0 : E) (Real.sqrt (2 * (c - a)))) ∧
      V ∩ range e = V ∩ D '' {z | z.2 = c - ‖z.1‖ ^ 2 / 2} ∧
      ∃ δ : ℝ, 0 < δ ∧
        cthickening δ (D '' {z | d ≤ z.2 ∧ z.2 ≤ c - ‖z.1‖ ^ 2 / 2}) ⊆ V := by
  let q : E → ℝ := fun y => c - ‖y‖ ^ 2 / 2
  let U : Set E := ball 0 (Real.sqrt (2 * (c - a)))
  let f := D.symm ∘ e
  have hq : ContDiff ℝ ∞ q := contDiff_const.sub ((contDiff_norm_sq ℝ).div_const 2)
  have hUiff (y : E) : y ∈ U ↔ a < q y := by
    rw [mem_ball_zero_iff, Real.lt_sqrt (norm_nonneg y)]
    dsimp [q]
    constructor <;> intro h <;> linarith
  have hf : IsSmoothEmbedding I 𝓘(ℝ, E × ℝ) ∞ f := he.diffeomorph_comp D.symm
  have hgraph : (fun y => (y, q y)) '' U ⊆ range f := by
    rintro z ⟨y, hy, rfl⟩
    have hmem := hcap.symm.subset (mem_image_of_mem D
      (show (y, q y) ∈ {z : E × ℝ | a ≤ z.2 ∧ z.2 = q z.1} from
        ⟨(hUiff y).mp hy |>.le, rfl⟩))
    obtain ⟨x, hx⟩ := hmem.2
    exact ⟨x, by simp only [f, Function.comp_def, hx, D.symm_apply_apply]⟩
  obtain ⟨V₀, hV₀, hgraphV₀, hV₀U, hV₀eq⟩ :=
    hf.exists_isOpen_inter_range_eq_graph isOpen_ball hq.contDiffOn hdim hgraph
  let C : Set (E × ℝ) := {z | a < z.2 ∧ z.2 < q z.1}
  have hC : IsOpen C := (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_snd (hq.continuous.comp continuous_fst))
  have hCU : C ⊆ U ×ˢ univ := fun z hz => ⟨(hUiff z.1).mpr (hz.1.trans hz.2), mem_univ _⟩
  have hclear (z : E × ℝ) (hz : z ∈ C) : z ∉ range f := by
    rintro ⟨x, hx⟩
    have hex : e x = D z := by
      have hh := congrArg D hx
      simpa only [f, Function.comp_def, D.apply_symm_apply] using hh
    have hmem := hcap.subset
      ⟨mem_image_of_mem D (show z ∈ {w : E × ℝ | a ≤ w.2 ∧ w.2 ≤ q w.1} from
        ⟨hz.1.le, hz.2.le⟩), x, hex⟩
    obtain ⟨w, hw, hwz⟩ := hmem
    have hwz' := D.injective hwz
    subst w
    exact hz.2.ne hw.2
  have hWeq : (V₀ ∪ C) ∩ range f = (V₀ ∪ C) ∩ {z | z.2 = q z.1} := by
    ext z
    constructor
    · rintro ⟨hz | hz, hfz⟩
      · exact ⟨Or.inl hz, (hV₀eq.subset ⟨hz, hfz⟩).2⟩
      · exact (hclear z hz hfz).elim
    · rintro ⟨hz | hz, hqz⟩
      · exact ⟨Or.inl hz, (hV₀eq.symm.subset ⟨hz, hqz⟩).2⟩
      · exact (hz.2.ne hqz).elim
  have hcontains : {z : E × ℝ | a < z.2 ∧ z.2 ≤ q z.1} ⊆ V₀ ∪ C := by
    intro z hz
    rcases hz.2.eq_or_lt with hqz | hqz
    · exact Or.inl (hgraphV₀ ⟨z.1, (hUiff z.1).mpr (hz.1.trans_eq hqz),
        Prod.ext rfl hqz.symm⟩)
    · exact Or.inr ⟨hz.1, hqz⟩
  let V := D '' (V₀ ∪ C)
  have hV : IsOpen V := D.toHomeomorph.isOpenMap _ (hV₀.union hC)
  have hDsub : D '' {z | a < z.2 ∧ z.2 ≤ q z.1} ⊆ V := image_mono hcontains
  have hrange : D '' range f = range e := by
    rw [← range_comp]
    congr 1
    funext x
    exact D.apply_symm_apply (e x)
  have hVeq : V ∩ range e = V ∩ D '' {z | z.2 = q z.1} := by
    change (D '' (V₀ ∪ C)) ∩ range e = (D '' (V₀ ∪ C)) ∩ D '' _
    have hinj : Function.Injective (D : E × ℝ → E × ℝ) := D.injective
    rw [← hrange, ← image_inter hinj, hWeq, image_inter hinj]
  have hcompact : IsCompact {z : E × ℝ | d ≤ z.2 ∧ z.2 ≤ q z.1} := by
    have hclosed : IsClosed {z : E × ℝ | d ≤ z.2 ∧ z.2 ≤ q z.1} :=
      (isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd (hq.continuous.comp continuous_fst))
    apply IsCompact.of_isClosed_subset
      ((isCompact_closedBall (0 : E) (Real.sqrt (2 * (c - d)))).prod
        (isCompact_Icc (a := d) (b := c))) hclosed
    intro z hz
    have hqn : z.2 ≤ c - ‖z.1‖ ^ 2 / 2 := hz.2
    exact ⟨mem_closedBall_zero_iff.mpr (Real.le_sqrt_of_sq_le (by linarith [hz.1])),
      hz.1, by linarith [sq_nonneg ‖z.1‖]⟩
  have hraised : {z : E × ℝ | d ≤ z.2 ∧ z.2 ≤ q z.1} ⊆
      {z | a < z.2 ∧ z.2 ≤ q z.1} := fun _ hz => ⟨had.trans_le hz.1, hz.2⟩
  obtain ⟨δ, hδ, hδV⟩ := (hcompact.image D.continuous).exists_cthickening_subset_open hV
    ((image_mono hraised).trans hDsub)
  refine ⟨V, hV, hDsub, ?_, hVeq, δ, hδ, hδV⟩
  rintro z ⟨w, hw, rfl⟩
  rw [D.symm_apply_apply]
  exact ((union_subset hV₀U hCU) hw).1

end DifferentialGeometry.Topology

theorem image_connectedComponentIn_superlevel_eq_quadratic_cap
    {E P H M : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ P H} [I.Boundaryless] [IsManifold I ∞ M]
    {e : M → E × ℝ} (he : IsSmoothEmbedding I 𝓘(ℝ, E × ℝ) ∞ e)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ P)
    (D : (E × ℝ) ≃ₘ[ℝ] (E × ℝ)) (hD : ∀ z, (D z).2 = z.2)
    {a c d : ℝ} (had : a < d) (hdc : d ≤ c)
    (hcap : (D '' {z | a ≤ z.2 ∧ z.2 ≤ c - ‖z.1‖ ^ 2 / 2}) ∩ range e =
      D '' {z | a ≤ z.2 ∧ z.2 = c - ‖z.1‖ ^ 2 / 2})
    {p : M} (hp : e p = D (0, c)) :
    e '' connectedComponentIn {x | d ≤ (e x).2} p =
      D '' {z | d ≤ z.2 ∧ z.2 = c - ‖z.1‖ ^ 2 / 2} := by
  let q : E → ℝ := fun y => c - ‖y‖ ^ 2 / 2
  let X : Set (E × ℝ) := {z | d ≤ z.2 ∧ z.2 = q z.1}
  let K := e ⁻¹' (D '' X)
  let S := {x | d ≤ (e x).2}
  have hq : Continuous q := continuous_const.sub (continuous_norm.pow 2 |>.div_const 2)
  have hgraph : X = (fun y => (y, q y)) '' closedBall (0 : E) (Real.sqrt (2 * (c - d))) := by
    ext z
    constructor
    · intro hz
      refine ⟨z.1, mem_closedBall_zero_iff.mpr (Real.le_sqrt_of_sq_le ?_), ?_⟩
      · dsimp [X, q] at hz
        linarith
      · exact Prod.ext rfl hz.2.symm
    · rintro ⟨y, hy, rfl⟩
      have hy' : ‖y‖ ^ 2 ≤ 2 * (c - d) :=
        (Real.le_sqrt (norm_nonneg y) (by linarith : 0 ≤ 2 * (c - d))).mp
          (mem_closedBall_zero_iff.mp hy)
      exact ⟨by dsimp [q]; linarith, rfl⟩
  have hXcompact : IsCompact X := by
    rw [hgraph]
    exact (isCompact_closedBall (0 : E) (Real.sqrt (2 * (c - d)))).image
      (continuous_id.prodMk hq)
  have hXpre : IsPreconnected X := by
    rw [hgraph]
    exact (convex_closedBall (0 : E) _).isPreconnected.image _
      (continuous_id.prodMk hq).continuousOn
  have hXrange : D '' X ⊆ range e := by
    intro z hz
    have hz' : z ∈ D '' {z | a ≤ z.2 ∧ z.2 = q z.1} := by
      exact image_mono (show X ⊆ {z : E × ℝ | a ≤ z.2 ∧ z.2 = q z.1} from
        fun y hy => ⟨had.le.trans hy.1, hy.2⟩) hz
    exact (hcap.symm.subset hz').2
  have heK : e '' K = D '' X := by
    exact image_preimage_eq_of_subset hXrange
  have hKclosed : IsClosed K := (hXcompact.image D.continuous).isClosed.preimage he.contMDiff.continuous
  have hKpre : IsPreconnected K := he.isEmbedding.isInducing.isPreconnected_image.mp (by
    rw [heK]
    exact hXpre.image D D.continuous.continuousOn)
  have hpK : p ∈ K := by
    change e p ∈ D '' X
    rw [hp]
    exact mem_image_of_mem D ⟨hdc, by simp [q]⟩
  have hKS : K ⊆ S := by
    rintro x ⟨z, hz, hzx⟩
    change d ≤ (e x).2
    rw [← hzx, hD]
    exact hz.1
  obtain ⟨V, hV, hbodyV, _, hVeq, _⟩ :=
    DifferentialGeometry.Topology.exists_cthickening_height_cap_graph_neighborhood he hdim D had hcap
  have hKV : K = S ∩ e ⁻¹' V := by
    ext x
    constructor
    · intro hx
      refine ⟨hKS hx, ?_⟩
      obtain ⟨z, hz, hzx⟩ := hx
      exact hbodyV ⟨z, ⟨had.trans_le hz.1, hz.2.le⟩, hzx⟩
    · rintro ⟨hxS, hxV⟩
      have hm := (hVeq.subset ⟨hxV, mem_range_self x⟩).2
      obtain ⟨z, hz, hzx⟩ := hm
      refine ⟨z, ⟨?_, hz⟩, hzx⟩
      change d ≤ (e x).2 at hxS
      rwa [← hzx, hD] at hxS
  have hKclopen : IsClopen ((Subtype.val : S → M) ⁻¹' K) := by
    refine ⟨hKclosed.preimage continuous_subtype_val, ?_⟩
    have heq : (Subtype.val : S → M) ⁻¹' K = (fun x : S => e x) ⁻¹' V := by
      ext x
      simp only [mem_preimage, hKV, mem_inter_iff, x.property, true_and]
    rw [heq]
    exact hV.preimage (he.contMDiff.continuous.comp continuous_subtype_val)
  have hKcomp : K = connectedComponentIn S p := by
    apply Subset.antisymm (hKpre.subset_connectedComponentIn hpK hKS)
    rw [connectedComponentIn_eq_image (hKS hpK)]
    rintro x ⟨y, hy, rfl⟩
    exact hKclopen.connectedComponent_subset hpK hy
  rw [← hKcomp]
  exact heK
