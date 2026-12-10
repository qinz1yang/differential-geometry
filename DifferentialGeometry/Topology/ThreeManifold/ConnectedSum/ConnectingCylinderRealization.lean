module

public import DifferentialGeometry.Topology.Manifold.BallChartRadialCollar
public import DifferentialGeometry.Topology.Manifold.CylinderCollar.DoubleSlabMatching
public import DifferentialGeometry.Topology.Attachment.TwoEndedCylinder.ClosedCover
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.ConnectingCylinder
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

noncomputable section
open Set Function Filter Manifold Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ConnectedSumQuotient


universe u v w

section CoverContent

variable {M : ConnectedClosedOrientedManifold.{u} 3}
  {N : ConnectedClosedOrientedManifold.{v} 3}
  (c : OrientedBallChart M.toClosedOrientedManifold)
  (d : OrientedBallChart N.toClosedOrientedManifold) (a : BoundaryAttachment)

def outerPunctured : Set c.toBallChart.Punctured :=
  {x | x.val ∉ c.chart '' ball (0 : (EuclideanSpace ℝ (Fin 3))) (5 / 4)}

theorem isClosed_outerPunctured : IsClosed (outerPunctured c) := by
  have hs : ball (0 : (EuclideanSpace ℝ (Fin 3))) (5 / 4) ⊆ c.chart.source := by
    intro x hx
    apply c.closedBall_subset_source
    exact (ball_subset_closedBall.trans (_root_.Metric.closedBall_subset_closedBall (by norm_num))) hx
  have h := c.chart.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball hs
  exact h.isClosed_compl.preimage continuous_subtype_val

theorem radialMap_mem_outerPunctured_iff
    (z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) {r : ℝ} (hr : r ∈ Icc (1 : ℝ) 2) :
    c.toBallChart.radialMap z r hr ∈ outerPunctured c ↔ 5 / 4 ≤ r := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr.1
  have hsrc : r • z.val ∈ c.chart.source := by
    apply c.closedBall_subset_source
    simpa only [mem_closedBall_zero_iff, BallChart.norm_radial z hr0] using hr.2
  constructor
  · intro h
    by_contra hn
    have hx : r • z.val ∈ ball (0 : (EuclideanSpace ℝ (Fin 3))) (5 / 4) := by
      rw [mem_ball_zero_iff, BallChart.norm_radial z hr0]
      exact lt_of_not_ge hn
    exact h ⟨r • z.val, hx, rfl⟩
  · intro h ⟨x, hx, heq⟩
    have hxs : x ∈ c.chart.source := c.closedBall_subset_source
      ((ball_subset_closedBall.trans (_root_.Metric.closedBall_subset_closedBall (by norm_num))) hx)
    have he := c.chart.injOn hxs hsrc heq
    rw [he, mem_ball_zero_iff, BallChart.norm_radial z hr0] at hx
    exact (not_lt_of_ge h) hx

def outerLeft (x : outerPunctured c) :
    (smoothConnectedSum M N c d a).toConnectedClosedOrientedManifold.Carrier :=
  inl c.toBallChart d.toBallChart a.val.toHomeomorph x.val

def outerRight (x : outerPunctured d) :
    (smoothConnectedSum M N c d a).toConnectedClosedOrientedManifold.Carrier :=
  inr c.toBallChart d.toBallChart a.val.toHomeomorph x.val

theorem isClosedEmbedding_outerLeft : _root_.Topology.IsClosedEmbedding (outerLeft c d a) := by
  let : CompactSpace (outerPunctured c) :=
    isCompact_iff_compactSpace.mp (isClosed_outerPunctured c).isCompact
  have hcont : Continuous (outerLeft c d a) :=
    (ConnectedSumQuotient.continuous_inl c.toBallChart d.toBallChart a.val.toHomeomorph).comp continuous_subtype_val
  exact hcont.isClosedEmbedding ((inl_injective _ _ _).comp Subtype.val_injective)

theorem isClosedEmbedding_outerRight : _root_.Topology.IsClosedEmbedding (outerRight c d a) := by
  let : CompactSpace (outerPunctured d) :=
    isCompact_iff_compactSpace.mp (isClosed_outerPunctured d).isCompact
  have hcont : Continuous (outerRight c d a) :=
    (ConnectedSumQuotient.continuous_inr c.toBallChart d.toBallChart a.val.toHomeomorph).comp continuous_subtype_val
  exact hcont.isClosedEmbedding ((inr_injective _ _ _).comp Subtype.val_injective)

private theorem punctured_radial_of_not_outer (x : c.toBallChart.Punctured)
    (hx : x ∉ outerPunctured c) :
    ∃ z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), ∃ r : ℝ, ∃ hr : r ∈ Icc (1 : ℝ) 2,
      r < 5 / 4 ∧ c.toBallChart.radialMap z r hr = x := by
  classical
  have hin : x.val ∈ c.chart '' ball (0 : (EuclideanSpace ℝ (Fin 3))) (5 / 4) := not_not.mp hx
  obtain ⟨y, hy, heq⟩ := hin
  have hy1 : 1 ≤ ‖y‖ := by
    by_contra h
    exact x.property ⟨y, mem_ball_zero_iff.mpr (lt_of_not_ge h), heq⟩
  have hyn : y ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans_le hy1))
  let z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := ⟨‖y‖⁻¹ • y, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hyn)]⟩
  have hz : ‖y‖ • z.val = y := by
    change ‖y‖ • (‖y‖⁻¹ • y) = y
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hyn), one_smul]
  have hy2 : ‖y‖ < 5 / 4 := mem_ball_zero_iff.mp hy
  refine ⟨z, ‖y‖, ⟨hy1, by linarith⟩, hy2, ?_⟩
  apply Subtype.ext
  exact (congrArg c.chart hz).trans heq

theorem outer_caps_connectingCylinder_cover :
    range (outerLeft c d a) ∪ range (outerRight c d a) ∪
      range (connectingCylinder c d a) = univ := by
  apply eq_univ_of_forall
  intro q
  obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := jointly_surjective c.toBallChart d.toBallChart a.val.toHomeomorph q
  · by_cases hx : x ∈ outerPunctured c
    · exact Or.inl (Or.inl ⟨⟨x, hx⟩, rfl⟩)
    · obtain ⟨z, r, hr, hrlt, rfl⟩ := punctured_radial_of_not_outer c x hx
      let t : unitInterval := ⟨(5 - 4 * r) / 2, by constructor <;> linarith [hr.1]⟩
      refine Or.inr ⟨(z, t), ?_⟩
      unfold connectingCylinder
      have ht : 0 ≤ (1 - 2 * t.val) / 4 := by dsimp [t]; linarith [hr.1]
      rw [collarMap_of_nonneg _ _ _ _ ht]
      apply congrArg (inl _ _ _)
      apply Subtype.ext
      change c.chart ((1 + (1 - 2 * t.val) / 4) • z.val) = c.chart (r • z.val)
      congr 2
      dsimp [t]
      ring
  · by_cases hx : x ∈ outerPunctured d
    · exact Or.inl (Or.inr ⟨⟨x, hx⟩, rfl⟩)
    · obtain ⟨z, r, hr, hrlt, rfl⟩ := punctured_radial_of_not_outer d x hx
      let t : unitInterval := ⟨(4 * r - 3) / 2, by constructor <;> linarith [hr.1]⟩
      refine Or.inr ⟨(a.val.symm z, t), ?_⟩
      by_cases he : r = 1
      · have htt : t = ⟨1 / 2, by constructor <;> norm_num⟩ := by
          apply Subtype.ext
          dsimp [t]
          rw [he]
          norm_num
        rw [htt, connectingCylinder_half, boundary_eq]
        change inr _ _ _ (d.toBallChart.boundaryMap (a.val (a.val.symm z))) = _
        rw [a.val.apply_symm_apply]
        apply congrArg (inr _ _ _)
        apply Subtype.ext
        change d.chart z.val = d.chart (r • z.val)
        rw [he, one_smul]
      · unfold connectingCylinder
        have hrg : 1 < r := lt_of_le_of_ne hr.1 (Ne.symm he)
        have ht : (1 - 2 * t.val) / 4 < 0 := by dsimp [t]; linarith
        rw [collarMap_of_neg _ _ _ _ ht, a.val.apply_symm_apply]
        apply congrArg (inr _ _ _)
        apply Subtype.ext
        change d.chart ((1 - (1 - 2 * t.val) / 4) • z.val) = d.chart (r • z.val)
        congr 2
        dsimp [t]
        ring

private theorem boundary_not_mem_outer (z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    c.toBallChart.boundaryMap z ∉ outerPunctured c := by
  intro hx
  exact hx ⟨z.val, mem_ball_zero_iff.mpr (by rw [norm_eq_of_mem_sphere]; norm_num), rfl⟩

theorem disjoint_outer_caps : Disjoint (range (outerLeft c d a)) (range (outerRight c d a)) := by
  apply disjoint_left.mpr
  rintro q ⟨x, rfl⟩ ⟨y, hy⟩
  obtain ⟨z, hz, _⟩ := (inl_eq_inr_iff c.toBallChart d.toBallChart a.val.toHomeomorph
    x.val y.val).mp hy.symm
  exact boundary_not_mem_outer c z (hz.symm ▸ x.property)

def outerLeftBoundary (z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) : outerPunctured c :=
  ⟨c.toBallChart.radialMap z (5 / 4) (by constructor <;> norm_num),
    (radialMap_mem_outerPunctured_iff c z (by constructor <;> norm_num)).mpr le_rfl⟩

def outerRightBoundary (z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) : outerPunctured d := outerLeftBoundary d (a.val z)

theorem connectingCylinder_eq_outerLeft_iff (q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × unitInterval) (x : outerPunctured c) :
    connectingCylinder c d a q = outerLeft c d a x ↔
      q.2 = 0 ∧ outerLeftBoundary c q.1 = x := by
  have hin (p : c.toBallChart.Punctured) :
      inl c.toBallChart d.toBallChart a.val.toHomeomorph p = outerLeft c d a x →
        p ∈ outerPunctured c := by
    intro h
    have he := inl_injective _ _ _ h
    exact he.symm ▸ x.property
  constructor
  · intro h
    by_cases hpos : 0 ≤ (1 - 2 * q.2.val) / 4
    · have heq := h
      unfold connectingCylinder at heq
      rw [collarMap_of_nonneg _ _ _ _ hpos] at heq
      have hout := hin _ heq
      have hrad := (radialMap_mem_outerPunctured_iff c q.1 _).mp hout
      have ht : q.2 = 0 := by
        apply Subtype.ext
        change q.2.val = 0
        linarith [q.2.property.1]
      refine ⟨ht, ?_⟩
      rw [show q = (q.1, (0 : unitInterval)) from Prod.ext rfl ht,
        connectingCylinder_zero] at h
      apply Subtype.ext
      exact inl_injective _ _ _ h
    · unfold connectingCylinder at h
      rw [collarMap_of_neg _ _ _ _ (lt_of_not_ge hpos)] at h
      obtain ⟨z, hz, _⟩ := (inl_eq_inr_iff c.toBallChart d.toBallChart a.val.toHomeomorph
        x.val _).mp h.symm
      exact False.elim (boundary_not_mem_outer c z (hz.symm ▸ x.property))
  · rintro ⟨ht, hx⟩
    rw [show q = (q.1, (0 : unitInterval)) from Prod.ext rfl ht, connectingCylinder_zero]
    exact congrArg (inl c.toBallChart d.toBallChart a.val.toHomeomorph) (congrArg Subtype.val hx)

theorem connectingCylinder_eq_outerRight_iff (q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × unitInterval) (x : outerPunctured d) :
    connectingCylinder c d a q = outerRight c d a x ↔
      q.2 = 1 ∧ outerRightBoundary d a q.1 = x := by
  constructor
  · intro h
    by_cases hpos : 0 ≤ (1 - 2 * q.2.val) / 4
    · unfold connectingCylinder at h
      rw [collarMap_of_nonneg _ _ _ _ hpos] at h
      obtain ⟨z, _, hz⟩ := (inl_eq_inr_iff c.toBallChart d.toBallChart a.val.toHomeomorph
        _ x.val).mp h
      exact False.elim (boundary_not_mem_outer d (a.val z) (hz.symm ▸ x.property))
    · have heq := h
      unfold connectingCylinder at heq
      rw [collarMap_of_neg _ _ _ _ (lt_of_not_ge hpos)] at heq
      have hrad := inr_injective _ _ _ heq
      have hout := hrad.symm ▸ x.property
      have hlow := (radialMap_mem_outerPunctured_iff d (a.val q.1) _).mp hout
      have ht : q.2 = 1 := by
        apply Subtype.ext
        change q.2.val = 1
        linarith [q.2.property.2]
      refine ⟨ht, ?_⟩
      rw [show q = (q.1, (1 : unitInterval)) from Prod.ext rfl ht,
        connectingCylinder_one] at h
      apply Subtype.ext
      exact inr_injective _ _ _ h
  · rintro ⟨ht, hx⟩
    rw [show q = (q.1, (1 : unitInterval)) from Prod.ext rfl ht, connectingCylinder_one]
    exact congrArg (inr c.toBallChart d.toBallChart a.val.toHomeomorph) (congrArg Subtype.val hx)

end CoverContent

section QuotientContent

variable {M : ConnectedClosedOrientedManifold.{u} 3}
  {N : ConnectedClosedOrientedManifold.{v} 3}
  (c : OrientedBallChart M.toClosedOrientedManifold)
  (d : OrientedBallChart N.toClosedOrientedManifold) (a : BoundaryAttachment)

theorem exists_outer_caps_cylinder_homeomorph :
    let endMap : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ⊕ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × unitInterval :=
      Sum.elim (fun z => (z, 0)) (fun z => (z, 1))
    let attaching : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ⊕ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → outerPunctured c ⊕ outerPunctured d :=
      Sum.map (outerLeftBoundary c) (outerRightBoundary d a)
    ∃ H : AdjunctionSpace endMap attaching ≃ₜ
        (smoothConnectedSum M N c d a).toConnectedClosedOrientedManifold.Carrier,
      (∀ q, H (adjunctionCell endMap attaching q) = connectingCylinder c d a q) ∧
      (∀ x, H (adjunctionLower (i := endMap) attaching (Sum.inl x)) = outerLeft c d a x) ∧
      (∀ x, H (adjunctionLower (i := endMap) attaching (Sum.inr x)) = outerRight c d a x) ∧
      (∀ q, H.symm (connectingCylinder c d a q) = adjunctionCell endMap attaching q) ∧
      (∀ x, H.symm (outerLeft c d a x) =
        adjunctionLower (i := endMap) attaching (Sum.inl x)) ∧
      ∀ x, H.symm (outerRight c d a x) =
        adjunctionLower (i := endMap) attaching (Sum.inr x) := by
  let f₀ : C(outerPunctured c,
      (smoothConnectedSum M N c d a).toConnectedClosedOrientedManifold.Carrier) :=
    ⟨outerLeft c d a, (isClosedEmbedding_outerLeft c d a).continuous⟩
  let f₁ : C(outerPunctured d,
      (smoothConnectedSum M N c d a).toConnectedClosedOrientedManifold.Carrier) :=
    ⟨outerRight c d a, (isClosedEmbedding_outerRight c d a).continuous⟩
  let T : C((Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × unitInterval,
      (smoothConnectedSum M N c d a).toConnectedClosedOrientedManifold.Carrier) :=
    ⟨connectingCylinder c d a, continuous_connectingCylinder c d a⟩
  have hcov : range T ∪ (range f₀ ∪ range f₁) = univ :=
    (union_comm _ _).trans (outer_caps_connectingCylinder_cover c d a)
  obtain ⟨H, hT, hL, hR⟩ := exists_adjunction_homeomorph_of_two_cap_cylinder_cover
    (outerLeftBoundary c) (outerRightBoundary d a) f₀ f₁ T
    (isClosedEmbedding_outerLeft c d a) (isClosedEmbedding_outerRight c d a)
    (isClosedEmbedding_connectingCylinder c d a) (disjoint_outer_caps c d a)
    (connectingCylinder_zero c d a) (connectingCylinder_one c d a)
    (fun q x h => (connectingCylinder_eq_outerLeft_iff c d a q x).mp h)
    (fun q x h => (connectingCylinder_eq_outerRight_iff c d a q x).mp h) hcov
  refine ⟨H, hT, hL, hR, ?_, ?_, ?_⟩
  · intro q
    exact H.symm_apply_eq.mpr (hT q).symm
  · intro x
    exact H.symm_apply_eq.mpr (hL x).symm
  · intro x
    exact H.symm_apply_eq.mpr (hR x).symm

theorem contMDiff_connectingCylinder_interior :
    let U : TopologicalSpace.Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
    letI : ChartedSpace ℝ (Ioo (0 : ℝ) 1) := U.instChartedSpace
    ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞
      (fun q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × Ioo (0 : ℝ) 1 =>
        connectingCylinder c d a (q.1, ⟨q.2.val, q.2.property.1.le, q.2.property.2.le⟩)) := by
  let U : TopologicalSpace.Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
  let : ChartedSpace ℝ (Ioo (0 : ℝ) 1) := U.instChartedSpace
  let phi : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × Ioo (0 : ℝ) 1 → connectingCylinderDomain := fun q =>
    ⟨(q.1, q.2.val), mem_univ _, by constructor <;> linarith [q.2.property.1, q.2.property.2]⟩
  have hphi : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ phi := by
    apply (ContMDiff.subtypeVal_comp_iff connectingCylinderDomain _).mp
    exact contMDiff_fst.prodMk
      ((contMDiff_subtype_val (I := 𝓘(ℝ, ℝ)) (U := U)).comp contMDiff_snd)
  exact (isLocalDiffeomorph_connectingCylinderOpen c d a).contMDiff.comp hphi

variable {P : Type*} [TopologicalSpace P]

theorem exists_homeomorph_of_outer_caps_cylinder_cover
    (f₀ : C(outerPunctured c, P)) (f₁ : C(outerPunctured d, P))
    (T : C((Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × unitInterval, P))
    (hf₀ : _root_.Topology.IsClosedEmbedding f₀)
    (hf₁ : _root_.Topology.IsClosedEmbedding f₁)
    (hT : _root_.Topology.IsClosedEmbedding T)
    (hdisj : Disjoint (range f₀) (range f₁))
    (hzero : ∀ z, T (z, 0) = f₀ (outerLeftBoundary c z))
    (hone : ∀ z, T (z, 1) = f₁ (outerRightBoundary d a z))
    (hcross₀ : ∀ q x, T q = f₀ x → q.2 = 0 ∧ outerLeftBoundary c q.1 = x)
    (hcross₁ : ∀ q x, T q = f₁ x → q.2 = 1 ∧ outerRightBoundary d a q.1 = x)
    (hcover : range T ∪ (range f₀ ∪ range f₁) = univ) :
    ∃ H : (smoothConnectedSum M N c d a).toConnectedClosedOrientedManifold.Carrier ≃ₜ P,
      (∀ q, H (connectingCylinder c d a q) = T q) ∧
      (∀ x, H (outerLeft c d a x) = f₀ x) ∧
      (∀ x, H (outerRight c d a x) = f₁ x) ∧
      (∀ q, H.symm (T q) = connectingCylinder c d a q) ∧
      (∀ x, H.symm (f₀ x) = outerLeft c d a x) ∧
      ∀ x, H.symm (f₁ x) = outerRight c d a x := by
  obtain ⟨A,hAT,hAL,hAR,hATi,hALi,hARi⟩ := exists_outer_caps_cylinder_homeomorph c d a
  obtain ⟨B,hBT,hBL,hBR⟩ := exists_adjunction_homeomorph_of_two_cap_cylinder_cover
    (outerLeftBoundary c) (outerRightBoundary d a) f₀ f₁ T
    hf₀ hf₁ hT hdisj hzero hone hcross₀ hcross₁ hcover
  let H := A.symm.trans B
  have hHT (q) : H (connectingCylinder c d a q) = T q := by
    change B (A.symm (connectingCylinder c d a q)) = T q
    rw [hATi,hBT]
  have hHL (x) : H (outerLeft c d a x) = f₀ x := by
    change B (A.symm (outerLeft c d a x)) = f₀ x
    rw [hALi,hBL]
  have hHR (x) : H (outerRight c d a x) = f₁ x := by
    change B (A.symm (outerRight c d a x)) = f₁ x
    rw [hARi,hBR]
  exact ⟨H,hHT,hHL,hHR,
    fun q => H.symm_apply_eq.mpr (hHT q).symm,
    fun x => H.symm_apply_eq.mpr (hHL x).symm,
    fun x => H.symm_apply_eq.mpr (hHR x).symm⟩

end QuotientContent

section OuterCaps

variable {M : ConnectedClosedOrientedManifold.{u} 3}
  {N : ConnectedClosedOrientedManifold.{v} 3}
  (c : OrientedBallChart M.toClosedOrientedManifold)
  (d : OrientedBallChart N.toClosedOrientedManifold) (a : BoundaryAttachment)

private theorem outerPunctured_mem_interior (x : outerPunctured c) :
    x.val.val ∈ c.toBallChart.interior := by
  rintro ⟨y, hy, hyx⟩
  exact x.property ⟨y, (closedBall_subset_ball (by norm_num : (1 : ℝ) < 5 / 4)) hy, hyx⟩

private theorem outerPunctured_not_mem_closedBall_image_iff (x : outerPunctured c) :
    x.val.val ∉ c.chart '' closedBall (0 : (EuclideanSpace ℝ (Fin 3))) (5 / 4) ↔
      x ∉ range (outerLeftBoundary c) := by
  constructor
  · rintro hx ⟨z, rfl⟩
    apply hx
    refine ⟨(5 / 4 : ℝ) • z.val, ?_, rfl⟩
    rw [mem_closedBall_zero_iff, BallChart.norm_radial z (by norm_num)]
  · intro hx hmem
    obtain ⟨y, hy, heq⟩ := hmem
    have hyn : ‖y‖ = 5 / 4 := by
      apply le_antisymm (mem_closedBall_zero_iff.mp hy)
      by_contra h
      exact x.property ⟨y, mem_ball_zero_iff.mpr (lt_of_not_ge h), heq⟩
    have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hyn]; norm_num)
    let z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := ⟨‖y‖⁻¹ • y, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]⟩
    apply hx
    refine ⟨z, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change c.chart ((5 / 4 : ℝ) • (‖y‖⁻¹ • y)) = x.val.val
    rw [← hyn, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy0), one_smul]
    exact heq

private theorem isClosed_outer_closedBall_image :
    IsClosed (c.chart '' closedBall (0 : (EuclideanSpace ℝ (Fin 3))) (5 / 4)) := by
  apply IsCompact.isClosed
  apply (isCompact_closedBall (0 : (EuclideanSpace ℝ (Fin 3))) (5 / 4)).image_of_continuousOn
  apply c.chart.contMDiffOn_toFun.continuousOn.mono
  exact (_root_.Metric.closedBall_subset_closedBall (by norm_num)).trans c.closedBall_subset_source

private theorem eventually_outerPunctured (x : outerPunctured c)
    (hx : x ∉ range (outerLeftBoundary c)) :
    ∀ᶠ y : c.toBallChart.interior in 𝓝 ⟨x.val.val, outerPunctured_mem_interior c x⟩,
      c.toBallChart.interiorToPunctured y ∈ outerPunctured c := by
  have hmem := (outerPunctured_not_mem_closedBall_image_iff c x).mpr hx
  have hopen := (isClosed_outer_closedBall_image c).isOpen_compl
  have hcont : ContinuousAt (fun y : c.toBallChart.interior => y.val)
      ⟨x.val.val, outerPunctured_mem_interior c x⟩ := continuous_subtype_val.continuousAt
  have hnhds : ∀ᶠ y : c.toBallChart.interior in 𝓝 ⟨x.val.val, outerPunctured_mem_interior c x⟩,
      y.val ∉ c.chart '' closedBall (0 : (EuclideanSpace ℝ (Fin 3))) (5 / 4) :=
    hcont.preimage_mem_nhds (hopen.mem_nhds hmem)
  filter_upwards [hnhds] with y hy
  rintro ⟨z, hz, heq⟩
  exact hy ⟨z, ball_subset_closedBall hz, heq⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {P : Type w} [TopologicalSpace P] [ChartedSpace H' P]

private theorem isLocalDiffeomorphAt_outerLeft_of_not_mem_boundary
    (H : (smoothConnectedSum M N c d a).toConnectedClosedOrientedManifold.Carrier → P)
    (f : M.Carrier → P)
    (hH : ∀ x : outerPunctured c, H (outerLeft c d a x) = f x.val.val)
    (x : outerPunctured c) (hx : x ∉ range (outerLeftBoundary c))
    (hf : IsLocalDiffeomorphAt (𝓡 3) J ∞ f x.val.val) :
    IsLocalDiffeomorphAt (𝓡 3) J ∞ H (outerLeft c d a x) := by
  let u : c.toBallChart.interior := ⟨x.val.val, outerPunctured_mem_interior c x⟩
  have heq : (H ∘ interiorLeft c.toBallChart d.toBallChart a.val) =ᶠ[𝓝 u]
      (fun y : c.toBallChart.interior => f y.val) := by
    filter_upwards [eventually_outerPunctured c x hx] with y hy
    exact hH ⟨c.toBallChart.interiorToPunctured y, hy⟩
  have hcomp : IsLocalDiffeomorphAt (𝓡 3) J ∞
      (H ∘ interiorLeft c.toBallChart d.toBallChart a.val) u :=
    DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq heq
      ((DifferentialGeometry.isLocalDiffeomorph_subtype_val c.toBallChart.interior u).comp
        J P hf)
  have hlocal := DifferentialGeometry.isLocalDiffeomorphAt_of_comp
    (I := 𝓡 3) (J := 𝓡 3) (K := J)
    (N := (smoothConnectedSum M N c d a).toConnectedClosedOrientedManifold.Carrier)
    (f := interiorLeft c.toBallChart d.toBallChart a.val) (g := H) (x := u)
    hcomp ((smoothConnectedSum M N c d a).interiorLeft_localDiffeomorph u)
  exact hlocal

private theorem isLocalDiffeomorphAt_outerRight_of_not_mem_boundary
    (H : (smoothConnectedSum M N c d a).toConnectedClosedOrientedManifold.Carrier → P)
    (f : N.Carrier → P)
    (hH : ∀ x : outerPunctured d, H (outerRight c d a x) = f x.val.val)
    (x : outerPunctured d) (hx : x ∉ range (outerRightBoundary d a))
    (hf : IsLocalDiffeomorphAt (𝓡 3) J ∞ f x.val.val) :
    IsLocalDiffeomorphAt (𝓡 3) J ∞ H (outerRight c d a x) := by
  have hx' : x ∉ range (outerLeftBoundary d) := by
    rintro ⟨z, rfl⟩
    apply hx
    refine ⟨a.val.symm z, ?_⟩
    change outerLeftBoundary d (a.val (a.val.symm z)) = outerLeftBoundary d z
    rw [a.val.apply_symm_apply]
  let u : d.toBallChart.interior := ⟨x.val.val, outerPunctured_mem_interior d x⟩
  have heq : (H ∘ interiorRight c.toBallChart d.toBallChart a.val) =ᶠ[𝓝 u]
      (fun y : d.toBallChart.interior => f y.val) := by
    filter_upwards [eventually_outerPunctured d x hx'] with y hy
    exact hH ⟨d.toBallChart.interiorToPunctured y, hy⟩
  have hcomp : IsLocalDiffeomorphAt (𝓡 3) J ∞
      (H ∘ interiorRight c.toBallChart d.toBallChart a.val) u :=
    DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq heq
      ((DifferentialGeometry.isLocalDiffeomorph_subtype_val d.toBallChart.interior u).comp
        J P hf)
  have hlocal := DifferentialGeometry.isLocalDiffeomorphAt_of_comp
    (I := 𝓡 3) (J := 𝓡 3) (K := J)
    (N := (smoothConnectedSum M N c d a).toConnectedClosedOrientedManifold.Carrier)
    (f := interiorRight c.toBallChart d.toBallChart a.val) (g := H) (x := u)
    hcomp ((smoothConnectedSum M N c d a).interiorRight_localDiffeomorph u)
  exact hlocal

end OuterCaps

variable {M : ConnectedClosedOrientedManifold.{u} 3}
  {N : ConnectedClosedOrientedManifold.{v} 3}
  (c : OrientedBallChart M.toClosedOrientedManifold)
  (d : OrientedBallChart N.toClosedOrientedManifold) (a : BoundaryAttachment)
  {E K P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace K] {I : ModelWithCorners ℝ E K}
  [TopologicalSpace P] [ChartedSpace K P]

private theorem radial_outer (z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) {r : ℝ} (hlo : 5 / 4 ≤ r) (hhi : r ≤ 2) :
    c.toBallChart.radialMap z r ⟨by linarith, hhi⟩ ∈ outerPunctured c := by
  intro hx
  obtain ⟨y,hy,he⟩ := hx
  have hys : y ∈ c.chart.source := c.closedBall_subset_source
    ((ball_subset_closedBall.trans (_root_.Metric.closedBall_subset_closedBall (by norm_num))) hy)
  have hrs : r • z.val ∈ c.chart.source := by
    apply c.closedBall_subset_source
    simpa only [mem_closedBall_zero_iff, BallChart.norm_radial z (by linarith : 0 ≤ r)] using hhi
  have he' : y = r • z.val := c.chart.injOn hys hrs he
  rw [he', mem_ball_zero_iff, BallChart.norm_radial z (by linarith : 0 ≤ r)] at hy
  linarith

private theorem connectingCylinderOpen_left (q : connectingCylinderDomain) (hq : q.val.2 ≤ 0) :
    ∃ x : outerPunctured c,
      connectingCylinderOpen c d a q = outerLeft c d a x ∧
      x.val.val = c.chart ((5 / 4 - q.val.2 / 2) • q.val.1.val) := by
  have hr : (5 / 4 - q.val.2 / 2 : ℝ) ∈ Icc (1 : ℝ) 2 := by
    constructor <;> linarith [q.property.2.1]
  let x : outerPunctured c := ⟨c.toBallChart.radialMap q.val.1 _ hr,
    radial_outer c q.val.1 (by linarith) hr.2⟩
  refine ⟨x, ?_, rfl⟩
  unfold connectingCylinderOpen
  rw [collarMap_of_nonneg _ _ _ _ (by linarith)]
  apply congrArg (inl c.toBallChart d.toBallChart a.val.toHomeomorph)
  apply Subtype.ext
  change c.chart ((1 + (1 - 2 * q.val.2) / 4) • q.val.1.val) =
    c.chart ((5 / 4 - q.val.2 / 2) • q.val.1.val)
  congr 2
  ring

private theorem connectingCylinderOpen_right (q : connectingCylinderDomain) (hq : 1 ≤ q.val.2) :
    ∃ x : outerPunctured d,
      connectingCylinderOpen c d a q = outerRight c d a x ∧
      x.val.val = d.chart ((3 / 4 + q.val.2 / 2) • (a.val q.val.1).val) := by
  have hr : (3 / 4 + q.val.2 / 2 : ℝ) ∈ Icc (1 : ℝ) 2 := by
    constructor <;> linarith [q.property.2.2]
  let x : outerPunctured d := ⟨d.toBallChart.radialMap (a.val q.val.1) _ hr,
    radial_outer d (a.val q.val.1) (by linarith) hr.2⟩
  refine ⟨x, ?_, rfl⟩
  unfold connectingCylinderOpen
  rw [collarMap_of_neg _ _ _ _ (by linarith)]
  apply congrArg (inr c.toBallChart d.toBallChart a.val.toHomeomorph)
  apply Subtype.ext
  change d.chart ((1 - (1 - 2 * q.val.2) / 4) • (a.val q.val.1).val) =
    d.chart ((3 / 4 + q.val.2 / 2) • (a.val q.val.1).val)
  congr 2
  ring

omit [TopologicalSpace P] in
private theorem connectingCylinderOpen_local_equation
    (H : (smoothConnectedSum M N c d a).toConnectedClosedOrientedManifold.Carrier → P)
    (f₀ : M.Carrier → P) (f₁ : N.Carrier → P) (T : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ → P)
    (hT : ∀ q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × unitInterval, H (connectingCylinder c d a q) = T (q.1,q.2.val))
    (hL : ∀ x, H (outerLeft c d a x) = f₀ x.val.val)
    (hR : ∀ x, H (outerRight c d a x) = f₁ x.val.val)
    (hzero : ∀ z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), T =ᶠ[𝓝 (z,0)]
      (fun q => f₀ (c.chart ((5 / 4 - q.2 / 2) • q.1.val))))
    (hone : ∀ z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), T =ᶠ[𝓝 (z,1)]
      (fun q => f₁ (d.chart ((3 / 4 + q.2 / 2) • (a.val q.1).val))))
    (q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × unitInterval) :
    let p : connectingCylinderDomain := ⟨(q.1,q.2.val), mem_univ _, by
      constructor <;> linarith [q.2.property.1,q.2.property.2]⟩
    (H ∘ connectingCylinderOpen c d a) =ᶠ[𝓝 p] (fun r => T r.val) := by
  let p : connectingCylinderDomain := ⟨(q.1,q.2.val), mem_univ _, by
      constructor <;> linarith [q.2.property.1,q.2.property.2]⟩
  have hslab (r : connectingCylinderDomain) (hr : r.val.2 ∈ Icc (0 : ℝ) 1) :
      H (connectingCylinderOpen c d a r) = T r.val := hT (r.val.1,⟨r.val.2,hr⟩)
  by_cases hz : q.2.val = 0
  · have ht : Tendsto (Subtype.val : connectingCylinderDomain → (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ) (𝓝 p) (𝓝 (q.1,0)) := by
      simpa only [p,hz] using continuous_subtype_val.tendsto p
    have hn : ∀ᶠ r : connectingCylinderDomain in 𝓝 p, r.val.2 < 1 :=
      (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const).mem_nhds (by
        change q.2.val < 1
        rw [hz]
        norm_num)
    filter_upwards [(hzero q.1).comp_tendsto ht,hn] with r hr hrt
    change H (connectingCylinderOpen c d a r) = T r.val
    by_cases hpos : 0 ≤ r.val.2
    · exact hslab r ⟨hpos,hrt.le⟩
    · obtain ⟨x,hx,hxr⟩ := connectingCylinderOpen_left c d a r (le_of_not_ge hpos)
      rw [hx,hL,hxr]
      exact hr.symm
  · by_cases ho : q.2.val = 1
    · have ht : Tendsto (Subtype.val : connectingCylinderDomain → (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ) (𝓝 p) (𝓝 (q.1,1)) := by
        simpa only [p,ho] using continuous_subtype_val.tendsto p
      have hn : ∀ᶠ r : connectingCylinderDomain in 𝓝 p, 0 < r.val.2 :=
        (isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)).mem_nhds (by
          change 0 < q.2.val
          rw [ho]
          norm_num)
      filter_upwards [(hone q.1).comp_tendsto ht,hn] with r hr hrt
      change H (connectingCylinderOpen c d a r) = T r.val
      by_cases hpos : r.val.2 ≤ 1
      · exact hslab r ⟨hrt.le,hpos⟩
      · obtain ⟨x,hx,hxr⟩ := connectingCylinderOpen_right c d a r (le_of_not_ge hpos)
        rw [hx,hR,hxr]
        exact hr.symm
    · have hn : ∀ᶠ r : connectingCylinderDomain in 𝓝 p, r.val.2 ∈ Ioo (0 : ℝ) 1 :=
        (isOpen_Ioo.preimage (continuous_snd.comp continuous_subtype_val)).mem_nhds
          ⟨lt_of_le_of_ne q.2.property.1 (Ne.symm hz),lt_of_le_of_ne q.2.property.2 ho⟩
      filter_upwards [hn] with r hr
      exact hslab r ⟨hr.1.le,hr.2.le⟩

private theorem isLocalDiffeomorphAt_cylinder_of_germs
    (H : (smoothConnectedSum M N c d a).toConnectedClosedOrientedManifold.Carrier → P)
    (f₀ : M.Carrier → P) (f₁ : N.Carrier → P)
    (T : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.SphereCylinderModel I ((Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ) P ∞)
    (hTs : univ ×ˢ Icc (0 : ℝ) 1 ⊆ T.source)
    (hT : ∀ q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × unitInterval, H (connectingCylinder c d a q) = T (q.1,q.2.val))
    (hL : ∀ x, H (outerLeft c d a x) = f₀ x.val.val)
    (hR : ∀ x, H (outerRight c d a x) = f₁ x.val.val)
    (hzero : ∀ z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), (T : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ → P) =ᶠ[𝓝 (z,0)]
      (fun q => f₀ (c.chart ((5 / 4 - q.2 / 2) • q.1.val))))
    (hone : ∀ z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), (T : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ → P) =ᶠ[𝓝 (z,1)]
      (fun q => f₁ (d.chart ((3 / 4 + q.2 / 2) • (a.val q.1).val))))
    (q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × unitInterval) :
    IsLocalDiffeomorphAt (𝓡 3) I ∞ H (connectingCylinder c d a q) := by
  let p : connectingCylinderDomain := ⟨(q.1,q.2.val), mem_univ _, by
      constructor <;> linarith [q.2.property.1,q.2.property.2]⟩
  have hloc : IsLocalDiffeomorphAt DifferentialGeometry.Topology.Manifold.SphereCylinderModel I ∞ (fun r : connectingCylinderDomain => T r.val) p :=
    (DifferentialGeometry.isLocalDiffeomorph_subtype_val connectingCylinderDomain p).comp I P
      (T.isLocalDiffeomorphAt _ _ ∞ (hTs ⟨mem_univ _,q.2.property⟩))
  have hcomp : IsLocalDiffeomorphAt DifferentialGeometry.Topology.Manifold.SphereCylinderModel I ∞ (H ∘ connectingCylinderOpen c d a) p :=
    DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq
      (connectingCylinderOpen_local_equation c d a H f₀ f₁ T hT hL hR hzero hone q) hloc
  have hh := DifferentialGeometry.isLocalDiffeomorphAt_of_comp hcomp
    (isLocalDiffeomorph_connectingCylinderOpen c d a p)
  simpa only [p, connectingCylinderOpen_restrict] using hh

theorem exists_diffeomorph_of_outer_caps_cylinder_collar_equations
    [T2Space P]
    (F₀ : PartialDiffeomorph (𝓡 3) I M.Carrier P ∞)
    (F₁ : PartialDiffeomorph (𝓡 3) I N.Carrier P ∞)
    (T : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.SphereCylinderModel I ((Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ) P ∞)
    (hF₀ : ∀ x : outerPunctured c, x.val.val ∈ F₀.source)
    (hF₁ : ∀ x : outerPunctured d, x.val.val ∈ F₁.source)
    (hTs : univ ×ˢ Icc (0 : ℝ) 1 ⊆ T.source)
    (hdisj : Disjoint (range (fun x : outerPunctured c => F₀ x.val.val))
      (range (fun x : outerPunctured d => F₁ x.val.val)))
    (hcross₀ : ∀ (q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × unitInterval) (x : outerPunctured c),
      T (q.1,q.2.val) = F₀ x.val.val → q.2 = 0 ∧ outerLeftBoundary c q.1 = x)
    (hcross₁ : ∀ (q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × unitInterval) (x : outerPunctured d),
      T (q.1,q.2.val) = F₁ x.val.val → q.2 = 1 ∧ outerRightBoundary d a q.1 = x)
    (hcover : range (fun q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × unitInterval => T (q.1,q.2.val)) ∪
      (range (fun x : outerPunctured c => F₀ x.val.val) ∪
        range (fun x : outerPunctured d => F₁ x.val.val)) = univ)
    (hzero : ∀ z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), (T : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ → P) =ᶠ[𝓝 (z,0)]
      (fun q => F₀ (c.chart ((5 / 4 - q.2 / 2) • q.1.val))))
    (hone : ∀ z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), (T : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ → P) =ᶠ[𝓝 (z,1)]
      (fun q => F₁ (d.chart ((3 / 4 + q.2 / 2) • (a.val q.1).val)))) :
    ∃ D : (smoothConnectedSum M N c d a).toConnectedClosedOrientedManifold.Carrier ≃ₘ⟮𝓡 3, I⟯ P,
      (∀ q, D (connectingCylinder c d a q) = T (q.1,q.2.val)) ∧
      (∀ x, D (outerLeft c d a x) = F₀ x.val.val) ∧
      (∀ x, D (outerRight c d a x) = F₁ x.val.val) ∧
      (∀ q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × unitInterval, D.symm (T (q.1,q.2.val)) = connectingCylinder c d a q) ∧
      (∀ x : outerPunctured c, D.symm (F₀ x.val.val) = outerLeft c d a x) ∧
      ∀ x : outerPunctured d, D.symm (F₁ x.val.val) = outerRight c d a x := by
  let f₀ : C(outerPunctured c, P) := ⟨fun x => F₀ x.val.val,
    continuousOn_univ.mp (F₀.contMDiffOn_toFun.continuousOn.comp
      (continuous_subtype_val.comp continuous_subtype_val).continuousOn (fun x _ => hF₀ x))⟩
  let f₁ : C(outerPunctured d, P) := ⟨fun x => F₁ x.val.val,
    continuousOn_univ.mp (F₁.contMDiffOn_toFun.continuousOn.comp
      (continuous_subtype_val.comp continuous_subtype_val).continuousOn (fun x _ => hF₁ x))⟩
  let t : C((Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × unitInterval, P) := ⟨fun q => T (q.1,q.2.val),
    continuousOn_univ.mp (T.contMDiffOn_toFun.continuousOn.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
      (fun q _ => hTs ⟨mem_univ _,q.2.property⟩))⟩
  let : CompactSpace (outerPunctured c) :=
    isCompact_iff_compactSpace.mp (isClosed_outerPunctured c).isCompact
  let : CompactSpace (outerPunctured d) :=
    isCompact_iff_compactSpace.mp (isClosed_outerPunctured d).isCompact
  have hf₀ : _root_.Topology.IsClosedEmbedding f₀ := f₀.continuous.isClosedEmbedding (by
    intro x y h
    exact Subtype.ext (Subtype.ext (F₀.injOn (hF₀ x) (hF₀ y) h)))
  have hf₁ : _root_.Topology.IsClosedEmbedding f₁ := f₁.continuous.isClosedEmbedding (by
    intro x y h
    exact Subtype.ext (Subtype.ext (F₁.injOn (hF₁ x) (hF₁ y) h)))
  have ht : _root_.Topology.IsClosedEmbedding t := t.continuous.isClosedEmbedding (by
    intro x y h
    have he := T.injOn (hTs ⟨mem_univ _,x.2.property⟩) (hTs ⟨mem_univ _,y.2.property⟩) h
    exact Prod.ext (congrArg (fun q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ => q.1) he) (Subtype.ext (congrArg (fun q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ => q.2) he)))
  have hz (z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) : t (z,0) = f₀ (outerLeftBoundary c z) := by
    have hh := (hzero z).eq_of_nhds
    change T (z,0) = F₀ (c.chart ((5 / 4 : ℝ) • z.val))
    simpa only [sub_zero,zero_div] using hh
  have ho (z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) : t (z,1) = f₁ (outerRightBoundary d a z) := by
    have hh := (hone z).eq_of_nhds
    convert hh using 1
    norm_num [t,f₁,outerRightBoundary,outerLeftBoundary,BallChart.radialMap]
  obtain ⟨H,hHT,hHL,hHR,_,_,_⟩ :=
    exists_homeomorph_of_outer_caps_cylinder_cover c d a f₀ f₁ t hf₀ hf₁ ht hdisj hz ho
      hcross₀ hcross₁ hcover
  have hloc : IsLocalDiffeomorph (𝓡 3) I ∞ H := by
    intro p
    have hmem : p ∈ range (outerLeft c d a) ∪ range (outerRight c d a) ∪
        range (connectingCylinder c d a) := by
      rw [outer_caps_connectingCylinder_cover]
      exact mem_univ _
    rcases hmem with (⟨x,rfl⟩ | ⟨x,rfl⟩) | ⟨q,rfl⟩
    · by_cases hx : x ∈ range (outerLeftBoundary c)
      · obtain ⟨z,rfl⟩ := hx
        have he := (connectingCylinder_eq_outerLeft_iff c d a (z,0) (outerLeftBoundary c z)).mpr ⟨rfl,rfl⟩
        rw [← he]
        exact isLocalDiffeomorphAt_cylinder_of_germs c d a H F₀ F₁ T hTs hHT hHL hHR hzero hone _
      · exact isLocalDiffeomorphAt_outerLeft_of_not_mem_boundary c d a H F₀ hHL x hx
          (F₀.isLocalDiffeomorphAt _ _ ∞ (hF₀ x))
    · by_cases hx : x ∈ range (outerRightBoundary d a)
      · obtain ⟨z,rfl⟩ := hx
        have he := (connectingCylinder_eq_outerRight_iff c d a (z,1) (outerRightBoundary d a z)).mpr ⟨rfl,rfl⟩
        rw [← he]
        exact isLocalDiffeomorphAt_cylinder_of_germs c d a H F₀ F₁ T hTs hHT hHL hHR hzero hone _
      · exact isLocalDiffeomorphAt_outerRight_of_not_mem_boundary c d a H F₁ hHR x hx
          (F₁.isLocalDiffeomorphAt _ _ ∞ (hF₁ x))
    · exact isLocalDiffeomorphAt_cylinder_of_germs c d a H F₀ F₁ T hTs hHT hHL hHR hzero hone q
  let D := hloc.diffeomorphOfBijective H.bijective
  refine ⟨D,hHT,hHL,hHR,?_,?_,?_⟩
  · intro q
    exact D.symm_apply_eq.mpr (hHT q).symm
  · intro x
    exact D.symm_apply_eq.mpr (hHL x).symm
  · intro x
    exact D.symm_apply_eq.mpr (hHR x).symm

private theorem exists_outerPunctured_of_not_mem_ball_image (x : M.Carrier)
    (hx : x ∉ c.chart '' ball (0 : (EuclideanSpace ℝ (Fin 3))) (5 / 4)) :
    ∃ y : outerPunctured c, y.val.val = x := by
  refine ⟨⟨⟨x, ?_⟩, hx⟩, rfl⟩
  exact fun h => hx ((image_mono (_root_.Metric.ball_subset_ball (by norm_num))) h)

private theorem exists_outer_caps_cylinder_germ_matching
    (F₀ : PartialDiffeomorph (𝓡 3) I M.Carrier P ∞)
    (F₁ : PartialDiffeomorph (𝓡 3) I N.Carrier P ∞)
    (T : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.SphereCylinderModel I ((Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ) P ∞)
    (hF₀ : ∀ x : outerPunctured c, x.val.val ∈ F₀.source)
    (hF₁ : ∀ x : outerPunctured d, x.val.val ∈ F₁.source)
    (hTs : univ ×ˢ Icc (0 : ℝ) 1 ⊆ T.source)
    (hzero : ∀ z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), T (z,0) = F₀ (outerLeftBoundary c z).val.val)
    (hone : ∀ z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), T (z,1) = F₁ (outerRightBoundary d a z).val.val)
    (hcross₀ : ∀ (q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × unitInterval) (x : outerPunctured c),
      T (q.1,q.2.val) = F₀ x.val.val → q.2 = 0 ∧ outerLeftBoundary c q.1 = x)
    (hcross₁ : ∀ (q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × unitInterval) (x : outerPunctured d),
      T (q.1,q.2.val) = F₁ x.val.val → q.2 = 1 ∧ outerRightBoundary d a q.1 = x) :
    ∃ G : ((Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ) ≃ₘ⟮DifferentialGeometry.Topology.Manifold.SphereCylinderModel, DifferentialGeometry.Topology.Manifold.SphereCylinderModel⟯ ((Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ),
      G '' (univ ×ˢ Icc (0 : ℝ) 1) = univ ×ˢ Icc (0 : ℝ) 1 ∧
      (∀ z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), G (z,0) = (z,0)) ∧ (∀ z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), G (z,1) = (z,1)) ∧
      (∀ z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), (fun q => T (G q)) =ᶠ[𝓝 (z,0)]
        (fun q => F₀ (c.chart ((5 / 4 - q.2 / 2) • q.1.val)))) ∧
      ∀ z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), (fun q => T (G q)) =ᶠ[𝓝 (z,1)]
        (fun q => F₁ (d.chart ((3 / 4 + q.2 / 2) • (a.val q.1).val))) := by
  have hF₀' : (c.chart '' ball (0 : (EuclideanSpace ℝ (Fin 3))) (5 / 4))ᶜ ⊆ F₀.source := by
    intro x hx
    obtain ⟨y, rfl⟩ := exists_outerPunctured_of_not_mem_ball_image c x hx
    exact hF₀ y
  have hF₁' : (d.chart '' ball (0 : (EuclideanSpace ℝ (Fin 3))) (5 / 4))ᶜ ⊆ F₁.source := by
    intro x hx
    obtain ⟨y, rfl⟩ := exists_outerPunctured_of_not_mem_ball_image d x hx
    exact hF₁ y
  obtain ⟨P₀,hP₀,hP₀eq,hP₀one,hP₀im⟩ :=
    BallChart.exists_outer_ball_complement_radial_collar c.toBallChart F₀ hF₀'
  obtain ⟨R₁,hR₁,hR₁eq,hR₁one,hR₁im⟩ :=
    BallChart.exists_outer_ball_complement_radial_collar d.toBallChart F₁ hF₁'
  let A := a.val.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)
  let P₁ := A.toPartialDiffeomorph.trans R₁
  have hP₁ : univ ×ˢ Icc (0 : ℝ) 1 ⊆ P₁.source := by
    intro q hq
    exact ⟨mem_univ _,hR₁ ⟨mem_univ _,hq.2⟩⟩
  have hP₁eq (q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ) :
      P₁ q = F₁ (d.chart ((7 / 4 - q.2 / 2) • (a.val q.1).val)) := by
    exact hR₁eq (A q)
  have hP₁one (z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) : P₁ (z,1) = F₁ (d.chart ((5 / 4 : ℝ) • (a.val z).val)) :=
    hR₁one (a.val z)
  have hzero' (z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) : T (z,0) = P₀ (z,1) := by
    rw [hP₀one]
    exact hzero z
  have hone' (z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) : T (z,1) = P₁ (z,1) := by
    rw [hP₁one]
    exact hone z
  have hmeet₀ : P₀ '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ T '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆
      P₀ '' (univ ×ˢ ({0} : Set ℝ)) ∪ P₀ '' (univ ×ˢ ({1} : Set ℝ)) := by
    intro y hy
    obtain ⟨x,hx,hxy⟩ := hP₀im hy.1
    obtain ⟨v,hv,rfl⟩ := exists_outerPunctured_of_not_mem_ball_image c x hx
    obtain ⟨q,hq,hqy⟩ := hy.2
    have hcross := hcross₀ (q.1,⟨q.2,hq.2⟩) v (hqy.trans hxy.symm)
    have hqt : q.2 = 0 := congrArg Subtype.val hcross.1
    apply Or.inr
    refine ⟨(q.1,1),⟨mem_univ _,rfl⟩,?_⟩
    rw [← hzero']
    have he : q = (q.1,0) := Prod.ext rfl hqt
    rw [← he]
    exact hqy
  have hmeet₁ : P₁ '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ T '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆
      P₁ '' (univ ×ˢ ({0} : Set ℝ)) ∪ P₁ '' (univ ×ˢ ({1} : Set ℝ)) := by
    intro y hy
    obtain ⟨p,hp,hpy⟩ := hy.1
    have hRmem : R₁ (A p) ∈ R₁ '' (univ ×ˢ Icc (0 : ℝ) 1) :=
      mem_image_of_mem R₁ ⟨mem_univ _,hp.2⟩
    obtain ⟨x,hx,hxR⟩ := hR₁im hRmem
    obtain ⟨v,hv,rfl⟩ := exists_outerPunctured_of_not_mem_ball_image d x hx
    obtain ⟨q,hq,hqy⟩ := hy.2
    have hxy : F₁ v.val.val = y := hxR.trans hpy
    have hcross := hcross₁ (q.1,⟨q.2,hq.2⟩) v (hqy.trans hxy.symm)
    have hqt : q.2 = 1 := congrArg Subtype.val hcross.1
    apply Or.inr
    refine ⟨(q.1,1),⟨mem_univ _,rfl⟩,?_⟩
    rw [← hone']
    have he : q = (q.1,1) := Prod.ext rfl hqt
    rw [← he]
    exact hqy
  obtain ⟨G,hGb,hG0,hG1,hGlo,hGhi⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_two_ended_slab_collar_matching
      P₀ P₁ T hP₀ hP₁ hTs hzero' hone' hmeet₀ hmeet₁
  refine ⟨G,hGb,hG0,hG1,?_,?_⟩
  · intro z
    filter_upwards [hGlo z] with q hq
    rw [hP₀eq] at hq
    change T (G q) = F₀ (c.chart ((7 / 4 - (1 + q.2) / 2) • q.1.val)) at hq
    rw [show (7 / 4 : ℝ) - (1 + q.2) / 2 = 5 / 4 - q.2 / 2 by ring] at hq
    exact hq
  · intro z
    filter_upwards [hGhi z] with q hq
    rw [hP₁eq] at hq
    change T (G q) = F₁ (d.chart ((7 / 4 - (2 - q.2) / 2) • (a.val q.1).val)) at hq
    rw [show (7 / 4 : ℝ) - (2 - q.2) / 2 = 3 / 4 + q.2 / 2 by ring] at hq
    exact hq

omit [TopologicalSpace P] in
private theorem cylinder_cross_reparametrization
    (G : ((Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ) ≃ₘ⟮DifferentialGeometry.Topology.Manifold.SphereCylinderModel, DifferentialGeometry.Topology.Manifold.SphereCylinderModel⟯ ((Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ))
    (hGb : G '' (univ ×ˢ Icc (0 : ℝ) 1) = univ ×ˢ Icc (0 : ℝ) 1)
    (hG0 : ∀ z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), G (z,0) = (z,0))
    (hG1 : ∀ z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), G (z,1) = (z,1))
    (T : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ → P)
    (f₀ : outerPunctured c → P) (f₁ : outerPunctured d → P)
    (hcross₀ : ∀ (q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × unitInterval) (x : outerPunctured c),
      T (q.1,q.2.val) = f₀ x → q.2 = 0 ∧ outerLeftBoundary c q.1 = x)
    (hcross₁ : ∀ (q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × unitInterval) (x : outerPunctured d),
      T (q.1,q.2.val) = f₁ x → q.2 = 1 ∧ outerRightBoundary d a q.1 = x) :
    (∀ (q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × unitInterval) (x : outerPunctured c),
      T (G (q.1,q.2.val)) = f₀ x → q.2 = 0 ∧ outerLeftBoundary c q.1 = x) ∧
    (∀ (q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × unitInterval) (x : outerPunctured d),
      T (G (q.1,q.2.val)) = f₁ x → q.2 = 1 ∧ outerRightBoundary d a q.1 = x) := by
  have hmem (q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × unitInterval) : G (q.1,q.2.val) ∈ univ ×ˢ Icc (0 : ℝ) 1 := by
    rw [← hGb]
    exact mem_image_of_mem G ⟨mem_univ _,q.2.property⟩
  constructor
  · intro q x h
    obtain ⟨ht,hx⟩ := hcross₀ ((G (q.1,q.2.val)).1,
      ⟨(G (q.1,q.2.val)).2,(hmem q).2⟩) x h
    have he : G (q.1,q.2.val) = G ((G (q.1,q.2.val)).1,0) := by
      rw [hG0]
      exact Prod.ext rfl (congrArg Subtype.val ht)
    have hg := G.injective he
    have hz : q.2 = 0 := Subtype.ext (congrArg Prod.snd hg)
    exact ⟨hz,(congrArg (outerLeftBoundary c) (congrArg Prod.fst hg)).trans hx⟩
  · intro q x h
    obtain ⟨ht,hx⟩ := hcross₁ ((G (q.1,q.2.val)).1,
      ⟨(G (q.1,q.2.val)).2,(hmem q).2⟩) x h
    have he : G (q.1,q.2.val) = G ((G (q.1,q.2.val)).1,1) := by
      rw [hG1]
      exact Prod.ext rfl (congrArg Subtype.val ht)
    have hg := G.injective he
    have hz : q.2 = 1 := Subtype.ext (congrArg Prod.snd hg)
    exact ⟨hz,(congrArg (outerRightBoundary d a) (congrArg Prod.fst hg)).trans hx⟩

omit [TopologicalSpace P] in
private theorem range_cylinder_reparametrization
    (G : ((Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ) ≃ₘ⟮DifferentialGeometry.Topology.Manifold.SphereCylinderModel, DifferentialGeometry.Topology.Manifold.SphereCylinderModel⟯ ((Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ))
    (hGb : G '' (univ ×ˢ Icc (0 : ℝ) 1) = univ ×ˢ Icc (0 : ℝ) 1)
    (T : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ → P) :
    range (fun q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × unitInterval => T (G (q.1,q.2.val))) =
      range (fun q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × unitInterval => T (q.1,q.2.val)) := by
  ext x
  constructor
  · rintro ⟨q,rfl⟩
    have hmem : G (q.1,q.2.val) ∈ univ ×ˢ Icc (0 : ℝ) 1 := by
      rw [← hGb]
      exact mem_image_of_mem G ⟨mem_univ _,q.2.property⟩
    exact ⟨((G (q.1,q.2.val)).1,⟨(G (q.1,q.2.val)).2,hmem.2⟩),rfl⟩
  · rintro ⟨q,rfl⟩
    have hmem : (q.1,q.2.val) ∈ G '' (univ ×ˢ Icc (0 : ℝ) 1) := by
      rw [hGb]
      exact ⟨mem_univ _,q.2.property⟩
    obtain ⟨r,hr,he⟩ := hmem
    exact ⟨(r.1,⟨r.2,hr.2⟩),congrArg T he⟩

private theorem exists_diffeomorph_of_reparametrized_cylinder
    [T2Space P]
    (F₀ : PartialDiffeomorph (𝓡 3) I M.Carrier P ∞)
    (F₁ : PartialDiffeomorph (𝓡 3) I N.Carrier P ∞)
    (T : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.SphereCylinderModel I ((Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ) P ∞)
    (hF₀ : ∀ x : outerPunctured c, x.val.val ∈ F₀.source)
    (hF₁ : ∀ x : outerPunctured d, x.val.val ∈ F₁.source)
    (hTs : univ ×ˢ Icc (0 : ℝ) 1 ⊆ T.source)
    (hdisj : Disjoint (range (fun x : outerPunctured c => F₀ x.val.val))
      (range (fun x : outerPunctured d => F₁ x.val.val)))
    (hcross₀ : ∀ (q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × unitInterval) (x : outerPunctured c),
      T (q.1,q.2.val) = F₀ x.val.val → q.2 = 0 ∧ outerLeftBoundary c q.1 = x)
    (hcross₁ : ∀ (q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × unitInterval) (x : outerPunctured d),
      T (q.1,q.2.val) = F₁ x.val.val → q.2 = 1 ∧ outerRightBoundary d a q.1 = x)
    (hcover : range (fun q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × unitInterval => T (q.1,q.2.val)) ∪
      (range (fun x : outerPunctured c => F₀ x.val.val) ∪
        range (fun x : outerPunctured d => F₁ x.val.val)) = univ)
    (G : ((Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ) ≃ₘ⟮DifferentialGeometry.Topology.Manifold.SphereCylinderModel, DifferentialGeometry.Topology.Manifold.SphereCylinderModel⟯ ((Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ))
    (hGb : G '' (univ ×ˢ Icc (0 : ℝ) 1) = univ ×ˢ Icc (0 : ℝ) 1)
    (hG0 : ∀ z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), G (z,0) = (z,0))
    (hG1 : ∀ z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), G (z,1) = (z,1))
    (hzero : ∀ z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), (fun q => T (G q)) =ᶠ[𝓝 (z,0)]
      (fun q => F₀ (c.chart ((5 / 4 - q.2 / 2) • q.1.val))))
    (hone : ∀ z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), (fun q => T (G q)) =ᶠ[𝓝 (z,1)]
      (fun q => F₁ (d.chart ((3 / 4 + q.2 / 2) • (a.val q.1).val)))) :
    ∃ D : (smoothConnectedSum M N c d a).toConnectedClosedOrientedManifold.Carrier ≃ₘ⟮𝓡 3, I⟯ P,
      (∀ q, D (connectingCylinder c d a q) = T (G (q.1,q.2.val))) ∧
      (∀ x, D (outerLeft c d a x) = F₀ x.val.val) ∧
      (∀ x, D (outerRight c d a x) = F₁ x.val.val) ∧
      (∀ q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × unitInterval, D.symm (T (G (q.1,q.2.val))) = connectingCylinder c d a q) ∧
      (∀ x : outerPunctured c, D.symm (F₀ x.val.val) = outerLeft c d a x) ∧
      ∀ x : outerPunctured d, D.symm (F₁ x.val.val) = outerRight c d a x := by
  let t := G.toPartialDiffeomorph.trans T
  have ht : univ ×ˢ Icc (0 : ℝ) 1 ⊆ t.source := by
    intro q hq
    refine ⟨mem_univ _,hTs ?_⟩
    change G q ∈ univ ×ˢ Icc (0 : ℝ) 1
    rw [← hGb]
    exact mem_image_of_mem G hq
  obtain ⟨hc₀,hc₁⟩ := cylinder_cross_reparametrization c d a G hGb hG0 hG1 T
    (fun x : outerPunctured c => F₀ x.val.val) (fun x : outerPunctured d => F₁ x.val.val)
    hcross₀ hcross₁
  have hcov : range (fun q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × unitInterval => t (q.1,q.2.val)) ∪
      (range (fun x : outerPunctured c => F₀ x.val.val) ∪
        range (fun x : outerPunctured d => F₁ x.val.val)) = univ := by
    change range (fun q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × unitInterval => T (G (q.1,q.2.val))) ∪ _ = _
    rw [range_cylinder_reparametrization G hGb T,hcover]
  exact exists_diffeomorph_of_outer_caps_cylinder_collar_equations c d a F₀ F₁ t hF₀ hF₁ ht
    hdisj hc₀ hc₁ hcov hzero hone

theorem exists_diffeomorph_of_outer_caps_cylinder_cover
    [T2Space P]
    (F₀ : PartialDiffeomorph (𝓡 3) I M.Carrier P ∞)
    (F₁ : PartialDiffeomorph (𝓡 3) I N.Carrier P ∞)
    (T : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.SphereCylinderModel I ((Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ) P ∞)
    (hF₀ : ∀ x : outerPunctured c, x.val.val ∈ F₀.source)
    (hF₁ : ∀ x : outerPunctured d, x.val.val ∈ F₁.source)
    (hTs : univ ×ˢ Icc (0 : ℝ) 1 ⊆ T.source)
    (hdisj : Disjoint (range (fun x : outerPunctured c => F₀ x.val.val))
      (range (fun x : outerPunctured d => F₁ x.val.val)))
    (hcross₀ : ∀ (q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × unitInterval) (x : outerPunctured c),
      T (q.1,q.2.val) = F₀ x.val.val → q.2 = 0 ∧ outerLeftBoundary c q.1 = x)
    (hcross₁ : ∀ (q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × unitInterval) (x : outerPunctured d),
      T (q.1,q.2.val) = F₁ x.val.val → q.2 = 1 ∧ outerRightBoundary d a q.1 = x)
    (hcover : range (fun q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × unitInterval => T (q.1,q.2.val)) ∪
      (range (fun x : outerPunctured c => F₀ x.val.val) ∪
        range (fun x : outerPunctured d => F₁ x.val.val)) = univ)
    (hzero : ∀ z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), T (z,0) = F₀ (outerLeftBoundary c z).val.val)
    (hone : ∀ z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), T (z,1) = F₁ (outerRightBoundary d a z).val.val) :
    ∃ G : ((Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ) ≃ₘ⟮DifferentialGeometry.Topology.Manifold.SphereCylinderModel, DifferentialGeometry.Topology.Manifold.SphereCylinderModel⟯ ((Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ),
      G '' (univ ×ˢ Icc (0 : ℝ) 1) = univ ×ˢ Icc (0 : ℝ) 1 ∧
      (∀ z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), G (z,0) = (z,0)) ∧ (∀ z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), G (z,1) = (z,1)) ∧
    ∃ D : (smoothConnectedSum M N c d a).toConnectedClosedOrientedManifold.Carrier ≃ₘ⟮𝓡 3, I⟯ P,
      (∀ q, D (connectingCylinder c d a q) = T (G (q.1,q.2.val))) ∧
      (∀ x, D (outerLeft c d a x) = F₀ x.val.val) ∧
      (∀ x, D (outerRight c d a x) = F₁ x.val.val) ∧
      (∀ q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × unitInterval, D.symm (T (G (q.1,q.2.val))) = connectingCylinder c d a q) ∧
      (∀ x : outerPunctured c, D.symm (F₀ x.val.val) = outerLeft c d a x) ∧
      ∀ x : outerPunctured d, D.symm (F₁ x.val.val) = outerRight c d a x := by
  obtain ⟨G,hGb,hG0,hG1,hGlo,hGhi⟩ :=
    exists_outer_caps_cylinder_germ_matching c d a F₀ F₁ T hF₀ hF₁ hTs hzero hone hcross₀ hcross₁
  exact ⟨G,hGb,hG0,hG1,
    exists_diffeomorph_of_reparametrized_cylinder c d a F₀ F₁ T hF₀ hF₁ hTs
      hdisj hcross₀ hcross₁ hcover G hGb hG0 hG1 hGlo hGhi⟩

end DifferentialGeometry.Topology.ConnectedSumQuotient
