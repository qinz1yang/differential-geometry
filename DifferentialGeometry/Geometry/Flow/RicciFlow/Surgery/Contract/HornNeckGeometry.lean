module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.HornCylinderEscape
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.HornNeckCoordinates
public import DifferentialGeometry.Topology.SphereSeparation.ComplementPair
public import DifferentialGeometry.Topology.Order.IntermediateValue
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.HornComponents
public import DifferentialGeometry.Geometry.Neck.NormalizedSpatial
public import DifferentialGeometry.Geometry.Neck.OpenImageCompactSide
public import DifferentialGeometry.Topology.SphereSeparation.BicollarComponents
public import DifferentialGeometry.Topology.SphereSeparation.BicollarLineReparametrization
public import DifferentialGeometry.Topology.SphereSeparation.ProductEnds
public import DifferentialGeometry.Topology.Covering.CylindricalModel
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.TerminalCutRetention
public import DifferentialGeometry.Geometry.Neck.CutCore
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.NeckTubeIndexBridge
public import DifferentialGeometry.Geometry.Neck.Orientation
public import DifferentialGeometry.Topology.Embedding.Diffeomorph
public import DifferentialGeometry.Topology.Manifold.HalfCylinderReparametrization
public import Mathlib.Topology.Order.IntermediateValue
public import DifferentialGeometry.Geometry.Neck.RecenteringBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoffRemainingFields
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CylinderCoOrientationReduction
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorphTrans
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.Terminal

@[expose] public section

section HornDistanceLevelSource

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.TerminalCorePresentation

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Topology.SphereSeparation

universe u
variable {D : OneStepIncoming.{u}} {eps Lambda : ℝ} (P : TerminalCorePresentation D eps Lambda)

theorem exists_outer_horn_point_at_distance_in_side
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c)
    (U : Set positiveHornDomain) (hU : IsPreconnected U)
    (y : Sphere 2) {s : ℝ} (hs : 0 < s)
    (hcenter : (⟨(y, s), mem_univ _, hs⟩ : positiveHornDomain) ∈ closure U)
    {A : ℝ} (hA : 0 < A)
    (hcompact : IsCompact (riemannianClosedBallOf D.terminal.metric (P.horn c e (y, s)) A))
    (T : ℝ) (htail : ∀ z : positiveHornDomain, T < z.val.2 → z ∈ U) :
    ∃ z ∈ U, riemannianEDistOf D.terminal.metric (P.horn c e (y, s))
      (P.positiveHornMap c e z) = ENNReal.ofReal A := by
  obtain ⟨t, ht, hT, hfar, _⟩ := P.exists_horn_point_distance_gt_of_isCompact_closedBall
    c e y hs.le A (max T 0) hcompact
  have htpos : 0 < t := (le_max_right T 0).trans_lt hT
  let b : positiveHornDomain := ⟨(y, t), mem_univ _, htpos⟩
  have hb : b ∈ U := htail b ((le_max_left T 0).trans_lt hT)
  have hcont : ContinuousOn (fun z : positiveHornDomain =>
      riemannianEDistOf D.terminal.metric (P.horn c e (y, s))
        (P.positiveHornMap c e z)) (closure U) :=
    ((continuous_riemannianEDist D.terminal.metric
      (P.horn c e (y, s))).comp
        (P.positiveHornMap_local c e).contMDiff.continuous).continuousOn
  have hnear : riemannianEDistOf D.terminal.metric (P.horn c e (y, s))
      (P.positiveHornMap c e ⟨(y, s), mem_univ _, hs⟩) < ENNReal.ofReal A := by
    change riemannianEDistOf D.terminal.metric (P.horn c e (y, s))
      (P.horn c e (y, s)) < ENNReal.ofReal A
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hA
  obtain ⟨z, hz, hdist⟩ :=
    IsPreconnected.exists_eq_of_mem_closure hU hcont hcenter hb hnear hfar.le
  exact ⟨z, hz, hdist⟩

theorem exists_inner_horn_point_at_distance_in_side
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c)
    (U : Set positiveHornDomain) (hU : IsPreconnected U)
    (y : Sphere 2) {s : ℝ} (hs : 0 < s)
    (hcenter : (⟨(y, s), mem_univ _, hs⟩ : positiveHornDomain) ∈ closure U)
    {A T : ℝ} (hA : 0 < A) (hT : 0 < T)
    (hbase : ENNReal.ofReal A < riemannianEDistOf D.terminal.metric
      (P.horn c e (y, s)) (P.horn c e (y, 0)))
    (hside : ∀ z : positiveHornDomain, z.val.2 < T → z ∈ U) :
    ∃ z ∈ U, riemannianEDistOf D.terminal.metric (P.horn c e (y, s))
      (P.positiveHornMap c e z) = ENNReal.ofReal A := by
  have hdist : Continuous (fun z => riemannianEDistOf D.terminal.metric
      (P.horn c e (y, s)) z) := continuous_riemannianEDist D.terminal.metric _
  have hhorn : ContinuousWithinAt (fun t : ℝ => P.horn c e (y, t)) (Ici 0) 0 :=
    ((P.horn_smooth c e).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => ⟨mem_univ _, ht⟩)) 0 (by simp)
  have hfar : {t : ℝ | ENNReal.ofReal A < riemannianEDistOf D.terminal.metric
      (P.horn c e (y, s)) (P.horn c e (y, t))} ∈ 𝓝[Ici 0] 0 :=
    (hdist.continuousAt.comp_continuousWithinAt hhorn)
      (isOpen_Ioi.mem_nhds hbase)
  have hfarPos : {t : ℝ | ENNReal.ofReal A < riemannianEDistOf D.terminal.metric
      (P.horn c e (y, s)) (P.horn c e (y, t))} ∈ 𝓝[>] (0 : ℝ) :=
    nhdsWithin_mono _ Ioi_subset_Ici_self hfar
  have hfarEvent : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal A < riemannianEDistOf D.terminal.metric
        (P.horn c e (y, s)) (P.horn c e (y, t)) := hfarPos
  have hpositive : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hbelow : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < T :=
    nhdsWithin_le_nhds (Iio_mem_nhds hT)
  obtain ⟨t, hfarT, htpos, htT⟩ := (hfarEvent.and (hpositive.and hbelow)).exists
  let b : positiveHornDomain := ⟨(y, t), mem_univ _, htpos⟩
  have hb : b ∈ U := hside b htT
  have hcont : ContinuousOn (fun z : positiveHornDomain =>
      riemannianEDistOf D.terminal.metric (P.horn c e (y, s))
        (P.positiveHornMap c e z)) (closure U) :=
    (hdist.comp (P.positiveHornMap_local c e).contMDiff.continuous).continuousOn
  have hnear : riemannianEDistOf D.terminal.metric (P.horn c e (y, s))
      (P.positiveHornMap c e ⟨(y, s), mem_univ _, hs⟩) < ENNReal.ofReal A := by
    change riemannianEDistOf D.terminal.metric (P.horn c e (y, s))
      (P.horn c e (y, s)) < ENNReal.ofReal A
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hA
  obtain ⟨z, hz, hlevel⟩ :=
    IsPreconnected.exists_eq_of_mem_closure hU hcont hcenter hb hnear hfarT.le
  exact ⟨z, hz, hlevel⟩

theorem exists_horn_side_points_at_distance
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c)
    {S : Set positiveHornDomain} (d : ComplementPair S)
    (hleft : S ⊆ closure d.left) (hright : S ⊆ closure d.right)
    (y : Sphere 2) {s : ℝ} (hs : 0 < s)
    (hcenter : (⟨(y, s), mem_univ _, hs⟩ : positiveHornDomain) ∈ S)
    {A Tlo Thi : ℝ} (hA : 0 < A) (hTlo : 0 < Tlo)
    (hcompact : IsCompact (riemannianClosedBallOf D.terminal.metric (P.horn c e (y, s)) A))
    (hbase : ENNReal.ofReal A < riemannianEDistOf D.terminal.metric
      (P.horn c e (y, s)) (P.horn c e (y, 0)))
    (hlow : ∀ z : positiveHornDomain, z.val.2 < Tlo → z ∈ d.left)
    (hhigh : ∀ z : positiveHornDomain, Thi < z.val.2 → z ∈ d.right) :
    ∃ a b : positiveHornDomain, a ∈ d.left ∧ b ∈ d.right ∧
      riemannianEDistOf D.terminal.metric (P.horn c e (y, s))
        (P.positiveHornMap c e a) = ENNReal.ofReal A ∧
      riemannianEDistOf D.terminal.metric (P.horn c e (y, s))
        (P.positiveHornMap c e b) = ENNReal.ofReal A := by
  obtain ⟨a, ha, hdistA⟩ := P.exists_inner_horn_point_at_distance_in_side c e d.left
    d.isConnected_left.isPreconnected y hs (hleft hcenter) hA hTlo hbase hlow
  obtain ⟨b, hb, hdistB⟩ := P.exists_outer_horn_point_at_distance_in_side c e d.right
    d.isConnected_right.isPreconnected y hs (hright hcenter) hA hcompact Thi hhigh
  exact ⟨a, b, ha, hb, hdistA, hdistB⟩

theorem exists_horn_side_points_at_scaled_distance
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c)
    {S : Set positiveHornDomain} (d : ComplementPair S)
    (hleft : S ⊆ closure d.left) (hright : S ⊆ closure d.right)
    (y : Sphere 2) {s : ℝ} (hs : 0 < s)
    (hcenter : (⟨(y, s), mem_univ _, hs⟩ : positiveHornDomain) ∈ S)
    (Q : ℝ) (hQ : 0 < Q) {A Tlo Thi : ℝ} (hA : 0 < A) (hTlo : 0 < Tlo)
    (hcompact : IsCompact (riemannianClosedBallOf (scaleMetric Q hQ D.terminal.metric)
      (P.horn c e (y, s)) A))
    (hbase : ENNReal.ofReal A < riemannianEDistOf (scaleMetric Q hQ D.terminal.metric)
      (P.horn c e (y, s)) (P.horn c e (y, 0)))
    (hlow : ∀ z : positiveHornDomain, z.val.2 < Tlo → z ∈ d.left)
    (hhigh : ∀ z : positiveHornDomain, Thi < z.val.2 → z ∈ d.right) :
    ∃ a b : positiveHornDomain, a ∈ d.left ∧ b ∈ d.right ∧
      riemannianEDistOf (scaleMetric Q hQ D.terminal.metric) (P.horn c e (y, s))
        (P.positiveHornMap c e a) = ENNReal.ofReal A ∧
      riemannianEDistOf (scaleMetric Q hQ D.terminal.metric) (P.horn c e (y, s))
        (P.positiveHornMap c e b) = ENNReal.ofReal A := by
  have hsqrt : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hmul : Real.sqrt Q * (A / Real.sqrt Q) = A := mul_div_cancel₀ _ hsqrt.ne'
  have hball : riemannianClosedBallOf (scaleMetric Q hQ D.terminal.metric)
      (P.horn c e (y, s)) A =
      riemannianClosedBallOf D.terminal.metric (P.horn c e (y, s)) (A / Real.sqrt Q) := by
    simpa only [hmul] using
      riemannianClosedBallOf_scaleMetric Q hQ D.terminal.metric (P.horn c e (y, s))
        (A / Real.sqrt Q)
  have hbasePhysical : ENNReal.ofReal (A / Real.sqrt Q) < riemannianEDistOf D.terminal.metric
      (P.horn c e (y, s)) (P.horn c e (y, 0)) := by
    have hzero : ENNReal.ofReal (Real.sqrt Q) ≠ 0 := (ENNReal.ofReal_pos.mpr hsqrt).ne'
    apply (ENNReal.mul_lt_mul_iff_right hzero ENNReal.ofReal_ne_top).mp
    rw [← ENNReal.ofReal_mul hsqrt.le, hmul, ← edistOf_scale]
    exact hbase
  obtain ⟨a, b, ha, hb, hdistA, hdistB⟩ := P.exists_horn_side_points_at_distance
    c e d hleft hright y hs hcenter (div_pos hA hsqrt) hTlo (hball ▸ hcompact)
      hbasePhysical hlow hhigh
  refine ⟨a, b, ha, hb, ?_, ?_⟩
  · rw [edistOf_scale, hdistA, ← ENNReal.ofReal_mul hsqrt.le, hmul]
  · rw [edistOf_scale, hdistB, ← ENNReal.ofReal_mul hsqrt.le, hmul]

end DifferentialGeometry.RicciFlow.Surgery.Topology.TerminalCorePresentation

end
end HornDistanceLevelSource

section HornNeckEssentialitySource

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Topology.SphereSeparation

universe u

private theorem positiveHornMap_range
    {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ)
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c) :
    range (P.positiveHornMap c e) = P.horn c e '' (univ ×ˢ Ioi (0:ℝ)) := by
  ext x
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨q.val,q.property,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨⟨q,hq⟩,rfl⟩

theorem exists_horn_normalized_neck_compact_side_exclusion_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ),
        ε ≤ eta → ∀ (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c)
          {δ : ℝ} {k : ℕ} (N : NormalizedNeck D.terminal.metric δ k),
          δ ≤ ε → ⌈ε⁻¹⌉₊ ≤ k →
          ∀ S : Set positiveHornDomain,
            P.positiveHornMap c e '' S = range (fun q : Sphere 2 => N.chart ⟨(q,0),by
              have hp := inv_pos.mpr N.delta_pos
              constructor <;> linarith⟩) →
            ¬ Nonempty (SphereSides S) := by
  obtain ⟨eta,heta,hexclude⟩ := Geometry.Neck.exists_spatial_neck_open_image_side_exclusion_tolerance
  refine ⟨min eta (1/12),lt_min heta (by norm_num),?_⟩
  intro D ε Λ P hε c e δ k N hδ hk S hS
  have hsmall : ε < 1/11 := lt_of_le_of_lt (hε.trans (min_le_right _ _)) (by norm_num)
  obtain ⟨nk,_,hmap⟩ := N.exists_spatialNeck hδ hsmall hk
  have hzero (q : Sphere 2) : (q,(0:ℝ)) ∈ neckBuffer δ := by
    have hp := inv_pos.mpr N.delta_pos
    constructor <;> linarith
  have hcenters : range (fun q : Sphere 2 => nk.map (q,0)) =
      range (fun q : Sphere 2 => N.chart ⟨(q,0),hzero q⟩) := by
    congr 1
    funext q
    exact hmap ⟨(q,0),hzero q⟩
  let : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
      (0 : ThreeSpace) (by norm_num : (0 : ℝ) ≤ 1))
  let : ConnectedSpace positiveHornDomain :=
    Subtype.connectedSpace (isConnected_univ.prod isConnected_Ioi)
  have hf : _root_.Topology.IsOpenEmbedding (P.positiveHornMap c e) :=
    .of_continuous_injective_isOpenMap (P.horn_interior_embedding c e).contMDiff.continuous
      (P.horn_interior_embedding c e).isEmbedding.injective (P.positiveHornMap_local c e).isOpenMap
  have hall : ∀ x ∈ range (P.positiveHornMap c e), Nonempty (Geometry.Neck.SpatialNeck D.terminal.metric ε x) := by
    intro x hx
    have hxpos : x ∈ P.horn c e '' (univ ×ˢ Ioi (0:ℝ)) := positiveHornMap_range P c e ▸ hx
    have hin : x ∈ interior (range (fun q : HalfNeckCylinder => P.horn c e q.val)) := by
      apply (P.isOpen_positive_horn c e).subset_interior_iff.mpr ?_ hxpos
      rintro y ⟨q,hq,rfl⟩
      exact ⟨⟨q,hq.2.le⟩,rfl⟩
    obtain ⟨δ',k',N',hc,hδ',hk'⟩ := P.horn_spatial_neck c e x hin
    obtain ⟨nx,_,_⟩ := N'.exists_spatialNeck hδ' hsmall
      ((Nat.ceil_le_floor_add_one ε⁻¹).trans hk')
    exact hc ▸ ⟨nx⟩
  have hpc : N.center ∈ range (P.positiveHornMap c e) := by
    apply image_subset_range (P.positiveHornMap c e) S
    rw [hS,← hcenters]
    exact ⟨nk.center,nk.center_eq⟩
  have hrange := (isConnected_range hf.continuous).isPreconnected.subset_connectedComponent hpc
  have hnc : ¬ IsCompact (connectedComponent N.center) := by
    intro hc
    apply P.not_isCompact_closure_positive_horn c e
    rw [← positiveHornMap_range P c e]
    exact hc.of_isClosed_subset isClosed_closure (closure_minimal hrange isClosed_connectedComponent)
  exact hexclude ε (hε.trans (min_le_left _ _)) positiveHornDomain D.slab.terminalRegularOpen
    D.terminal.metric N.center nk (P.positiveHornMap c e) hf hall hnc S (hS.trans hcenters.symm)

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Topology.SphereSeparation
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

private def hornLineHomeomorph : NeckCylinder ≃ₜ positiveHornDomain where
  toFun q := ⟨(q.1,Real.exp q.2),mem_univ _,Real.exp_pos _⟩
  invFun q := (q.val.1,Real.log q.val.2)
  left_inv q := by simp only [Real.log_exp]
  right_inv q := by apply Subtype.ext; simp only [Real.exp_log q.property.2]
  continuous_toFun := (continuous_fst.prodMk (Real.continuous_exp.comp continuous_snd)).subtype_mk _
  continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).log (fun q => ne_of_gt q.property.2))

private def neckLineHomeomorph (δ : ℝ) (hδ : 0 < δ) : NeckCylinder ≃ₜ neckCentralOpen δ :=
  (bicollarLineHomeomorph δ⁻¹ (inv_pos.mpr hδ)).trans
    (Homeomorph.setCongr (by ext q; simp only [neckCentralOpen,
      TopologicalSpace.Opens.coe_mk, mem_prod, mem_univ, true_and, mem_Ioo]; rfl))

private theorem neckLineHomeomorph_center (δ : ℝ) (hδ : 0 < δ) (q : Sphere 2) :
    (neckLineHomeomorph δ hδ (q,0)).val = (q,0) :=
  bicollarLineHomeomorph_center δ⁻¹ (inv_pos.mpr hδ) q

universe u

theorem exists_horn_neck_end_separation_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ),
        ε ≤ eta → ∀ (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c)
          {δ : ℝ} {k : ℕ} (N : NormalizedNeck D.terminal.metric δ k),
          δ ≤ ε → ⌈ε⁻¹⌉₊ ≤ k →
          ∀ Θ : neckCentralOpen δ → positiveHornDomain,
            IsSmoothEmbedding NeckCylinderModel NeckCylinderModel ∞ Θ →
            (∀ z, P.horn c e (Θ z).val =
              N.chart (TopologicalSpace.Opens.inclusion (neckCentralOpen_le_buffer δ) z)) →
            ∃ (p : ComplementPair (range (fun q : Sphere 2 => Θ ⟨(q,0),mem_univ _,
                neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),inv_pos.mpr N.delta_pos⟩)))
              (R : ℝ), 0 < R ∧
              (frontier p.left = range (fun q : Sphere 2 => Θ ⟨(q,0),mem_univ _,
                neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),inv_pos.mpr N.delta_pos⟩)) ∧
              (frontier p.right = range (fun q : Sphere 2 => Θ ⟨(q,0),mem_univ _,
                neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),inv_pos.mpr N.delta_pos⟩)) ∧
              (closure p.left = p.left ∪ range (fun q : Sphere 2 => Θ ⟨(q,0),mem_univ _,
                neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),inv_pos.mpr N.delta_pos⟩)) ∧
              (closure p.right = p.right ∪ range (fun q : Sphere 2 => Θ ⟨(q,0),mem_univ _,
                neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),inv_pos.mpr N.delta_pos⟩)) ∧
              IsCompact (closure ((Subtype.val : positiveHornDomain → NeckCylinder) '' p.left)) ∧
              (∀ a : ℝ, 0 < a → IsCompact
                (closure p.left ∩ {q : positiveHornDomain | a ≤ q.val.2})) ∧
              (∀ q : positiveHornDomain, q.val.2 < Real.exp (-R) → q ∈ p.left) ∧
              (∀ q : positiveHornDomain, Real.exp R < q.val.2 → q ∈ p.right) ∧
              (∀ q : Sphere 2, Real.exp (-R) <
                (Θ ⟨(q,0),mem_univ _,neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),
                  inv_pos.mpr N.delta_pos⟩).val.2 ∧
                (Θ ⟨(q,0),mem_univ _,neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),
                  inv_pos.mpr N.delta_pos⟩).val.2 < Real.exp R) := by
  obtain ⟨eta,heta,hexclude⟩ := exists_horn_normalized_neck_compact_side_exclusion_tolerance
  refine ⟨eta,heta,?_⟩
  intro D ε Λ P hε c e δ k N hδ hk Θ hΘ hmap
  let H := hornLineHomeomorph
  let B := neckLineHomeomorph δ N.delta_pos
  let φ : NeckCylinder → NeckCylinder := H.symm ∘ Θ ∘ B
  have hΘopen : _root_.Topology.IsOpenEmbedding Θ :=
    ⟨hΘ.isEmbedding, Manifold.isOpen_range_of_isSmoothEmbedding (by rfl) hΘ⟩
  have hφ : _root_.Topology.IsOpenEmbedding φ :=
    H.symm.isOpenEmbedding.comp (hΘopen.comp B.isOpenEmbedding)
  let : SimplyConnectedSpace NeckCylinder := DifferentialGeometry.Topology.simplyConnectedSpace_sphereTwo_prod_real
  let : LocallyPathConnectedSpace (Sphere 2) := ChartedSpace.locallyPathConnectedSpace
    (EuclideanSpace ℝ (Fin 2)) (Sphere 2)
  let : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
      (0 : ThreeSpace) (by norm_num : (0 : ℝ) ≤ 1))
  obtain ⟨L,U,hL,hU,hLop,hUop,hLU,hcover,_,_,hLcl,hUcl,_,_,_⟩ :=
    bicollar_complement_components φ hφ
  let T := range (fun q : Sphere 2 => φ (q,0))
  let p : ComplementPair T := ⟨L,U,hLop,hUop,hL,hU,hLU,hcover⟩
  have hTc : IsCompact T := isCompact_range (hφ.continuous.comp (continuous_id.prodMk continuous_const))
  have hTL : T ⊆ closure p.left := by rw [show p.left = L from rfl,hLcl]; exact subset_union_right
  have hTU : T ⊆ closure p.right := by rw [show p.right = U from rfl,hUcl]; exact subset_union_right
  let S := range (fun q : Sphere 2 => Θ ⟨(q,0),mem_univ _,
    neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),inv_pos.mpr N.delta_pos⟩)
  have hHT : H '' T = S := by
    rw [← range_comp]
    congr 1
    funext q
    change H (H.symm (Θ (B (q,0)))) = _
    rw [H.apply_symm_apply]
    congr 1
    apply Subtype.ext
    exact neckLineHomeomorph_center δ N.delta_pos q
  have hS : P.positiveHornMap c e '' S = range (fun q : Sphere 2 => N.chart ⟨(q,0),by
      have hp := inv_pos.mpr N.delta_pos
      constructor <;> linarith⟩) := by
    rw [← range_comp]
    congr 1
    funext q
    exact hmap ⟨(q,0),mem_univ _,neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),inv_pos.mpr N.delta_pos⟩
  have hnot : ¬ Nonempty (SphereSides T) := by
    rintro ⟨d⟩
    exact hexclude P hε c e N hδ hk S hS ⟨hHT ▸ d.image H⟩
  obtain ⟨R,hR,hband,htails⟩ := (p.compact_side_or_separates_product_ends hTc hTL hTU).resolve_left hnot
  have orient : ∃ p' : ComplementPair T,
      (univ ×ˢ Iio (-R) ⊆ p'.left ∧ univ ×ˢ Ioi R ⊆ p'.right) ∧
        T ⊆ closure p'.left ∧ T ⊆ closure p'.right := by
    rcases htails with h | h
    · exact ⟨p,h,hTL,hTU⟩
    · exact ⟨p.swap,h,hTU,hTL⟩
  obtain ⟨p',⟨hlo,hhi⟩,hTleft,hTright⟩ := orient
  let d : ComplementPair S := {
    left := H '' p'.left
    right := H '' p'.right
    isOpen_left := H.isOpenMap _ p'.isOpen_left
    isOpen_right := H.isOpenMap _ p'.isOpen_right
    isConnected_left := H.isConnected_image.mpr p'.isConnected_left
    isConnected_right := H.isConnected_image.mpr p'.isConnected_right
    disjoint := Set.disjoint_image_of_injective H.injective p'.disjoint
    union_eq_compl := by rw [← image_union,p'.union_eq_compl,H.image_compl,hHT] }
  have hSl : S ⊆ closure d.left := by
    change S ⊆ closure (H '' p'.left)
    rw [← hHT,← H.image_closure]
    exact image_mono hTleft
  have hSr : S ⊆ closure d.right := by
    change S ⊆ closure (H '' p'.right)
    rw [← hHT,← H.image_closure]
    exact image_mono hTright
  have hlo' : ∀ q : positiveHornDomain, q.val.2 < Real.exp (-R) → q ∈ d.left := by
    intro q hq
    refine ⟨H.symm q,hlo ⟨mem_univ _,?_⟩,H.apply_symm_apply q⟩
    change Real.log q.val.2 < -R
    rw [← Real.exp_lt_exp,Real.exp_log q.property.2]
    exact hq
  have hhi' : ∀ q : positiveHornDomain, Real.exp R < q.val.2 → q ∈ d.right := by
    intro q hq
    refine ⟨H.symm q,hhi ⟨mem_univ _,?_⟩,H.apply_symm_apply q⟩
    change R < Real.log q.val.2
    rw [← Real.exp_lt_exp,Real.exp_log q.property.2]
    exact hq
  have hfullcompact : IsCompact (closure ((Subtype.val : positiveHornDomain → NeckCylinder) '' d.left)) := by
    have hbound : (Subtype.val : positiveHornDomain → NeckCylinder) '' d.left ⊆
        univ ×ˢ Icc (0:ℝ) (Real.exp R) := by
      rintro q ⟨z,hz,rfl⟩
      refine ⟨mem_univ _,z.property.2.le,?_⟩
      by_contra hn
      exact d.disjoint.le_bot ⟨hz,hhi' z (lt_of_not_ge hn)⟩
    exact (isCompact_univ.prod isCompact_Icc).of_isClosed_subset isClosed_closure
      (closure_minimal hbound (isClosed_univ.prod isClosed_Icc))
  have hcompact : ∀ a : ℝ, 0 < a → IsCompact
      (closure d.left ∩ {q : positiveHornDomain | a ≤ q.val.2}) := by
    intro a ha
    have hbound : closure d.left ∩ {q : positiveHornDomain | a ≤ q.val.2} ⊆
        H '' (univ ×ˢ Icc (Real.log a) R) := by
      intro q hq
      refine ⟨H.symm q,⟨mem_univ _,?_,?_⟩,H.apply_symm_apply q⟩
      · change Real.log a ≤ Real.log q.val.2
        exact Real.log_le_log ha hq.2
      · change Real.log q.val.2 ≤ R
        by_contra hn
        have hqr : Real.exp R < q.val.2 := by
          simpa only [Real.exp_log q.property.2] using Real.exp_lt_exp.mpr (lt_of_not_ge hn)
        exact (d.disjoint.closure_left d.isOpen_right).le_bot ⟨hq.1,hhi' q hqr⟩
    exact ((isCompact_univ.prod isCompact_Icc).image H.continuous).of_isClosed_subset
      (isClosed_closure.inter (isClosed_le continuous_const continuous_subtype_val.snd)) hbound
  refine ⟨d,R,hR,d.frontier_left_eq hSl,d.frontier_right_eq hSr,
    d.closure_left_eq hSl,d.closure_right_eq hSr,hfullcompact,hcompact,hlo',hhi',?_⟩
  · intro q
    have h := (hband ⟨q,rfl⟩).2
    have heq : φ (q,0) = H.symm (Θ ⟨(q,0),mem_univ _,
        neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),inv_pos.mpr N.delta_pos⟩) := by
      change H.symm (Θ (B (q,0))) = _
      congr 2
      apply Subtype.ext
      exact neckLineHomeomorph_center δ N.delta_pos q
    change -R < (φ (q,0)).2 ∧ (φ (q,0)).2 < R at h
    rw [heq] at h
    change -R < Real.log _ ∧ Real.log _ < R at h
    constructor
    · simpa only [Real.exp_log (Θ _).property.2] using Real.exp_lt_exp.mpr h.1
    · simpa only [Real.exp_log (Θ _).property.2] using Real.exp_lt_exp.mpr h.2

theorem exists_deep_horn_neck_end_separation_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ),
        ε ≤ eta → ∀ (c : ConnectedComponents D.slab.terminalRegularOpen) (_ : c ∈ P.component)
          (e : P.hornIndex c) (r : ℝ),
          ∃ Q : ℝ, 0 < Q ∧ ∀ {δ : ℝ} {k : ℕ} (N : NormalizedNeck D.terminal.metric δ k),
            δ ≤ ε → ⌊ε⁻¹⌋₊ + 1 ≤ k → N.center ∈ TerminalCorePresentation.hornHalfRange P c e → Q < N.scale →
            ∃ Θ : neckCentralOpen δ → positiveHornDomain,
              IsSmoothEmbedding NeckCylinderModel NeckCylinderModel ∞ Θ ∧
              (∀ z, P.horn c e (Θ z).val =
                N.chart (TopologicalSpace.Opens.inclusion (neckCentralOpen_le_buffer δ) z)) ∧
              (∀ z, r < (Θ z).val.2) ∧
              ∃ (p : ComplementPair (range (fun q : Sphere 2 => Θ ⟨(q,0),mem_univ _,
                  neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),inv_pos.mpr N.delta_pos⟩)))
                (R : ℝ), 0 < R ∧
              (frontier p.left = range (fun q : Sphere 2 => Θ ⟨(q,0),mem_univ _,
                neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),inv_pos.mpr N.delta_pos⟩)) ∧
              (frontier p.right = range (fun q : Sphere 2 => Θ ⟨(q,0),mem_univ _,
                neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),inv_pos.mpr N.delta_pos⟩)) ∧
              (closure p.left = p.left ∪ range (fun q : Sphere 2 => Θ ⟨(q,0),mem_univ _,
                neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),inv_pos.mpr N.delta_pos⟩)) ∧
              (closure p.right = p.right ∪ range (fun q : Sphere 2 => Θ ⟨(q,0),mem_univ _,
                neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),inv_pos.mpr N.delta_pos⟩)) ∧
              IsCompact (closure ((Subtype.val : positiveHornDomain → NeckCylinder) '' p.left)) ∧
              (∀ a : ℝ, 0 < a → IsCompact
                (closure p.left ∩ {q : positiveHornDomain | a ≤ q.val.2})) ∧
                (∀ q : positiveHornDomain, q.val.2 < Real.exp (-R) → q ∈ p.left) ∧
                (∀ q : positiveHornDomain, Real.exp R < q.val.2 → q ∈ p.right) ∧
                (∀ q : Sphere 2, Real.exp (-R) <
                  (Θ ⟨(q,0),mem_univ _,neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),
                    inv_pos.mpr N.delta_pos⟩).val.2 ∧
                  (Θ ⟨(q,0),mem_univ _,neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),
                    inv_pos.mpr N.delta_pos⟩).val.2 < Real.exp R) := by
  obtain ⟨eta,heta,hseparate⟩ := exists_horn_neck_end_separation_tolerance
  refine ⟨min eta (1/8646),lt_min heta (by norm_num),?_⟩
  intro D ε Λ P hε c hc e r
  obtain ⟨Q,hQ,hcoords⟩ := P.exists_scale_threshold_neck_coordinates_beyond_depth c hc e r
  refine ⟨Q,hQ,?_⟩
  intro δ k N hδ hk hcenter hscale
  have hεsmall : ε ≤ 1/8646 := hε.trans (min_le_right _ _)
  have hεpos : 0 < ε := N.delta_pos.trans_le hδ
  have hlarge : (1:ℝ) ≤ ε⁻¹ := (le_inv_comm₀ (by norm_num) hεpos).mpr (by linarith)
  have hfloor : 1 ≤ ⌊ε⁻¹⌋₊ := (Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast hlarge)
  have hk2 : 2 ≤ k := by omega
  obtain ⟨Θ,hΘ,hmap,hdepth⟩ := hcoords N hk2 (hδ.trans hεsmall) hcenter hscale
  obtain ⟨p,R,hR,hfrontl,hfrontr,hcll,hclr,hfullcompact,hcompact,hlo,hhi,hband⟩ := hseparate P (hε.trans (min_le_left _ _)) c e N hδ
    ((Nat.ceil_le_floor_add_one ε⁻¹).trans hk) Θ hΘ hmap
  exact ⟨Θ,hΘ,hmap,hdepth,p,R,hR,hfrontl,hfrontr,hcll,hclr,hfullcompact,hcompact,hlo,hhi,hband⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology

end
end HornNeckEssentialitySource

section HornNeckRetentionSource

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry
open DifferentialGeometry.Topology.ThreeManifold.Surgery
open scoped Manifold ContDiff Topology
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.TerminalCorePresentation

universe u

variable {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ)

private local instance : Finite P.HornCutIndex := by
  let : Finite P.component := P.component_finite.to_subtype
  let (c : P.component) : Finite (P.hornIndex c.val) := P.hornIndex_finite c.val
  infer_instance

theorem cuttingSphereComponent_mem_of_central_horn_matching
    (δ : P.HornCutIndex → ℝ) (hδ : ∀ j, 0 < δ j) (hδ1 : ∀ j, δ j < 1)
    (a : ∀ c, P.hornIndex c → ℝ) (ha : ∀ c e, 1 < a c e)
    (f : ∀ j, bufferedCylinder (δ j) → D.stage.Carrier)
    (hf : ∀ j, _root_.Topology.IsOpenEmbedding (f j))
    (hd : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
    (ν : P.HornCutIndex → Sphere 2 ≃ Sphere 2)
    (hmatch : ∀ j q, q ∈ controlledCylinder (δ j) →
      f j q = (P.horn j.1.val j.2 (ν j q.val.1, a j.1.val j.2 - q.val.2)).val)
    (j : P.HornCutIndex) (side : Bool) :
    cuttingSphereComponent hδ f hf hd (j,side) ∈
      scalarSublevelComponents D.slab.terminalRegularOpen D.terminal.metric f (P.coreRadius^2)⁻¹ ↔
      side = true := by
  have hi (j : P.HornCutIndex) : 1 < (δ j)⁻¹ := (one_lt_inv₀ (hδ j)).mpr (hδ1 j)
  have hcore : cutCore f = cutCore (P.hornCutMap δ a) := by
    apply cutCore_eq_of_central_sphere_reparametrization ν
    intro j q hq
    exact hmatch j q ⟨by linarith [(hi j),hq.1],by linarith [(hi j),hq.2]⟩
  let x := cuttingSphereAttachment hδ f (fun j => (hf j).injective) hd ⟨(j,side),spherePoint⟩
  change ConnectedComponents.mk x ∈ _ ↔ _
  rw [mem_scalarSublevelComponents_of_cutCore_eq D.slab.terminalRegularOpen D.terminal.metric
    (P.coreRadius^2)⁻¹ hcore x]
  have hx : (Homeomorph.setCongr hcore x).val =
      (P.horn j.1.val j.2 (ν j spherePoint,a j.1.val j.2-Topology.boolSign side)).val := by
    apply hmatch j _
    cases side <;> constructor <;> norm_num [Topology.boolSign] <;> linarith [hi j]
  cases side
  · obtain ⟨hz,hn⟩ := (P.hornCutMap_retains_exactly_inner_side δ hδ a ha j).2 (ν j spherePoint)
    have heq : Homeomorph.setCongr hcore x =
        (⟨(P.horn j.1.val j.2 (ν j spherePoint,a j.1.val j.2+1)).val,hz⟩ : cutCore (P.hornCutMap δ a)) := by
      apply Subtype.ext
      simpa [Topology.boolSign] using hx
    rw [heq]
    exact iff_of_false hn (by decide)
  · obtain ⟨hz,hm⟩ := (P.hornCutMap_retains_exactly_inner_side δ hδ a ha j).1 (ν j spherePoint)
    have heq : Homeomorph.setCongr hcore x =
        (⟨(P.horn j.1.val j.2 (ν j spherePoint,a j.1.val j.2-1)).val,hz⟩ : cutCore (P.hornCutMap δ a)) := by
      apply Subtype.ext
      exact hx
    rw [heq]
    exact iff_of_true hm rfl

theorem retainedCore_terminal_of_central_horn_matching
    (δ : P.HornCutIndex → ℝ) (hδ : ∀ j, 0 < δ j) (hδ1 : ∀ j, δ j < 1)
    (a : ∀ c, P.hornIndex c → ℝ) (ha : ∀ c e, 0 < a c e)
    (f : ∀ j, bufferedCylinder (δ j) → D.stage.Carrier)
    (ν : P.HornCutIndex → Sphere 2 ≃ Sphere 2)
    (hmatch : ∀ j q, q ∈ controlledCylinder (δ j) →
      f j q = (P.horn j.1.val j.2 (ν j q.val.1, a j.1.val j.2 - q.val.2)).val) :
    MapsTo (Subtype.val : cutCore f → D.stage.Carrier)
      (retainedCore f (scalarSublevelComponents D.slab.terminalRegularOpen D.terminal.metric f
        (P.coreRadius^2)⁻¹)) D.slab.terminalRegularOpen := by
  have hi (j : P.HornCutIndex) : 1 < (δ j)⁻¹ := (one_lt_inv₀ (hδ j)).mpr (hδ1 j)
  have hcore : cutCore f = cutCore (P.hornCutMap δ a) := by
    apply cutCore_eq_of_central_sphere_reparametrization ν
    intro j q hq
    exact hmatch j q ⟨by linarith [hi j,hq.1],by linarith [hi j,hq.2]⟩
  intro x hx
  have hret : (Homeomorph.setCongr hcore x) ∈ retainedCore (P.hornCutMap δ a)
      (scalarSublevelComponents D.slab.terminalRegularOpen D.terminal.metric (P.hornCutMap δ a)
        (P.coreRadius^2)⁻¹) := by
    exact (mem_scalarSublevelComponents_of_cutCore_eq D.slab.terminalRegularOpen D.terminal.metric
      (P.coreRadius^2)⁻¹ hcore x).mp hx
  exact P.hornCutMap_retained_terminal δ hδ a ha hret

theorem retained_oriented_neck_family_of_horn_matching
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (a : ∀ c, P.hornIndex c → ℝ) (ha : ∀ c e, δ⁻¹ + 1 < a c e)
    (x : P.HornCutIndex → D.slab.terminalRegularOpen) (k : P.HornCutIndex → ℕ)
    (d : ∀ j, normalizedDatum D.terminal.metric (x j) δ (k j))
    (ν : P.HornCutIndex → Sphere 2 ≃ Sphere 2)
    (hmatch : ∀ j (q : bufferedCylinder δ),
      (d j).oriented.map q = P.horn j.1.val j.2 (ν j q.val.1, a j.1.val j.2 - q.val.2)) :
    let f := fun j => neckAmbientMap D.slab.terminalRegularOpen (d j).oriented
    ∃ (hf : ∀ j, _root_.Topology.IsOpenEmbedding (f j))
      (hd : Pairwise fun i j => Disjoint (range (f i)) (range (f j))),
      (∀ j side, cuttingSphereComponent (fun _ => hδ) f hf hd (j,side) ∈
        scalarSublevelComponents D.slab.terminalRegularOpen D.terminal.metric f (P.coreRadius^2)⁻¹ ↔ side = true) ∧
      MapsTo (Subtype.val : cutCore f → D.stage.Carrier)
        (retainedCore f (scalarSublevelComponents D.slab.terminalRegularOpen D.terminal.metric f
          (P.coreRadius^2)⁻¹)) D.slab.terminalRegularOpen := by
  let f := fun j => neckAmbientMap D.slab.terminalRegularOpen (d j).oriented
  have hf : ∀ j, _root_.Topology.IsOpenEmbedding (f j) :=
    fun j => isOpenEmbedding_neckAmbientMap D.slab.terminalRegularOpen (d j).oriented
  have hnonneg (j : P.HornCutIndex) (q : bufferedCylinder δ) : 0 < a j.1.val j.2-q.val.2 := by
    have hq : q.val.2 < δ⁻¹ + 1 := q.property.2
    linarith [ha j.1.val j.2]
  have hsubset (j : P.HornCutIndex) : range ((d j).oriented.map) ⊆ hornHalfRange P j.1.val j.2 := by
    rintro x ⟨q,rfl⟩
    rw [hmatch]
    exact ⟨⟨(ν j q.val.1, a j.1.val j.2 - q.val.2),(hnonneg j q).le⟩,rfl⟩
  have hd : Pairwise fun i j => Disjoint (range (f i)) (range (f j)) := by
    intro i j hij
    rw [disjoint_left]
    rintro x ⟨q,rfl⟩ ⟨q',heq⟩
    have hindices : (⟨i.1.val,i.2⟩ : (c : ConnectedComponents D.slab.terminalRegularOpen) × P.hornIndex c) ≠
        ⟨j.1.val,j.2⟩ := by
      intro hh
      apply hij
      cases i with
      | mk c e =>
        cases j with
        | mk c' e' =>
          have hcc := congrArg Sigma.fst hh
          have hc : c = c' := Subtype.ext hcc
          subst c'
          exact congrArg (Sigma.mk c) (eq_of_heq (Sigma.mk.inj_iff.mp hh).2)
    exact (P.hornHalfRange_pairwise_disjoint hindices).le_bot
      ⟨hsubset i ⟨q,rfl⟩,hsubset j ⟨q',Subtype.ext heq⟩⟩
  have ham (c) (e : P.hornIndex c) : 1 < a c e := by linarith [ha c e,inv_pos.mpr hδ]
  have hm (j) (q : bufferedCylinder δ) (_ : q ∈ controlledCylinder δ) :
      f j q = (P.horn j.1.val j.2 (ν j q.val.1, a j.1.val j.2 - q.val.2)).val :=
    congrArg Subtype.val (hmatch j q)
  exact ⟨hf,hd,fun j side => P.cuttingSphereComponent_mem_of_central_horn_matching
    (fun _ => δ) (fun _ => hδ) (fun _ => hδ1) a ham f hf hd ν hm j side,
    P.retainedCore_terminal_of_central_horn_matching (fun _ => δ) (fun _ => hδ)
      (fun _ => hδ1) a (fun c e => zero_lt_one.trans (ham c e)) f ν hm⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology.TerminalCorePresentation

end
end HornNeckRetentionSource

section HornReparametrizationSource

set_option autoImplicit false
noncomputable section

open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.TerminalCorePresentation

universe u

variable {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ)
  (F : ∀ c, P.hornIndex c → NeckCylinder ≃ₘ⟮NeckCylinderModel, NeckCylinderModel⟯ NeckCylinder)
  (hfix : ∀ c e (q : NeckCylinder), q.2 ≤ (P.hornCollar c e).radius → F c e q = q)
  (b : ∀ c, P.hornIndex c → ℝ)
  (htail : ∀ c e (q : NeckCylinder), b c e ≤ q.2 → F c e q = q)

include hfix in
private theorem fixes_nonpositive (c : ConnectedComponents D.slab.terminalRegularOpen)
    (e : P.hornIndex c) (q : NeckCylinder) (hq : q.2 ≤ 0) : F c e q = q :=
  hfix c e q (hq.trans (P.hornCollar c e).radius_pos.le)

include hfix in
private theorem reparametrized_half_range (c : ConnectedComponents D.slab.terminalRegularOpen)
    (e : P.hornIndex c) :
    range (fun q : HalfNeckCylinder => P.horn c e (F c e q.val)) =
      range (fun q : HalfNeckCylinder => P.horn c e q.val) :=
  range_comp_halfCylinder (F c e) (fixes_nonpositive P F hfix c e)
    (fun q : HalfNeckCylinder => P.horn c e q.val)

def reparametrizeHorns : TerminalCorePresentation D ε Λ where
  epsilon_pos := P.epsilon_pos
  Lambda_ge_one := P.Lambda_ge_one
  coreRadius := P.coreRadius
  coreRadius_pos := P.coreRadius_pos
  coreRadius_eq := P.coreRadius_eq
  component := P.component
  component_finite := P.component_finite
  core := P.core
  core_isCompact := P.core_isCompact
  core_isConnected := P.core_isConnected
  core_empty := P.core_empty
  coreCharts := P.coreCharts
  core_smooth := P.core_smooth
  core_induced := P.core_induced
  core_interior_eq := P.core_interior_eq
  core_boundary_eq := P.core_boundary_eq
  component_iff_meets_low := P.component_iff_meets_low
  low_mem_interior_core := P.low_mem_interior_core
  hornIndex := P.hornIndex
  hornIndex_finite := P.hornIndex_finite
  hornIndex_empty := P.hornIndex_empty
  horn := fun c e q => P.horn c e (F c e q)
  horn_smooth := by
    intro c e
    apply (P.horn_smooth c e).comp (F c e).contMDiff.contMDiffOn
    rintro q ⟨_, hq⟩
    exact ⟨mem_univ _, (halfCylinder_image_nonneg_iff (F c e) (fixes_nonpositive P F hfix c e) q).mpr hq⟩
  horn_interior_embedding := by
    intro c e
    change IsSmoothEmbedding NeckCylinderModel ThreeModel ∞
      (P.positiveHornMap c e ∘ positiveCylinderDiffeomorph (F c e) (fixes_nonpositive P F hfix c e))
    have he : IsSmoothEmbedding NeckCylinderModel ThreeModel ∞ (P.positiveHornMap c e) :=
      P.horn_interior_embedding c e
    exact he.comp_diffeomorph (positiveCylinderDiffeomorph (F c e) (fixes_nonpositive P F hfix c e))
  horn_injOn := by
    intro c e p hp q hq he
    apply (F c e).injective
    exact P.horn_injOn c e
      ⟨mem_univ _, (halfCylinder_image_nonneg_iff (F c e) (fixes_nonpositive P F hfix c e) p).mpr hp.2⟩
      ⟨mem_univ _, (halfCylinder_image_nonneg_iff (F c e) (fixes_nonpositive P F hfix c e) q).mpr hq.2⟩ he
  horn_proper := by
    intro c e
    exact (P.horn_proper c e).comp
      (halfCylinderHomeomorph (F c e) (fixes_nonpositive P F hfix c e)).isProperMap
  horn_range_disjoint := by
    intro c e e' he
    rw [reparametrized_half_range P F hfix, reparametrized_half_range P F hfix]
    exact P.horn_range_disjoint c e e' he
  horn_meets_core := by
    intro c e
    rw [reparametrized_half_range P F hfix, P.horn_meets_core]
    congr 1
    funext y
    rw [hfix c e (y, 0) (P.hornCollar c e).radius_pos.le]
  horn_base_covers_boundary := by
    intro c hc
    rw [P.horn_base_covers_boundary c hc]
    congr 1
    funext e
    congr 1
    funext y
    rw [hfix c e (y, 0) (P.hornCollar c e).radius_pos.le]
  hornCollar := fun c e =>
    { radius := (P.hornCollar c e).radius
      radius_pos := (P.hornCollar c e).radius_pos
      neighborhood := (P.hornCollar c e).neighborhood
      toDiffeomorph := (P.hornCollar c e).toDiffeomorph
      zero_eq := fun y => by
        rw [hfix c e (y, 0) (P.hornCollar c e).radius_pos.le]
        exact (P.hornCollar c e).zero_eq y }
  horn_collar_core_side := P.horn_collar_core_side
  horn_collar_eq := by
    intro c e q hq
    rw [hfix c e (q.1, q.2) q.2.property.2.le]
    exact P.horn_collar_eq c e q hq
  horn_covers_component := by
    intro c hc
    rw [P.horn_covers_component c hc]
    congr 1
    congr 1
    funext e
    exact (reparametrized_half_range P F hfix c e).symm
  horn_scalar_large := by
    intro c e y s hs
    exact P.horn_scalar_large c e (F c e (y, s)).1 (F c e (y, s)).2
      ((halfCylinder_image_nonneg_iff (F c e) (fixes_nonpositive P F hfix c e) (y, s)).mpr hs)
  horn_base_scalar := by
    intro c e y
    rw [hfix c e (y, 0) (P.hornCollar c e).radius_pos.le]
    exact P.horn_base_scalar c e y
  horn_scalar_diverges := by
    intro c e L
    obtain ⟨s, hs⟩ := P.horn_scalar_diverges c e L
    refine ⟨max s (b c e), ?_⟩
    intro y u hu
    rw [htail c e (y, u) ((le_max_right _ _).trans hu)]
    exact hs y u ((le_max_left _ _).trans hu)
  horn_spatial_neck := by
    intro c e x hx
    rw [reparametrized_half_range P F hfix] at hx
    exact P.horn_spatial_neck c e x hx

@[simp]
theorem reparametrizeHorns_core : (P.reparametrizeHorns F hfix b htail).core = P.core := rfl

@[simp]
theorem reparametrizeHorns_horn (c : ConnectedComponents D.slab.terminalRegularOpen)
    (e : P.hornIndex c) (q : NeckCylinder) :
    (P.reparametrizeHorns F hfix b htail).horn c e q = P.horn c e (F c e q) := rfl

theorem reparametrizeHorns_range (c : ConnectedComponents D.slab.terminalRegularOpen)
    (e : P.hornIndex c) :
    range (fun q : HalfNeckCylinder => (P.reparametrizeHorns F hfix b htail).horn c e q.val) =
      range (fun q : HalfNeckCylinder => P.horn c e q.val) :=
  reparametrized_half_range P F hfix c e

theorem reparametrizeHorns_eq_neck_on_collar
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c)
    {δ : ℝ} {k : ℕ} (N : NormalizedNeck D.terminal.metric δ k)
    (Θ : neckCentralOpen δ → positiveHornDomain)
    (hΘ : ∀ q, P.horn c e (Θ q).val = N.chart (Opens.inclusion (neckCentralOpen_le_buffer δ) q))
    (a : ℝ) (hF : ∀ q : neckCentralOpen δ, F c e (q.val.1, a - q.val.2) = (Θ q).val) :
    ∀ q : neckCentralOpen δ,
      (P.reparametrizeHorns F hfix b htail).horn c e (q.val.1, a - q.val.2) =
        N.chart (Opens.inclusion (neckCentralOpen_le_buffer δ) q) := by
  intro q
  rw [reparametrizeHorns_horn, hF]
  exact hΘ q

theorem reparametrizeHorns_eq_at_base
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c)
    (q : NeckCylinder) (hq : q.2 ≤ (P.hornCollar c e).radius) :
    (P.reparametrizeHorns F hfix b htail).horn c e q = P.horn c e q := by
  rw [reparametrizeHorns_horn, hfix c e q hq]

theorem reparametrizeHorns_eq_at_end
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c)
    (q : NeckCylinder) (hq : b c e ≤ q.2) :
    (P.reparametrizeHorns F hfix b htail).horn c e q = P.horn c e q := by
  rw [reparametrizeHorns_horn, htail c e q hq]

theorem reparametrizeHorns_eq_neck_retainedCollar
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c)
    {δ : ℝ} {k : ℕ} (N : NormalizedNeck D.terminal.metric δ k)
    (Θ : neckCentralOpen δ → positiveHornDomain)
    (hΘ : ∀ q, P.horn c e (Θ q).val = N.chart (Opens.inclusion (neckCentralOpen_le_buffer δ) q))
    (a : ℝ) (hF : ∀ q : neckCentralOpen δ, F c e (q.val.1, a - q.val.2) = (Θ q).val)
    (q : neckRetainedCollar δ) :
    (P.reparametrizeHorns F hfix b htail).horn c e (q.val.1, a - q.val.2) =
      N.chart ⟨q.val, by
        change -δ⁻¹ - 1 < q.val.2 ∧ q.val.2 < δ⁻¹ + 1
        constructor <;> linarith [q.property.1, q.property.2, inv_pos.mpr N.delta_pos]⟩ := by
  have hq : q.val ∈ neckCentralOpen δ :=
    ⟨mem_univ _, by linarith [q.property.1, inv_pos.mpr N.delta_pos], q.property.2⟩
  exact P.reparametrizeHorns_eq_neck_on_collar F hfix b htail c e N Θ hΘ a hF ⟨q.val, hq⟩

def reparametrizeHornsOfCompactSupport
    (K : ∀ c, P.hornIndex c → Set NeckCylinder)
    (hK : ∀ c e, IsCompact (K c e)) (hF : ∀ c e, EqOn (F c e) id (K c e)ᶜ) :
    TerminalCorePresentation D ε Λ := by
  choose B hB using fun c e => exists_axial_bound_of_compact_support (F c e) (K c e) (hK c e) (hF c e)
  exact P.reparametrizeHorns F hfix B hB

@[simp]
theorem reparametrizeHornsOfCompactSupport_horn
    (K : ∀ c, P.hornIndex c → Set NeckCylinder)
    (hK : ∀ c e, IsCompact (K c e)) (hF : ∀ c e, EqOn (F c e) id (K c e)ᶜ)
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c) (q : NeckCylinder) :
    (P.reparametrizeHornsOfCompactSupport F hfix K hK hF).horn c e q = P.horn c e (F c e q) := rfl

@[simp]
theorem reparametrizeHornsOfCompactSupport_core
    (K : ∀ c, P.hornIndex c → Set NeckCylinder)
    (hK : ∀ c e, IsCompact (K c e)) (hF : ∀ c e, EqOn (F c e) id (K c e)ᶜ) :
    (P.reparametrizeHornsOfCompactSupport F hfix K hK hF).core = P.core := rfl

theorem reparametrizeHornsOfCompactSupport_range
    (K : ∀ c, P.hornIndex c → Set NeckCylinder)
    (hK : ∀ c e, IsCompact (K c e)) (hF : ∀ c e, EqOn (F c e) id (K c e)ᶜ)
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c) :
    range (fun q : HalfNeckCylinder => (P.reparametrizeHornsOfCompactSupport F hfix K hK hF).horn c e q.val) =
      range (fun q : HalfNeckCylinder => P.horn c e q.val) :=
  reparametrized_half_range P F hfix c e

theorem reparametrizeHornsOfCompactSupport_eq_neck_retainedCollar
    (K : ∀ c, P.hornIndex c → Set NeckCylinder)
    (hK : ∀ c e, IsCompact (K c e)) (hcompact : ∀ c e, EqOn (F c e) id (K c e)ᶜ)
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c)
    {δ : ℝ} {k : ℕ} (N : NormalizedNeck D.terminal.metric δ k)
    (Θ : neckCentralOpen δ → positiveHornDomain)
    (hΘ : ∀ q, P.horn c e (Θ q).val = N.chart (Opens.inclusion (neckCentralOpen_le_buffer δ) q))
    (a : ℝ) (hF : ∀ q : neckCentralOpen δ, F c e (q.val.1, a - q.val.2) = (Θ q).val)
    (q : neckRetainedCollar δ) :
    (P.reparametrizeHornsOfCompactSupport F hfix K hK hcompact).horn c e (q.val.1, a - q.val.2) =
      N.chart ⟨q.val, by
        change -δ⁻¹ - 1 < q.val.2 ∧ q.val.2 < δ⁻¹ + 1
        constructor <;> linarith [q.property.1, q.property.2, inv_pos.mpr N.delta_pos]⟩ := by
  have hq : q.val ∈ neckCentralOpen δ :=
    ⟨mem_univ _, by linarith [q.property.1, inv_pos.mpr N.delta_pos], q.property.2⟩
  rw [reparametrizeHornsOfCompactSupport_horn, hF ⟨q.val, hq⟩]
  exact hΘ ⟨q.val, hq⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology.TerminalCorePresentation

end
end HornReparametrizationSource

section HornScalarLevelSource

noncomputable section
open Set Function Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.Surgery.Topology.TerminalCorePresentation
universe u
variable {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ)

theorem exists_horn_scalar_eq
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c)
    (y : Sphere 2) {Q : ℝ} (hQ : Λ * (P.coreRadius ^ 2)⁻¹ < Q) :
    ∃ t : ℝ, 0 < t ∧ metricScalarAt D.terminal.metric (P.horn c e (y, t)) = Q := by
  obtain ⟨r, hr⟩ := P.horn_scalar_diverges c e Q
  let T := max r 1
  have hT : 0 ≤ T := le_trans zero_le_one (le_max_right r 1)
  have hhi : Q ≤ metricScalarAt D.terminal.metric (P.horn c e (y, T)) :=
    (hr y T (le_max_left r 1)).le
  have hlo : metricScalarAt D.terminal.metric (P.horn c e (y, 0)) < Q :=
    (P.horn_base_scalar c e y).trans_lt hQ
  have hcont : ContinuousOn (fun t : ℝ => metricScalarAt D.terminal.metric (P.horn c e (y, t))) (Icc 0 T) := by
    apply (metricScalar_smooth D.terminal.metric).continuous.comp_continuousOn
    exact (P.horn_smooth c e).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨mem_univ _, ht.1⟩)
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc hT hcont ⟨hlo.le, hhi⟩
  refine ⟨t, lt_of_le_of_ne ht.1 ?_, heq⟩
  intro he
  rw [← he] at heq
  exact hlo.ne heq

theorem exists_neck_scale_eq
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c)
    (y : Sphere 2) {Q : ℝ} (hQ : Λ * (P.coreRadius ^ 2)⁻¹ < Q) :
    ∃ t : ℝ, 0 < t ∧ ∃ (δ : ℝ) (k : ℕ) (N : NormalizedNeck D.terminal.metric δ k),
      N.center = P.horn c e (y, t) ∧ N.scale = Q ∧ δ ≤ ε ∧ ⌊ε⁻¹⌋₊ + 1 ≤ k := by
  obtain ⟨t, ht, hscalar⟩ := P.exists_horn_scalar_eq c e y hQ
  have hopen := P.isOpen_positive_horn c e
  have hsub : P.horn c e '' (univ ×ˢ Ioi (0 : ℝ)) ⊆
      range (fun p : HalfNeckCylinder => P.horn c e p.val) := by
    rintro x ⟨p, hp, rfl⟩
    exact ⟨⟨p, hp.2.le⟩, rfl⟩
  have hin : P.horn c e (y, t) ∈ interior (range (fun p : HalfNeckCylinder => P.horn c e p.val)) :=
    interior_maximal hsub hopen ⟨(y, t), ⟨mem_univ _, ht⟩, rfl⟩
  obtain ⟨δ, k, N, hcenter, hδε, hk⟩ := P.horn_spatial_neck c e _ hin
  refine ⟨t, ht, δ, k, N, hcenter, ?_, hδε, hk⟩
  rw [N.scale_scalar, hcenter]
  exact hscalar

theorem exists_neck_family_scale_eq (y : Sphere 2) {Q : ℝ}
    (hQ : Λ * (P.coreRadius ^ 2)⁻¹ < Q) :
    ∃ (t : ∀ c, P.hornIndex c → ℝ) (δ : ∀ c, P.hornIndex c → ℝ)
      (k : ∀ c, P.hornIndex c → ℕ)
      (N : ∀ c e, NormalizedNeck D.terminal.metric (δ c e) (k c e)),
      ∀ c e, 0 < t c e ∧ (N c e).center = P.horn c e (y, t c e) ∧
        (N c e).scale = Q ∧ δ c e ≤ ε ∧ ⌊ε⁻¹⌋₊ + 1 ≤ k c e := by
  classical
  choose t ht δ k N hc hs hδ hk using fun c e => P.exists_neck_scale_eq c e y hQ
  exact ⟨t, δ, k, N, fun c e => ⟨ht c e, hc c e, hs c e, hδ c e, hk c e⟩⟩

theorem exists_neck_family_scale_eq_and_scalar_lower (y : Sphere 2) {Q : ℝ}
    (hQ : Λ * (P.coreRadius ^ 2)⁻¹ < Q) (hε : ε ≤ 1 / 8646) :
    ∃ (t : ∀ c, P.hornIndex c → ℝ) (δ : ∀ c, P.hornIndex c → ℝ)
      (k : ∀ c, P.hornIndex c → ℕ)
      (N : ∀ c e, NormalizedNeck D.terminal.metric (δ c e) (k c e)),
      ∀ c e, 0 < t c e ∧ (N c e).center = P.horn c e (y, t c e) ∧
        (N c e).scale = Q ∧ δ c e ≤ ε ∧ ⌊ε⁻¹⌋₊ + 1 ≤ k c e ∧
        ∀ x : neckBuffer (δ c e), x ∈ neckClosedTest (δ c e) →
          Q / 2 ≤ metricScalarAt D.terminal.metric ((N c e).chart x) := by
  obtain ⟨t, δ, k, N, hN⟩ := P.exists_neck_family_scale_eq y hQ
  refine ⟨t, δ, k, N, ?_⟩
  intro c e
  obtain ⟨ht, hc, hs, hδ, hk⟩ := hN c e
  refine ⟨ht, hc, hs, hδ, hk, ?_⟩
  intro x hx
  have hε1 : 1 ≤ ε⁻¹ := ((one_lt_inv₀ P.epsilon_pos).mpr (by linarith : ε < 1)).le
  have hfloor : 1 ≤ ⌊ε⁻¹⌋₊ := Nat.le_floor (by exact_mod_cast hε1)
  have hk2 : 2 ≤ k c e := by omega
  have hδhalf : δ c e ≤ 1 / 2 := by linarith
  have hratio := (N c e).abs_scalar_ratio_sub_one_le hk2 hδhalf x hx
  rw [hs] at hratio
  have hQpos : 0 < Q := hs ▸ (N c e).scale_pos
  have hbound : (1 / 2 : ℝ) ≤ metricScalarAt D.terminal.metric ((N c e).chart x) / Q := by
    have hlo := (abs_le.mp hratio).1
    linarith
  have h := (le_div_iff₀ hQpos).mp hbound
  linarith

end DifferentialGeometry.RicciFlow.Surgery.Topology.TerminalCorePresentation

end
end HornScalarLevelSource

section FullNeckHornCaptureSource

set_option autoImplicit false
noncomputable section

open Set Function TopologicalSpace Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

private theorem neckBuffer_le_centralOpen {δ δ₀ : ℝ} (hfit : δ⁻¹ + 1 < δ₀⁻¹) :
    neckBuffer δ ≤ neckCentralOpen δ₀ := by
  intro q hq
  exact ⟨mem_univ _, by linarith [hq.1], by linarith [hq.2]⟩

namespace TerminalCorePresentation

universe u

variable {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ)

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem exists_scale_threshold_full_neck_in_horn
    (c : ConnectedComponents D.slab.terminalRegularOpen) (hc : c ∈ P.component)
    (e : P.hornIndex c) (r : ℝ) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ {δ₀ : ℝ} {k : ℕ}
      (N : NormalizedNeck D.terminal.metric δ₀ k),
      2 ≤ k → δ₀ ≤ 1 / 8646 → N.center ∈ hornHalfRange P c e → Q < N.scale →
      ∀ {δ : ℝ} (hδ : δ₀ ≤ δ) (hδ1 : δ < 1), δ⁻¹ + 1 < δ₀⁻¹ →
      ∃ Θ : neckBuffer δ → positiveHornDomain,
        IsSmoothEmbedding NeckCylinderModel NeckCylinderModel ∞ Θ ∧
        (∀ q : neckBuffer δ, P.horn c e (Θ q).val = (N.monoDelta hδ hδ1).chart q) ∧
        (∀ q : neckBuffer δ, r < (Θ q).val.2) ∧
        ∃ K : Set D.slab.terminalRegularOpen, IsCompact K ∧
          range (N.monoDelta hδ hδ1).chart ⊆ K ∧
          K ⊆ P.horn c e '' (univ ×ˢ Ioi r) := by
  obtain ⟨Q, hQ, hcoords⟩ := P.exists_scale_threshold_neck_coordinates_beyond_depth c hc e r
  refine ⟨Q, hQ, ?_⟩
  intro δ₀ k N hk hδ₀ hcenter hscale δ hδ hδ1 hfit
  obtain ⟨Θ, hΘ, hΘeq, hΘdepth⟩ := hcoords N hk hδ₀ hcenter hscale
  let j := Opens.inclusion (neckBuffer_le_centralOpen hfit)
  let Θ' := Θ ∘ j
  have hj : IsSmoothEmbedding NeckCylinderModel NeckCylinderModel ∞ j :=
    Geometry.Neck.isSmoothEmbedding_opens_inclusion (neckBuffer_le_centralOpen hfit)
  have hΘ' : IsSmoothEmbedding NeckCylinderModel NeckCylinderModel ∞ Θ' :=
    IsSmoothEmbedding.comp hΘ hj (by simp)
  have hΘ'eq (q : neckBuffer δ) : P.horn c e (Θ' q).val = (N.monoDelta hδ hδ1).chart q :=
    hΘeq (j q)
  let B : Set NeckCylinder := univ ×ˢ Icc (-(δ⁻¹ + 1)) (δ⁻¹ + 1)
  have hBc : IsCompact B := isCompact_univ.prod isCompact_Icc
  have hBsub : B ⊆ neckCentralOpen δ₀ := by
    rintro q ⟨_, hq⟩
    exact ⟨mem_univ _, by linarith [hq.1], by linarith [hq.2]⟩
  let K₀ : Set (neckCentralOpen δ₀) := Subtype.val ⁻¹' B
  have hK₀ : IsCompact K₀ := _root_.Topology.IsInducing.subtypeVal.isCompact_preimage' hBc
    (fun q hq => ⟨⟨q, hBsub hq⟩, rfl⟩)
  let f : neckCentralOpen δ₀ → D.slab.terminalRegularOpen :=
    fun q => N.chart (Opens.inclusion (neckCentralOpen_le_buffer δ₀) q)
  let K := f '' K₀
  have hK : IsCompact K := hK₀.image
    (N.chart.continuous.comp (continuous_inclusion (neckCentralOpen_le_buffer δ₀)))
  refine ⟨Θ', hΘ', hΘ'eq, fun q => hΘdepth (j q), K, hK, ?_, ?_⟩
  · rintro x ⟨q, rfl⟩
    exact ⟨j q, ⟨mem_univ _, by change -(δ⁻¹ + 1) ≤ q.val.2; linarith [q.property.1], q.property.2.le⟩, rfl⟩
  · rintro x ⟨q, hq, rfl⟩
    exact ⟨(Θ q).val, ⟨mem_univ _, hΘdepth q⟩, hΘeq q⟩

end TerminalCorePresentation

end DifferentialGeometry.RicciFlow.Surgery.Topology

end
end FullNeckHornCaptureSource

section EndNeckContractReductionSource

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

def cylinderAxialReflectionShift (c : ℝ) : PartialDiffeomorph CylinderModel CylinderModel Cylinder Cylinder ∞ :=
  cylinderAxialReflection.trans (cylinderAxialShift c)

theorem cylinderAxialReflectionShift_source (c : ℝ) :
    (cylinderAxialReflectionShift c).source = Set.univ := by
  rw [cylinderAxialReflectionShift, _root_.PartialDiffeomorph.trans_source]
  simp [cylinderAxialReflection, cylinderAxialShift]

@[simp]
theorem cylinderAxialReflectionShift_apply (c : ℝ) (y : Cylinder) :
    cylinderAxialReflectionShift c y = (y.1, c - y.2) := by
  rw [cylinderAxialReflectionShift, _root_.PartialDiffeomorph.trans_apply,
    cylinderAxialReflection_apply]
  simp only [cylinderAxialShift, sub_eq_add_neg, add_comm]

theorem cylinderAxialReflectionShift_symm_apply (c : ℝ) (y : Cylinder) :
    (cylinderAxialReflectionShift c).symm y = (y.1, c - y.2) := by
  have hy : (y.1, y.2 - c) ∈ (cylinderAxialShift c).source := trivial
  have h := PartialDiffeomorph.trans_symm_apply cylinderAxialReflection
    (cylinderAxialShift c) hy
  have hshift : (cylinderAxialShift c) (y.1, y.2 - c) = y := by
    apply Prod.ext
    · rfl
    · simp only [cylinderAxialShift]
      ring
  have hrefl : cylinderAxialReflection.symm (y.1, y.2 - c) = (y.1, c - y.2) := by
    rw [cylinderAxialReflection_symm_apply]
    apply Prod.ext
    · rfl
    · ring
  rw [hshift, hrefl] at h
  simpa [cylinderAxialReflectionShift] using h

theorem cylinderAxialReflectionShift_fiberPreserving (c : ℝ) :
    CylinderFiberPreserving (cylinderAxialReflectionShift c) := by
  intro y a
  rw [cylinderAxialReflectionShift_apply, cylinderAxialReflectionShift_apply]

theorem cylinderAxialReflectionShift_symm_fiberPreserving (c : ℝ) :
    CylinderFiberPreserving (cylinderAxialReflectionShift c).symm := by
  intro y a
  rw [cylinderAxialReflectionShift_symm_apply, cylinderAxialReflectionShift_symm_apply]

theorem cylinderAxialReflectionShift_axial_fderiv (c : ℝ) (y : Cylinder) :
    fderiv ℝ (fun a : ℝ => (cylinderAxialReflectionShift c (y.1, a)).2) y.2 1 = -1 := by
  have h : (fun a : ℝ => (cylinderAxialReflectionShift c (y.1, a)).2) = fun a : ℝ => c - a := by
    funext a
    rw [cylinderAxialReflectionShift_apply]
  rw [h]
  simp

theorem not_cylinderAxiallyIncreasing_cylinderAxialReflectionShift (c : ℝ) :
    ¬ CylinderAxiallyIncreasing (cylinderAxialReflectionShift c) := by
  intro h
  have hpos := h (DifferentialGeometry.Topology.sphereTwoNorth, (0 : ℝ))
    (by rw [cylinderAxialReflectionShift_source]; exact Set.mem_univ _)
  rw [cylinderAxialReflectionShift_axial_fderiv] at hpos
  norm_num at hpos

theorem not_cylinderCoOriented_cylinderAxialReflectionShift (c : ℝ) :
    ¬ CylinderCoOriented (cylinderAxialReflectionShift c) :=
  fun h => not_cylinderAxiallyIncreasing_cylinderAxialReflectionShift c h.2.2

theorem cylinderAxialReflectionShift_trans_reflection_apply (c : ℝ) (y : Cylinder) :
    (cylinderAxialReflectionShift c).trans cylinderAxialReflection y =
      cylinderAxialShift (-c) y := by
  rw [_root_.PartialDiffeomorph.trans_apply, cylinderAxialReflectionShift_apply,
    cylinderAxialReflection_apply]
  apply Prod.ext
  · rfl
  · simp only [cylinderAxialShift]
    ring

theorem cylinderAxialReflectionShift_zero (y : Cylinder) :
    cylinderAxialReflectionShift 0 y = cylinderAxialReflection y := by
  rw [cylinderAxialReflectionShift_apply, cylinderAxialReflection_apply]
  simp

end DifferentialGeometry.Geometry.Neck

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Neck

universe u

variable {D : OneStepIncoming.{u}}

private theorem not_isCompact_Ici_zero : ¬ IsCompact (Set.Ici (0 : ℝ)) := by
  intro h
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp (Metric.isCompact_iff_isClosed_bounded.mp h).2
  have h1 : |C| + 1 ≤ C := by
    have h2 := hC (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (by positivity : (0 : ℝ) ≤ |C| + 1))
    have h3 : dist (0 : ℝ) (|C| + 1) = |C| + 1 := by
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    rwa [h3] at h2
  have hCnonneg : 0 ≤ C := by linarith [abs_nonneg C]
  rw [abs_of_nonneg hCnonneg] at h1
  linarith

theorem not_isCompact_univ_halfNeckCylinder : ¬ IsCompact (Set.univ : Set HalfNeckCylinder) := by
  intro h
  have himage : IsCompact (Set.range fun p : HalfNeckCylinder => p.1.2) := by
    simpa [Set.image_univ] using h.image continuous_subtype_val.snd
  have hrange : Set.range (fun p : HalfNeckCylinder => p.1.2) = Set.Ici (0 : ℝ) := by
    ext t
    constructor
    · rintro ⟨p, rfl⟩
      exact p.2
    · intro ht
      exact ⟨⟨(DifferentialGeometry.Topology.sphereTwoNorth, t), ht⟩, rfl⟩
  rw [hrange] at himage
  exact not_isCompact_Ici_zero himage

theorem TerminalCorePresentation.horn_range_not_isCompact {ε Λ : ℝ}
    (P : TerminalCorePresentation D ε Λ)
    (c : ConnectedComponents ↥D.slab.terminalRegularOpen) (e : P.hornIndex c) :
    ¬ IsCompact (Set.range fun p : HalfNeckCylinder => P.horn c e p.1) := by
  intro hcomp
  have hpre := (P.horn_proper c e).isCompact_preimage hcomp
  rw [Set.preimage_range] at hpre
  exact not_isCompact_univ_halfNeckCylinder hpre

theorem AdaptedHistoricalNeck.chart_apply_reflectionShift
    {horn : NeckCylinder → ↥D.slab.terminalRegularOpen} {d h : ℝ} {k : ℕ}
    (A : AdaptedHistoricalNeck D horn d h k) (p : neckBuffer d) :
    A.chart (cylinderAxialReflectionShift A.shift p.1) = A.neck.chart p := by
  rw [cylinderAxialReflectionShift_apply]
  exact A.chart_eq_neck p

theorem TerminalCorePresentation.component_eq_empty_of_forall_not_low {ε Λ : ℝ}
    (P : TerminalCorePresentation D ε Λ)
    (h : ∀ x : ↥D.slab.terminalRegularOpen,
      ¬ metricScalarAt D.terminal.metric x ≤ (P.coreRadius ^ 2)⁻¹) :
    P.component = ∅ := by
  ext c
  constructor
  · intro hc
    obtain ⟨x, -, hx⟩ := (P.component_iff_meets_low c).mp hc
    exact absurd hx (h x)
  · intro hc
    exact hc.elim

theorem TerminalCorePresentation.core_eq_componentSet_of_isEmpty_hornIndex {ε Λ : ℝ}
    (P : TerminalCorePresentation D ε Λ)
    {c : ConnectedComponents ↥D.slab.terminalRegularOpen} (hc : c ∈ P.component)
    (h : IsEmpty (P.hornIndex c)) :
    P.core c = {x : ↥D.slab.terminalRegularOpen | ConnectedComponents.mk x = c} := by
  rw [P.horn_covers_component c hc, Set.iUnion_of_empty, Set.union_empty]

theorem TerminalCorePresentation.core_eq_componentSet_or_hornIndex_nonempty {ε Λ : ℝ}
    (P : TerminalCorePresentation D ε Λ)
    {c : ConnectedComponents ↥D.slab.terminalRegularOpen} (hc : c ∈ P.component) :
    P.core c = {x : ↥D.slab.terminalRegularOpen | ConnectedComponents.mk x = c} ∨
      Nonempty (P.hornIndex c) := by
  by_cases h : Nonempty (P.hornIndex c)
  · exact Or.inr h
  · exact Or.inl (P.core_eq_componentSet_of_isEmpty_hornIndex hc ⟨fun a => h ⟨a⟩⟩)

theorem TerminalCorePresentation.coreRadius_inv_sq_lt_scalar_of_not_mem_core {ε Λ : ℝ}
    (P : TerminalCorePresentation D ε Λ)
    {c : ConnectedComponents ↥D.slab.terminalRegularOpen} (hc : c ∈ P.component)
    {x : ↥D.slab.terminalRegularOpen} (hxc : ConnectedComponents.mk x = c)
    (hx : x ∉ P.core c) :
    (P.coreRadius ^ 2)⁻¹ < metricScalarAt D.terminal.metric x := by
  apply lt_of_not_ge
  intro h
  exact hx (interior_subset (P.low_mem_interior_core c hc x hxc h))

end DifferentialGeometry.RicciFlow.Surgery.Topology

end
end EndNeckContractReductionSource
