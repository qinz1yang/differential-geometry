module

public import DifferentialGeometry.Geometry.Collapse.BoundaryCollar.CollarHeight
public import DifferentialGeometry.Topology.Manifold.RegularLevel.Blend
public import DifferentialGeometry.Geometry.Collapse.BoundaryCollar.CollarVerticalAcceleration
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspFirstExit
public import DifferentialGeometry.Geometry.Collapse.BoundaryCollar.CollarOverlapGeometry
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAffineHeightSupport
public import DifferentialGeometry.Geometry.Collapse.BoundaryCollar.CollarOverlapVertical
public import DifferentialGeometry.Topology.Connected.Separation
public import DifferentialGeometry.Geometry.Collapse.BoundaryCollar.InnerCollarSublevel
public import DifferentialGeometry.Topology.Manifold.RegularLevel.BoundaryProduct

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

universe u

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}

theorem CuspEmbedding.mfderiv_apply_of_eventuallyEq {X : Set W.Carrier}
    (e : CuspEmbedding W g K δ X) {G η : W.Carrier → ℝ} (hη : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ η)
    {p : CuspHalfSpace} (hp : p ∈ cuspDomain) (heq : G =ᶠ[𝓝 (e.toFun p)] η)
    (c : TangentSpace halfCollarModel p) :
    (show ℝ from mfderiv W.model 𝓘(ℝ, ℝ) G (e.toFun p)
        (mfderiv halfCollarModel W.model e.toFun p c)) =
      (show ℝ from mfderiv halfCollarModel 𝓘(ℝ, ℝ) (η ∘ e.toFun) p c) := by
  have hed : MDifferentiableAt halfCollarModel W.model e.toFun p :=
    (e.contMDiffOn.contMDiffAt (isOpen_cuspDomain.mem_nhds hp)).mdifferentiableAt (by simp)
  have hηd : MDifferentiableAt W.model 𝓘(ℝ, ℝ) η (e.toFun p) := (hη _).mdifferentiableAt (by simp)
  rw [mfderiv_comp p hηd hed, heq.mfderiv_eq]
  rfl

theorem CuspEmbedding.exists_inner_collar_function {X : Set W.Carrier} (e : CuspEmbedding W g K δ X)
    (hK : 1 ≤ K) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 1000) :
    ∃ F : W.Carrier → ℝ, ContMDiff W.model 𝓘(ℝ, ℝ) ∞ F ∧ (∀ x ∈ X, F x ≤ 90) ∧
      ∀ y, F y ≤ 90 → y ∈ e.toFun '' {p : CuspHalfSpace | p.2.val 0 ≤ 181 / 2} := by
  obtain ⟨η, F, a, har, hη, hF, hb, -, hchar, -⟩ :=
    e.exists_smooth_height_and_sublevel_diffeomorph_with_c2_bounds hK hδ0 hδ (ε := 1 / 1000) (by norm_num) le_rfl
  refine ⟨F, hF, fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨t, rfl⟩ := (Set.ext_iff.mp e.boundary_image x).mpr hx
    refine (hchar _).mpr ⟨(t, halfZero), ?_, rfl, Or.inl ?_⟩
    · change (0 : ℝ) < 100
      norm_num
    · change (0 : ℝ) ≤ 2
      norm_num
  · obtain ⟨p, hp, rfl, hcase⟩ := (hchar y).mp hy
    refine ⟨p, ?_, rfl⟩
    change p.2.val 0 ≤ 181 / 2
    rcases hcase with h2 | ⟨h98, hη90⟩
    · linarith
    · rcases le_or_gt (p.2.val 0) 2 with h2 | h2
      · linarith
      · have h := (hb p hp h2.le h98).1
        linarith [(abs_lt.mp h).1]

theorem NearlyCuspidalBoundary.exists_inner_collar_functions_of_disjoint_collar_images (B : NearlyCuspidalBoundary W g K δ)
    (hK : 1 ≤ K) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 1000) {i j : Fin B.count}
    (hdisj : Disjoint ((B.collar i).toFun '' {p : CuspHalfSpace | p.2.val 0 < 92})
      ((B.collar j).toFun '' {p : CuspHalfSpace | p.2.val 0 < 92})) :
    ∃ Fi Fj : W.Carrier → ℝ, ContMDiff W.model 𝓘(ℝ, ℝ) ∞ Fi ∧
      ContMDiff W.model 𝓘(ℝ, ℝ) ∞ Fj ∧ (∀ x ∈ B.component i, Fi x ≤ 90) ∧
      (∀ x ∈ B.component j, Fj x ≤ 90) ∧ Disjoint {x | Fi x ≤ 90} {y | Fj y ≤ 90} ∧
      ∀ x y, Fi x ≤ 90 → Fj y ≤ 90 → ENNReal.ofReal 1 ≤ riemannianEDistOf g x y := by
  obtain ⟨Fi, hFi, hXi, hsubi⟩ := (B.collar i).exists_inner_collar_function hK hδ0 hδ
  obtain ⟨Fj, hFj, hXj, hsubj⟩ := (B.collar j).exists_inner_collar_function hK hδ0 hδ
  obtain ⟨hd, hsep⟩ := B.disjoint_sublevels_and_one_le_edist_of_disjoint_collar_images (by linarith) hdisj hsubi hsubj
  exact ⟨Fi, Fj, hFi, hFj, hXi, hXj, hd, hsep⟩

theorem CuspEmbedding.exists_diffeomorph_torus_Icc_of_regular {X : Set W.Carrier}
    (e : CuspEmbedding W g K δ X) {Y : Set W.Carrier} {u : W.Carrier → ℝ} {a b : ℝ}
    (hab : a < b) (hu : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ u)
    (hreg : ∀ x, mfderiv W.model 𝓘(ℝ, ℝ) u x ≠ 0) (hXa : ∀ x ∈ X, u x = a)
    (hYb : ∀ x ∈ Y, u x = b) (hbd : ∀ x, W.model.IsBoundaryPoint x → x ∈ X ∨ x ∈ Y)
    (hY : Y.Nonempty) :
    haveI : Fact (a < b) := ⟨hab⟩
    ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) W.model (Topology.Torus × Icc a b) W.Carrier ∞,
      (∀ p, u (D p) = p.2.1) ∧ (∀ p, D p ∈ X ↔ p.2.1 = a) ∧ ∀ p, D p ∈ Y ↔ p.2.1 = b := by
  obtain ⟨hj, hjinj, hjd, hjbd⟩ := e.boundary_param
  have hmem : ∀ x, x ∈ range (fun t : Topology.Torus => e.toFun (t, halfZero)) ↔ x ∈ X :=
    fun x => Set.ext_iff.mp e.boundary_image x
  have hja : ∀ t : Topology.Torus, u (e.toFun (t, halfZero)) = a := fun t =>
    hXa _ ((hmem _).mp (mem_range_self t))
  have hbd' : ∀ x, W.model.IsBoundaryPoint x →
      x ∈ range (fun t : Topology.Torus => e.toFun (t, halfZero)) ∨ x ∈ Y := fun x hx =>
    (hbd x hx).imp_left (hmem x).mpr
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2 := by
    rw [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin]
  cases W with
  | mk k M orientation =>
    cases k with
    | closed =>
      obtain ⟨t₀⟩ := (inferInstance : Nonempty Topology.Torus)
      have hh := ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓡 3) (M := M)
      have hb : e.toFun (t₀, halfZero) ∈ (𝓡 3).boundary M := hjbd t₀
      rw [hh] at hb
      exact hb.elim
    | withBoundary =>
      obtain ⟨D, hDu, hDX, hDY⟩ :=
        exists_diffeomorph_prod_Icc_of_boundary_param (m := 2) (J := torusModel) (T := Topology.Torus) hdim
          hab hu hreg hYb hY (k := K + 1) (by omega) hj hjinj hjd hjbd hja hbd'
      exact ⟨D, hDu, fun p => (hmem _).symm.trans (hDX p), hDY⟩

theorem CuspEmbedding.exists_diffeomorph_torus_Icc_of_two_collars {Xi Xj : Set W.Carrier}
    (ei : CuspEmbedding W g K δ Xi) (ej : CuspEmbedding W g K δ Xj)
    {Fi Fj : W.Carrier → ℝ} {ai aj c₁ c₂ : ℝ} (hc : c₁ < c₂)
    (hFi : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ Fi) (hFj : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ Fj)
    (hXi : ∀ x ∈ Xi, Fi x = ai) (hai : ai < c₁) (hXj : ∀ x ∈ Xj, Fj x = aj)
    (hXjc : ∀ x ∈ Xj, c₂ ≤ Fi x)
    (hbd : ∀ x, W.model.IsBoundaryPoint x → x ∈ Xi ∨ x ∈ Xj)
    (hregi : ∀ x, Fi x < c₁ → mfderiv W.model 𝓘(ℝ, ℝ) Fi x ≠ 0)
    (hregj : ∀ x, c₂ < Fi x → mfderiv W.model 𝓘(ℝ, ℝ) Fj x ≠ 0)
    (htr : ∀ x, c₁ ≤ Fi x → Fi x ≤ c₂ → ∃ v : TangentSpace W.model x,
      0 < (show ℝ from mfderiv W.model 𝓘(ℝ, ℝ) Fi x v) ∧
        (show ℝ from mfderiv W.model 𝓘(ℝ, ℝ) Fj x v) < 0) :
    ∃ (u : W.Carrier → ℝ) (C a b : ℝ) (hab : a < b), ContMDiff W.model 𝓘(ℝ, ℝ) ∞ u ∧
      (∀ x, mfderiv W.model 𝓘(ℝ, ℝ) u x ≠ 0) ∧ (∀ x, Fi x ≤ c₁ → u x = Fi x) ∧
      (∀ x, c₂ ≤ Fi x → u x = C - Fj x) ∧
      haveI : Fact (a < b) := ⟨hab⟩
      ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) W.model (Topology.Torus × Icc a b) W.Carrier ∞,
        (∀ p, u (D p) = p.2.1) ∧ (∀ p, D p ∈ Xi ↔ p.2.1 = a) ∧ ∀ p, D p ∈ Xj ↔ p.2.1 = b := by
  obtain ⟨t₀⟩ := (inferInstance : Nonempty Topology.Torus)
  have hx₀ : ej.toFun (t₀, halfZero) ∈ Xj := by
    have h : ej.toFun (t₀, halfZero) ∈ range (fun t : Topology.Torus => ej.toFun (t, halfZero)) :=
      mem_range_self t₀
    rwa [ej.boundary_image] at h
  have : Nonempty W.Carrier := ⟨ej.toFun (t₀, halfZero)⟩
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℝ, ∀ x, Fj x ≤ M₀ := by
    obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
      hFj.continuous.continuousOn
    exact ⟨Fj x₀, fun x => hx₀ (mem_univ x)⟩
  set C : ℝ := c₂ + M₀ with hC
  have hg₂ : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (fun x => C - Fj x) := contMDiff_const.sub hFj
  have hdg₂ : ∀ x (v : TangentSpace W.model x),
      (show ℝ from mfderiv W.model 𝓘(ℝ, ℝ) (fun x => C - Fj x) x v) =
        -(show ℝ from mfderiv W.model 𝓘(ℝ, ℝ) Fj x v) := by
    intro x v
    set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv W.model 𝓘(ℝ, ℝ) Fj x with hL
    have h : HasMFDerivAt W.model 𝓘(ℝ, ℝ) (fun x => C - Fj x) x
        ((0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) - L) :=
      (hasMFDerivAt_const C x).sub ((hFj x).mdifferentiableAt (by simp)).hasMFDerivAt
    rw [h.mfderiv]
    change (0 - L) v = -L v
    exact zero_sub (L v)
  obtain ⟨u, hu, hureg, hu₁, hu₂⟩ := exists_regular_blend (I := W.model) (g₁ := Fi)
    (g₂ := fun x => C - Fj x) hc hFi hg₂ hregi
    (fun x hx h0 => hregj x hx (by
      refine ContinuousLinearMap.ext fun v => ?_
      have h1 := hdg₂ x v
      rw [h0] at h1
      change (0 : ℝ) = -(show ℝ from mfderiv W.model 𝓘(ℝ, ℝ) Fj x v) at h1
      change (show ℝ from mfderiv W.model 𝓘(ℝ, ℝ) Fj x v) = 0
      linarith))
    (fun x _ hx => by linarith [hM₀ x])
    (fun x h1 h2 => by
      obtain ⟨v, hv₁, hv₂⟩ := htr x h1 h2
      refine ⟨v, hv₁, ?_⟩
      rw [hdg₂]
      linarith)
  have hab : ai < C - aj := by
    have h1 := hXj _ hx₀
    have h2 := hM₀ (ej.toFun (t₀, halfZero))
    linarith
  have huXi : ∀ x ∈ Xi, u x = ai := fun x hx => by
    rw [hu₁ x (by rw [hXi x hx]; exact hai.le), hXi x hx]
  have huXj : ∀ x ∈ Xj, u x = C - aj := fun x hx => by
    rw [hu₂ x (hXjc x hx), hXj x hx]
  exact ⟨u, C, ai, C - aj, hab, hu, hureg, hu₁, hu₂,
    ei.exists_diffeomorph_torus_Icc_of_regular hab hu hureg huXi huXj hbd ⟨_, hx₀⟩⟩

theorem NearlyCuspidalBoundary.product_of_overlapping_collars [ConnectedSpace W.Carrier]
    (B : NearlyCuspidalBoundary W g K δ) (hK : 1 ≤ K) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 1000)
    {i j : Fin B.count} (hij : i ≠ j)
    (hover : ((B.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92} ∩
      (B.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}).Nonempty) :
    ∃ (u : W.Carrier → ℝ) (a b : ℝ) (hab : a < b), ContMDiff W.model 𝓘(ℝ, ℝ) ∞ u ∧
      (∀ x, mfderiv W.model 𝓘(ℝ, ℝ) u x ≠ 0) ∧
      haveI : Fact (a < b) := ⟨hab⟩
      ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) W.model (Topology.Torus × Icc a b) W.Carrier ∞,
        (∀ p, u (D p) = p.2.1) ∧ (∀ p, D p ∈ B.component i ↔ p.2.1 = a) ∧
          ∀ p, D p ∈ B.component j ↔ p.2.1 = b := by
  set ei := B.collar i with hei
  set ej := B.collar j with hej
  obtain ⟨ηi, Gi, ai, hai, hηi, hGi, hηiz, hηiv, hdηi, hHηi, hXi, hGiη, hGireg, hGi97, hGi93,
    -, hGiband⟩ := ei.exists_global_height hK hδ0 hδ (ε := 1 / 1000) (by norm_num) le_rfl
  obtain ⟨ηj, Gj, aj, -, hηj, hGj, hηjz, hηjv, hdηj, hHηj, hXj, hGjη, hGjreg, -, -, hGj96,
    -⟩ := ej.exists_global_height hK hδ0 hδ (ε := 1 / 1000) (by norm_num) le_rfl
  obtain ⟨y₀, ⟨pi, hpi, hpix⟩, ⟨pj, hpj, hpjx⟩⟩ := hover
  have hpi' : pi.2.val 0 < 92 := hpi
  have hpj' : pj.2.val 0 < 92 := hpj
  have hpid : pi ∈ cuspDomain := lt_trans hpi' (by unfold cuspDepth; norm_num)
  have hpjd : pj ∈ cuspDomain := lt_trans hpj' (by unfold cuspDepth; norm_num)
  have hp : ei.toFun pi = ej.toFun pj := hpix.trans hpjx.symm
  have hcover := B.overlap_cover hij hK hδ hηi hηj le_rfl hηiz hηiv hdηi hHηi hηjz hηjv hdηj
    hHηj hpid hpjd hpi' hpj' hp
  have hlev_ij := B.overlap_levels hij hK hδ hηj le_rfl hηjz hηjv hdηj hHηj hpjd hpi' hpj' hp
  have hlev_ji := B.overlap_levels hij.symm hK hδ hηi le_rfl hηiz hηiv hdηi hHηi hpid hpj' hpi'
    hp.symm
  obtain ⟨hs1, hs2⟩ := sqrt_one_sub_add_bounds hδ
  have hXjc : ∀ x ∈ B.component j, 93 ≤ Gi x := by
    intro x hx
    by_contra hlt
    push Not at hlt
    obtain ⟨q, hq, rfl⟩ := hGi97 x (by linarith)
    exact B.not_mem_image_of_mem_component hij hx
      ⟨q, lt_trans (show q.2.val 0 < 98 from hq) (by unfold cuspDepth; norm_num), rfl⟩
  have hbd : ∀ x, W.model.IsBoundaryPoint x → x ∈ B.component i ∨ x ∈ B.component j := by
    intro x hx
    have hxb : x ∈ W.model.boundary W.Carrier := hx
    rcases hcover x with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · left
      have hqd : q ∈ cuspDomain := lt_trans (show q.2.val 0 < 97 from hq)
        (by unfold cuspDepth; norm_num)
      have hz := (ei.boundary_preimage hqd).mp hxb
      refine (Set.ext_iff.mp ei.boundary_image _).mp ⟨q.1, ?_⟩
      change ei.toFun (q.1, halfZero) = ei.toFun q
      rw [← cusp_eq_halfZero_of_height_eq_zero hz]
    · right
      have hqd : q ∈ cuspDomain := lt_trans (show q.2.val 0 < 97 from hq)
        (by unfold cuspDepth; norm_num)
      have hz := (ej.boundary_preimage hqd).mp hxb
      refine (Set.ext_iff.mp ej.boundary_image _).mp ⟨q.1, ?_⟩
      change ej.toFun (q.1, halfZero) = ej.toFun q
      rw [← cusp_eq_halfZero_of_height_eq_zero hz]
  have hregj : ∀ x, 93 < Gi x → mfderiv W.model 𝓘(ℝ, ℝ) Gj x ≠ 0 := by
    intro x hx
    refine hGjreg x ?_
    rcases hcover x with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · have hq' : q.2.val 0 < 97 := hq
      have hqd : q ∈ cuspDomain := lt_trans hq' (by unfold cuspDepth; norm_num)
      have hq93 : 9299 / 100 < q.2.val 0 := by
        by_contra hle
        push Not at hle
        linarith [hGi93 q hqd hle]
      obtain ⟨q', hq'd, hq'x, hq'z⟩ := hlev_ij q.1 (H := q.2.val 0) (by linarith) (by linarith)
      rw [← cusp_eq_lift] at hq'x
      rw [← hq'x]
      exact hGj96 q' hq'd (by linarith)
    · have hq' : q.2.val 0 < 97 := hq
      have hqd : q ∈ cuspDomain := lt_trans hq' (by unfold cuspDepth; norm_num)
      rcases lt_or_ge (q.2.val 0) (959 / 10) with hlt | hge
      · exact hGj96 q hqd hlt
      · exfalso
        obtain ⟨q', hq'd, hq'x, hq'z⟩ := hlev_ji q.1 (H := q.2.val 0) (by linarith)
          (by linarith)
        rw [← cusp_eq_lift] at hq'x
        rw [← hq'x] at hx
        linarith [hGi93 q' hq'd (by linarith)]
  have htr : ∀ x, 92 ≤ Gi x → Gi x ≤ 93 → ∃ v : TangentSpace W.model x,
      0 < (show ℝ from mfderiv W.model 𝓘(ℝ, ℝ) Gi x v) ∧
        (show ℝ from mfderiv W.model 𝓘(ℝ, ℝ) Gj x v) < 0 := by
    intro x hx1 hx2
    obtain ⟨p, hpd, rfl, hp1, hp2⟩ := hGiband x hx1 hx2
    refine ⟨mfderiv halfCollarModel W.model ei.toFun p cuspUnitVertical, ?_, ?_⟩
    · have h := ei.mfderiv_apply_of_eventuallyEq hηi hpd
        (hGiη p hpd (by linarith) (by linarith)) cuspUnitVertical
      have h2 := hηiv p hpd (by linarith) (by linarith)
      exact lt_of_lt_of_eq (lt_trans (by norm_num) h2) h.symm
    · obtain ⟨q, hqd, hqx, hqz⟩ := hlev_ij p.1 (H := p.2.val 0) (by linarith) (by linarith)
      rw [← cusp_eq_lift] at hqx
      have hq3 : 3 ≤ q.2.val 0 := by
        have hx' : ei.toFun (p.1, halfSpaceOneLift (p.2.val 0)) =
            ej.toFun (q.1, halfSpaceOneLift (q.2.val 0)) := by
          rw [← cusp_eq_lift, ← cusp_eq_lift, hqx]
        have h1 := B.height_lower_of_mem_two_collars hij p.2.2 (by linarith) q.2.2 hqd hx'
        have h2 := mul_le_mul_of_nonneg_right hs1 (by linarith : (0 : ℝ) ≤ 999 / 10 - p.2.val 0)
        have h3 := mul_le_mul_of_nonneg_right hs2 q.2.2
        nlinarith
      have hGjeq : Gj =ᶠ[𝓝 (ei.toFun p)] ηj := by
        rw [← hqx]
        exact hGjη q hqd hq3 (by linarith)
      have hηjd : MDifferentiableAt W.model 𝓘(ℝ, ℝ) ηj (ei.toFun p) :=
        (hηj _).mdifferentiableAt (by simp)
      have hed : MDifferentiableAt halfCollarModel W.model ei.toFun p :=
        (ei.contMDiffOn.contMDiffAt (isOpen_cuspDomain.mem_nhds hpd)).mdifferentiableAt (by simp)
      have hval : (show ℝ from mfderiv W.model 𝓘(ℝ, ℝ) Gj (ei.toFun p)
          (mfderiv halfCollarModel W.model ei.toFun p cuspUnitVertical)) =
          (show ℝ from mfderiv halfCollarModel 𝓘(ℝ, ℝ) (ηj ∘ ei.toFun) p cuspUnitVertical) := by
        rw [mfderiv_comp p hηjd hed, hGjeq.mfderiv_eq]
        rfl
      rw [hval]
      have hx' : ei.toFun (p.1, halfSpaceOneLift (p.2.val 0)) =
          ej.toFun (q.1, halfSpaceOneLift (q.2.val 0)) := by
        rw [← cusp_eq_lift, ← cusp_eq_lift, hqx]
      have hB := B.vertical_transversal hij hK hδ hηj le_rfl hηjz hηjv hdηj hHηj (t := p.1)
        (h := p.2.val 0) (by linarith) (by linarith) q.2.2 (by linarith) hx'
      have hpq : (p.1, halfSpaceOneLift (p.2.val 0)) = p := (cusp_eq_lift p).symm
      have hB' : (show ℝ from mfderiv halfCollarModel 𝓘(ℝ, ℝ) (ηj ∘ ei.toFun) p
          cuspUnitVertical) ≤ -7 / 10 := by
        have h3 := hB
        rwa [hpq] at h3
      exact lt_of_le_of_lt hB' (by norm_num)
  obtain ⟨u, C, a, b, hab, hu, hureg, -, -, D, hDu, hDi, hDj⟩ :=
    ei.exists_diffeomorph_torus_Icc_of_two_collars ej (Fi := Gi) (Fj := Gj) (c₁ := 92) (c₂ := 93)
      (by norm_num) hGi hGj hXi (by linarith) hXj hXjc hbd
      (fun x hx => hGireg x (by linarith)) hregj htr
  exact ⟨u, a, b, hab, hu, hureg, D, hDu, hDi, hDj⟩

theorem NearlyCuspidalBoundary.product_diffeomorph_or_separated_collars [ConnectedSpace W.Carrier]
    (B : NearlyCuspidalBoundary W g K δ) (hK : 1 ≤ K) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 1000) :
    (∃ (i j : Fin B.count), i ≠ j ∧ ∃ (u : W.Carrier → ℝ) (a b : ℝ) (hab : a < b),
      ContMDiff W.model 𝓘(ℝ, ℝ) ∞ u ∧ (∀ x, mfderiv W.model 𝓘(ℝ, ℝ) u x ≠ 0) ∧
      haveI : Fact (a < b) := ⟨hab⟩
      ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) W.model (Topology.Torus × Icc a b) W.Carrier ∞,
        (∀ p, u (D p) = p.2.1) ∧ (∀ p, D p ∈ B.component i ↔ p.2.1 = a) ∧
          ∀ p, D p ∈ B.component j ↔ p.2.1 = b) ∨
    ∀ i j : Fin B.count, i ≠ j →
      Disjoint ((B.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})
        ((B.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}) ∧
      ∃ Fi Fj : W.Carrier → ℝ, ContMDiff W.model 𝓘(ℝ, ℝ) ∞ Fi ∧
        ContMDiff W.model 𝓘(ℝ, ℝ) ∞ Fj ∧ (∀ x ∈ B.component i, Fi x ≤ 90) ∧
        (∀ x ∈ B.component j, Fj x ≤ 90) ∧ Disjoint {x | Fi x ≤ 90} {y | Fj y ≤ 90} ∧
        ∀ x y, Fi x ≤ 90 → Fj y ≤ 90 → ENNReal.ofReal 1 ≤ riemannianEDistOf g x y := by
  by_cases h : ∃ (i j : Fin B.count), i ≠ j ∧
      ((B.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92} ∩
        (B.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}).Nonempty
  · obtain ⟨i, j, hij, hover⟩ := h
    exact Or.inl ⟨i, j, hij, B.product_of_overlapping_collars hK hδ0 hδ hij hover⟩
  · refine Or.inr fun i j hij => ?_
    have hdisj : Disjoint ((B.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})
        ((B.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}) := by
      rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
      exact fun hne => h ⟨i, j, hij, hne⟩
    exact ⟨hdisj, B.exists_inner_collar_functions_of_disjoint_collar_images hK hδ0 hδ hdisj⟩

end DifferentialGeometry.Geometry.Collapse
