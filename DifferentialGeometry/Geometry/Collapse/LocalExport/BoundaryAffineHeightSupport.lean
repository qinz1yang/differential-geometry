module

public import DifferentialGeometry.Analysis.Calculus.Manifold.GermDerivative
public import DifferentialGeometry.Analysis.InnerProductSpace.Coisometry
public import DifferentialGeometry.Analysis.InnerProductSpace.EuclideanOne
public import DifferentialGeometry.Analysis.LinearAlgebra.Basic
public import DifferentialGeometry.Geometry.Collapse.BoundaryCloud.AffineHeightDual
public import DifferentialGeometry.Geometry.Collapse.BoundaryCollar.CollarHeight
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspFirstExit
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAffineHeight
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCollar
public import DifferentialGeometry.Geometry.Thurston.ConstantCurvatureAtlas

@[expose] public section

set_option autoImplicit false

noncomputable section

section MoveCollarOverlap

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Collapse

universe u

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}

theorem NearlyCuspidalBoundary.not_mem_image_of_mem_component
    (B : NearlyCuspidalBoundary W g K δ) {i j : Fin B.count} (hij : i ≠ j) {y : W.Carrier}
    (hy : y ∈ B.component j) : y ∉ (B.collar i).toFun '' cuspDomain := by
  rintro ⟨p, hp, rfl⟩
  have hbd : (B.collar i).toFun p ∈ W.model.boundary W.Carrier := by
    rw [← B.covers]
    exact mem_iUnion.mpr ⟨j, hy⟩
  have hz : p.2.val 0 = 0 := ((B.collar i).boundary_preimage hp).mp hbd
  have hpi : (B.collar i).toFun p ∈ B.component i := by
    refine (Set.ext_iff.mp (B.collar i).boundary_image _).mp ⟨p.1, ?_⟩
    change (B.collar i).toFun (p.1, halfZero) = (B.collar i).toFun p
    rw [← cusp_eq_halfZero_of_height_eq_zero hz]
  exact (Set.disjoint_left.mp (B.disjoint hij)) hpi hy

theorem NearlyCuspidalBoundary.one_le_edist_of_disjoint_collar_images (B : NearlyCuspidalBoundary W g K δ)
    (hδ : δ ≤ 1 / 2) {i j : Fin B.count}
    (hdisj : Disjoint ((B.collar i).toFun '' {p : CuspHalfSpace | p.2.val 0 < 92})
      ((B.collar j).toFun '' {p : CuspHalfSpace | p.2.val 0 < 92}))
    {x y : W.Carrier} (hx : x ∈ (B.collar i).toFun '' {p : CuspHalfSpace | p.2.val 0 ≤ 181 / 2})
    (hy : y ∈ (B.collar j).toFun '' {p : CuspHalfSpace | p.2.val 0 < 92}) :
    ENNReal.ofReal 1 ≤ riemannianEDistOf g x y := by
  obtain ⟨p, hp, rfl⟩ := hx
  have hp' : p.2.val 0 ≤ 181 / 2 := hp
  have hy' : y ∉ (B.collar i).toFun '' {p : CuspHalfSpace | p.2.val 0 < 92} :=
    fun h => Set.disjoint_left.mp hdisj h hy
  have h := (B.collar i).ofReal_le_riemannianEDistOf_of_not_mem_image_height_lt
    (h := 92) (by norm_num [cuspDepth]) (by linarith) hy'
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) h
  have hs : 7 / 10 ≤ Real.sqrt (1 - δ) := by
    rw [show (7 / 10 : ℝ) = Real.sqrt ((7 / 10) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by linarith)
  nlinarith

theorem NearlyCuspidalBoundary.disjoint_sublevels_and_one_le_edist_of_disjoint_collar_images (B : NearlyCuspidalBoundary W g K δ) (hδ : δ ≤ 1 / 2)
    {i j : Fin B.count}
    (hdisj : Disjoint ((B.collar i).toFun '' {p : CuspHalfSpace | p.2.val 0 < 92})
      ((B.collar j).toFun '' {p : CuspHalfSpace | p.2.val 0 < 92}))
    {Fi Fj : W.Carrier → ℝ}
    (hFi : ∀ y, Fi y ≤ 90 → y ∈ (B.collar i).toFun '' {p : CuspHalfSpace | p.2.val 0 ≤ 181 / 2})
    (hFj : ∀ y, Fj y ≤ 90 → y ∈ (B.collar j).toFun '' {p : CuspHalfSpace | p.2.val 0 ≤ 181 / 2}) :
    Disjoint {x | Fi x ≤ 90} {y | Fj y ≤ 90} ∧
      ∀ x y, Fi x ≤ 90 → Fj y ≤ 90 → ENNReal.ofReal 1 ≤ riemannianEDistOf g x y := by
  have hsep : ∀ x y, Fi x ≤ 90 → Fj y ≤ 90 → ENNReal.ofReal 1 ≤ riemannianEDistOf g x y := by
    intro x y hx hy
    obtain ⟨q, hq, rfl⟩ := hFj y hy
    have hq' : q.2.val 0 ≤ 181 / 2 := hq
    exact B.one_le_edist_of_disjoint_collar_images hδ hdisj (hFi x hx) ⟨q, (by linarith : q.2.val 0 < 92), rfl⟩
  refine ⟨Set.disjoint_left.mpr fun x hx hx' => ?_, hsep⟩
  have h := hsep x x hx hx'
  rw [riemannianEDistOf_self] at h
  have h1 : (0 : ℝ≥0∞) < ENNReal.ofReal 1 := by norm_num
  exact absurd (h1.trans_le h) (lt_irrefl 0)

theorem CuspEmbedding.sublevel_subset {X : Set W.Carrier} (e : CuspEmbedding W g K δ X)
    (hK : 1 ≤ K) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 1000) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) :
    ∃ (η F : W.Carrier → ℝ) (a : ℝ) (har : a < 90), ContMDiff W.model 𝓘(ℝ, ℝ) ∞ η ∧
      ContMDiff W.model 𝓘(ℝ, ℝ) ∞ F ∧
      (∀ p ∈ cuspDomain, 2 ≤ p.2.val 0 → p.2.val 0 ≤ 98 → |η (e.toFun p) - p.2.val 0| < ε) ∧
      (∀ y, F y ≤ 90 → ∃ p ∈ cuspDomain, e.toFun p = y ∧ p.2.val 0 ≤ 90 + ε) ∧
      ∃ cs : ChartedSpace (EuclideanHalfSpace 3) {x : W.Carrier // F x ≤ 90},
        letI := cs
        IsManifold (𝓡∂ 3) ∞ {x : W.Carrier // F x ≤ 90} ∧
        (∀ y : {x : W.Carrier // F x ≤ 90}, (𝓡∂ 3).IsBoundaryPoint y ↔
          (y.1 ∈ X ∨ F y.1 = 90)) ∧
        haveI : Fact (a < 90) := ⟨har⟩
        ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) (𝓡∂ 3) (Topology.Torus × Icc a 90)
            {x : W.Carrier // F x ≤ 90} ∞,
          (∀ p, F (D p).1 = p.2.1) ∧ ∀ p, (D p).1 ∈ X ↔ p.2.1 = a := by
  obtain ⟨η, F, a, har, hη, hF, hb, -, hchar, cs, hman, -, hbd, D, hD⟩ :=
    e.exists_smooth_height_and_sublevel_diffeomorph_with_c2_bounds hK hδ0 hδ hε hε1
  refine ⟨η, F, a, har, hη, hF, fun p hp h2 h98 => (hb p hp h2 h98).1, ?_, cs, hman, hbd, D, hD⟩
  intro y hy
  obtain ⟨p, hp, rfl, hcase⟩ := (hchar y).mp hy
  refine ⟨p, hp, rfl, ?_⟩
  rcases hcase with h2 | ⟨h98, hη90⟩
  · linarith
  · rcases le_or_gt (p.2.val 0) 2 with h2 | h2
    · linarith
    · have h := (hb p hp h2.le h98).1
      linarith [(abs_lt.mp h).1]

end DifferentialGeometry.Geometry.Collapse
end
end
end MoveCollarOverlap

section MoveSupportListsCollar

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function Bundle Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.Topology.Manifold DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

universe u

section FirstExit

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
  {X : Set W.Carrier}

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem CuspEmbedding.exists_abs_height_sub_lt_of_edist_lt (e : CuspEmbedding W g K δ X)
    {p : CuspHalfSpace} {s : ℝ} (hs : 0 < s) (hps : p.2.val 0 + s < cuspDepth) {y : W.Carrier}
    (hy : riemannianEDistOf g (e.toFun p) y < ENNReal.ofReal (Real.sqrt (1 - δ) * s)) :
    ∃ q ∈ cuspDomain, e.toFun q = y ∧ |q.2.val 0 - p.2.val 0| < s := by
  let : RiemannianBundle (fun x : W.Carrier => TangentSpace W.model x) := ⟨g.toRiemannianMetric⟩
  by_contra hcon
  have hy' : y ∉ e.toFun '' {q : CuspHalfSpace | p.2.val 0 - s < q.2.val 0 ∧
      q.2.val 0 < p.2.val 0 + s} := by
    rintro ⟨q, hq, rfl⟩
    exact hcon ⟨q, lt_trans hq.2 hps, rfl, abs_lt.mpr ⟨by linarith [hq.1], by linarith [hq.2]⟩⟩
  change Manifold.riemannianEDist W.model (e.toFun p) y < _ at hy
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hy
  have hy'' : γ 1 ∉ e.toFun '' {q : CuspHalfSpace | p.2.val 0 - s < q.2.val 0 ∧
      q.2.val 0 < p.2.val 0 + s} := by
    rw [hγ1]
    exact hy'
  obtain ⟨q, -, hqside, hq⟩ := e.exists_exit_le_pathELength hγ hps (by linarith) (by linarith)
    hγ0 hy''
  have hqs : |q.2.val 0 - p.2.val 0| = s := by
    rcases hqside with h | h
    · rw [h, show p.2.val 0 - s - p.2.val 0 = -s by ring, abs_neg, abs_of_pos hs]
    · rw [h, show p.2.val 0 + s - p.2.val 0 = s by ring, abs_of_pos hs]
  rw [hqs] at hq
  exact absurd (lt_of_le_of_lt hq hlen) (lt_irrefl _)

end FirstExit

namespace BoundaryCollar

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier}
  {K : ℕ} {A : ℝ → ℝ} {w₀ ε : ℝ}

theorem exists_of_mem_tsupport_block (P : BoundaryCollar W g K A w₀ ε)
    {b : Fin P.cusp.count} {x : W.Carrier} (hx : x ∈ tsupport (P.block b)) :
    ∃ p ∈ cuspDomain, (P.cusp.collar b).toFun p = x ∧ 20 - ε ≤ p.2.val 0 ∧
      p.2.val 0 ≤ 90 + ε := by
  obtain ⟨p, hp, rfl⟩ := P.tsupport_block_subset b hx
  have hp98 : p.2.val 0 ≤ 98 := by linarith [hp.2, P.tolerance_le_one]
  exact ⟨p, cusp_mem_cuspDomain_of_le (b := 98) (by norm_num [cuspDepth]) hp98, rfl, hp.1, hp.2⟩

theorem one_le_edist_of_mem_tsupport_block (P : BoundaryCollar W g K A w₀ ε)
    (hε : ε ≤ 1 / 2) {i j : Fin P.cusp.count}
    (hdisj : Disjoint ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})
      ((P.cusp.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}))
    {x y : W.Carrier} (hx : x ∈ tsupport (P.block i)) (hy : y ∈ tsupport (P.block j)) :
    ENNReal.ofReal 1 ≤ riemannianEDistOf g x y := by
  obtain ⟨p, -, rfl, -, hp⟩ := P.exists_of_mem_tsupport_block hx
  obtain ⟨q, -, rfl, -, hq⟩ := P.exists_of_mem_tsupport_block hy
  exact P.cusp.one_le_edist_of_disjoint_collar_images (by linarith [P.threshold]) hdisj
    ⟨p, show p.2.val 0 ≤ 181 / 2 by linarith, rfl⟩ ⟨q, show q.2.val 0 < 92 by linarith, rfl⟩

theorem subsingleton_supports_of_edist_lt_one (P : BoundaryCollar W g K A w₀ ε)
    (hε : ε ≤ 1 / 2)
    (hdisj : ∀ i j : Fin P.cusp.count, i ≠ j →
      Disjoint ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})
        ((P.cusp.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}))
    {D : Set W.Carrier} (hD : ∀ x ∈ D, ∀ y ∈ D, riemannianEDistOf g x y < ENNReal.ofReal 1) :
    {b : Fin P.cusp.count | (tsupport (P.block b) ∩ D).Nonempty}.Subsingleton := by
  intro i hi j hj
  by_contra hij
  obtain ⟨x, hxS, hxD⟩ := hi
  obtain ⟨y, hyS, hyD⟩ := hj
  exact absurd (hD x hxD y hyD)
    (not_lt.mpr (P.one_le_edist_of_mem_tsupport_block hε (hdisj i j hij) hxS hyS))

theorem band_of_mem_tsupport_of_edist_lt (P : BoundaryCollar W g K A w₀ ε)
    (hε : ε ≤ 1 / 4) {b : Fin P.cusp.count} {x y : W.Carrier} (hx : x ∈ tsupport (P.block b))
    (hxy : riemannianEDistOf g x y < ENNReal.ofReal (1 / 250)) :
    ∃ q ∈ cuspDomain, (P.cusp.collar b).toFun q = y ∧ 19 < q.2.val 0 ∧ q.2.val 0 < 91 ∧
      19 < P.height b y ∧ P.height b y < 91 := by
  obtain ⟨p, -, rfl, hp20, hp90⟩ := P.exists_of_mem_tsupport_block hx
  have hw : 0 ≤ w₀ := (P.cusp.collar b).delta_nonneg
  have hs : (4 / 5 : ℝ) ≤ Real.sqrt (1 - w₀) := by
    rw [show (4 / 5 : ℝ) = Real.sqrt ((4 / 5) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by linarith [P.threshold])
  have hxy' : riemannianEDistOf g ((P.cusp.collar b).toFun p) y <
      ENNReal.ofReal (Real.sqrt (1 - w₀) * (1 / 200)) :=
    hxy.trans_le (ENNReal.ofReal_le_ofReal (by nlinarith))
  obtain ⟨q, hq, rfl, hqp⟩ := (P.cusp.collar b).exists_abs_height_sub_lt_of_edist_lt
    (s := 1 / 200) (by norm_num) (by norm_num [cuspDepth]; linarith) hxy'
  obtain ⟨hqp1, hqp2⟩ := abs_lt.mp hqp
  have hη := abs_lt.mp (P.height_contract b q hq (by linarith) (by linarith)).1
  refine ⟨q, hq, rfl, by linarith, by linarith, by linarith, by linarith⟩

theorem reference_domain (P : BoundaryCollar W g K A w₀ ε) (hε : ε ≤ 1 / 4)
    {ρ : W.Carrier → ℝ} (hρ : ∀ x, 0 < ρ x) {Λ r C L : ℝ} (hΛ : 0 ≤ Λ)
    (hlip : ∀ x y, ENNReal.ofReal |ρ x - ρ y| ≤ ENNReal.ofReal Λ * riemannianEDistOf g x y)
    (hsmall : ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
      ρ ((P.cusp.collar i).toFun q) < r)
    (hL : 0 < L) (hC : C ≤ 95 / 100 * L) (hΛC : Λ * C ≤ 1 / 2) (hr : r * (1000 * L) < 1)
    {p : W.Carrier} {b : Fin P.cusp.count}
    (hmeet : ∃ x ∈ tsupport (P.block b), riemannianEDistOf g p x < ENNReal.ofReal (C * ρ p)) :
    ρ p < 2 * r ∧ ∀ y, riemannianEDistOf g p y < ENNReal.ofReal (C * ρ p) →
      ∃ q ∈ cuspDomain, (P.cusp.collar b).toFun q = y ∧ 19 < q.2.val 0 ∧ q.2.val 0 < 91 ∧
        19 < P.height b y ∧ P.height b y < 91 := by
  obtain ⟨x, hx, hpx⟩ := hmeet
  have hρp := hρ p
  have hCρ : 0 < C * ρ p := by
    by_contra hle
    push Not at hle
    rw [ENNReal.ofReal_of_nonpos hle] at hpx
    exact absurd hpx (not_lt.mpr bot_le)
  have hC0 : 0 < C := pos_of_mul_pos_left hCρ hρp.le
  have hρx : ρ x < r := by
    obtain ⟨q, -, rfl, -, hq⟩ := P.exists_of_mem_tsupport_block hx
    exact hsmall b q (by linarith [P.tolerance_le_one])
  have hdiff : |ρ p - ρ x| ≤ Λ * (C * ρ p) := by
    have h1 : ENNReal.ofReal |ρ p - ρ x| ≤ ENNReal.ofReal (Λ * (C * ρ p)) := by
      rw [ENNReal.ofReal_mul hΛ]
      exact (hlip p x).trans (by gcongr)
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have hρ2 : ρ p < 2 * r := by
    have h2 : Λ * (C * ρ p) ≤ 1 / 2 * ρ p := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hΛC hρp.le
    have h3 := (abs_le.mp hdiff).2
    linarith
  refine ⟨hρ2, fun y hy => P.band_of_mem_tsupport_of_edist_lt hε hx ?_⟩
  have htri : riemannianEDistOf g x y ≤ riemannianEDistOf g p x + riemannianEDistOf g p y := by
    rw [riemannianEDistOf_comm g p x]
    exact riemannianEDistOf_triangle g x p y
  have hsum : riemannianEDistOf g p x + riemannianEDistOf g p y <
      ENNReal.ofReal (C * ρ p) + ENNReal.ofReal (C * ρ p) :=
    ENNReal.add_lt_add hpx hy
  rw [← ENNReal.ofReal_add hCρ.le hCρ.le] at hsum
  refine htri.trans_lt (hsum.trans_le (ENNReal.ofReal_le_ofReal ?_))
  have h4 : C * ρ p ≤ 95 / 100 * L * ρ p := mul_le_mul_of_nonneg_right hC hρp.le
  have h5 : L * ρ p ≤ L * (2 * r) := mul_le_mul_of_nonneg_left hρ2.le hL.le
  nlinarith

theorem subsingleton_supports_meeting_reference_domain (P : BoundaryCollar W g K A w₀ ε)
    (hε : ε ≤ 1 / 4)
    (hdisj : ∀ i j : Fin P.cusp.count, i ≠ j →
      Disjoint ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})
        ((P.cusp.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}))
    {ρ : W.Carrier → ℝ} (hρ : ∀ x, 0 < ρ x) {Λ r C L : ℝ} (hΛ : 0 ≤ Λ)
    (hlip : ∀ x y, ENNReal.ofReal |ρ x - ρ y| ≤ ENNReal.ofReal Λ * riemannianEDistOf g x y)
    (hsmall : ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
      ρ ((P.cusp.collar i).toFun q) < r)
    (hL : 0 < L) (hC : C ≤ 95 / 100 * L) (hΛC : Λ * C ≤ 1 / 2) (hr : r * (1000 * L) < 1)
    (p : W.Carrier) :
    {b : Fin P.cusp.count | ∃ x ∈ tsupport (P.block b),
      riemannianEDistOf g p x < ENNReal.ofReal (C * ρ p)}.Subsingleton := by
  intro i hi j hj
  by_contra hij
  obtain ⟨x, hxS, hxD⟩ := hi
  obtain ⟨y, hyS, hyD⟩ := hj
  have hsep := P.one_le_edist_of_mem_tsupport_block (by linarith) (hdisj i j hij) hxS hyS
  have hρ2 := (P.reference_domain hε hρ hΛ hlip hsmall hL hC hΛC hr ⟨x, hxS, hxD⟩).1
  have hCρ : 0 < C * ρ p := by
    by_contra hle
    push Not at hle
    rw [ENNReal.ofReal_of_nonpos hle] at hxD
    exact absurd hxD (not_lt.mpr bot_le)
  have htri : riemannianEDistOf g x y ≤
      riemannianEDistOf g p x + riemannianEDistOf g p y := by
    rw [riemannianEDistOf_comm g p x]
    exact riemannianEDistOf_triangle g x p _
  have hsum := ENNReal.add_lt_add hxD hyD
  rw [← ENNReal.ofReal_add hCρ.le hCρ.le] at hsum
  have hlt : 2 * (C * ρ p) < 1 := by
    have h4 : C * ρ p ≤ 95 / 100 * L * ρ p := mul_le_mul_of_nonneg_right hC (hρ p).le
    have h5 : L * ρ p ≤ L * (2 * r) := mul_le_mul_of_nonneg_left hρ2.le hL.le
    nlinarith
  have hfin := htri.trans_lt (hsum.trans_le (ENNReal.ofReal_le_ofReal (by linarith :
    C * ρ p + C * ρ p ≤ 1)))
  exact absurd (hsep.trans_lt hfin) (lt_irrefl _)

theorem mvfderiv_eq_zero_of_not_mem_tsupport {F : W.Carrier → ℝ × ℝ} {x : W.Carrier}
    (hx : x ∉ tsupport F) (u : TangentSpace W.model x) : mvfderiv W.model F x u = 0 := by
  have hev : F =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  rw [DifferentialGeometry.Analysis.mvfderiv_congr hev u, mvfderiv_const]
  rfl

theorem norm_mvfderiv_block_le (P : BoundaryCollar W g K A w₀ ε) (hε : ε ≤ 1 / 1000)
    {P₀ : ℝ} (hP₀ : ∀ t, ‖fderiv ℝ boundaryBlock t‖ ≤ P₀) (b : Fin P.cusp.count)
    (x : W.Carrier) (u : TangentSpace W.model x) :
    ‖mvfderiv W.model (P.block b) x u‖ ≤ (1 + 1 / 200) * P₀ * Real.sqrt (g.inner x u u) := by
  have hP0 : 0 ≤ P₀ := (norm_nonneg _).trans (hP₀ 0)
  by_cases hx : x ∈ tsupport (P.block b)
  · obtain ⟨p, hp, rfl, hp20, hp90⟩ := P.exists_of_mem_tsupport_block hx
    have hO : IsOpen ((P.cusp.collar b).toFun '' {q : CuspHalfSpace | 2 < q.2.val 0 ∧ q.2.val 0 < 98}) :=
      (P.cusp.collar b).isOpen_image ((isOpen_lt continuous_const continuous_cusp_height).inter
        (isOpen_lt continuous_cusp_height continuous_const))
        fun q hq => cusp_mem_cuspDomain_of_le (b := 98) (by norm_num [cuspDepth]) hq.2.le
    have hmem : (P.cusp.collar b).toFun p ∈ (P.cusp.collar b).toFun '' {q : CuspHalfSpace | 2 < q.2.val 0 ∧ q.2.val 0 < 98} :=
      ⟨p, ⟨by linarith [P.tolerance_le_one], by linarith [P.tolerance_le_one]⟩, rfl⟩
    have hev : P.block b =ᶠ[𝓝 ((P.cusp.collar b).toFun p)] fun y => boundaryBlock (P.height b y) := by
      filter_upwards [hO.mem_nhds hmem] with y hy
      exact indicator_of_mem hy _
    have hηd : MDifferentiableAt W.model 𝓘(ℝ, ℝ) (P.height b) ((P.cusp.collar b).toFun p) :=
      (P.contMDiff_height b _).mdifferentiableAt (by simp)
    have hBd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) boundaryBlock (P.height b ((P.cusp.collar b).toFun p)) :=
      ((contDiff_boundaryBlock.differentiable (by simp)) _).mdifferentiableAt
    have hval : mvfderiv W.model (P.block b) ((P.cusp.collar b).toFun p) u =
        fderiv ℝ boundaryBlock (P.height b ((P.cusp.collar b).toFun p))
          (mvfderiv W.model (P.height b) ((P.cusp.collar b).toFun p) u) := by
      have h2 : mvfderiv W.model (boundaryBlock ∘ P.height b) ((P.cusp.collar b).toFun p) u =
          mvfderiv 𝓘(ℝ, ℝ) boundaryBlock (P.height b ((P.cusp.collar b).toFun p))
            (mfderiv W.model 𝓘(ℝ, ℝ) (P.height b) ((P.cusp.collar b).toFun p) u) :=
        mvfderiv_comp_apply _ hBd hηd u
      rw [mvfderiv_eq_fderiv] at h2
      rw [DifferentialGeometry.Analysis.mvfderiv_congr hev u]
      exact h2
    rw [hval]
    have hd := ((P.cusp.collar b).smooth_height_differential_bounds_of_contract (by linarith [P.threshold])
      (P.contMDiff_height b) P.tolerance_pos.le hε hp
      (P.height_contract b p hp (by linarith) (by linarith)).2.1).1 u
    calc ‖fderiv ℝ boundaryBlock (P.height b ((P.cusp.collar b).toFun p))
            (mvfderiv W.model (P.height b) ((P.cusp.collar b).toFun p) u)‖
        ≤ ‖fderiv ℝ boundaryBlock (P.height b ((P.cusp.collar b).toFun p))‖ *
            ‖mvfderiv W.model (P.height b) ((P.cusp.collar b).toFun p) u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ P₀ * ((1 + 1 / 200) * Real.sqrt (g.inner ((P.cusp.collar b).toFun p) u u)) := by
          rw [Real.norm_eq_abs]
          exact mul_le_mul (hP₀ _) hd (abs_nonneg _) hP0
      _ = (1 + 1 / 200) * P₀ * Real.sqrt (g.inner ((P.cusp.collar b).toFun p) u u) := by ring
  · rw [mvfderiv_eq_zero_of_not_mem_tsupport hx, norm_zero]
    positivity

theorem sum_norm_mvfderiv_block_le (P : BoundaryCollar W g K A w₀ ε) (hε : ε ≤ 1 / 1000)
    (hdisj : ∀ i j : Fin P.cusp.count, i ≠ j →
      Disjoint ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})
        ((P.cusp.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}))
    {P₀ : ℝ} (hP₀ : ∀ t, ‖fderiv ℝ boundaryBlock t‖ ≤ P₀) (x : W.Carrier)
    (u : TangentSpace W.model x) :
    ∑ b, ‖mvfderiv W.model (P.block b) x u‖ ≤ (1 + 1 / 200) * P₀ * Real.sqrt (g.inner x u u) := by
  classical
  have hP0 : 0 ≤ P₀ := (norm_nonneg _).trans (hP₀ 0)
  by_cases h : ∃ b₀, x ∈ tsupport (P.block b₀)
  · obtain ⟨b₀, hb₀⟩ := h
    rw [Finset.sum_eq_single b₀]
    · exact P.norm_mvfderiv_block_le hε hP₀ b₀ x u
    · intro b _ hb
      have hxb : x ∉ tsupport (P.block b) := by
        intro hxb
        have h1 := P.one_le_edist_of_mem_tsupport_block (by linarith) (hdisj b b₀ hb) hxb hb₀
        rw [riemannianEDistOf_self] at h1
        exact absurd h1 (not_le.mpr (by norm_num))
      rw [mvfderiv_eq_zero_of_not_mem_tsupport hxb, norm_zero]
    · intro hb
      exact absurd (Finset.mem_univ b₀) hb
  · push Not at h
    rw [Finset.sum_eq_zero fun b _ => by rw [mvfderiv_eq_zero_of_not_mem_tsupport (h b), norm_zero]]
    positivity

end BoundaryCollar

end DifferentialGeometry.Geometry.Collapse
end
end
end MoveSupportListsCollar

section MoveBoundaryAffineHeightWitness

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry.MetricGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

namespace DifferentialGeometry.Geometry.Collapse

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem exists_axis_witness {X Y : Type*} [MetricSpace X] [MetricSpace Y] {m : ℕ} {p : X}
    {a : Y} {ε : ℝ}
    (ψ : KleinerLottApprox p (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin m)), a)) ε)
    (hε : ε ≤ 1 / 10000) (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin 1))
    (hA : A.comp (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.id ℝ _) {L r : ℝ}
    (hL : 0 < L) (hLr : L + r + 1 ≤ ε⁻¹ / 2) (x : X) (hx : dist x p < r) :
    ∃ y : X, dist y p < L + r + 3 * ε ∧ |dist x y - L| ≤ 3 * ε ∧
      |A ((ψ.toFun y).fst - (ψ.toFun x).fst) 0 - L| < 2 * ε := by
  have hεpos := ψ.error_pos
  obtain ⟨hAv, hv1⟩ := DifferentialGeometry.Analysis.adjoint_single A hA
  set v₀ := ContinuousLinearMap.adjoint A (EuclideanSpace.single 0 1) with hv₀
  set T : WithLp 2 (EuclideanSpace ℝ (Fin m) × Y) :=
    WithLp.toLp 2 ((ψ.toFun x).fst + L • v₀, (ψ.toFun x).snd) with hT
  have hεi : 10000 ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hεpos]
    linarith only [hε]
  have hxb : x ∈ ball p ε⁻¹ := mem_ball.mpr (by linarith only [hx, hLr, hL, hεi])
  have hTx : dist T (ψ.toFun x) = L := by
    have hsnd : T.snd = (ψ.toFun x).snd := rfl
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [WithLp.prod_dist_eq_add (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal), hsnd, dist_self, h2,
      Real.zero_rpow (by norm_num), add_zero, Real.rpow_two, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq dist_nonneg]
    change dist ((ψ.toFun x).fst + L • v₀) (ψ.toFun x).fst = L
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hv1, mul_one, Real.norm_eq_abs,
      abs_of_pos hL]
  have hxq := (abs_le.mp (ψ.radial_error x hxb)).2
  have hTq : dist T (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin m)), a)) < ε⁻¹ - ε := by
    have := dist_triangle T (ψ.toFun x) (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin m)), a))
    linarith only [this, hTx, hxq, hx, hLr, hε, hεi]
  obtain ⟨y, hyb, hTy⟩ := ψ.coverage_witness T hTq
  have hdist := ψ.distortion x hxb y hyb
  have hψ1 := dist_triangle (ψ.toFun x) T (ψ.toFun y)
  have hψ2 := dist_triangle (ψ.toFun x) (ψ.toFun y) T
  rw [dist_comm T (ψ.toFun x)] at hTx
  rw [dist_comm (ψ.toFun y) T] at hψ2
  have hψ3 : |dist x y - L| ≤ 3 * ε := by
    rw [abs_le] at hdist ⊢
    constructor <;> linarith only [hdist.1, hdist.2, hψ1, hψ2, hTx, hTy]
  refine ⟨y, ?_, hψ3, ?_⟩
  · have h1 := dist_triangle y x p
    rw [dist_comm y x] at h1
    have h2 := (abs_le.mp hψ3).2
    linarith only [h1, h2, hx]
  · have hsplit : (ψ.toFun y).fst - (ψ.toFun x).fst = L • v₀ + ((ψ.toFun y).fst - T.fst) := by
      change (ψ.toFun y).fst - (ψ.toFun x).fst =
        L • v₀ + ((ψ.toFun y).fst - ((ψ.toFun x).fst + L • v₀))
      abel
    have hAe : A (L • v₀) 0 = L := by
      rw [map_smul, hAv]
      simp
    have herr : |A ((ψ.toFun y).fst - T.fst) 0| < 2 * ε := by
      have h1 : |A ((ψ.toFun y).fst - T.fst) 0| ≤ ‖(ψ.toFun y).fst - T.fst‖ :=
        DifferentialGeometry.Analysis.abs_row_apply_le A ((_root_.ContinuousLinearMap.norm_le_one_of_comp_adjoint A hA)) _
      have h2 : ‖(ψ.toFun y).fst - T.fst‖ ≤ dist (ψ.toFun y) T := by
        rw [← dist_eq_norm]
        exact WithLp.dist_fst_le _ _
      rw [dist_comm] at hTy
      linarith only [h1, h2, hTy, hεpos]
    rw [hsplit, map_add, PiLp.add_apply, hAe, add_sub_cancel_left]
    exact herr

theorem exists_axis_witness_raw {X Y : Type*} [MetricSpace X] [MetricSpace Y] {m : ℕ}
    {p : X} {a : Y} {ε : ℝ}
    (ψ : KleinerLottApprox p (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin m)), a)) ε)
    (hε : ε ≤ 1 / 10000) (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin 1))
    (hA : A.comp (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.id ℝ _) {L r E : ℝ}
    (hL : 0 < L) (hLr : L + r + 1 ≤ ε⁻¹ / 2) (u : X → ℝ)
    (hraw : ∀ y, dist y p < L + r + 1 → |u y - A (ψ.toFun y).fst 0| < E) (x : X)
    (hx : dist x p < r) :
    ∃ y : X, dist y p < L + r + 3 * ε ∧ |dist x y - L| ≤ 3 * ε ∧
      |A ((ψ.toFun y).fst - (ψ.toFun x).fst) 0 - L| < 2 * ε ∧
      |(u y - u x) - A ((ψ.toFun y).fst - (ψ.toFun x).fst) 0| ≤ 2 * E := by
  obtain ⟨y, hy, hxy, hAy⟩ := exists_axis_witness ψ hε A hA hL hLr x hx
  have hεpos := ψ.error_pos
  have h1 := hraw y (by linarith)
  have h2 := hraw x (by have := dist_nonneg (x := x) (y := p); linarith)
  refine ⟨y, hy, hxy, hAy, ?_⟩
  have he : (u y - u x) - A ((ψ.toFun y).fst - (ψ.toFun x).fst) 0 =
      (u y - A (ψ.toFun y).fst 0) - (u x - A (ψ.toFun x).fst 0) := by
    simp only [map_sub, PiLp.sub_apply]
    ring
  rw [he]
  calc _ ≤ |u y - A (ψ.toFun y).fst 0| + |u x - A (ψ.toFun x).fst 0| := abs_sub _ _
    _ ≤ 2 * E := by linarith

section Slopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem differential_of_witness (g : SmoothRiemannianMetric I M) (x : M)
    (f h : TangentSpace I x →L[ℝ] ℝ) {θ δ₀ δ₁ γ E β L ℓ Δu Δa : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1)
    (h0 : 0 ≤ δ₀) (h1 : 0 ≤ δ₁) (hγ : 0 ≤ γ) (hE : 0 ≤ E) (hβ : 0 ≤ β)
    (hbud : δ₀ + δ₁ + γ + 2 * E + 5 * β ≤ θ ^ 2 / 100000)
    (hf : ∀ u : TangentSpace I x, |f u| ≤ (1 + δ₀) * Real.sqrt (g.inner x u u))
    (hh : ∀ u : TangentSpace I x, |h u| ≤ (1 + δ₀) * Real.sqrt (g.inner x u u))
    (w : TangentSpace I x) (hw : g.inner x w w = 1) (hℓ1 : 1 ≤ ℓ) (hℓ : |ℓ - L| ≤ 3 * β)
    (hfs : |f w - Δu / ℓ| ≤ δ₁) (hhs : |h w - Δa / ℓ| ≤ γ) (hΔ : |Δu - Δa| ≤ 2 * E)
    (ha : |Δa - L| ≤ 2 * β) :
    ∃ θ' < θ, ∀ u : TangentSpace I x, |f u - h u| ≤ θ' * Real.sqrt (g.inner x u u) := by
  have hℓpos : 0 < ℓ := by linarith
  have hℓL := (abs_le.mp hℓ).2
  have haL := (abs_le.mp ha).1
  have hΔl := (abs_le.mp hΔ).1
  have hs₂ : 1 - (5 * β + 2 * E) ≤ Δa / ℓ := by
    rw [le_div_iff₀ hℓpos]
    nlinarith
  have hs₁ : 1 - (5 * β + 2 * E) ≤ Δu / ℓ := by
    rw [le_div_iff₀ hℓpos]
    nlinarith
  exact exists_lt_abs_sub_le_of_slopes g x f h hθ hθ1 h0 h1 hγ (by positivity)
    (by linarith) hf hh w hw hfs hhs hs₁ hs₂

end Slopes

section Direction

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X]

theorem exists_test_direction (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
    (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) {R : ℝ}
    (hR : 0 < R) (x z : X) (hxz : x ≠ z) :
    let hMc : CompleteSpace X := ‹CompleteSpace X›
    letI := mX.rescale R⁻¹ (inv_pos.mpr hR)
    letI := radialScaledBundle g R⁻¹ (inv_pos.mpr hR)
    letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
      Bundle.instIsContinuousRiemannianBundle ((scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g).toContinuousRiemannianMetric)
    letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
      radialScaledManifold (m := mX) g hmetric R⁻¹ (inv_pos.mpr hR)
    letI : CompleteSpace X := (mX.rescale_completeSpace_iff R⁻¹ (inv_pos.mpr hR)).mpr hMc
    let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
      scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g
    have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) gR := isMetricNorm_of_riemannianBundle gR
    ∃ w : TangentSpace 𝓘(ℝ, E3) x, gR.inner x w w = 1 ∧
      intrinsicGeodesic gR hnR x w (dist x z) = z := by
  have hMc : CompleteSpace X := ‹CompleteSpace X›
  let mR := mX.rescale R⁻¹ (inv_pos.mpr hR)
  let _ := radialScaledBundle g R⁻¹ (inv_pos.mpr hR)
  let _ : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g).toContinuousRiemannianMetric)
  let _ : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric R⁻¹ (inv_pos.mpr hR)
  let _ : CompleteSpace X := (mX.rescale_completeSpace_iff R⁻¹ (inv_pos.mpr hR)).mpr hMc
  let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
    scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g
  have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) gR := isMetricNorm_of_riemannianBundle gR
  change ∃ w : TangentSpace 𝓘(ℝ, E3) x, gR.inner x w w = 1 ∧
    intrinsicGeodesic gR hnR x w (@dist X mR.toDist x z) = z
  obtain ⟨v, hv, hlen⟩ := minExp_of_ne_top gR hnR x z (by
    rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, E3))]
    exact edist_ne_top x z)
  rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, E3)), @edist_dist X mR.toPseudoMetricSpace,
    ENNReal.toReal_ofReal (@dist_nonneg X mR.toPseudoMetricSpace x z)] at hlen
  set d := @dist X mR.toDist x z with hd
  have hdpos : 0 < d := (@dist_pos X mR x z).mpr hxz
  have hvv : gR.inner x v v = d ^ 2 := by
    rw [← hlen, Real.sq_sqrt (metric_inner_self_nonneg gR x v)]
  refine ⟨d⁻¹ • v, ?_, ?_⟩
  · have h1 : gR.inner x (d⁻¹ • v) (d⁻¹ • v) = d⁻¹ * (d⁻¹ * gR.inner x v v) := by
      simp only [map_smul, smul_apply, smul_eq_mul]
    rw [h1, hvv]
    field_simp
  · rw [← intrinsicGeodesic_smul gR hnR x (d⁻¹ • v) d, smul_smul, mul_inv_cancel₀ hdpos.ne',
      one_smul]
    exact hv

end Direction

end DifferentialGeometry.Geometry.Collapse
end
end
end MoveBoundaryAffineHeightWitness

