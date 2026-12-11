module

public import DifferentialGeometry.Analysis.Calculus.Cutoff.BoundaryBlockProfile
public import DifferentialGeometry.Geometry.Collapse.BoundaryCollar.InnerCollarSublevel
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspBoundaryBandUpperDistance
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspFiniteCurvature
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspFirstExit
public import DifferentialGeometry.Geometry.Hyperbolic.CuspTorusArea
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspCollarBounds
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPremises

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

universe u

section Kernels

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
  {X : Set W.Carrier}

theorem CuspEmbedding.exists_height_mem_of_edist_lt_one (e : CuspEmbedding W g K δ X)
    (hδ : δ ≤ 3 / 4) {p : CuspHalfSpace} (hp : p.2.val 0 ≤ 91) {x : W.Carrier}
    (hx : riemannianEDistOf g (e.toFun p) x < 1)
    (h9 : ENNReal.ofReal 9 < distanceToBoundary W g x) :
    ∃ q ∈ cuspDomain, e.toFun q = x ∧ 6 < q.2.val 0 ∧ q.2.val 0 < 93 := by
  have hmem : x ∈ e.toFun '' {q : CuspHalfSpace | q.2.val 0 < 93} := by
    by_contra hnot
    have h1 := e.ofReal_le_riemannianEDistOf_of_not_mem_image_height_lt
      (h := 93) (by norm_num [cuspDepth]) (p := p) (by linarith) hnot
    have hs : (1 / 2 : ℝ) ≤ Real.sqrt (1 - δ) := by
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have hge : (1 : ℝ) ≤ Real.sqrt (1 - δ) * (93 - p.2.val 0) := by
      nlinarith [Real.sqrt_nonneg (1 - δ)]
    have : (1 : ℝ≥0∞) ≤ riemannianEDistOf g (e.toFun p) x := by
      calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := _root_.ENNReal.ofReal_one.symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal hge
        _ ≤ _ := h1
    exact absurd hx (not_lt.mpr this)
  obtain ⟨q, hq93, rfl⟩ := hmem
  have hq : q ∈ cuspDomain := cusp_mem_cuspDomain_of_le (b := 93) (by norm_num [cuspDepth])
    (le_of_lt hq93)
  refine ⟨q, hq, rfl, ?_, hq93⟩
  have hbd : e.toFun (q.1, halfZero) ∈ W.model.boundary W.Carrier :=
    (e.boundary_preimage (mem_cuspDomain_halfZero q.1)).mpr Topology.ThreeManifold.halfZero_coord
  have hle : distanceToBoundary W g (e.toFun q) ≤
      riemannianEDistOf g (e.toFun q) (e.toFun (q.1, halfZero)) :=
    iInf_le (fun b : W.model.boundary W.Carrier => riemannianEDistOf g (e.toFun q) b) ⟨_, hbd⟩
  have hup := e.riemannianEDistOf_le_flat hq (mem_cuspDomain_halfZero q.1)
  rw [riemannianEDistOf_self, ENNReal.toReal_zero] at hup
  have hz0 : 0 ≤ q.2.val 0 := q.2.2
  have hsq : Real.sqrt ((q.2.val 0 - (halfZero : EuclideanHalfSpace 1).val 0) ^ 2 + 0 ^ 2) =
      q.2.val 0 := by
    rw [Topology.ThreeManifold.halfZero_coord, sub_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hz0]
  change riemannianEDistOf g (e.toFun q) (e.toFun (q.1, halfZero)) ≤ ENNReal.ofReal
    (Real.sqrt (1 + δ) * Real.sqrt ((q.2.val 0 - (halfZero : EuclideanHalfSpace 1).val 0) ^ 2
      + 0 ^ 2)) at hup
  rw [hsq] at hup
  have h9' : ENNReal.ofReal 9 < ENNReal.ofReal (Real.sqrt (1 + δ) * q.2.val 0) :=
    h9.trans_le (hle.trans hup)
  have h9r : 9 < Real.sqrt (1 + δ) * q.2.val 0 :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).mp h9'
  have hs : Real.sqrt (1 + δ) < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  nlinarith [Real.sqrt_nonneg (1 + δ)]

theorem CuspEmbedding.contMDiff_indicator_boundaryBlock_height (e : CuspEmbedding W g K δ X)
    {η : W.Carrier → ℝ} (hη : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ η) {ε : ℝ} (hε1 : ε ≤ 1)
    (hZ : ∀ p ∈ cuspDomain, 2 ≤ p.2.val 0 → p.2.val 0 ≤ 98 → |η (e.toFun p) - p.2.val 0| < ε) :
    ContMDiff W.model 𝓘(ℝ, ℝ × ℝ) ∞
      ((e.toFun '' {p : CuspHalfSpace | 2 < p.2.val 0 ∧ p.2.val 0 < 98}).indicator
        (fun x => boundaryBlock (η x))) := by
  have hO : IsOpen (e.toFun '' {p : CuspHalfSpace | 2 < p.2.val 0 ∧ p.2.val 0 < 98}) :=
    e.isOpen_image ((isOpen_lt continuous_const continuous_cusp_height).inter
      (isOpen_lt continuous_cusp_height continuous_const))
      fun p hp => cusp_mem_cuspDomain_of_le (b := 98) (by norm_num [cuspDepth]) hp.2.le
  have hT : IsClosed (e.toFun '' {p : CuspHalfSpace | 20 - ε ≤ p.2.val 0 ∧ p.2.val 0 ≤ 90 + ε}) :=
    (e.isCompact_image_band (by norm_num [cuspDepth]; linarith)).isClosed
  refine contMDiff_indicator_boundaryBlock hO hT ?_ hη.contMDiffOn ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, ⟨by linarith [hp.1], by linarith [hp.2]⟩, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩ hnot
    have hpd : p ∈ cuspDomain :=
      cusp_mem_cuspDomain_of_le (b := 98) (by norm_num [cuspDepth]) hp.2.le
    have h := abs_lt.mp (hZ p hpd hp.1.le hp.2.le)
    by_cases hlow : p.2.val 0 < 20 - ε
    · exact boundaryBlock_eq_zero_of_le (by linarith)
    · by_cases hhigh : 90 + ε < p.2.val 0
      · exact boundaryBlock_eq_zero_of_ge (by linarith)
      · exact (hnot ⟨p, ⟨not_lt.mp hlow, not_lt.mp hhigh⟩, rfl⟩).elim

theorem CuspEmbedding.tsupport_indicator_boundaryBlock_height (e : CuspEmbedding W g K δ X)
    {η : W.Carrier → ℝ} {ε : ℝ} (hε1 : ε ≤ 1)
    (hZ : ∀ p ∈ cuspDomain, 2 ≤ p.2.val 0 → p.2.val 0 ≤ 98 → |η (e.toFun p) - p.2.val 0| < ε) :
    tsupport ((e.toFun '' {p : CuspHalfSpace | 2 < p.2.val 0 ∧ p.2.val 0 < 98}).indicator
        (fun x => boundaryBlock (η x))) ⊆
      e.toFun '' {p : CuspHalfSpace | 20 - ε ≤ p.2.val 0 ∧ p.2.val 0 ≤ 90 + ε} := by
  refine closure_minimal ?_ (e.isCompact_image_band (by norm_num [cuspDepth]; linarith)).isClosed
  intro x hx
  by_cases hxO : x ∈ e.toFun '' {p : CuspHalfSpace | 2 < p.2.val 0 ∧ p.2.val 0 < 98}
  · obtain ⟨p, hp, rfl⟩ := hxO
    rw [mem_support, indicator_of_mem (mem_image_of_mem e.toFun hp)] at hx
    have hpd : p ∈ cuspDomain :=
      cusp_mem_cuspDomain_of_le (b := 98) (by norm_num [cuspDepth]) hp.2.le
    have h := abs_lt.mp (hZ p hpd hp.1.le hp.2.le)
    refine ⟨p, ⟨?_, ?_⟩, rfl⟩
    · by_contra hlow
      exact hx (boundaryBlock_eq_zero_of_le (by linarith))
    · by_contra hhigh
      exact hx (boundaryBlock_eq_zero_of_ge (by linarith))
  · rw [mem_support, indicator_of_notMem hxO] at hx
    exact (hx rfl).elim

theorem mem_of_indicator_boundaryBlock_ne_zero {S : Set W.Carrier} {η : W.Carrier → ℝ}
    {x : W.Carrier} (hx : S.indicator (fun x => boundaryBlock (η x)) x ≠ 0) :
    x ∈ S ∧ 20 < η x ∧ η x < 90 := by
  by_cases hxS : x ∈ S
  · rw [indicator_of_mem hxS] at hx
    exact ⟨hxS, mem_Ioo_of_boundaryBlock_ne_zero hx⟩
  · rw [indicator_of_notMem hxS] at hx
    exact (hx rfl).elim

theorem CuspEmbedding.indicator_boundaryBlock_height_snd_eq_one (e : CuspEmbedding W g K δ X)
    {η : W.Carrier → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hZ : ∀ p ∈ cuspDomain, 2 ≤ p.2.val 0 → p.2.val 0 ≤ 98 → |η (e.toFun p) - p.2.val 0| < ε)
    {p : CuspHalfSpace} (h30 : 30 + ε ≤ p.2.val 0) (h80 : p.2.val 0 ≤ 80 - ε) :
    ((e.toFun '' {p : CuspHalfSpace | 2 < p.2.val 0 ∧ p.2.val 0 < 98}).indicator
        (fun x => boundaryBlock (η x)) (e.toFun p)).2 = 1 := by
  have hpd : p ∈ cuspDomain :=
    cusp_mem_cuspDomain_of_le (b := 98) (by norm_num [cuspDepth]) (by linarith)
  have h := abs_lt.mp (hZ p hpd (by linarith) (by linarith))
  have hmem : e.toFun p ∈ e.toFun '' {p : CuspHalfSpace | 2 < p.2.val 0 ∧ p.2.val 0 < 98} :=
    mem_image_of_mem e.toFun ⟨by linarith, by linarith⟩
  rw [indicator_of_mem hmem, boundaryBlock_snd]
  exact boundaryProfile_eq_one ⟨by linarith, by linarith⟩

end Kernels

structure BoundaryCollar (W : CompactCarrier.{u})
    (g : SmoothRiemannianMetric W.model W.Carrier) (K : ℕ) (A : ℝ → ℝ) (w₀ ε : ℝ)
    extends BoundaryCollapsePremises W g K A w₀ where
  threshold : w₀ ≤ 1 / 6408
  tolerance_pos : 0 < ε
  tolerance_le_one : ε ≤ 1
  height : Fin cusp.count → W.Carrier → ℝ
  contMDiff_height : ∀ i, ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (height i)
  height_contract : ∀ i, ∀ p ∈ cuspDomain, 2 ≤ p.2.val 0 → p.2.val 0 ≤ 98 →
    |height i ((cusp.collar i).toFun p) - p.2.val 0| < ε ∧
    (∀ v : TangentSpace halfCollarModel p,
      |(show ℝ from mfderiv halfCollarModel 𝓘(ℝ, ℝ) (height i ∘ (cusp.collar i).toFun) p v) -
          (show ℝ from v.2 0)| ≤
        ε * Real.sqrt ((cusp.collar i).cusp.metric.inner p v v)) ∧
    ∀ v w : TangentSpace halfCollarModel p,
      |(CovariantDerivative.trivial W.model W.Carrier ℝ).hessian (leviCivitaConnection g)
          (fun y => height i y - (invFunOn (cusp.collar i).toFun cuspDomain y).2.val 0)
          ((cusp.collar i).toFun p)
          (mfderiv halfCollarModel W.model (cusp.collar i).toFun p v)
          (mfderiv halfCollarModel W.model (cusp.collar i).toFun p w)| ≤
        ε * Real.sqrt ((cusp.collar i).cusp.metric.inner p v v) *
          Real.sqrt ((cusp.collar i).cusp.metric.inner p w w)
  level : Fin cusp.count → W.Carrier → ℝ
  levelBase : Fin cusp.count → ℝ
  levelBase_lt : ∀ i, levelBase i < 90
  contMDiff_level : ∀ i, ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (level i)
  level_eq_height : ∀ i (p : CuspHalfSpace), 2 ≤ p.2.val 0 → p.2.val 0 ≤ 95 →
    level i ((cusp.collar i).toFun p) = height i ((cusp.collar i).toFun p)
  level_sublevel_eq : ∀ i, {y | level i y ≤ 90} = (cusp.collar i).toFun '' {p | p ∈ cuspDomain ∧
    (p.2.val 0 ≤ 2 ∨ (p.2.val 0 ≤ 98 ∧ height i ((cusp.collar i).toFun p) ≤ 90))}
  retained : ∀ i, ∃ cs : ChartedSpace (EuclideanHalfSpace 3) {x : W.Carrier // level i x ≤ 90},
    letI := cs
    IsManifold (𝓡∂ 3) ∞ {x : W.Carrier // level i x ≤ 90} ∧
    ContMDiff (𝓡∂ 3) W.model ∞ (fun x : {x : W.Carrier // level i x ≤ 90} => x.1) ∧
    (∀ y : {x : W.Carrier // level i x ≤ 90}, (𝓡∂ 3).IsBoundaryPoint y ↔
      (y.1 ∈ cusp.component i ∨ level i y.1 = 90)) ∧
    haveI : Fact (levelBase i < 90) := ⟨levelBase_lt i⟩
    ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) (𝓡∂ 3) (Topology.Torus × Icc (levelBase i) 90)
        {x : W.Carrier // level i x ≤ 90} ∞,
      (∀ p, level i (D p).1 = p.2.1) ∧ ∀ p, (D p).1 ∈ cusp.component i ↔ p.2.1 = levelBase i
  buffer : ∀ i (p : CuspHalfSpace) (x : W.Carrier), p.2.val 0 ≤ 91 →
    riemannianEDistOf g ((cusp.collar i).toFun p) x < 1 →
    ENNReal.ofReal 9 < distanceToBoundary W g x →
    ∃ q ∈ cuspDomain, (cusp.collar i).toFun q = x ∧ 6 < q.2.val 0 ∧ q.2.val 0 < 93 ∧
      5 < height i x ∧ height i x < 95
  pinching : ∀ i, ∀ q ∈ cuspDomain, ∀ u w : TangentSpace W.model ((cusp.collar i).toFun q),
    -(1 / 2) * (g.inner _ u u * g.inner _ w w - g.inner _ u w ^ 2) ≤
        metricRm04StandardAt g ((cusp.collar i).toFun q) u w w u ∧
      metricRm04StandardAt g ((cusp.collar i).toFun q) u w w u ≤
        -(1 / 8) * (g.inner _ u u * g.inner _ w w - g.inner _ u w ^ 2)

namespace BoundaryCollar

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier}
  {K : ℕ} {A : ℝ → ℝ} {w₀ ε : ℝ}

theorem nonempty_of_premises (P : BoundaryCollapsePremises W g K A w₀) (hK : 2 ≤ K)
    (hw : w₀ ≤ 1 / 6408) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Nonempty (BoundaryCollar W g K A w₀ ε) := by
  have h := fun i => (P.cusp.collar i).exists_innerCollar_diffeomorph_torus_Icc
    (by omega) hε
  choose η F a har hη hF hZ hmid hchar hret using h
  refine ⟨{
    toBoundaryCollapsePremises := P
    threshold := hw
    tolerance_pos := hε
    tolerance_le_one := hε1
    height := η
    contMDiff_height := hη
    height_contract := hZ
    level := F
    levelBase := a
    levelBase_lt := har
    contMDiff_level := hF
    level_eq_height := hmid
    level_sublevel_eq := fun i => by
      ext y
      constructor
      · intro hy
        obtain ⟨p, hp, rfl, h⟩ := (hchar i y).mp hy
        exact ⟨p, ⟨hp, h⟩, rfl⟩
      · rintro ⟨p, ⟨hp, h⟩, rfl⟩
        exact (hchar i _).mpr ⟨p, hp, rfl, h⟩
    retained := hret
    buffer := ?_
    pinching := ?_ }⟩
  · intro i p x hp hx h9
    obtain ⟨q, hq, rfl, h6, h93⟩ := (P.cusp.collar i).exists_height_mem_of_edist_lt_one
      (by linarith) hp hx h9
    have h := abs_lt.mp (hZ i q hq (by linarith) (by linarith)).1
    exact ⟨q, hq, rfl, h6, h93, by linarith, by linarith⟩
  · intro i q hq u w
    exact (P.cusp.collar i).sectional_pinching hK (P.cusp.collar i).delta_nonneg hw hq u w

def ofPremises (P : BoundaryCollapsePremises W g K A w₀) (hK : 2 ≤ K) (hw : w₀ ≤ 1 / 6408)
    (hε : 0 < ε) (hε1 : ε ≤ 1) : BoundaryCollar W g K A w₀ ε :=
  Classical.choice (nonempty_of_premises P hK hw hε hε1)

theorem nonempty_of_hypotheses (h : boundaryCollapseHypotheses W g K A w₀) (hK : 2 ≤ K)
    (hw : w₀ ≤ 1 / 6408) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Nonempty (BoundaryCollar W g K A w₀ ε) :=
  nonempty_of_premises (BoundaryCollapsePremises.ofHypotheses h) hK hw hε hε1

def block (P : BoundaryCollar W g K A w₀ ε) (i : Fin P.cusp.count) : W.Carrier → ℝ × ℝ :=
  ((P.cusp.collar i).toFun '' {p : CuspHalfSpace | 2 < p.2.val 0 ∧ p.2.val 0 < 98}).indicator
    (fun x => boundaryBlock (P.height i x))

def cutoff (P : BoundaryCollar W g K A w₀ ε) (i : Fin P.cusp.count) : W.Carrier → ℝ :=
  fun x => (P.block i x).2

variable (P : BoundaryCollar W g K A w₀ ε) (i : Fin P.cusp.count)

theorem contMDiff_block : ContMDiff W.model 𝓘(ℝ, ℝ × ℝ) ∞ (P.block i) :=
  (P.cusp.collar i).contMDiff_indicator_boundaryBlock_height (P.contMDiff_height i)
    P.tolerance_le_one fun p hp h2 h98 => (P.height_contract i p hp h2 h98).1

theorem contMDiff_cutoff : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (P.cutoff i) :=
  contDiff_snd.contMDiff.comp (P.contMDiff_block i)

theorem tsupport_block_subset : tsupport (P.block i) ⊆
    (P.cusp.collar i).toFun '' {p : CuspHalfSpace | 20 - ε ≤ p.2.val 0 ∧ p.2.val 0 ≤ 90 + ε} :=
  (P.cusp.collar i).tsupport_indicator_boundaryBlock_height P.tolerance_le_one
    fun p hp h2 h98 => (P.height_contract i p hp h2 h98).1

theorem tsupport_cutoff_subset : tsupport (P.cutoff i) ⊆
    (P.cusp.collar i).toFun '' {p : CuspHalfSpace | 20 - ε ≤ p.2.val 0 ∧ p.2.val 0 ≤ 90 + ε} := by
  refine (closure_mono ?_).trans (P.tsupport_block_subset i)
  intro x hx
  rw [mem_support] at hx ⊢
  intro h
  exact hx (by change (P.block i x).2 = 0; rw [h]; rfl)

theorem height_mem_of_block_ne_zero {x : W.Carrier} (hx : P.block i x ≠ 0) :
    20 < P.height i x ∧ P.height i x < 90 :=
  (mem_of_indicator_boundaryBlock_ne_zero hx).2

theorem cutoff_mem_Icc (x : W.Carrier) : P.cutoff i x ∈ Icc (0 : ℝ) 1 := by
  change (P.block i x).2 ∈ Icc (0 : ℝ) 1
  by_cases hx : x ∈ (P.cusp.collar i).toFun '' {p : CuspHalfSpace | 2 < p.2.val 0 ∧ p.2.val 0 < 98}
  · rw [block, indicator_of_mem hx, boundaryBlock_snd]
    exact boundaryProfile_mem_Icc _
  · rw [block, indicator_of_notMem hx]
    exact ⟨le_rfl, zero_le_one⟩

theorem cutoff_eq_one {p : CuspHalfSpace} (h30 : 30 + ε ≤ p.2.val 0) (h80 : p.2.val 0 ≤ 80 - ε) :
    P.cutoff i ((P.cusp.collar i).toFun p) = 1 :=
  (P.cusp.collar i).indicator_boundaryBlock_height_snd_eq_one P.tolerance_pos.le
    (fun q hq h2 h98 => (P.height_contract i q hq h2 h98).1) h30 h80

theorem exists_of_level_le {y : W.Carrier} (hy : P.level i y ≤ 90) :
    ∃ p ∈ cuspDomain, (P.cusp.collar i).toFun p = y ∧ p.2.val 0 < 91 := by
  have hy' : y ∈ {y | P.level i y ≤ 90} := hy
  rw [P.level_sublevel_eq i] at hy'
  obtain ⟨p, ⟨hp, h⟩, rfl⟩ := hy'
  refine ⟨p, hp, rfl, ?_⟩
  rcases h with h2 | ⟨h98, hη⟩
  · linarith
  · by_contra h91
    have h := abs_lt.mp (P.height_contract i p hp (by linarith) h98).1
    linarith [P.tolerance_le_one]

theorem buffer_of_level_le {y x : W.Carrier} (hy : P.level i y ≤ 90)
    (hx : riemannianEDistOf g y x < 1) (h9 : ENNReal.ofReal 9 < distanceToBoundary W g x) :
    ∃ q ∈ cuspDomain, (P.cusp.collar i).toFun q = x ∧ 6 < q.2.val 0 ∧ q.2.val 0 < 93 ∧
      5 < P.height i x ∧ P.height i x < 95 := by
  obtain ⟨p, -, rfl, hp⟩ := P.exists_of_level_le i hy
  exact P.buffer i p x hp.le hx h9

end BoundaryCollar

end DifferentialGeometry.Geometry.Collapse
