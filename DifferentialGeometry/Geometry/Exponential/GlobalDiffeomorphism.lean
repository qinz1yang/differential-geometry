module

public import DifferentialGeometry.Geometry.Exponential.TransferIsotopyCk
public import DifferentialGeometry.Topology.Manifold.OpenEmbedding
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.Compactness.Paracompact
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.OrderClosed
import all Mathlib.Topology.Separation.CompletelyRegular
import all Mathlib.Topology.Separation.Regular

@[expose] public section

open DifferentialGeometry.Geometry.Riemannian.Exponential

set_option autoImplicit false

noncomputable section
open scoped Manifold ContDiff Topology ENNReal
open Set Function Bundle Filter Metric

namespace DifferentialGeometry.Geometry.Riemannian.Exponential

open DifferentialGeometry.Geometry.Riemannian.Exponential (contMDiff_scaledExp)
open DifferentialGeometry.Geometry.Riemannian.Exponential (tanLen)
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section Complete
variable [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [LocallyCompactSpace M]

variable (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)

omit [LocallyCompactSpace M] in
theorem scaledExp_zero_field (X : ∀ y : M, TangentSpace I y) (t : ℝ) {p : M}
    (hp : X p = 0) : scaledExp g hEnorm X t p = p := by
  simp only [scaledExp, hp, smul_zero]
  exact expMapIntrinsic_zero g hEnorm p

omit [FiniteDimensional ℝ E] [I.Boundaryless] [NeZero (Module.finrank ℝ E)] [T2Space M]
  [SigmaCompactSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [PseudoEMetricSpace M]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [LocallyCompactSpace M] in
theorem tanLen_lt_of_CkSmall (A : CkAtlas I M) {D2 : Set M} (hD2A : D2 ⊆ A.cover)
    (X : ∀ y : M, TangentSpace I y) (hX0 : ∀ p, p ∉ D2 → X p = 0) {k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hsmall : CkSmall g A X k ε) (p : M) : tanLen g (secBundle X p) < ε := by
  by_cases hp : p ∈ D2
  · obtain ⟨i, hpi⟩ := mem_iUnion.mp (hD2A hp)
    have hxb : extChartAt I (A.ctr i) p ∈
        closedBall (extChartAt I (A.ctr i) (A.ctr i)) (A.rad i) := ball_subset_closedBall hpi.2
    have h1 := (hsmall i _ hxb).1
    rwa [(extChartAt I (A.ctr i)).left_inv hpi.1] at h1
  · have h0 : secBundle X p = ⟨p, (0 : E)⟩ := by simp only [secBundle, hX0 p hp]; rfl
    have : tanLen g (secBundle X p) = 0 := by
      rw [h0]
      have h00 : g.inner p (0 : TangentSpace I p) (0 : TangentSpace I p) = 0 := by
        rw [(g.inner p).map_zero]; rfl
      change Real.sqrt (g.inner p (0 : TangentSpace I p) (0 : TangentSpace I p)) = 0
      rw [h00, Real.sqrt_zero]
    rwa [this]

theorem scaledExp_global [ConnectedSpace M] (A : CkAtlas I M) {D2 : Set M}
    (hD2 : IsCompact D2) (hD2A : D2 ⊆ A.cover) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ X : (∀ y : M, TangentSpace I y),
      ContMDiff I I.tangent ∞ (secBundle X) → (∀ p, p ∉ D2 → X p = 0) →
      CkSmall g A X 1 ε₀ → ∀ t : ℝ, |t| ≤ 2 →
        IsLocalDiffeomorph I I ∞ (scaledExp g hEnorm X t) ∧
        (∀ x : M, Function.Injective (mfderiv I I (scaledExp g hEnorm X t) x)) ∧
        Function.Bijective (scaledExp g hEnorm X t) := by
  have hU : IsOpen A.cover := isOpen_iUnion fun i => A.isOpen_U i
  obtain ⟨D', hD'c, hD2D', hD'U⟩ := exists_compact_between hD2 hU hD2A
  obtain ⟨ε₁, hε₁, hgood⟩ := transfer_family_good g hEnorm A hD'c hD'U
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_riemannian (I := I) hD2
    (U := fun _ : Unit => interior D') (fun _ => isOpen_interior) (by rw [iUnion_const]; exact hD2D')
  obtain ⟨δ0, hδ0, hδ0le⟩ : ∃ δ0 : ℝ, 0 < δ0 ∧ ENNReal.ofReal δ0 ≤ δ := by
    rcases eq_top_or_lt_top δ with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · exact ⟨δ.toReal, ENNReal.toReal_pos hδ.ne' h.ne, by rw [ENNReal.ofReal_toReal h.ne]⟩
  refine ⟨min ε₁ (δ0 / 4), lt_min hε₁ (by linarith), ?_⟩
  intro X hX hX0 hsmall t ht
  have hε0 : 0 < min ε₁ (δ0 / 4) := lt_min hε₁ (by linarith)
  have hsmall1 : CkSmall g A X 1 ε₁ := by
    intro i x hx
    exact ⟨((hsmall i x hx).1).trans_le (min_le_left _ _),
      fun j hj => ((hsmall i x hx).2 j (hj.trans le_rfl)).trans_le (min_le_left _ _)⟩
  have hgt := hgood X hX hsmall1 t ht
  set Et := scaledExp g hEnorm X t with hEt
  have hsm : ContMDiff I I ∞ Et := contMDiff_scaledExp_fam g hEnorm X hX t
  have hid : ∀ p, p ∉ D2 → Et p = p := fun p hp =>
    scaledExp_zero_field g hEnorm X t (hX0 p hp)
  have hdist : ∀ p, Manifold.riemannianEDist I p (Et p) < δ := by
    intro p
    have hlen := tanLen_lt_of_CkSmall g A hD2A X hX0 hε0 hsmall p
    have hm : |t| * tanLen g (secBundle X p) ≤ 2 * (min ε₁ (δ0 / 4)) :=
      mul_le_mul ht hlen.le (Real.sqrt_nonneg _) (by norm_num)
    have h2 : 2 * (min ε₁ (δ0 / 4)) < δ0 := by
      have := min_le_right ε₁ (δ0 / 4); linarith
    refine lt_of_le_of_lt ((edist_scaledExp_le g hEnorm X t p).trans
      (ENNReal.ofReal_le_ofReal hm)) ?_
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hδ0).mpr h2) hδ0le
  have hmemD' : ∀ p ∈ D2, Et p ∈ D' := by
    intro p hp
    obtain ⟨_, _, h⟩ := hleb p hp (Et p) (hdist p)
    exact interior_subset h
  have hinj : Injective Et := by
    intro p q hpq
    have key : ∀ p q, p ∈ D' → q ∈ D' → Et p = Et q → p = q :=
      fun p q hp hq h => hgt.2 hp hq h
    by_cases hp : p ∈ D2
    · by_cases hq : q ∈ D2
      · exact key p q ((hD2D'.trans interior_subset) hp) ((hD2D'.trans interior_subset) hq) hpq
      · have hqE : q = Et p := by rw [hpq, hid q hq]
        exact key p q ((hD2D'.trans interior_subset) hp) (hqE ▸ hmemD' p hp) hpq
    · by_cases hq : q ∈ D2
      · have hpE : p = Et q := by rw [← hpq, hid p hp]
        exact key p q (hpE ▸ hmemD' q hq) ((hD2D'.trans interior_subset) hq) hpq
      · rw [← hid p hp, ← hid q hq, hpq]
  have himm : ∀ p, Injective (mfderiv I I Et p) := by
    intro p
    by_cases hp : p ∈ D2
    · exact hgt.1 p (hD2A hp)
    · have hev : Et =ᶠ[𝓝 p] id := by
        filter_upwards [hD2.isClosed.isOpen_compl.mem_nhds hp] with y hy
        exact hid y hy
      rw [hev.mfderiv_eq, mfderiv_id]
      exact fun a b h => h
  have hloc : IsLocalDiffeomorph I I ∞ Et :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv Et hsm himm rfl
  refine ⟨hloc, himm, hinj, ?_⟩
  have hclosed : IsClosed (range Et) := by
    have heq : range Et = Et '' D2 ∪ closure D2ᶜ := by
      apply Subset.antisymm
      · rintro _ ⟨x, rfl⟩
        by_cases hx : x ∈ D2
        · exact Or.inl ⟨x, hx, rfl⟩
        · exact Or.inr (by rw [hid x hx]; exact subset_closure hx)
      · rintro y (⟨x, _, rfl⟩ | hy)
        · exact ⟨x, rfl⟩
        · have hfix : closure D2ᶜ ⊆ {p | Et p = p} :=
            closure_minimal (fun p hp => hid p hp) (isClosed_eq hsm.continuous continuous_id)
          exact ⟨y, hfix hy⟩
    rw [heq]
    exact (hD2.image hsm.continuous).isClosed.union isClosed_closure
  have hclopen : IsClopen (range Et) := ⟨hclosed, hloc.isOpen_range⟩
  rcases isClopen_iff.mp hclopen with h | h
  · exact absurd h (Set.range_nonempty Et).ne_empty
  · exact range_eq_univ.mp h

end Complete

def clampBump : ContDiffBump (1 / 2 : ℝ) := ⟨1, 3 / 2, one_pos, by norm_num⟩

def clamp (t : ℝ) : ℝ := t * clampBump t

theorem contDiff_clamp : ContDiff ℝ ∞ clamp :=
  contDiff_id.mul clampBump.contDiff

theorem contMDiff_clamp : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ clamp :=
  contDiff_clamp.contMDiff

theorem abs_clamp_le (t : ℝ) : |clamp t| ≤ 2 := by
  by_cases h : clampBump.rOut ≤ dist t (1 / 2 : ℝ)
  · rw [clamp, clampBump.zero_of_le_dist h]; simp
  · have h' : dist t (1 / 2 : ℝ) < 3 / 2 := not_le.mp h
    rw [Real.dist_eq, abs_lt] at h'
    rw [clamp, abs_mul, abs_of_nonneg (clampBump.nonneg)]
    have h1 := clampBump.le_one (x := t)
    have h2 : |t| ≤ 2 := abs_le.mpr ⟨by linarith [h'.1], by linarith [h'.2]⟩
    nlinarith [abs_nonneg t, clampBump.nonneg (x := t)]

theorem clamp_eq_self {t : ℝ} (ht : t ∈ Ioo (-1 / 2 : ℝ) (3 / 2)) : clamp t = t := by
  have : clampBump t = 1 := by
    apply clampBump.one_of_mem_closedBall
    rw [mem_closedBall, Real.dist_eq, abs_le]
    change -1 ≤ t - 1 / 2 ∧ t - 1 / 2 ≤ 1
    constructor <;> linarith [ht.1, ht.2]
  rw [clamp, this, mul_one]

theorem clamp_eventuallyEq_id {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    clamp =ᶠ[𝓝 t] id := by
  filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo (-1 / 2 : ℝ) (3 / 2) from
    ⟨by linarith [ht.1], by linarith [ht.2]⟩)] with s hs
  exact clamp_eq_self hs

theorem clamp_zero : clamp 0 = 0 := by simp [clamp]

section Family
variable [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [LocallyCompactSpace M]

variable (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)

def thetaMap (X : ∀ y : M, TangentSpace I y) : ℝ × M → ℝ × M :=
  fun q => (q.1, scaledExp g hEnorm X (clamp q.1) q.2)

omit [LocallyCompactSpace M] in
theorem contMDiff_thetaS (X : ∀ y : M, TangentSpace I y)
    (hX : ContMDiff I I.tangent ∞ (secBundle X)) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => scaledExp g hEnorm X (clamp q.1) q.2) :=
  contMDiff_scaledExp (J := 𝓘(ℝ, ℝ).prod I) g hEnorm
    (fun q : ℝ × M => secBundle X q.2) (fun q : ℝ × M => clamp q.1)
    (hX.comp contMDiff_snd) (contMDiff_clamp.comp contMDiff_fst)

omit [LocallyCompactSpace M] in
theorem contMDiff_thetaMap (X : ∀ y : M, TangentSpace I y)
    (hX : ContMDiff I I.tangent ∞ (secBundle X)) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ (thetaMap g hEnorm X) :=
  contMDiff_fst.prodMk (contMDiff_thetaS g hEnorm X hX)

omit [LocallyCompactSpace M] in
theorem thetaMap_mfderiv_injective (X : ∀ y : M, TangentSpace I y)
    (hX : ContMDiff I I.tangent ∞ (secBundle X))
    (hmf : ∀ μ : ℝ, |μ| ≤ 2 → ∀ x : M,
      Injective (mfderiv I I (scaledExp g hEnorm X μ) x)) (q : ℝ × M) :
    Injective (mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) (thetaMap g hEnorm X) q) := by
  obtain ⟨μ, x⟩ := q
  have hS := contMDiff_thetaS g hEnorm X hX
  have hmd : mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) (thetaMap g hEnorm X) (μ, x) =
      (mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (@Prod.fst ℝ M) (μ, x)).prod
        (mfderiv (𝓘(ℝ, ℝ).prod I) I
          (fun q : ℝ × M => scaledExp g hEnorm X (clamp q.1) q.2) (μ, x)) :=
    mfderiv_prodMk (mdifferentiableAt_fst) (hS.mdifferentiableAt (by simp))
  rw [injective_iff_map_eq_zero]
  intro w hw
  rw [hmd, mfderiv_fst] at hw
  have hw' : (w.1, (mfderiv (𝓘(ℝ, ℝ).prod I) I
      (fun q : ℝ × M => scaledExp g hEnorm X (clamp q.1) q.2) (μ, x)) w) =
      ((0 : ℝ), (0 : TangentSpace I (scaledExp g hEnorm X (clamp μ) x))) := hw
  obtain ⟨h1, h2⟩ := Prod.mk.inj hw'
  have hι : mfderiv I (𝓘(ℝ, ℝ).prod I) (fun y : M => (μ, y)) x =
      (mfderiv I 𝓘(ℝ, ℝ) (fun _ : M => μ) x).prod (mfderiv I I (@id M) x) :=
    mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_id
  have hιw : mfderiv I (𝓘(ℝ, ℝ).prod I) (fun y : M => (μ, y)) x w.2 = w := by
    rw [hι, mfderiv_const, mfderiv_id]
    refine Prod.ext ?_ rfl
    change (0 : ℝ) = w.1
    exact h1.symm
  have hcomp : mfderiv I I (scaledExp g hEnorm X (clamp μ)) x =
      (mfderiv (𝓘(ℝ, ℝ).prod I) I
        (fun q : ℝ × M => scaledExp g hEnorm X (clamp q.1) q.2) (μ, x)).comp
        (mfderiv I (𝓘(ℝ, ℝ).prod I) (fun y : M => (μ, y)) x) :=
    mfderiv_comp x (hS.mdifferentiableAt (by simp))
      ((contMDiff_const.prodMk contMDiff_id :
        ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞ (fun y : M => (μ, y))).mdifferentiableAt (by simp))
  have h3 : mfderiv I I (scaledExp g hEnorm X (clamp μ)) x w.2 = 0 := by
    rw [hcomp]
    change (mfderiv (𝓘(ℝ, ℝ).prod I) I
      (fun q : ℝ × M => scaledExp g hEnorm X (clamp q.1) q.2) (μ, x))
        (mfderiv I (𝓘(ℝ, ℝ).prod I) (fun y : M => (μ, y)) x w.2) = 0
    rw [hιw]; exact h2
  have h4 : w.2 = 0 :=
    (injective_iff_map_eq_zero _).mp (hmf (clamp μ) (abs_clamp_le μ) x) w.2 h3
  exact Prod.ext h1 h4

theorem exists_inverse_family [ConnectedSpace M] (A : CkAtlas I M) {D2 : Set M}
    (hD2 : IsCompact D2) (hD2A : D2 ⊆ A.cover) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ X : (∀ y : M, TangentSpace I y),
      ContMDiff I I.tangent ∞ (secBundle X) → (∀ p, p ∉ D2 → X p = 0) →
      CkSmall g A X 1 ε₀ →
      ∃ G : ℝ → M → M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => G q.1 q.2) ∧
        (∀ μ x, G μ (scaledExp g hEnorm X (clamp μ) x) = x) ∧
        (∀ μ y, scaledExp g hEnorm X (clamp μ) (G μ y) = y) := by
  obtain ⟨ε₀, hε₀, hglob⟩ := scaledExp_global g hEnorm A hD2 hD2A
  refine ⟨ε₀, hε₀, fun X hX hX0 hsmall => ?_⟩
  have hall := fun t (ht : |t| ≤ 2) => hglob X hX hX0 hsmall t ht
  have hbij : Bijective (thetaMap g hEnorm X) := by
    constructor
    · rintro ⟨μ, x⟩ ⟨μ', x'⟩ h
      have h1 : μ = μ' := congrArg Prod.fst h
      subst h1
      have h2 : scaledExp g hEnorm X (clamp μ) x =
          scaledExp g hEnorm X (clamp μ) x' := congrArg Prod.snd h
      rw [(hall _ (abs_clamp_le μ)).2.2.1 h2]
    · rintro ⟨μ, y⟩
      obtain ⟨x, hx⟩ := (hall _ (abs_clamp_le μ)).2.2.2 y
      exact ⟨(μ, x), by simp only [thetaMap, hx]⟩
  have hloc : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ (thetaMap g hEnorm X) :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv _
      (contMDiff_thetaMap g hEnorm X hX)
      (thetaMap_mfderiv_injective g hEnorm X hX
        (fun μ hμ x => (hall μ hμ).2.1 x)) rfl
  let Td := hloc.diffeomorphOfBijective hbij
  have hTd : ∀ q, Td q = thetaMap g hEnorm X q := fun q => rfl
  have hfst : ∀ μ y, (Td.symm (μ, y)).1 = μ := by
    intro μ y
    have := hTd (Td.symm (μ, y))
    rw [Td.apply_symm_apply] at this
    exact (congrArg Prod.fst this).symm
  refine ⟨fun μ y => (Td.symm (μ, y)).2,
    contMDiff_snd.comp (Td.symm.contMDiff.comp (contMDiff_fst.prodMk contMDiff_snd)), ?_, ?_⟩
  · intro μ x
    have : Td (μ, x) = (μ, scaledExp g hEnorm X (clamp μ) x) := rfl
    have h2 := Td.symm_apply_apply (μ, x)
    rw [this] at h2
    exact congrArg Prod.snd h2
  · intro μ y
    have h2 := hTd (Td.symm (μ, y))
    rw [Td.apply_symm_apply] at h2
    have h3 := congrArg Prod.snd h2
    simp only [thetaMap, hfst] at h3
    exact h3.symm

end Family
end DifferentialGeometry.Geometry.Riemannian.Exponential
