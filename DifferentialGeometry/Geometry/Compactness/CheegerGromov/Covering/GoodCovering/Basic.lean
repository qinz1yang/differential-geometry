module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.InjectivityRadiusDecay.Defs
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Covering.BallMultiplicityBound
public import DifferentialGeometry.Topology.MetricSpace.Packing

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov
namespace Covering

open _root_.Bundle
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type uE} [NormedAddCommGroup E]
variable [InnerProductSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable [I.Boundaryless]

namespace InjectivityRadiusDecay

variable {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}

noncomputable def _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.InjectivityRadiusDecay.lambda (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) (D r : Real) : Real :=
  hd.mu r / D

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.InjectivityRadiusDecay.mu_hasInj_of_le (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X)
    {k : Nat} {x : (X.obj k).M} {R : Real}
    (hx : hd.dist k x (X.obj k).basepoint <= R) :
    CheegerGromov.Pointed.Bounds.HasInjRadiusAt (I := I) (X.obj k) x (hd.mu R) := by
  have hdecay : CheegerGromov.Pointed.Bounds.HasInjRadiusAt (I := I) (X.obj k) x
      (hd.mu (hd.dist k x (X.obj k).basepoint)) := by
    simpa [BoundedGeometry.InjectivityRadiusDecay.mu] using hd.decay k x
  exact CheegerGromov.Pointed.Bounds.HasInjRadiusAt.mono (I := I) hdecay (hd.mu_pos R) (hd.mu_antitone hx)

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.InjectivityRadiusDecay.lambda_pos (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) {D : Real} (hD : 0 < D)
    (r : Real) : 0 < hd.lambda D r :=
  div_pos (hd.mu_pos r) hD

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.InjectivityRadiusDecay.lambda_antitone (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) {D : Real} (hD : 0 < D) :
    Antitone (hd.lambda D) := by
  intro r₁ r₂ h
  exact mul_le_mul_of_nonneg_right (hd.mu_antitone h) (inv_nonneg.mpr hD.le)

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.InjectivityRadiusDecay.lambda_le_mu (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) {D : Real} (hD : 1 ≤ D)
    (r : Real) : hd.lambda D r ≤ hd.mu r :=
  div_le_self (hd.mu_nonneg r) hD

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.InjectivityRadiusDecay.lambda_continuous (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) (D : Real) :
    Continuous (hd.lambda D) := by
  unfold BoundedGeometry.InjectivityRadiusDecay.lambda BoundedGeometry.InjectivityRadiusDecay.mu
  fun_prop

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.InjectivityRadiusDecay.lambda_le_one_at_zero (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) {D : Real}
    (hD : hd.a * (min hd.baseInj.ρ 1) ^ (Module.finrank Real E) ≤ D) :
    hd.lambda D 0 ≤ 1 := by
  have hpos : 0 < hd.a * (min hd.baseInj.ρ 1) ^ (Module.finrank Real E) :=
    mul_pos hd.a_pos (pow_pos (lt_min hd.baseInj.pos one_pos) _)
  have hDpos : 0 < D := lt_of_lt_of_le hpos hD
  unfold BoundedGeometry.InjectivityRadiusDecay.lambda BoundedGeometry.InjectivityRadiusDecay.mu
  rw [mul_zero, Real.exp_zero, mul_one]
  exact (div_le_one hDpos).mpr hD

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.InjectivityRadiusDecay.lambda_hasInjRadiusAt (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) {D : Real}
    (hD : 1 ≤ D) (k : Nat) (x : (X.obj k).M) :
    CheegerGromov.Pointed.Bounds.HasInjRadiusAt (I := I) (X.obj k) x
      (hd.lambda D (hd.dist k x (X.obj k).basepoint)) := by
  have hdecay := hd.decay k x
  rw [CheegerGromov.Pointed.Bounds.hasInjRadiusAt_iff] at hdecay ⊢
  refine ⟨hd.lambda_pos (lt_of_lt_of_le one_pos hD) _, ?_⟩
  intro hcomplete
  exact le_trans (ENNReal.ofReal_le_ofReal (hd.lambda_le_mu hD _))
    (hdecay.2 hcomplete)

end InjectivityRadiusDecay

section Packing

variable {α : Type*} {β : Type*}

theorem exists_maximal_pairwiseDisjoint (f : α → Set β) :
    ∃ S : Set α, S.PairwiseDisjoint f ∧
      ∀ T : Set α, S ⊆ T → T.PairwiseDisjoint f → T ⊆ S := by
  have hchainub : ∀ c ⊆ {T : Set α | T.PairwiseDisjoint f}, IsChain (· ⊆ ·) c →
      ∃ ub ∈ {T : Set α | T.PairwiseDisjoint f}, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hchain
    refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
    intro x hx y hy hxy
    rw [Set.mem_sUnion] at hx hy
    obtain ⟨s₁, hs₁, hx⟩ := hx
    obtain ⟨s₂, hs₂, hy⟩ := hy
    rcases hchain.total hs₁ hs₂ with hsub | hsub
    · exact hc hs₂ (hsub hx) hy hxy
    · exact hc hs₁ hx (hsub hy) hxy
  obtain ⟨S, hSpd, hSmax⟩ :=
    zorn_subset {T : Set α | T.PairwiseDisjoint f} hchainub
  exact ⟨S, hSpd, fun T hST hT => hSmax hT hST⟩

theorem exists_not_disjoint_of_maximal_pairwiseDisjoint (f : α → Set β) {S : Set α}
    (hS : S.PairwiseDisjoint f)
    (hmax : ∀ T : Set α, S ⊆ T → T.PairwiseDisjoint f → T ⊆ S)
    {z : α} (hz : z ∉ S) :
    ∃ x ∈ S, ¬ Disjoint (f z) (f x) := by
  by_contra hcon
  push Not at hcon
  exact hz (hmax (insert z S) (Set.subset_insert z S)
    (hS.insert fun y hy _ => hcon y hy) (Set.mem_insert z S))

end Packing

namespace InjectivityRadiusDecay

variable {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}

def _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.InjectivityRadiusDecay.lambdaBall (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) (D : Real) (k : Nat)
    (x : (X.obj k).M) : Set ((X.obj k).M) :=
  letI : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace
  Metric.eball x (ENNReal.ofReal (hd.lambda D (hd.dist k x (X.obj k).basepoint)))

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.InjectivityRadiusDecay.exists_lambdaNet (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) (D : Real) (k : Nat) :
    ∃ S : Set ((X.obj k).M),
      S.PairwiseDisjoint (hd.lambdaBall D k) ∧
      ∀ T : Set ((X.obj k).M),
        S ⊆ T → T.PairwiseDisjoint (hd.lambdaBall D k) → T ⊆ S := by
  by_cases hD : 0 < D
  · let ρ : (X.obj k).M → ENNReal :=
      fun x => ENNReal.ofReal (hd.lambda D (hd.dist k x (X.obj k).basepoint))
    have hρ : ∀ x, 0 < ρ x :=
      fun x => ENNReal.ofReal_pos.mpr (hd.lambda_pos hD (hd.dist k x (X.obj k).basepoint))
    let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace
    obtain ⟨S, hS, hmax, -, -⟩ :=
      Metric.exists_maximal_disjoint_eball_net (X := (X.obj k).M) (ρ := ρ) hρ
    refine ⟨S, ?_, ?_⟩
    · exact hS
    · intro T hST hT
      exact hmax T hST hT
  · let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace
    have hball : ∀ x, hd.lambdaBall D k x = ∅ := by
      intro x
      rw [BoundedGeometry.InjectivityRadiusDecay.lambdaBall, Metric.eball_eq_empty_iff, ENNReal.ofReal_eq_zero]
      unfold BoundedGeometry.InjectivityRadiusDecay.lambda
      exact div_nonpos_of_nonneg_of_nonpos (hd.mu_nonneg _) (le_of_not_gt hD)
    refine ⟨Set.univ, ?_, ?_⟩
    · intro x _ y _ _
      change Disjoint (hd.lambdaBall D k x) (hd.lambdaBall D k y)
      rw [hball x, hball y]
      simp
    · intro T _ _
      exact Set.subset_univ T

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.InjectivityRadiusDecay.lambdaNet_cover (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) (D : Real) (k : Nat)
    (hD : 0 < D) {S : Set ((X.obj k).M)}
    (hS : S.PairwiseDisjoint (hd.lambdaBall D k))
    (hmax : ∀ T : Set ((X.obj k).M),
      S ⊆ T → T.PairwiseDisjoint (hd.lambdaBall D k) → T ⊆ S)
    (z : (X.obj k).M) :
    letI : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace
    ∃ x ∈ S, edist z x <
      ENNReal.ofReal (hd.lambda D (hd.dist k z (X.obj k).basepoint)) +
      ENNReal.ofReal (hd.lambda D (hd.dist k x (X.obj k).basepoint)) := by
  let ρ : (X.obj k).M → ENNReal :=
    fun x => ENNReal.ofReal (hd.lambda D (hd.dist k x (X.obj k).basepoint))
  have hρ : ∀ x, 0 < ρ x :=
    fun x => ENNReal.ofReal_pos.mpr (hd.lambda_pos hD (hd.dist k x (X.obj k).basepoint))
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace
  have hSρ : S.PairwiseDisjoint (fun x => Metric.eball x (ρ x)) := hS
  have hmaxρ : ∀ T : Set ((X.obj k).M),
      S ⊆ T → T.PairwiseDisjoint (fun x => Metric.eball x (ρ x)) → T ⊆ S := by
    intro T hST hT
    exact hmax T hST hT
  obtain ⟨x, hx, hlt⟩ := Metric.exists_edist_lt_add_of_maximal_disjoint_eball hρ hSρ hmaxρ z
  exact ⟨x, hx, by simpa only [ρ] using hlt⟩

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.InjectivityRadiusDecay.lambdaNet_separated (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) (D : Real) (k : Nat)
    (hD : 0 < D) {S : Set ((X.obj k).M)}
    (hS : S.PairwiseDisjoint (hd.lambdaBall D k))
    {x y : (X.obj k).M} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    letI : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace
    ENNReal.ofReal (hd.lambda D (hd.dist k x (X.obj k).basepoint)) ≤ edist x y := by
  let ρ : (X.obj k).M → ENNReal :=
    fun x => ENNReal.ofReal (hd.lambda D (hd.dist k x (X.obj k).basepoint))
  have hρ : ∀ x, 0 < ρ x :=
    fun x => ENNReal.ofReal_pos.mpr (hd.lambda_pos hD (hd.dist k x (X.obj k).basepoint))
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace
  have hSρ : S.PairwiseDisjoint (fun x => Metric.eball x (ρ x)) := hS
  have h := Metric.edist_le_of_pairwiseDisjoint_eball hρ hSρ hx hy hxy
  simpa only [ρ] using h

protected theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.InjectivityRadiusDecay.RealizesDistance.dist_comm {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X}
    (hre : hd.RealizesDistance) (k : Nat) (x y : (X.obj k).M) :
    hd.dist k x y = hd.dist k y x := by
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace
  have : ENNReal.ofReal (hd.dist k x y) = ENNReal.ofReal (hd.dist k y x) := by
    rw [← hre.edist_eq k x y, ← hre.edist_eq k y x, edist_comm]
  exact (ENNReal.ofReal_eq_ofReal_iff (hre.dist_nonneg k x y)
    (hre.dist_nonneg k y x)).mp this

protected theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.InjectivityRadiusDecay.RealizesDistance.dist_triangle {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X}
    (hre : hd.RealizesDistance) (k : Nat) (x y z : (X.obj k).M) :
    hd.dist k x z ≤ hd.dist k x y + hd.dist k y z := by
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace
  have h1 : ENNReal.ofReal (hd.dist k x z) ≤
      ENNReal.ofReal (hd.dist k x y) + ENNReal.ofReal (hd.dist k y z) := by
    rw [← hre.edist_eq k x z, ← hre.edist_eq k x y, ← hre.edist_eq k y z]
    exact edist_triangle x y z
  rw [← ENNReal.ofReal_add (hre.dist_nonneg k x y) (hre.dist_nonneg k y z)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (hre.dist_nonneg k x y) (hre.dist_nonneg k y z))).mp h1

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.InjectivityRadiusDecay.RealizesDistance.distO_sub_le {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X}
    (hre : hd.RealizesDistance) (k : Nat) (x y : (X.obj k).M) :
    hd.dist k y (X.obj k).basepoint - hd.dist k x (X.obj k).basepoint ≤ hd.dist k x y := by
  have h := hre.dist_triangle k y x (X.obj k).basepoint
  have hc := hre.dist_comm k y x
  linarith

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.InjectivityRadiusDecay.lambda_eq (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) (D r : Real) :
    hd.lambda D r =
      (hd.a * (min hd.baseInj.ρ 1) ^ (Module.finrank Real E) / D) * Real.exp (-hd.C * r) := by
  unfold BoundedGeometry.InjectivityRadiusDecay.lambda BoundedGeometry.InjectivityRadiusDecay.mu
  ring

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.InjectivityRadiusDecay.lambda_exp_le (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) {D : Real} (hD : 0 < D)
    {s t d : Real} (h : s - t ≤ d) :
    hd.lambda D t ≤ Real.exp (hd.C * d) * hd.lambda D s := by
  rw [hd.lambda_eq D, hd.lambda_eq D]
  have hP : 0 ≤ hd.a * (min hd.baseInj.ρ 1) ^ (Module.finrank Real E) / D :=
    le_of_lt (div_pos (mul_pos hd.a_pos (pow_pos (lt_min hd.baseInj.pos one_pos) _)) hD)
  rw [show Real.exp (hd.C * d) *
        (hd.a * (min hd.baseInj.ρ 1) ^ (Module.finrank Real E) / D *
          Real.exp (-hd.C * s))
      = hd.a * (min hd.baseInj.ρ 1) ^ (Module.finrank Real E) / D *
          Real.exp (hd.C * d + -hd.C * s) from by
        rw [Real.exp_add]; ring]
  apply mul_le_mul_of_nonneg_left _ hP
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left h hd.C_nonneg]

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.InjectivityRadiusDecay.lambda_ratio_le (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) (hre : hd.RealizesDistance)
    (D : Real) (k : Nat) (hD : 0 < D) (x y : (X.obj k).M) :
    hd.lambda D (hd.dist k x (X.obj k).basepoint) ≤
      Real.exp (hd.C * hd.dist k x y) *
        hd.lambda D (hd.dist k y (X.obj k).basepoint) := by
  rw [hd.lambda_eq D, hd.lambda_eq D]
  have hP : 0 ≤ hd.a * (min hd.baseInj.ρ 1) ^ (Module.finrank Real E) / D :=
    le_of_lt (div_pos (mul_pos hd.a_pos (pow_pos (lt_min hd.baseInj.pos one_pos) _)) hD)
  rw [show Real.exp (hd.C * hd.dist k x y) *
        (hd.a * (min hd.baseInj.ρ 1) ^ (Module.finrank Real E) / D *
          Real.exp (-hd.C * hd.dist k y (X.obj k).basepoint))
      = hd.a * (min hd.baseInj.ρ 1) ^ (Module.finrank Real E) / D *
          Real.exp (hd.C * hd.dist k x y + -hd.C * hd.dist k y (X.obj k).basepoint) from by
        rw [Real.exp_add]; ring]
  apply mul_le_mul_of_nonneg_left _ hP
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left (hre.distO_sub_le k x y) hd.C_nonneg]

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.InjectivityRadiusDecay.lambdaNet_dist_separated (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) (D : Real)
    (k : Nat) (hD : 0 < D) (hre : hd.RealizesDistance) {S : Set ((X.obj k).M)}
    (hS : S.PairwiseDisjoint (hd.lambdaBall D k))
    {x y : (X.obj k).M} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    hd.lambda D (hd.dist k x (X.obj k).basepoint) ≤ hd.dist k x y := by
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace
  have hsep := hd.lambdaNet_separated D k hD hS hx hy hxy
  exact (ENNReal.ofReal_le_ofReal_iff (hre.dist_nonneg k x y)).mp
    (le_of_le_of_eq hsep (hre.edist_eq k x y))

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.InjectivityRadiusDecay.net_multiplicity (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) (D : Real) (k : Nat)
    (hD : 0 < D) (hre : hd.RealizesDistance)
    (vc : BallMultiplicityBound (I := I) X) (hvc : vc.dist = hd.dist) (R : Real)
    (hRcap : 4 * hd.lambda D R ≤ vc.r0)
    {S : Set ((X.obj k).M)} (hS : S.PairwiseDisjoint (hd.lambdaBall D k))
    (hSR : ∀ x ∈ S, hd.dist k x (X.obj k).basepoint ≤ R)
    (z : (X.obj k).M) (J : Finset ((X.obj k).M)) (hJS : ↑J ⊆ S)
    (hJz : ∀ x ∈ J, hd.dist k x z ≤ 4 * hd.lambda D R) :
    J.card ≤ vc.multiplicity 4 := by
  classical
  have hr : 0 < hd.lambda D R := hd.lambda_pos hD R
  have hsep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → hd.lambda D R ≤ hd.dist k i j := by
    intro i hi j hj hij
    have hiS : i ∈ S := hJS (Finset.mem_coe.mpr hi)
    have hjS : j ∈ S := hJS (Finset.mem_coe.mpr hj)
    calc hd.lambda D R
        ≤ hd.lambda D (hd.dist k i (X.obj k).basepoint) :=
          hd.lambda_antitone hD (hSR i hiS)
      _ ≤ hd.dist k i j :=
          hd.lambdaNet_dist_separated D k hD hre hS hiS hjS hij
  have hmul := vc.card_le 4 k
    (centers := fun i : {x // x ∈ J} => (i : (X.obj k).M)) (r := hd.lambda D R) hr hRcap
    (fun i j hij => by
      rw [hvc]; exact hsep i i.2 j j.2 (fun h => hij (Subtype.ext h)))
    z Finset.univ
    (fun j _ => by rw [hvc]; exact hJz j j.2)
  rwa [Finset.card_univ, Fintype.card_coe] at hmul

structure _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.InjectivityRadiusDecay.PackingBound (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) (D : Real) where
  A : Real → Nat
  card_le : ∀ (k : Nat) (r : Real) (J : Finset ((X.obj k).M)),
    (∀ x ∈ J, hd.dist k x (X.obj k).basepoint ≤ r) →
    (∀ x ∈ J, ∀ y ∈ J, x ≠ y → hd.lambda D r ≤ hd.dist k x y) →
    J.card ≤ A r

namespace PackingBound

def _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.InjectivityRadiusDecay.PackingBound.subseq {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X} {D : Real}
    (pb : hd.PackingBound D) (f : Nat -> Nat) :
    (hd.subseq f).PackingBound D where
  A := pb.A
  card_le := by
    intro k r J hJr hsep
    refine pb.card_le (f k) r J ?_ ?_
    · intro x hx
      simpa [BoundedGeometry.InjectivityRadiusDecay.subseq, CheegerGromov.Pointed.PointedRiemannianSeq.subseq] using hJr x hx
    · intro x hx y hy hxy
      simpa only [BoundedGeometry.InjectivityRadiusDecay.lambda, BoundedGeometry.InjectivityRadiusDecay.mu,
        BoundedGeometry.InjectivityRadiusDecay.subseq, CheegerGromov.Pointed.Bounds.BaseInjBound.subseq, CheegerGromov.Pointed.PointedRiemannianSeq.subseq] using
        hsep x hx y hy hxy

end PackingBound

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.InjectivityRadiusDecay.net_count_le (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) (hre : hd.RealizesDistance)
    (D : Real) (k : Nat) (hD : 0 < D) (pb : hd.PackingBound D)
    {S : Set ((X.obj k).M)} (hS : S.PairwiseDisjoint (hd.lambdaBall D k))
    (r : Real) (J : Finset ((X.obj k).M)) (hJS : ↑J ⊆ S)
    (hJr : ∀ x ∈ J, hd.dist k x (X.obj k).basepoint ≤ r) :
    J.card ≤ pb.A r := by
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace
  let : MetricSpace (X.obj k).M :=
    EMetricSpace.toMetricSpaceOfDist (fun x y => hd.dist k x y)
      (fun x y => hre.dist_nonneg k x y)
      (fun x y => hre.edist_eq k x y)
  let ρ : (X.obj k).M → ℝ :=
    fun x => hd.lambda D (hd.dist k x (X.obj k).basepoint)
  have hρ : ∀ x, 0 < ρ x := fun x => hd.lambda_pos hD _
  have hpack : ∀ r' (J' : Finset (X.obj k).M),
      (∀ x ∈ J', Dist.dist x (X.obj k).basepoint ≤ r') →
      (∀ x ∈ J', ∀ y ∈ J', x ≠ y → ρ x ≤ Dist.dist x y) → J'.card ≤ pb.A r' := by
    intro r' J' hJ'r hsep'
    refine pb.card_le k r' J' ?_ ?_
    · intro x hx
      exact hJ'r x hx
    · intro x hx y hy hxy
      exact le_trans (hd.lambda_antitone hD (hJ'r x hx)) (hsep' x hx y hy hxy)
  have hSball : S.PairwiseDisjoint (fun x => Metric.ball x (ρ x)) := by
    have hS' : S.PairwiseDisjoint (fun x => Metric.eball x
        (ENNReal.ofReal (hd.lambda D (hd.dist k x (X.obj k).basepoint)))) := hS
    have hfun : (fun x => Metric.eball x
        (ENNReal.ofReal (hd.lambda D (hd.dist k x (X.obj k).basepoint)))) =
        (fun x => Metric.ball x (hd.lambda D (hd.dist k x (X.obj k).basepoint))) := by
      funext x
      exact Metric.eball_ofReal
    rw [hfun] at hS'
    exact hS'
  have hmain := Metric.finite_and_card_le_of_packingBound (X := (X.obj k).M)
    (X.obj k).basepoint hρ hpack hSball r
  have hJsub : (↑J : Set (X.obj k).M) ⊆ {x ∈ S | Dist.dist x (X.obj k).basepoint ≤ r} := by
    intro x hx
    exact ⟨hJS (Finset.mem_coe.mpr hx), hJr x hx⟩
  have hle := Set.ncard_le_ncard hJsub hmain.1
  simpa using hle.trans hmain.2

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.InjectivityRadiusDecay.net_finite_in_ball (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) (hre : hd.RealizesDistance)
    (D : Real) (k : Nat) (hD : 0 < D) (pb : hd.PackingBound D)
    {S : Set ((X.obj k).M)} (hS : S.PairwiseDisjoint (hd.lambdaBall D k)) (r : Real) :
    (S ∩ {x | hd.dist k x (X.obj k).basepoint ≤ r}).Finite := by
  by_contra hinf
  have hinf' : (S ∩ {x | hd.dist k x (X.obj k).basepoint ≤ r}).Infinite := hinf
  obtain ⟨t, hts, htcard⟩ := hinf'.exists_subset_card_eq (pb.A r + 1)
  have hcard := BoundedGeometry.InjectivityRadiusDecay.net_count_le hd hre D k hD pb hS r t
    (hts.trans Set.inter_subset_left)
    (fun x hx => (hts (Finset.mem_coe.mpr hx)).2)
  omega

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.InjectivityRadiusDecay.exists_finite_cover (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) (hre : hd.RealizesDistance)
    (D : Real) (k : Nat) (hD : 0 < D) (pb : hd.PackingBound D)
    {S : Set ((X.obj k).M)} (hSdisj : S.PairwiseDisjoint (hd.lambdaBall D k))
    (hSmax : ∀ T : Set ((X.obj k).M),
      S ⊆ T → T.PairwiseDisjoint (hd.lambdaBall D k) → T ⊆ S) (r : Real) :
    ∃ J ⊆ S, J.Finite ∧
      ∀ z : (X.obj k).M, hd.dist k z (X.obj k).basepoint ≤ r →
        ∃ x ∈ J,
          (letI : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace
           edist z x <
             ENNReal.ofReal (hd.lambda D (hd.dist k z (X.obj k).basepoint)) +
             ENNReal.ofReal (hd.lambda D (hd.dist k x (X.obj k).basepoint))) := by
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace
  refine ⟨S ∩ {x | hd.dist k x (X.obj k).basepoint ≤ r + 2 * hd.lambda D 0},
    Set.inter_subset_left,
    hd.net_finite_in_ball hre D k hD pb hSdisj _, ?_⟩
  intro z hz
  obtain ⟨x, hxS, hcov⟩ := hd.lambdaNet_cover D k hD hSdisj hSmax z
  have hcov_dist : hd.dist k z x <
      hd.lambda D (hd.dist k z (X.obj k).basepoint) +
      hd.lambda D (hd.dist k x (X.obj k).basepoint) := by
    have h := hcov
    rw [hre.edist_eq k z x,
        ← ENNReal.ofReal_add (hd.lambda_pos hD _).le (hd.lambda_pos hD _).le] at h
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hre.dist_nonneg k z x)).mp h
  refine ⟨x, ⟨hxS, ?_⟩, hcov⟩
  have ht := hre.dist_triangle k x z (X.obj k).basepoint
  have hcomm := hre.dist_comm k x z
  have hlz := hd.lambda_antitone hD (hre.dist_nonneg k z (X.obj k).basepoint)
  have hlx := hd.lambda_antitone hD (hre.dist_nonneg k x (X.obj k).basepoint)
  simp only [Set.mem_ofPred_eq]
  linarith

structure _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.InjectivityRadiusDecay.GoodCovering (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) (D : Real) (k : Nat) where
  centers : Set ((X.obj k).M)
  disjoint : centers.PairwiseDisjoint (hd.lambdaBall D k)
  maximal : ∀ T : Set ((X.obj k).M),
    centers ⊆ T → T.PairwiseDisjoint (hd.lambdaBall D k) → T ⊆ centers
  cover : ∀ z : (X.obj k).M, ∃ x ∈ centers,
    (letI : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace
     edist z x < ENNReal.ofReal (hd.lambda D (hd.dist k z (X.obj k).basepoint)) +
       ENNReal.ofReal (hd.lambda D (hd.dist k x (X.obj k).basepoint)))
  separated : ∀ {x y : (X.obj k).M}, x ∈ centers → y ∈ centers → x ≠ y →
    (letI : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace
     ENNReal.ofReal (hd.lambda D (hd.dist k x (X.obj k).basepoint)) ≤ edist x y)

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.InjectivityRadiusDecay.exists_goodCovering (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) (D : Real) (k : Nat)
    (hD : 0 < D) : Nonempty (hd.GoodCovering D k) := by
  obtain ⟨S, hSdisj, hSmax⟩ := hd.exists_lambdaNet D k
  exact ⟨{ centers := S
           disjoint := hSdisj
           maximal := hSmax
           cover := fun z => hd.lambdaNet_cover D k hD hSdisj hSmax z
           separated := fun hx hy hxy => hd.lambdaNet_separated D k hD hSdisj hx hy hxy }⟩

def _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.InjectivityRadiusDecay.lambdaBallC (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) (D : Real) (k : Nat) (c : Real)
    (x : (X.obj k).M) : Set ((X.obj k).M) :=
  letI : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace
  Metric.eball x (ENNReal.ofReal (c * hd.lambda D (hd.dist k x (X.obj k).basepoint)))

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.InjectivityRadiusDecay.lambdaBallC_subset (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) (D : Real) (k : Nat)
    (hD : 0 < D) {c : Real} (hc : c ≤ 1) (x : (X.obj k).M) :
    hd.lambdaBallC D k c x ⊆ hd.lambdaBall D k x := by
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace
  intro w hw
  exact lt_of_lt_of_le hw (ENNReal.ofReal_le_ofReal (by
    nlinarith [hd.lambda_pos hD (hd.dist k x (X.obj k).basepoint)]))

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.InjectivityRadiusDecay.lambdaBallC_pairwiseDisjoint (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) (D : Real)
    (k : Nat) (hD : 0 < D) {c : Real} (hc : c ≤ 1) {S : Set ((X.obj k).M)}
    (hS : S.PairwiseDisjoint (hd.lambdaBall D k)) :
    S.PairwiseDisjoint (hd.lambdaBallC D k c) :=
  hS.mono (fun x => hd.lambdaBallC_subset D k hD hc x)

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.InjectivityRadiusDecay.mem_lambdaBallC_dist (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) (hre : hd.RealizesDistance)
    (D : Real) (k : Nat) (c : Real) (x z : (X.obj k).M) :
    z ∈ hd.lambdaBallC D k c x ↔
      hd.dist k z x < c * hd.lambda D (hd.dist k x (X.obj k).basepoint) := by
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace
  change edist z x < ENNReal.ofReal (c * hd.lambda D (hd.dist k x (X.obj k).basepoint)) ↔ _
  rw [hre.edist_eq k z x]
  exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hre.dist_nonneg k z x)

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.InjectivityRadiusDecay.lambdaBallC_subset_of_inter (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X)
    (hre : hd.RealizesDistance) (D : Real) (k : Nat) {c₁ c₂ : Real} (x y : (X.obj k).M)
    (hinter : (hd.lambdaBallC D k c₁ x ∩ hd.lambdaBallC D k c₁ y).Nonempty)
    (hc : 2 * (c₁ * hd.lambda D (hd.dist k x (X.obj k).basepoint)) +
          c₁ * hd.lambda D (hd.dist k y (X.obj k).basepoint)
        ≤ c₂ * hd.lambda D (hd.dist k y (X.obj k).basepoint)) :
    hd.lambdaBallC D k c₁ x ⊆ hd.lambdaBallC D k c₂ y := by
  obtain ⟨w, hwx, hwy⟩ := hinter
  rw [hd.mem_lambdaBallC_dist hre] at hwx hwy
  have hxy : hd.dist k x y <
      c₁ * hd.lambda D (hd.dist k x (X.obj k).basepoint) +
      c₁ * hd.lambda D (hd.dist k y (X.obj k).basepoint) := by
    have ht := hre.dist_triangle k x w y
    have hcomm := hre.dist_comm k x w
    linarith
  intro z hz
  rw [hd.mem_lambdaBallC_dist hre] at hz ⊢
  have ht := hre.dist_triangle k z x y
  linarith

end InjectivityRadiusDecay

end Covering
end DifferentialGeometry.Geometry.Compactness.CheegerGromov
