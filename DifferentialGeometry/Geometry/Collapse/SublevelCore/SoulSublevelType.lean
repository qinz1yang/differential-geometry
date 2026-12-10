module

public import DifferentialGeometry.Topology.VectorBundle.DiscCoreExhaustion

public import DifferentialGeometry.Geometry.Collapse.SublevelCore.CoreSublevelIsotopy
public import DifferentialGeometry.Geometry.Collapse.SublevelCore.DistanceBallIsotopy
public import DifferentialGeometry.Geometry.Collapse.SublevelCore.TransverseCore
public import DifferentialGeometry.Topology.Manifold.RegularLevel.SublevelTransfer
public import DifferentialGeometry.Topology.VectorBundle.ClosedDiscCompact
public import DifferentialGeometry.Topology.VectorBundle.DiscRadiusDiffeomorph
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.Compact
import all Mathlib.Topology.VectorBundle.Constructions

public section

set_option autoImplicit false

noncomputable section

open Set Filter Bundle Manifold
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Metric.Comparison

open DifferentialGeometry.Topology.Morse DifferentialGeometry.Manifold.RegularLevel
open DifferentialGeometry.Topology.VectorBundle

section Disc

variable {EB F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [FiniteDimensional ℝ EB] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V IB]
  [IsContMDiffRiemannianBundle IB ∞ F V]

end Disc

section Soul

open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent DifferentialGeometry.Geometry.Operator

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

variable {EB F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [FiniteDimensional ℝ EB] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [CompactSpace B]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V IB]
  [IsContMDiffRiemannianBundle IB ∞ F V]

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [IsManifold IB ∞ B]
  [ContMDiffVectorBundle ∞ F V IB] in
theorem noncompact_sublevel_disc_embedding (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) {p : M} {η : M → ℝ} {ε : ℝ≥0} {e : ℝ}
    (hε1 : (ε : ℝ) < 1) (he : e < 1 / 40) (hclose : ∀ x, |η x - dist p x| < e)
    (hlip : LipschitzWith ε (fun x => η x - dist p x))
    {W : Set M} (hW : IsOpen W) (hCW : ∀ x, 1 / 10 ≤ dist p x → dist p x ≤ 10 → x ∈ W)
    (hηW : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ η W)
    (hgrad : ∀ x, 1 / 10 ≤ dist p x → dist p x ≤ 10 →
      (1 - (ε : ℝ)) ^ 2 ≤
        g.inner x (gradientFun (I := I) g η x) (gradientFun (I := I) g η x))
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    (j : PartialDiffeomorph I I N M ∞)
    (eN : PartialDiffeomorph (IB.prod 𝓘(ℝ, F)) I (TotalSpace F V) N ∞)
    (hdisc : {z : TotalSpace F V | ‖z.2‖ ≤ 1} ⊆ eN.source)
    (hDN : (eN : TotalSpace F V → N) '' {z | ‖z.2‖ ≤ 1} ⊆ j.source)
    (hAD : {x | η x ≤ 1 / 8} ⊆
      interior ((j : N → M) '' ((eN : TotalSpace F V → N) '' {z | ‖z.2‖ ≤ 1})))
    (hDb : (j : N → M) '' ((eN : TotalSpace F V → N) '' {z | ‖z.2‖ ≤ 1}) ⊆ {x | η x < 3})
    (hdef : ∀ q ∈ frontier ((j : N → M) '' ((eN : TotalSpace F V → N) '' {z | ‖z.2‖ ≤ 1})),
      ∃ U : Set M, IsOpen U ∧ q ∈ U ∧ ∃ f : M → ℝ,
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U ∧
        ((j : N → M) '' ((eN : TotalSpace F V → N) '' {z | ‖z.2‖ ≤ 1})) ∩ U =
          {x | f x ≤ 0} ∩ U ∧
        0 < mvfderiv (I := I) f q
          ((g.inner q (gradientFun (I := I) g η q) (gradientFun (I := I) g η q))⁻¹ •
            gradientFun (I := I) g η q))
    {ρ : ℝ} (hρ : ρ ∈ Icc (1 / 5 : ℝ) 2) :
    ∃ Hs : ℝ → Diffeomorph I I M M ∞,
      Hs 0 = Diffeomorph.refl I M ∞ ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Hs q.1 q.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => (Hs q.1).symm q.2) ∧
      (∃ S : Set M, IsCompact S ∧ S ⊆ η ⁻¹' Ioo (1 / 8) 3 ∧
        ∀ t x, x ∉ S → Hs t x = x ∧ (Hs t).symm x = x) ∧
      ∃ Ψ : PartialDiffeomorph (IB.prod 𝓘(ℝ, F)) I (TotalSpace F V) M ∞,
        {z : TotalSpace F V | ‖z.2‖ ≤ 1} ⊆ Ψ.source ∧
        (∀ z, Ψ z = Hs 1 (j (eN z))) ∧
        (Ψ : TotalSpace F V → M) '' {z | ‖z.2‖ ≤ 1} = {x | η x ≤ ρ} := by
  obtain ⟨Hs, h0, hs1, hs2, hsupp, himg⟩ := radial_core_isotopy_of_transverse g hEnorm hε1 he
    hclose hlip hW hCW hηW hgrad (isClosed_image_closedUnitDisc j eN hdisc hDN) hAD hDb hdef hρ
  refine ⟨Hs, h0, hs1, hs2, hsupp, eN.trans (j.trans (Hs 1).toPartialDiffeomorph), ?_,
    fun z => rfl, ?_⟩
  · intro z hz
    rw [PartialDiffeomorph.trans_source, PartialDiffeomorph.trans_source]
    refine ⟨hdisc hz, hDN ⟨z, hz, rfl⟩, ?_⟩
    change j (eN z) ∈ (univ : Set M)
    exact mem_univ _
  · change ((Hs 1) ∘ (j : N → M) ∘ (eN : TotalSpace F V → N)) '' {z | ‖z.2‖ ≤ 1} = _
    rw [image_comp, image_comp]
    exact himg

theorem noncompact_sublevel_diffeomorph (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) {p : M} {η : M → ℝ} {ε : ℝ≥0} {e : ℝ}
    (hε1 : (ε : ℝ) < 1) (he : e < 1 / 40) (hclose : ∀ x, |η x - dist p x| < e)
    (hlip : LipschitzWith ε (fun x => η x - dist p x))
    {W : Set M} (hW : IsOpen W) (hCW : ∀ x, 1 / 10 ≤ dist p x → dist p x ≤ 10 → x ∈ W)
    (hηW : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ η W)
    (hgrad : ∀ x, 1 / 10 ≤ dist p x → dist p x ≤ 10 →
      (1 - (ε : ℝ)) ^ 2 ≤
        g.inner x (gradientFun (I := I) g η x) (gradientFun (I := I) g η x))
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    (j : PartialDiffeomorph I I N M ∞)
    (eN : PartialDiffeomorph (IB.prod 𝓘(ℝ, F)) I (TotalSpace F V) N ∞)
    (hdisc : {z : TotalSpace F V | ‖z.2‖ ≤ 1} ⊆ eN.source)
    (hDN : (eN : TotalSpace F V → N) '' {z | ‖z.2‖ ≤ 1} ⊆ j.source)
    (hAD : {x | η x ≤ 1 / 8} ⊆
      interior ((j : N → M) '' ((eN : TotalSpace F V → N) '' {z | ‖z.2‖ ≤ 1})))
    (hDb : (j : N → M) '' ((eN : TotalSpace F V → N) '' {z | ‖z.2‖ ≤ 1}) ⊆ {x | η x < 3})
    (hdef : ∀ q ∈ frontier ((j : N → M) '' ((eN : TotalSpace F V → N) '' {z | ‖z.2‖ ≤ 1})),
      ∃ U : Set M, IsOpen U ∧ q ∈ U ∧ ∃ f : M → ℝ,
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U ∧
        ((j : N → M) '' ((eN : TotalSpace F V → N) '' {z | ‖z.2‖ ≤ 1})) ∩ U =
          {x | f x ≤ 0} ∩ U ∧
        0 < mvfderiv (I := I) f q
          ((g.inner q (gradientFun (I := I) g η q) (gradientFun (I := I) g η q))⁻¹ •
            gradientFun (I := I) g η q))
    {m : ℕ} (hd : Module.finrank ℝ (EB × F) = m + 1) (hE : Module.finrank ℝ E = m + 1)
    {ρ : ℝ} (hρ : ρ ∈ Icc (1 / 5 : ℝ) 2) :
    let I' := I.transContinuousLinearEquiv
      (ContinuousLinearEquiv.ofFinrankEq (hE.trans (Module.finrank_fin_fun ℝ).symm) :
        E ≃L[ℝ] MorseModel (m + 1))
    ∃ f : M → ℝ, ∃ hf : ContMDiff I' 𝓘(ℝ, ℝ) ∞ f,
      ∃ hr : ∀ x, f x = ρ → mfderiv I' 𝓘(ℝ, ℝ) f x ≠ 0,
      (∀ x, f x ≤ ρ ↔ η x ≤ ρ) ∧ (∀ x, f x = ρ ↔ η x = ρ) ∧
      (∃ O : Set M, IsOpen O ∧ η ⁻¹' Icc (1 / 8) 3 ⊆ O ∧ EqOn f η O) ∧
      ∃ Hs : ℝ → Diffeomorph I I M M ∞,
        Hs 0 = Diffeomorph.refl I M ∞ ∧
        ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Hs q.1 q.2) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => (Hs q.1).symm q.2) ∧
        (∃ S : Set M, IsCompact S ∧ S ⊆ η ⁻¹' Ioo (1 / 8) 3 ∧
          ∀ t x, x ∉ S → Hs t x = x ∧ (Hs t).symm x = x) ∧
        let _ := normClosedDiscBundleChartedSpace (IB := IB) (V := V) hd 1 one_pos
        let _ := sublevelChartedSpace I' hf hr
        ∃ Φ : Diffeomorph (morseModelWithCornersHalfSpace m) (morseModelWithCornersHalfSpace m)
          {z : TotalSpace F V // ‖z.2‖ ≤ 1} {x : M // f x ≤ ρ} ∞,
          ∀ z, (Φ z : M) = Hs 1 (j (eN z)) := by
  intro I'
  let eM : E ≃L[ℝ] MorseModel (m + 1) :=
    ContinuousLinearEquiv.ofFinrankEq (hE.trans (Module.finrank_fin_fun ℝ).symm)
  obtain ⟨Hs, h0, hs1, hs2, hsupp, Ψ, hΨs, hΨ, hΨimg⟩ :=
    noncompact_sublevel_disc_embedding g hEnorm hε1 he hclose hlip hW hCW hηW hgrad j eN
      hdisc hDN hAD hDb hdef hρ
  have hη : Continuous η :=
    (hlip.continuous.add (continuous_const.dist continuous_id)).congr
      (fun x => sub_add_cancel (η x) (dist p x))
  have : ProperSpace M :=
    ⟨fun x r => DifferentialGeometry.Geometry.Exponential.soul_isCompact_closedBall
      (I := I) g hEnorm x r⟩
  have hK : IsCompact (η ⁻¹' Icc (1 / 8 : ℝ) 3) :=
    isCompact_preimage_of_abs_sub_dist_lt hη hclose isCompact_Icc
  have hann := radialBand_subset_annulus hclose he
  have hKW : η ⁻¹' Icc (1 / 8 : ℝ) 3 ⊆ W := fun x hx =>
    hCW x (hann hx).1.le (hann hx).2.le
  obtain ⟨f, hfI, ⟨O, hO, hKO, hOW, hEq⟩, hlo, hhi⟩ :=
    Topology.Manifold.exists_contMDiff_eqOn_band hη hW hηW (by norm_num : (1 / 8 : ℝ) < 3) hK hKW
  have hρb : ρ ∈ Icc (1 / 8 : ℝ) 3 := ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
  have hle : ∀ x, f x ≤ ρ ↔ η x ≤ ρ := fun x => Topology.Manifold.band_le_iff hEq hKO hlo hhi hρb
  have hf : ContMDiff I' 𝓘(ℝ, ℝ) ∞ f := eM.contMDiff_transContinuousLinearEquiv_left.mpr hfI
  have hr : ∀ x, f x = ρ → mfderiv I' 𝓘(ℝ, ℝ) f x ≠ 0 := by
    intro x hx hzero
    have hηx : η x = ρ := (Topology.Manifold.band_eq_iff hEq hKO hlo hhi hρb).1 hx
    have hxK : x ∈ η ⁻¹' Icc (1 / 8 : ℝ) 3 := by
      change η x ∈ Icc (1 / 8 : ℝ) 3
      rw [hηx]
      exact hρb
    have hzI : mfderiv I 𝓘(ℝ, ℝ) f x = 0 :=
      (isCriticalPointAt_transContinuousLinearEquiv_iff I eM f x).mp hzero
    have hfη : f =ᶠ[𝓝 x] η := Filter.eventuallyEq_of_mem (hO.mem_nhds (hKO hxK)) hEq
    have hηd : MDifferentiableAt I 𝓘(ℝ, ℝ) η x :=
      (hηW.contMDiffAt (hW.mem_nhds (hKW hxK))).mdifferentiableAt (by simp)
    have hfd : HasMFDerivAt I 𝓘(ℝ, ℝ) f x (mfderiv I 𝓘(ℝ, ℝ) η x) :=
      hηd.hasMFDerivAt.congr_of_eventuallyEq hfη
    have hzη : mfderiv I 𝓘(ℝ, ℝ) η x = 0 := by
      rw [← hfd.mfderiv]
      exact hzI
    have hd0 : mvfderiv (I := I) η x = 0 := by
      unfold mvfderiv
      rw [hzη]
      rfl
    have hpos : 0 < g.inner x (gradientFun (I := I) g η x) (gradientFun (I := I) g η x) := by
      have hm : 0 < 1 - (ε : ℝ) := by linarith
      exact lt_of_lt_of_le (by positivity) (hgrad x (hann hxK).1.le (hann hxK).2.le)
    rw [inner_gradientFun, hd0] at hpos
    exact lt_irrefl _ hpos
  have himg : (Ψ : TotalSpace F V → M) '' {z | ‖z.2‖ ≤ 1} = {x | f x ≤ ρ} := by
    rw [hΨimg]
    ext x
    exact (hle x).symm
  refine ⟨f, hf, hr, hle, fun x => Topology.Manifold.band_eq_iff hEq hKO hlo hhi hρb, ⟨O, hO, hKO, hEq⟩, Hs, h0,
    hs1, hs2, hsupp, ?_⟩
  obtain ⟨Φ, hΦ⟩ := exists_closedDisc_diffeomorph_sublevel hd eM Ψ hΨs hf hr himg
  exact ⟨Φ, fun z => (hΦ z).trans (hΨ z)⟩

theorem noncompact_distance_ball_homeomorph (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) {p : M} {η : M → ℝ} {ε : ℝ≥0} {e : ℝ}
    (hε : (ε : ℝ) < 1 / 2) (he : e < 1 / 40) (hclose : ∀ x, |η x - dist p x| < e)
    (hlip : LipschitzWith ε (fun x => η x - dist p x))
    {W : Set M} (hW : IsOpen W) (hCW : ∀ x, 1 / 10 ≤ dist p x → dist p x ≤ 10 → x ∈ W)
    (hηW : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ η W)
    (hgrad : ∀ x, 1 / 10 ≤ dist p x → dist p x ≤ 10 →
      (1 - (ε : ℝ)) ^ 2 ≤
        g.inner x (gradientFun (I := I) g η x) (gradientFun (I := I) g η x))
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    (j : PartialDiffeomorph I I N M ∞)
    (eN : PartialDiffeomorph (IB.prod 𝓘(ℝ, F)) I (TotalSpace F V) N ∞)
    (hdisc : {z : TotalSpace F V | ‖z.2‖ ≤ 1} ⊆ eN.source)
    (hDN : (eN : TotalSpace F V → N) '' {z | ‖z.2‖ ≤ 1} ⊆ j.source)
    (hAD : {x | η x ≤ 1 / 8} ⊆
      interior ((j : N → M) '' ((eN : TotalSpace F V → N) '' {z | ‖z.2‖ ≤ 1})))
    (hDb : (j : N → M) '' ((eN : TotalSpace F V → N) '' {z | ‖z.2‖ ≤ 1}) ⊆ {x | η x < 3})
    (hdef : ∀ q ∈ frontier ((j : N → M) '' ((eN : TotalSpace F V → N) '' {z | ‖z.2‖ ≤ 1})),
      ∃ U : Set M, IsOpen U ∧ q ∈ U ∧ ∃ f : M → ℝ,
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U ∧
        ((j : N → M) '' ((eN : TotalSpace F V → N) '' {z | ‖z.2‖ ≤ 1})) ∩ U =
          {x | f x ≤ 0} ∩ U ∧
        0 < mvfderiv (I := I) f q
          ((g.inner q (gradientFun (I := I) g η q) (gradientFun (I := I) g η q))⁻¹ •
            gradientFun (I := I) g η q))
    {m : ℕ} (hd : Module.finrank ℝ (EB × F) = m + 1) (hE : Module.finrank ℝ E = m + 1)
    {ρ : ℝ} (hρ : ρ ∈ Icc (1 / 5 : ℝ) 2) :
    ∃ h : {z : TotalSpace F V // ‖z.2‖ ≤ 1} ≃ₜ Metric.closedBall p ρ,
      ∀ z, ((h z : M) ∈ Metric.sphere p ρ ↔ ‖z.1.2‖ = 1) ∧
        ((h z : M) ∈ Metric.ball p ρ ↔ ‖z.1.2‖ < 1) := by
  obtain ⟨f, hf, hr, hle, heq, -, Hs, -, -, -, -, hΦ⟩ :=
    noncompact_sublevel_diffeomorph g hEnorm (lt_trans hε (by norm_num)) he hclose hlip hW
      hCW hηW hgrad j eN hdisc hDN hAD hDb hdef hd hE hρ
  let I' := I.transContinuousLinearEquiv
    (ContinuousLinearEquiv.ofFinrankEq (hE.trans (Module.finrank_fin_fun ℝ).symm) :
      E ≃L[ℝ] MorseModel (m + 1))
  let _ := normClosedDiscBundleChartedSpace (IB := IB) (V := V) hd 1 one_pos
  have := normClosedDiscBundle_isManifold (IB := IB) (V := V) hd 1 one_pos
  let _ := sublevelChartedSpace I' hf hr
  have := sublevelIsManifold I' hf hr
  obtain ⟨Φ, -⟩ := hΦ
  obtain ⟨G, -, -, -, -, -, hGball, hGsph, hGb⟩ :=
    radial_distance_sublevel_isotopy g hEnorm hε he hclose hlip hW hCW hηW hgrad hρ
  obtain ⟨gB, hgB, hgBeq⟩ :=
    (inferInstance : IsContMDiffRiemannianBundle IB ∞ F V).exists_contMDiff
  have : IsContinuousRiemannianBundle F V := ⟨gB, hgB.continuous, hgBeq⟩
  have : CompactSpace {z : TotalSpace F V // ‖z.2‖ ≤ 1} :=
    isCompact_iff_compactSpace.mp (isCompact_closedDiscBundle 1)
  have hmem : ∀ z, G 1 (Φ z) ∈ Metric.closedBall p ρ := by
    intro z
    rw [← hGball]
    exact ⟨Φ z, (hle _).1 (Φ z).2, rfl⟩
  let k : {z : TotalSpace F V // ‖z.2‖ ≤ 1} → Metric.closedBall p ρ :=
    fun z => ⟨G 1 (Φ z), hmem z⟩
  have hk : Continuous k :=
    ((G 1).continuous.comp (continuous_subtype_val.comp Φ.continuous)).subtype_mk _
  have hinj : Function.Injective k := by
    intro z w hzw
    have h1 : G 1 (Φ z) = G 1 (Φ w) := congrArg Subtype.val hzw
    exact Φ.injective (Subtype.ext ((G 1).injective h1))
  have hsurj : Function.Surjective k := by
    rintro ⟨y, hy⟩
    rw [← hGball] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    refine ⟨Φ.symm ⟨x, (hle x).2 hx⟩, Subtype.ext ?_⟩
    change G 1 (Φ (Φ.symm ⟨x, (hle x).2 hx⟩) : M) = G 1 x
    rw [Φ.apply_symm_apply]
  let h := hk.homeoOfEquivCompactToT2 (f := Equiv.ofBijective k ⟨hinj, hsurj⟩)
  have hbd : ∀ z : {z : TotalSpace F V // ‖z.2‖ ≤ 1}, η (Φ z : M) = ρ ↔ ‖z.1.2‖ = 1 := by
    intro z
    have hb : (morseModelWithCornersHalfSpace m).IsBoundaryPoint (Φ z) ↔ f (Φ z) = ρ :=
      sublevelBoundary_iff I' hf hr (Φ z)
    have hz : (morseModelWithCornersHalfSpace m).IsBoundaryPoint z ↔ ‖z.1.2‖ = 1 :=
      normClosedDiscBundle_boundary_iff (IB := IB) hd 1 one_pos z
    exact (heq _).symm.trans (hb.symm.trans
      (((Φ.isLocalDiffeomorph z).isBoundaryPoint_iff (by simp)).symm.trans hz))
  refine ⟨h, fun z => ⟨?_, ?_⟩⟩
  · exact (Set.ext_iff.mp hGsph (G 1 (Φ z : M))).symm.trans
      (((G 1).injective.mem_set_image).trans (hbd z))
  · have hle1 : η (Φ z : M) ≤ ρ := (hle _).1 (Φ z).2
    refine (Set.ext_iff.mp hGb (G 1 (Φ z : M))).symm.trans
      (((G 1).injective.mem_set_image).trans ?_)
    change η (Φ z : M) < ρ ↔ ‖z.1.2‖ < 1
    rw [lt_iff_le_and_ne, lt_iff_le_and_ne]
    exact ⟨fun h' => ⟨z.2, fun h1 => h'.2 ((hbd z).2 h1)⟩,
      fun h' => ⟨hle1, fun h1 => h'.2 ((hbd z).1 h1)⟩⟩

theorem soul_disc_sublevel_type {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] [T3Space N] (gN : SmoothRiemannianMetric I N)
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (j : PartialDiffeomorph I I N M ∞) (n : N) {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1 / 10) (hcpt : IsCompact (riemannianClosedBallOf gN n 10))
    (hsrc : riemannianClosedBallOf gN n 10 ⊆ j.source)
    (hlower : ∀ z ∈ riemannianClosedBallOf gN n 10, ∀ v : TangentSpace I z,
      (1 - lam) ^ 2 * gN.inner z v v ≤
        g.inner (j z) (mfderiv I I j z v) (mfderiv I I j z v))
    (hupper : ∀ z ∈ riemannianClosedBallOf gN n 10, ∀ v : TangentSpace I z,
      g.inner (j z) (mfderiv I I j z v) (mfderiv I I j z v) ≤
        (1 + lam) ^ 2 * gN.inner z v v)
    {η : M → ℝ} {ε : ℝ≥0} {e : ℝ} (hε1 : (ε : ℝ) < 1) (he : e < 1 / 40)
    (hclose : ∀ x, |η x - dist (j n) x| < e)
    (hlip : LipschitzWith ε (fun x => η x - dist (j n) x))
    {W : Set M} (hW : IsOpen W)
    (hCW : ∀ x, 1 / 10 ≤ dist (j n) x → dist (j n) x ≤ 10 → x ∈ W)
    (hηW : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ η W)
    (hgrad : ∀ x, 1 / 10 ≤ dist (j n) x → dist (j n) x ≤ 10 →
      (1 - (ε : ℝ)) ^ 2 ≤
        g.inner x (gradientFun (I := I) g η x) (gradientFun (I := I) g η x))
    (eN : PartialDiffeomorph (IB.prod 𝓘(ℝ, F)) I (TotalSpace F V) N ∞)
    (hdisc : {z : TotalSpace F V | ‖z.2‖ ≤ 1} ⊆ eN.source)
    (hin : riemannianClosedBallOf gN n (1 / 2) ⊆
      interior ((eN : TotalSpace F V → N) '' {z | ‖z.2‖ ≤ 1}))
    (hout : (eN : TotalSpace F V → N) '' {z | ‖z.2‖ ≤ 1} ⊆ riemannianBallOf gN n 2)
    {O : Set N} (hO : IsOpen O) (Vf : (x : N) → TangentSpace I x)
    (hV : ContMDiffOn I I.tangent ∞ (fun x => (⟨x, Vf x⟩ : TangentBundle I N)) O)
    (hdef : ∀ q ∈ frontier ((eN : TotalSpace F V → N) '' {z | ‖z.2‖ ≤ 1}),
      ∃ L : Set N, IsOpen L ∧ q ∈ L ∧ ∃ f : N → ℝ, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f L ∧
        (eN : TotalSpace F V → N) '' {z | ‖z.2‖ ≤ 1} ∩ L = {x | f x ≤ 0} ∩ L ∧
        0 < mvfderiv (I := I) f q (Vf q))
    {Wc : Set M} (hWc : IsOpen Wc)
    (hfrWc : frontier ((j : N → M) '' ((eN : TotalSpace F V → N) '' {z | ‖z.2‖ ≤ 1})) ⊆ Wc)
    (hWcO : Wc ⊆ (j : N → M) '' (O ∩ j.source)) (hpWc : j n ∉ Wc)
    {α Bd : ℝ}
    (hZB : ∀ x ∈ Wc, √(g.inner x (modelPushedField j Vf x) (modelPushedField j Vf x)) ≤ Bd)
    (hdir : ∀ x ∈ Wc, ∀ u ∈ Comparison.Soul.inwardMinimizingDirections (I := I) g hEnorm (j n) x,
      g.inner x (modelPushedField j Vf x) u ≤ -α)
    (hmargin : ε * Bd < α)
    {m : ℕ} (hd : Module.finrank ℝ (EB × F) = m + 1) (hE : Module.finrank ℝ E = m + 1) :
    let I' := I.transContinuousLinearEquiv
      (ContinuousLinearEquiv.ofFinrankEq (hE.trans (Module.finrank_fin_fun ℝ).symm) :
        E ≃L[ℝ] MorseModel (m + 1))
    ∃ j₁ : PartialDiffeomorph I I N M ∞, j₁.source = j.source ∧ j₁ n = j n ∧
      (j₁ : N → M) '' ((eN : TotalSpace F V → N) '' {z | ‖z.2‖ ≤ 1}) = {x | η x ≤ 1} ∧
      ∀ ρ ∈ Icc (1 / 5 : ℝ) 2, ∃ f : M → ℝ, ∃ hf : ContMDiff I' 𝓘(ℝ, ℝ) ∞ f,
        ∃ hr : ∀ x, f x = ρ → mfderiv I' 𝓘(ℝ, ℝ) f x ≠ 0,
        (∀ x, f x ≤ ρ ↔ η x ≤ ρ) ∧
        let _ := normClosedDiscBundleChartedSpace (IB := IB) (V := V) hd 1 one_pos
        let _ := sublevelChartedSpace I' hf hr
        ∃ Φ : Diffeomorph (morseModelWithCornersHalfSpace m) (morseModelWithCornersHalfSpace m)
          {z : TotalSpace F V // ‖z.2‖ ≤ 1} {x : M // f x ≤ ρ} ∞,
          ∃ K : Diffeomorph I I M M ∞, ∀ z, (Φ z : M) = K (j₁ (eN z)) := by
  intro I'
  obtain ⟨gB, hgB, hgBeq⟩ :=
    (inferInstance : IsContMDiffRiemannianBundle IB ∞ F V).exists_contMDiff
  have : IsContinuousRiemannianBundle F V := ⟨gB, hgB.continuous, hgBeq⟩
  have hDNc : IsClosed ((eN : TotalSpace F V → N) '' {z | ‖z.2‖ ≤ 1}) :=
    ((isCompact_closedDiscBundle 1).image_of_continuousOn
      (eN.contMDiffOn.continuousOn.mono hdisc)).isClosed
  have hDN10 : (eN : TotalSpace F V → N) '' {z | ‖z.2‖ ≤ 1} ⊆
      riemannianClosedBallOf gN n 10 := fun z hz => by
    have h := hout hz
    change riemannianEDistOf gN n z < _ at h
    change riemannianEDistOf gN n z ≤ _
    exact h.le.trans (ENNReal.ofReal_le_ofReal (by norm_num))
  obtain ⟨-, -, -, -, -, j₁, hj₁s, -, hj₁n, hj₁D, -, hAD, hDb, hdef₁⟩ :=
    exists_core_sublevel_isotopy_of_source_collar gN g hEnorm j n hlam0 hlam1 hcpt hsrc hlower hupper hε1
      he hclose hlip hW hCW hηW hgrad hDNc hin hout hO Vf hV hdef hWc hfrWc hWcO hpWc hZB hdir
      hmargin
  refine ⟨j₁, hj₁s, hj₁n, hj₁D, fun ρ hρ => ?_⟩
  have hclose₁ : ∀ x, |η x - dist (j₁ n) x| < e := by rw [hj₁n]; exact hclose
  have hlip₁ : LipschitzWith ε (fun x => η x - dist (j₁ n) x) := by rw [hj₁n]; exact hlip
  have hCW₁ : ∀ x, 1 / 10 ≤ dist (j₁ n) x → dist (j₁ n) x ≤ 10 → x ∈ W := by
    rw [hj₁n]; exact hCW
  have hgrad₁ : ∀ x, 1 / 10 ≤ dist (j₁ n) x → dist (j₁ n) x ≤ 10 →
      (1 - (ε : ℝ)) ^ 2 ≤
        g.inner x (gradientFun (I := I) g η x) (gradientFun (I := I) g η x) := by
    rw [hj₁n]; exact hgrad
  obtain ⟨f, hf, hr, hle, -, -, Hs, -, -, -, -, hΦ⟩ :=
    noncompact_sublevel_diffeomorph g hEnorm hε1 he hclose₁ hlip₁ hW hCW₁ hηW hgrad₁ j₁ eN
      hdisc (by rw [hj₁s]; exact hDN10.trans hsrc) hAD hDb
      (fun q hq => by
        obtain ⟨L, hL, hqL, f', hf', hset, h1⟩ := hdef₁ q hq
        exact ⟨L, hL, hqL, f', hf', hset, by rw [h1]; exact one_pos⟩) hd hE hρ
  obtain ⟨Φ, hΦ'⟩ := hΦ
  exact ⟨f, hf, hr, hle, Φ, Hs 1, hΦ'⟩

end Soul

end DifferentialGeometry.Geometry.Collapse
