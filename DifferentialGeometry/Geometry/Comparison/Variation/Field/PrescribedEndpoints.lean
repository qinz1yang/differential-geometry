import DifferentialGeometry.Geometry.Comparison.Variation.Field.PairRealization
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.MFDerivAlongCurve
import DifferentialGeometry.Topology.Manifold.CurveExtension
import DifferentialGeometry.Topology.Manifold.SmoothInterval
import DifferentialGeometry.Geometry.Comparison.Variation.EndpointParallel
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Topology.Manifold.LocalModification
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Topology.Manifold.PrescribedVelocityHomotopy

noncomputable section

open Bundle Filter Function Manifold Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Riemannian.Variation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem exists_variation_with_prescribed_endpoints
    (g : SmoothRiemannianMetric I M) (gamma : ℝ → M) (Y : ℝ → E)
    {a b : ℝ} (hab : a < b) {J : Set ℝ} (hJ : IsOpen J) (habJ : Icc a b ⊆ J)
    (hY : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t => (⟨gamma t, Y t⟩ : TangentBundle I M)) J)
    (betaA betaB : ℝ → M) {P : Set ℝ} (hP : IsOpen P) (h0 : (0 : ℝ) ∈ P)
    (hbetaA : ContMDiffOn 𝓘(ℝ, ℝ) I (8 : ℕ) betaA P)
    (hbetaB : ContMDiffOn 𝓘(ℝ, ℝ) I (8 : ℕ) betaB P)
    (hA0 : betaA 0 = gamma a) (hB0 : betaB 0 = gamma b)
    (hAv : (mfderiv 𝓘(ℝ, ℝ) I betaA 0 1 : E) = Y a)
    (hBv : (mfderiv 𝓘(ℝ, ℝ) I betaB 0 1 : E) = Y b) :
    ∃ f : ℝ → ℝ → M, IsSmoothVariation (I := I) f ∧
      (∀ t ∈ Icc a b, f 0 =ᶠ[𝓝 t] gamma) ∧
      (∀ t ∈ Icc a b,
        (fun r => (mfderiv 𝓘(ℝ, ℝ) I (fun e => f e r) 0 1 : E)) =ᶠ[𝓝 t] Y) ∧
      (fun e => f e a) =ᶠ[𝓝 0] betaA ∧ (fun e => f e b) =ᶠ[𝓝 0] betaB := by
  let L : ℝ → TangentBundle I M := fun t => ⟨gamma t, Y t⟩
  let U := (fun t : ℝ => a + t) ⁻¹' J
  have hU : IsOpen U := hJ.preimage (continuous_const.add continuous_id)
  have hLU : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t => L (a + t)) U :=
    hY.comp (contMDiff_const.add contMDiff_id).contMDiffOn (fun _ ht => ht)
  have hseg : Icc (0 : ℝ) (b - a) ⊆ U := by
    intro t ht
    exact habJ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨Z, hZ, hZgerm⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_global_smooth_curve_eq_near_interval
      (I := I.tangent) (sub_pos.mpr hab).le hU hseg hLU
  let Z' : ℝ → TangentBundle I M := fun t => Z (t - a)
  have hZ' : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ Z' :=
    hZ.comp (contMDiff_id.sub contMDiff_const)
  have hZ'eq (t : ℝ) (ht : t ∈ Icc a b) : Z' =ᶠ[𝓝 t] L := by
    have heq := (hZgerm (t - a) ⟨by linarith [ht.1], by linarith [ht.2]⟩).comp_tendsto
      (continuous_id.sub continuous_const).continuousAt.tendsto
    filter_upwards [heq] with r hr
    have hsum : a + (r - a) = r := by ring
    simpa only [Z', Function.comp_apply, Pi.sub_apply, id_eq, hsum] using hr
  let gamma' : ℝ → M := fun t => (Z' t).proj
  let Y' : ℝ → E := fun t => (Z' t).snd
  have hY' : ContMDiff 𝓘(ℝ, ℝ) I.tangent (8 : ℕ)
      (fun t => (⟨gamma' t, Y' t⟩ : TangentBundle I M)) :=
    hZ'.of_le (WithTop.coe_le_coe.mpr le_top)
  have hbase (t : ℝ) (ht : t ∈ Icc a b) : gamma' =ᶠ[𝓝 t] gamma := by
    filter_upwards [hZ'eq t ht] with r hr
    exact congrArg (fun z : TangentBundle I M => z.proj) hr
  have hfield (t : ℝ) (ht : t ∈ Icc a b) : Y' =ᶠ[𝓝 t] Y := by
    filter_upwards [hZ'eq t ht] with r hr
    exact congrArg (fun z : TangentBundle I M => (z.snd : E)) hr
  let L0 : ℝ := |a - 1| + |b + 1| + 1
  let chi : ContDiffBump (0 : ℝ) :=
    { rIn := L0, rOut := L0 + 1,
      rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  let W : ℝ → E := fun t => chi t • Y' t
  have hW : ContMDiff 𝓘(ℝ, ℝ) I.tangent (8 : ℕ)
      (fun t => (⟨gamma' t, W t⟩ : TangentBundle I M)) := by
    change ∀ t, ContMDiffAt 𝓘(ℝ, ℝ) I.tangent (8 : ℕ)
      (fun t => (⟨gamma' t, W t⟩ : TangentBundle I M)) t
    intro t
    exact DifferentialGeometry.Geometry.Riemannian.Variation.ContMDiffAt.smul_tangentBundleAlong
      (gamma := gamma') (a := fun t : ℝ => chi t) (V := Y') (t := t) (n := (8 : WithTop ℕ∞))
      (chi.contDiff.contMDiff.contMDiffAt.of_le
        (by norm_num : (8 : WithTop ℕ∞) ≤ ∞)) (hY'.contMDiffAt)
  have hWc : IsCompact (closure {t : ℝ | W t ≠ 0}) := by
    have hsupp0 : Function.support W ⊆ Function.support chi := by
      intro t ht
      simp only [Function.mem_support] at ht ⊢
      intro hchi
      exact ht (by simp only [W, hchi, zero_smul])
    have hsupp : {t : ℝ | W t ≠ 0} ⊆ tsupport chi :=
      fun t ht => subset_closure (hsupp0 ht)
    have hchic : IsCompact (tsupport chi) := chi.hasCompactSupport.isCompact
    exact hchic.of_isClosed_subset isClosed_closure
      (closure_minimal hsupp hchic.isClosed)
  obtain ⟨F0, hF0, hF00, hF0v, _⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_homotopy_with_prescribed_initial_velocity
      (g := g) (n := (8 : ℕ∞)) hW hWc
  let f0 : ℝ → ℝ → M := fun s t => F0 (s, t)
  have hF0' : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (8 : ℕ) F0 := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hF0
  have hcenter0 : ∀ t, f0 0 t = gamma' t := fun t => hF00 t
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hbig (t : ℝ) (ht : t ∈ Icc a b) : t ∈ uIcc (a - 1) (b + 1) := by
    rw [uIcc_of_le (by linarith : a - 1 ≤ b + 1)]
    constructor <;> linarith [ht.1, ht.2]
  have hfield0 (t : ℝ) (ht : t ∈ uIcc (a - 1) (b + 1)) :
      (mfderiv 𝓘(ℝ, ℝ) I (fun e => f0 e t) 0 1 : E) = Y' t := by
    have htmin : min (a - 1) (b + 1) ≤ t := by
      rcases mem_uIcc.mp ht with h | h
      · exact le_trans (min_le_left _ _) h.1
      · exact le_trans (min_le_right _ _) h.1
    have htmax : t ≤ max (a - 1) (b + 1) := by
      rcases mem_uIcc.mp ht with h | h
      · exact le_trans h.2 (le_max_right _ _)
      · exact le_trans h.2 (le_max_left _ _)
    have hmin : -(|a - 1| + |b + 1|) ≤ t := by
      have h : -(|a - 1| + |b + 1|) ≤ min (a - 1) (b + 1) := by
        rcases le_total (a - 1) (b + 1) with h | h
        · rw [min_eq_left h]
          nlinarith [neg_abs_le (a - 1), abs_nonneg (b + 1)]
        · rw [min_eq_right h]
          nlinarith [neg_abs_le (b + 1), abs_nonneg (a - 1)]
      linarith
    have hmax : t ≤ |a - 1| + |b + 1| := by
      have h : max (a - 1) (b + 1) ≤ |a - 1| + |b + 1| := by
        rcases le_total (a - 1) (b + 1) with h | h
        · rw [max_eq_right h]
          nlinarith [le_abs_self (b + 1), abs_nonneg (a - 1)]
        · rw [max_eq_left h]
          nlinarith [le_abs_self (a - 1), abs_nonneg (b + 1)]
      linarith
    have htabs : |t| ≤ |a - 1| + |b + 1| := abs_le.mpr ⟨hmin, hmax⟩
    have htmem : t ∈ Metric.closedBall (0 : ℝ) L0 := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      change |t| ≤ |a - 1| + |b + 1| + 1
      linarith
    have hchi1 : chi t = 1 := chi.one_of_mem_closedBall htmem
    have hWt : W t = Y' t := by simp only [W, hchi1, one_smul]
    change (mfderiv 𝓘(ℝ, ℝ) I (fun s => F0 (s, t)) 0 (1 : ℝ) : E) = Y' t
    simpa only [hWt] using hF0v t
  have hA0' : betaA 0 = F0 (0, a) := by
    change betaA 0 = f0 0 a
    rw [hcenter0]
    exact hA0.trans ((hbase a ha).self_of_nhds.symm)
  have hB0' : betaB 0 = F0 (0, b) := by
    change betaB 0 = f0 0 b
    rw [hcenter0]
    exact hB0.trans ((hbase b hb).self_of_nhds.symm)
  have hAv' : (mfderiv 𝓘(ℝ, ℝ) I betaA 0 1 : E) =
      (mfderiv 𝓘(ℝ, ℝ) I (fun e => F0 (e, a)) 0 1 : E) := by
    exact hAv.trans (((hfield0 a (hbig a ha)).trans (hfield a ha).self_of_nhds).symm)
  have hBv' : (mfderiv 𝓘(ℝ, ℝ) I betaB 0 1 : E) =
      (mfderiv 𝓘(ℝ, ℝ) I (fun e => F0 (e, b)) 0 1 : E) := by
    exact hBv.trans (((hfield0 b (hbig b hb)).trans (hfield b hb).self_of_nhds).symm)
  obtain ⟨dA, hdA, hdAP, FA, hFA, hFA0, hFAv, hFAA, hFAB⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_local_modification_preserving_zero_jet
      F0 hP h0 hF0'.contMDiffOn betaA hbetaA hab.ne hA0' hAv'
  have h0A : (0 : ℝ) ∈ Ioo (-dA) dA := ⟨neg_neg_of_pos hdA, hdA⟩
  have hB0A : betaB 0 = FA (0, b) := hB0'.trans (hFA0 b).symm
  have hBvA : (mfderiv 𝓘(ℝ, ℝ) I betaB 0 1 : E) =
      (mfderiv 𝓘(ℝ, ℝ) I (fun e => FA (e, b)) 0 1 : E) :=
    hBv'.trans (hFAv b).symm
  obtain ⟨dB, hdB, hdBA, FB, hFB, hFB0, hFBv, hFBB, hFBA⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_local_modification_preserving_zero_jet
      FA isOpen_Ioo h0A hFA betaB (hbetaB.mono hdAP) hab.ne' hB0A hBvA
  obtain ⟨sigma, hsigma, hsigmaId, hsigmaBound⟩ :=
    DifferentialGeometry.exists_smooth_bounded_eventuallyEq_id (half_pos hdB)
  have hsigma0 : sigma 0 = 0 := hsigmaId.self_of_nhds
  have hsigmaRange (e : ℝ) : sigma e ∈ Ioo (-dB) dB := by
    have h := (abs_le.mp (hsigmaBound e))
    constructor <;> linarith [h.1, h.2]
  let f : ℝ → ℝ → M := fun e t => FB (sigma e, t)
  have hf : IsSmoothVariation (I := I) f := by
    have hcomp : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (8 : ℕ) (fun z : ℝ × ℝ => FB (sigma z.1, z.2)) :=
      hFB.comp_contMDiff
        (((hsigma.comp contDiff_fst).prodMk contDiff_snd).of_le
          (WithTop.coe_le_coe.mpr le_top)).contMDiff
        (fun z => ⟨hsigmaRange z.1, mem_univ _⟩)
    change ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I (8 : ℕ) (fun z : ℝ × ℝ => f z.1 z.2)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hcomp
  have hfinalCenter (t : ℝ) : f 0 t = gamma' t := by
    change FB (sigma 0, t) = gamma' t
    rw [hsigma0, hFB0, hFA0]
    exact hcenter0 t
  have hfinalField (t : ℝ) : (mfderiv 𝓘(ℝ, ℝ) I (fun e => f e t) 0 1 : E) =
      (mfderiv 𝓘(ℝ, ℝ) I (fun e => F0 (e, t)) 0 1 : E) := by
    have heq : (fun e => f e t) =ᶠ[𝓝 0] fun e => FB (e, t) := by
      filter_upwards [hsigmaId] with e he
      exact congrArg (fun z => FB (z, t)) he
    have hvel := congrArg (fun D : ℝ →L[ℝ] E => D 1) (heq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := I))
    exact hvel.trans ((hFBv t).trans (hFAv t))
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
  · intro t ht
    filter_upwards [hbase t ht] with r hr
    exact (hfinalCenter r).trans hr
  · intro t ht
    filter_upwards [hfield t ht, Ioo_mem_nhds (show a - 1 < t by linarith [ht.1])
      (show t < b + 1 by linarith [ht.2])] with r hr hlarge
    exact (hfinalField r).trans ((hfield0 r (by
      rw [uIcc_of_le (by linarith : a - 1 ≤ b + 1)]
      exact ⟨hlarge.1.le, hlarge.2.le⟩)).trans hr)
  · filter_upwards [hsigmaId, isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-dB) dB from
      ⟨neg_neg_of_pos hdB, hdB⟩)] with e he heB
    change sigma e = e at he
    change FB (sigma e, a) = betaA e
    rw [he, hFBA e heB]
    exact hFAA e (hdBA heB)
  · filter_upwards [hsigmaId, isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-dB) dB from
      ⟨neg_neg_of_pos hdB, hdB⟩)] with e he heB
    change sigma e = e at he
    change FB (sigma e, b) = betaB e
    rw [he]
    exact hFBB e heB

end DifferentialGeometry.Geometry.Riemannian.Variation

namespace DifferentialGeometry.Geometry.Riemannian.Variation

universe uM uE uH

theorem exists_compatible_variations_of_endpoint_fields
    {n : ℕ} {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Fin (n + 1) → Type uM} [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    (g : (i : Fin (n + 1)) → SmoothRiemannianMetric I (M i))
    (alpha : (i : Fin (n + 1)) → ℝ → M i) (Y : Fin (n + 1) → ℝ → E)
    (a b : Fin (n + 1) → ℝ) (hab : ∀ i, a i < b i)
    (J : Fin (n + 1) → Set ℝ) (hJ : ∀ i, IsOpen (J i))
    (hseg : ∀ i, Icc (a i) (b i) ⊆ J i)
    (hY : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t => (⟨alpha i t, Y i t⟩ : TangentBundle I (M i))) (J i))
    (F : (i : Fin n) → M i.castSucc → M i.succ)
    (U : (i : Fin n) → Set (M i.castSucc)) (hUopen : ∀ i, IsOpen (U i))
    (hF : ∀ i, ContMDiffOn I I (8 : ℕ) (F i) (U i))
    (hsource : ∀ i, alpha i.castSucc (b i.castSucc) ∈ U i)
    (hpoint : ∀ i, F i (alpha i.castSucc (b i.castSucc)) = alpha i.succ (a i.succ))
    (hfield : ∀ i,
      (mfderiv I I (F i : M i.castSucc → M i.succ) (alpha i.castSucc (b i.castSucc))
        (Y i.castSucc (b i.castSucc)) : E) = Y i.succ (a i.succ))
    (hfirst : Y 0 (a 0) = 0) :
    ∃ f : (i : Fin (n + 1)) → ℝ → ℝ → M i,
      (∀ i, IsSmoothVariation (I := I) (f i)) ∧
      (∀ i t, t ∈ Icc (a i) (b i) → f i 0 =ᶠ[𝓝 t] alpha i) ∧
      (∀ i t, t ∈ Icc (a i) (b i) →
        (fun r => (mfderiv 𝓘(ℝ, ℝ) I (fun e => f i e r) 0 1 : E)) =ᶠ[𝓝 t] Y i) ∧
      (∀ᶠ e in 𝓝 (0 : ℝ), f 0 e (a 0) = alpha 0 (a 0)) ∧
      ∀ᶠ e in 𝓝 (0 : ℝ), ∀ i : Fin n,
        f i.castSucc e (b i.castSucc) ∈ U i ∧
        F i (f i.castSucc e (b i.castSucc)) = f i.succ e (a i.succ) := by
  classical
  let V : (i : Fin (n + 1)) → Set (M i) :=
    Fin.lastCases (motive := fun i => Set (M i)) univ U
  have hV (i : Fin (n + 1)) : V i ∈ 𝓝 (alpha i (b i)) := by
    cases i using Fin.lastCases with
    | last => simp only [V, Fin.lastCases_last]; exact univ_mem
    | cast i =>
      simpa only [V, Fin.lastCases_castSucc] using (hUopen i).mem_nhds (hsource i)
  have hex (i : Fin (n + 1)) := exists_contMDiff_curve_with_velocity_range_subset
    (I := I) (BoundarylessManifold.isInteriorPoint (I := I)) (Y i (b i)) (hV i)
  choose beta hbeta hrange hjet using hex
  have hbeta0 (i : Fin (n + 1)) : beta i 0 = alpha i (b i) :=
    congrArg TotalSpace.proj (hjet i)
  have hbetav (i : Fin (n + 1)) :
      (mfderiv 𝓘(ℝ, ℝ) I (beta i) 0 1 : E) = Y i (b i) :=
    congrArg (fun z : TangentBundle I (M i) => (z.2 : E)) (hjet i)
  have hbetaSource (i : Fin n) (e : ℝ) : beta i.castSucc e ∈ U i := by
    simpa only [V, Fin.lastCases_castSucc] using hrange i.castSucc (mem_range_self e)
  let betaA : (i : Fin (n + 1)) → ℝ → M i :=
    Fin.cases (motive := fun i => ℝ → M i) (fun _ => alpha 0 (a 0))
      (fun i e => F i (beta i.castSucc e))
  have hbetaA (i : Fin (n + 1)) : ContMDiff 𝓘(ℝ, ℝ) I (8 : ℕ) (betaA i) := by
    cases i using Fin.cases with
    | zero => simpa only [betaA, Fin.cases_zero] using
        (contMDiff_const : ContMDiff 𝓘(ℝ, ℝ) I (8 : ℕ) (fun _ : ℝ => alpha 0 (a 0)))
    | succ i =>
      simpa only [betaA, Fin.cases_succ, Function.comp_def] using
        (hF i).comp_contMDiff
          ((hbeta i.castSucc).of_le (WithTop.coe_le_coe.mpr le_top)) (hbetaSource i)
  have hbetaA0 (i : Fin (n + 1)) : betaA i 0 = alpha i (a i) := by
    cases i using Fin.cases with
    | zero => rfl
    | succ i => simpa only [betaA, Fin.cases_succ, hbeta0] using hpoint i
  have hbetaAv (i : Fin (n + 1)) :
      (mfderiv 𝓘(ℝ, ℝ) I (betaA i) 0 1 : E) = Y i (a i) := by
    cases i using Fin.cases with
    | zero =>
      simp only [betaA, Fin.cases_zero, mfderiv_const, hfirst]
      rfl
    | succ i =>
      have heq := mfderiv_comp_apply 0
        (((hF i _ (hbetaSource i 0)).contMDiffAt
          ((hUopen i).mem_nhds (hbetaSource i 0))).mdifferentiableAt (by norm_num))
        ((hbeta i.castSucc).mdifferentiableAt (by simp)) (1 : ℝ)
      change (mfderiv 𝓘(ℝ, ℝ) I (betaA i.succ) 0 1 : E) =
        (mfderiv I I (F i : M i.castSucc → M i.succ) (beta i.castSucc 0) : E →L[ℝ] E)
          (mfderiv 𝓘(ℝ, ℝ) I (beta i.castSucc) 0 1) at heq
      have hmap : (mfderiv I I (F i : M i.castSucc → M i.succ) (beta i.castSucc 0) : E →L[ℝ] E) =
          mfderiv I I (F i : M i.castSucc → M i.succ) (alpha i.castSucc (b i.castSucc)) :=
        mfderiv_congr_point (hbeta0 i.castSucc)
      rw [hbetav] at heq
      exact heq.trans ((congrArg (fun L : E →L[ℝ] E => L (Y i.castSucc (b i.castSucc)))
        hmap).trans (hfield i))
  have hvar (i : Fin (n + 1)) := exists_variation_with_prescribed_endpoints
    (g i) (alpha i) (Y i) (hab i) (hJ i) (hseg i) (hY i)
    (betaA i) (beta i) isOpen_univ (mem_univ (0 : ℝ))
    (hbetaA i).contMDiffOn
    ((hbeta i).of_le (WithTop.coe_le_coe.mpr le_top)).contMDiffOn
    (hbetaA0 i) (hbeta0 i) (hbetaAv i) (hbetav i)
  choose f hf hcenter hvariation hleft hright using hvar
  refine ⟨f, hf, hcenter, hvariation, ?_, ?_⟩
  · filter_upwards [hleft 0] with e he
    exact he
  · have hjoin (i : Fin n) : ∀ᶠ e in 𝓝 (0 : ℝ),
        f i.castSucc e (b i.castSucc) ∈ U i ∧
        F i (f i.castSucc e (b i.castSucc)) = f i.succ e (a i.succ) := by
      filter_upwards [hright i.castSucc, hleft i.succ] with e heR heL
      rw [heR, heL]
      exact ⟨hbetaSource i e, rfl⟩
    exact eventually_all.mpr hjoin

end DifferentialGeometry.Geometry.Riemannian.Variation
