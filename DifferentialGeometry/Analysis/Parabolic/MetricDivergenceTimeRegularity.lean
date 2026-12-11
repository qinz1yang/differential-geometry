module

public import DifferentialGeometry.Analysis.Parabolic.MetricDivergenceHigherRegularity
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.TimeSecondWeakDerivative
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.WeakPartialRegularity
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

public section

section

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

theorem exists_local_weak_partial_trees_of_second_time_derivative_of_metric_divergence_equation
    {D : TimeInterval.RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I_hs M}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I_hs) (M := M) D g)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (α : M) {Ω Ω₀ : Set EuStd} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω)
    {c d : ℝ} (hac : a < c) (hdb : d < b) (hcd : c < d) (N : ℕ) :
    let μ := volume.restrict (Icc a b)
    let ν := μ.prod (volume.restrict Ω)
    let ρ := fun p : ℝ × EuStd => densityOnEuclid (I := I_hs) (g p.1) α p.2
    let A := fun i j (p : ℝ × EuStd) => weightedInvGramOnEuclid (I := I_hs) (g p.1) α i j p.2
    ∀ U : Lp ℝ 2 ν, ∀ K : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      ∀ F : ∀ m : ℕ, (Fin m → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν,
      (∀ i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
        (fun z => K i (t, z)) (fun z => U (t, z)) Ω) →
      (∀ m < N + 2, ∀ β i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
        (fun z => F (m + 1) (Fin.cons i β) (t, z)) (fun z => F m β (t, z)) Ω) →
      (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω →
        (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ i, ∑ j, ∫ p, A i j p * K i p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) -
            ∫ p, F 0 (fun i => Fin.elim0 i) p * φ p ∂ν) →
      let μ₀ := μ.restrict (Icc c d)
      let ν₀ := μ₀.prod (volume.restrict Ω₀)
      ∀ Ft : ∀ m : ℕ, (Fin m → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν₀,
        (∀ m < N, ∀ β i, ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv i
          (fun z => Ft (m + 1) (Fin.cons i β) (t, z)) (fun z => Ft m β (t, z)) Ω₀) →
        (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Ioo c d ×ˢ Ω₀ →
          (∫ p, F 0 (fun i => Fin.elim0 i) p * fderiv ℝ φ p (1, 0) ∂ν₀) =
            -∫ p, Ft 0 (fun i => Fin.elim0 i) p * φ p ∂ν₀) →
        ∃ Q Rt : ∀ m : ℕ, (Fin m → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν₀,
          (∀ m < N + 2, ∀ β i, ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv i
            (fun z => Q (m + 1) (Fin.cons i β) (t, z)) (fun z => Q m β (t, z)) Ω₀) ∧
          (∀ m < N, ∀ β i, ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv i
            (fun z => Rt (m + 1) (Fin.cons i β) (t, z)) (fun z => Rt m β (t, z)) Ω₀) ∧
          (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
            tsupport φ ⊆ Ioo c d ×ˢ Ω₀ →
            (∫ p, U p * fderiv ℝ φ p (1, 0) ∂ν₀) = -∫ p, Q 0 (fun i => Fin.elim0 i) p * φ p ∂ν₀) ∧
          ∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
            tsupport φ ⊆ Ioo c d ×ˢ Ω₀ →
            (∫ p, Q 0 (fun i => Fin.elim0 i) p * fderiv ℝ φ p (1, 0) ∂ν₀) = -∫ p, Rt 0 (fun i => Fin.elim0 i) p * φ p ∂ν₀ := by
  intro μ ν ρ A U K F hK hF hweak μ₀ ν₀ Ft hFtweak hFt
  have hzero : 0 < (N + 2) + 2 := Nat.zero_lt_succ _
  have hone : 1 < (N + 2) + 2 := Nat.succ_lt_succ (Nat.zero_lt_succ _)
  have htwo : 2 ≤ N + 2 := Nat.le_add_left 2 N
  have hone' : 1 ≤ N + 2 := (by decide : 1 ≤ 2).trans htwo
  have hlt {m : ℕ} (hm : m < N) : m < N + 2 :=
    hm.trans_le (Nat.le_add_right N 2)
  have hlt' {m : ℕ} (hm : m < N + 2) : m < (N + 2) + 2 :=
    hm.trans_le (Nat.le_add_right (N + 2) 2)
  have hadd {m : ℕ} (hm : m < N) : m + 2 < N + 2 := Nat.add_lt_add_right hm 2
  have hsucc {m : ℕ} (hm : m < N) : m + 1 < N + 2 := by omega
  have htwo_ne : (2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞) := by norm_num
  have htwo_ge : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have halgebra {ι : Type} [Fintype ι] (r d u s : ℝ)
      (a da h : ι → ι → ℝ) (v : ι → ℝ) :
      r * ((∑ i, ∑ j, a i j * h i j) + (∑ i, ∑ j, da i j * v i) + s - d * u) =
        (∑ i, ∑ j, (r * a i j) * h i j) +
          ((∑ i, (∑ j, r * da i j) * v i) + (r * s + -(r * d) * u)) := by
    simp only [mul_sub, Finset.mul_sum, Finset.sum_mul, mul_add, mul_assoc]
    ring
  obtain ⟨P, Q, hP, hPweak, hQweak, hQtime⟩ :=
    exists_local_weak_partial_trees_of_metric_divergence_equation
      hG hab hreg α hΩ hΩc hΩs hΩ₀ hΩ₀Ω hac hdb hcd (N + 2) U K F hK hF hweak
  let e : Fin 0 → Fin (Module.finrank ℝ EuN) := fun i => Fin.elim0 i
  let S := F 0 e
  let V := fun i => P 1 (Fin.cons i e)
  let H := fun i j => P 2 (Fin.cons j (Fin.cons i e))
  let R := Q 0 e
  have hsub : Ω₀ ⊆ Ω := subset_closure.trans hΩ₀Ω
  have hmeasure : ν₀ ≤ ν :=
    Measure.prod_mono Measure.restrict_le_self (Measure.restrict_mono hsub le_rfl)
  have hV (i) : V i =ᵐ[ν₀] K i := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun (Lp.stronglyMeasurable (V i)).measurable
        (Lp.stronglyMeasurable (K i)).measurable)).mpr
    filter_upwards [hPweak 0 hzero e i, Measure.ae_ae_of_ae_prod hP,
      ae_restrict_of_ae (s := Icc c d) (hK i),
      (Lp.memLp (V i)).prodMk_left htwo_ne,
      ((Lp.memLp (K i)).mono_measure hmeasure).prodMk_left htwo_ne] with t ht hu hk hm hkLp
    exact DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ₀
      (hasWeakPartialDeriv_congr_ae i hu ht) (hk.restrict hΩ₀ hsub)
      (hm.locallyIntegrable htwo_ge) (hkLp.locallyIntegrable htwo_ge)
  have hHV (i j) : ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv j
      (fun z => H i j (t, z)) (fun z => V i (t, z)) Ω₀ :=
    hPweak 1 hone (Fin.cons i e) j
  let G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I_hs) (M := M) D :=
    { metric := g
      connection := fun t => leviCivitaConnection (g t)
      metricCompatible := fun t => leviCivitaConnection_isMetricCompatible (g t) }
  let W := toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target
  have hW : IsOpen W := (toEuclidean (E := EuN)).isOpenMap _ isOpen_interior
  have hΩW : closure Ω ⊆ W := hΩs
  have hbounded (C : ℝ × EuStd → ℝ) (hC : ContinuousOn C (D.regular ×ˢ W)) :
      MemLp C ∞ ν₀ := by
    have hm := (hC.mono (_root_.Set.prod_mono hreg hΩW)).memLp_top_of_subset_isCompact
      (isCompact_Icc.prod hΩc) (measurableSet_Icc.prod hΩ.measurableSet)
      (_root_.Set.prod_mono Subset.rfl subset_closure) (μ := (volume : Measure ℝ).prod volume)
    rw [← Measure.prod_restrict] at hm
    exact hm.mono_measure hmeasure
  have hρ : ContDiffOn ℝ (⊤ : ℕ∞) ρ (D.regular ×ˢ W) :=
    (Dirichlet.densityOnEuclid_family_contDiffOn (G := G) hG Subset.rfl α).mono
      (_root_.Set.prod_mono Subset.rfl (image_mono interior_subset))
  have hρne (p : ℝ × EuStd) (hp : p ∈ D.regular ×ˢ W) : ρ p ≠ 0 :=
    ne_of_gt (densityOnEuclid_pos (g p.1) α ((image_mono interior_subset) hp.2))
  have hρinv := hbounded (fun p => (ρ p)⁻¹) (hρ.continuousOn.inv₀ hρne)
  have hDρsmooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ ρ p (1, 0))
      (D.regular ×ˢ W) :=
    (hρ.fderiv_of_isOpen (D.regular_isOpen.prod hW) (by simp)).clm_apply contDiffOn_const
  have hDρ := hbounded _ hDρsmooth.continuousOn
  have hA (i j) : ContDiffOn ℝ (⊤ : ℕ∞) (A i j) (D.regular ×ˢ W) :=
    Dirichlet.weightedInvGramOnEuclid_family_contDiffOn (G := G) hG Subset.rfl α Subset.rfl i j
  have hAb (i j) := hbounded (A i j) (hA i j).continuousOn
  have hDAb (i j) : MemLp
      (fun p => fderiv ℝ (fun z => A i j (p.1, z)) p.2 (EuclideanSpace.single j 1)) ∞ ν₀ :=
    hbounded _ (((Dirichlet.weightedInvGramOnEuclid_family_fderiv_contDiffOn
      (G := G) hG Subset.rfl α hW Subset.rfl i j).clm_apply contDiffOn_const).continuousOn)
  have hAs (i j) : ∀ᵐ t ∂μ₀, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A i j (t, z)) Ω₀ := by
    filter_upwards [ae_restrict_of_ae (s := Icc c d)
      (ae_restrict_mem (μ := volume) measurableSet_Icc)] with t ht
    exact (hA i j).comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun z hz => ⟨hreg ht, hΩW (subset_closure (hsub hz))⟩)
  have hregion : Ioo c d ×ˢ Ω₀ ⊆ D.regular ×ˢ W :=
    _root_.Set.prod_mono (fun t ht => hreg ⟨(hac.trans ht.1).le, (ht.2.trans hdb).le⟩)
      (hsub.trans (subset_closure.trans hΩW))
  have hweak₀ (φ : ℝ × EuStd → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo c d ×ˢ Ω₀) :
      (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν₀) =
        (∑ i, ∑ j, ∫ p, A i j p * V i p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν₀) -
          ∫ p, S p * φ p ∂ν₀ := by
    have hbase := hweak φ hφ hφc
      (hφs.trans (_root_.Set.prod_mono (fun t ht => ⟨hac.trans ht.1, ht.2.trans hdb⟩) hsub))
    have hφsupport : tsupport φ ⊆ Icc c d ×ˢ Ω₀ :=
      hφs.trans (_root_.Set.prod_mono Ioo_subset_Icc_self Subset.rfl)
    have hres (v : ℝ × EuStd) (C : ℝ × EuStd → ℝ) :
        (∫ p, C p * fderiv ℝ φ p v ∂ν) = ∫ p, C p * fderiv ℝ φ p v ∂ν₀ := by
      apply integral_eq_integral_restrict_prod_of_support_subset hΩ₀.measurableSet hsub
      intro p hp
      rw [image_eq_zero_of_notMem_tsupport (f := fun p => fderiv ℝ φ p v)
        (fun hs => hp (hφsupport (tsupport_fderiv_apply_subset ℝ v hs))), mul_zero]
    have hresφ : (∫ p, S p * φ p ∂ν) = ∫ p, S p * φ p ∂ν₀ := by
      apply integral_eq_integral_restrict_prod_of_support_subset hΩ₀.measurableSet hsub
      intro p hp
      rw [image_eq_zero_of_notMem_tsupport (fun hs => hp (hφsupport hs)), mul_zero]
    dsimp only [S, e] at hresφ
    refine (hres (1, 0) (fun p => ρ p * U p)).symm.trans
      (hbase.trans (congrArg₂ (fun x y : ℝ => x - y) ?_ hresφ))
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    refine (hres (0, EuclideanSpace.single j 1) (fun p => A i j p * K i p)).trans ?_
    apply integral_congr_ae
    filter_upwards [hV i] with p hp
    rw [hp]
  obtain ⟨R₀, hR₀, hR₀weak⟩ := exists_lp_weak_deriv_of_weighted_divergence
    htwo_ge isOpen_Ioo hΩ₀ (1 : ℝ)
    ((Lp.memLp U).mono_measure hmeasure) ((Lp.memLp S).mono_measure hmeasure)
    V H hAb hDAb hAs hHV (hρ.mono hregion) (fun p hp => hρne p (hregion hp))
    hρinv (hρinv.fun_mul (r := ∞) hDρ) hweak₀
  have hmem : ∀ᵐ p ∂ν₀, p ∈ Ioo c d ×ˢ Ω₀ := by
    have htime : μ₀ = volume.restrict (Ioo c d) := by
      change (volume.restrict (Icc a b)).restrict (Icc c d) = volume.restrict (Ioo c d)
      rw [Measure.restrict_restrict measurableSet_Icc,
        inter_eq_left.mpr (Icc_subset_Icc hac.le hdb.le)]
      exact Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
    change ∀ᵐ p ∂μ₀.prod (volume.restrict Ω₀), p ∈ Ioo c d ×ˢ Ω₀
    rw [htime]
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.prod hΩ₀.measurableSet)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (ae_restrict_mem hΩ₀.measurableSet).mono fun z hz => ⟨ht, hz⟩
  have hRalign : R = R₀ := Sobolev.lp_eq_of_weak_deriv_integral
    (isOpen_Ioo.prod hΩ₀) hmem htwo_ge (1, 0) hQtime hR₀weak
  have hroot (φ : ℝ × EuStd → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo c d ×ˢ Ω₀) :
      (∫ p, P 0 e p * fderiv ℝ φ p (1, 0) ∂ν₀) = -∫ p, Q 0 e p * φ p ∂ν₀ := by
    refine (integral_congr_ae ?_).trans (hQtime φ hφ hφc hφs)
    filter_upwards [hP] with p hp
    rw [hp]
  have htime := integral_fderiv_prod_left_eq_neg_of_finite_weak_partial_trees
    (N + 2) (1 : ℝ) (fun m β p => P m β p) (fun m β p => Q m β p)
    (fun m _ β => (Lp.memLp (P m β)).locallyIntegrable htwo_ge)
    (fun m _ β => (Lp.memLp (Q m β)).locallyIntegrable htwo_ge)
    (fun m hm β i => hPweak m (hlt' hm) β i) hQweak hroot
  have hSm (m β) := (Lp.memLp (F m β)).mono_measure hmeasure
  let S₀ := fun m β => (hSm m β).toLp (F m β)
  have hS₀ (m β) : S₀ m β =ᵐ[ν₀] F m β := (hSm m β).coeFn_toLp
  have hSweak (m) (hm : m < N) (β i) : ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv i
      (fun z => S₀ (m + 1) (Fin.cons i β) (t, z)) (fun z => S₀ m β (t, z)) Ω₀ := by
    filter_upwards [ae_restrict_of_ae (s := Icc c d) (hF m (hlt hm) β i),
      Measure.ae_ae_of_ae_prod (hS₀ m β),
      Measure.ae_ae_of_ae_prod (hS₀ (m + 1) (Fin.cons i β))] with t ht hu hv
    exact (ht.restrict hΩ₀ hsub).congr_ae (Filter.EventuallyEq.symm hu) (Filter.EventuallyEq.symm hv)
  let B := fun i j p => (ρ p)⁻¹ * A i j p
  let C := fun i (p : ℝ × EuStd) =>
    ∑ j, (ρ p)⁻¹ * fderiv ℝ (fun z => A i j (p.1, z)) p.2 (EuclideanSpace.single j 1)
  let r := fun p => (ρ p)⁻¹
  let q := fun p => -((ρ p)⁻¹ * fderiv ℝ ρ p (1, 0))
  have hr : ContDiffOn ℝ (⊤ : ℕ∞) r (D.regular ×ˢ W) := hρ.inv hρne
  have hq : ContDiffOn ℝ (⊤ : ℕ∞) q (D.regular ×ˢ W) := (hr.mul hDρsmooth).neg
  have hB (i j) : ContDiffOn ℝ (⊤ : ℕ∞) (B i j) (D.regular ×ˢ W) := hr.mul (hA i j)
  have hC (i) : ContDiffOn ℝ (⊤ : ℕ∞) (C i) (D.regular ×ˢ W) := by
    apply ContDiffOn.sum
    intro j _
    exact hr.mul ((Dirichlet.weightedInvGramOnEuclid_family_fderiv_contDiffOn
      (G := G) hG Subset.rfl α hW Subset.rfl i j).clm_apply contDiffOn_const)
  let Idx := (Fin (Module.finrank ℝ EuN) × Fin (Module.finrank ℝ EuN)) ⊕
    (Fin (Module.finrank ℝ EuN) ⊕ Bool)
  let Y : Idx → ∀ m : ℕ, (Fin m → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν₀ :=
    Sum.elim (fun ij m β => P (m + 2) (Fin.snoc (Fin.snoc β ij.2) ij.1))
      (Sum.elim (fun i m β => P (m + 1) (Fin.snoc β i))
        (fun b m β => if b then S₀ m β else P m β))
  let DY : Idx → ∀ m : ℕ, (Fin m → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν₀ :=
    Sum.elim (fun ij m β => Q (m + 2) (Fin.snoc (Fin.snoc β ij.2) ij.1))
      (Sum.elim (fun i m β => Q (m + 1) (Fin.snoc β i))
        (fun b m β => if b then Ft m β else Q m β))
  let Z : Idx → ℝ × EuStd → ℝ :=
    Sum.elim (fun ij => B ij.1 ij.2) (Sum.elim C (fun b => if b then r else q))
  have hZ (i) : ContDiffOn ℝ (⊤ : ℕ∞) (Z i) (D.regular ×ˢ W) := by
    rcases i with ⟨i, j⟩ | (i | b)
    · exact hB i j
    · exact hC i
    · cases b
      · exact hq
      · exact hr
  have hsnoc (i : Fin (Module.finrank ℝ EuN)) :
      (Fin.snoc e i : Fin 1 → Fin (Module.finrank ℝ EuN)) = Fin.cons i e := by
    ext j; fin_cases j; rfl
  have hsnoc₂ (i j : Fin (Module.finrank ℝ EuN)) :
      (Fin.snoc (Fin.cons j e) i : Fin 2 → Fin (Module.finrank ℝ EuN)) =
        Fin.cons j (Fin.cons i e) := by
    rw [← Fin.cons_snoc_eq_snoc_cons, hsnoc]
  have hY (i) (φ : ℝ × EuStd → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo c d ×ˢ Ω₀) :
      (∫ p, Y i 0 e p * fderiv ℝ φ p (1, 0) ∂ν₀) = -∫ p, DY i 0 e p * φ p ∂ν₀ := by
    rcases i with ⟨i, j⟩ | (i | b)
    · change (∫ p, P 2 (Fin.snoc (Fin.snoc e j) i) p * fderiv ℝ φ p (1, 0) ∂ν₀) =
        -∫ p, Q 2 (Fin.snoc (Fin.snoc e j) i) p * φ p ∂ν₀
      rw [hsnoc j, hsnoc₂ i j]
      exact htime 2 htwo (Fin.cons j (Fin.cons i e)) φ hφ hφc hφs
    · change (∫ p, P 1 (Fin.snoc e i) p * fderiv ℝ φ p (1, 0) ∂ν₀) =
        -∫ p, Q 1 (Fin.snoc e i) p * φ p ∂ν₀
      rw [hsnoc i]
      exact htime 1 hone' (Fin.cons i e) φ hφ hφc hφs
    · cases b
      · exact hroot φ hφ hφc hφs
      · refine (integral_congr_ae ?_).trans (hFt φ hφ hφc hφs)
        filter_upwards [hS₀ 0 e] with p hp
        exact congrArg (fun z => z * fderiv ℝ φ p (1, 0)) hp
  have hRsum : R =ᵐ[ν₀] fun p => ∑ i : Idx, Z i p * Y i 0 e p := by
    rw [hRalign]
    filter_upwards [hR₀, hS₀ 0 e, hP] with p hp hs hu
    change S₀ 0 e p = S p at hs
    change P 0 e p = U p at hu
    rw [hp]
    simp only [Idx, Z, Y, Fintype.sum_sum_type, Fintype.sum_bool, Bool.false_eq_true,
      ↓reduceIte, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, hsnoc, hsnoc₂, hs, hu]
    dsimp only [B, C, r, q]
    simpa only [Finset.sum_add_distrib, add_assoc, mul_assoc, mul_sub, H, V] using
      halgebra (ι := Fin (Module.finrank ℝ EuN)) (ρ p)⁻¹ (fderiv ℝ ρ p (1, 0)) (U p) (S p)
        (fun i j => A i j p)
        (fun i j => fderiv ℝ (fun z => A i j (p.1, z)) p.2 (EuclideanSpace.single j 1))
        (fun i j => H i j p) (fun i => V i p)
  have hYw (j : Idx) (m) (hm : m < N) (β i) : ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv i
      (fun z => Y j (m + 1) (Fin.cons i β) (t, z)) (fun z => Y j m β (t, z)) Ω₀ := by
    rcases j with ij | (j | b)
    · change ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv i
        (fun z => P ((m + 2) + 1) (Fin.snoc (Fin.snoc (Fin.cons i β) ij.2) ij.1) (t, z))
        (fun z => P (m + 2) (Fin.snoc (Fin.snoc β ij.2) ij.1) (t, z)) Ω₀
      rw [← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons]
      exact hPweak (m + 2) (hlt' (hadd hm)) (Fin.snoc (Fin.snoc β ij.2) ij.1) i
    · change ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv i
        (fun z => P ((m + 1) + 1) (Fin.snoc (Fin.cons i β) j) (t, z))
        (fun z => P (m + 1) (Fin.snoc β j) (t, z)) Ω₀
      rw [← Fin.cons_snoc_eq_snoc_cons]
      exact hPweak (m + 1) (hlt' (hsucc hm)) (Fin.snoc β j) i
    · cases b
      · exact hPweak m (hlt' (hlt hm)) β i
      · exact hSweak m hm β i
  have hDYw (j : Idx) (m) (hm : m < N) (β i) : ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv i
      (fun z => DY j (m + 1) (Fin.cons i β) (t, z)) (fun z => DY j m β (t, z)) Ω₀ := by
    rcases j with ij | (j | b)
    · change ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv i
        (fun z => Q ((m + 2) + 1) (Fin.snoc (Fin.snoc (Fin.cons i β) ij.2) ij.1) (t, z))
        (fun z => Q (m + 2) (Fin.snoc (Fin.snoc β ij.2) ij.1) (t, z)) Ω₀
      rw [← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons]
      exact hQweak (m + 2) (hadd hm) (Fin.snoc (Fin.snoc β ij.2) ij.1) i
    · change ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv i
        (fun z => Q ((m + 1) + 1) (Fin.snoc (Fin.cons i β) j) (t, z))
        (fun z => Q (m + 1) (Fin.snoc β j) (t, z)) Ω₀
      rw [← Fin.cons_snoc_eq_snoc_cons]
      exact hQweak (m + 1) (hsucc hm) (Fin.snoc β j) i
    · cases b
      · exact hQweak m (hlt hm) β i
      · exact hFtweak m hm β i
  have hIc : Icc c d ⊆ D.regular := (Icc_subset_Icc hac.le hdb.le).trans hreg
  obtain ⟨Rt, _, hRtw, hRt⟩ := exists_lp_weak_deriv_partial_tree_of_finite_sum
    (μ := μ) isCompact_Icc D.regular_isOpen hIc hW hΩ₀
    (hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure))
    (hΩ₀Ω.trans (subset_closure.trans hΩs)) htwo_ge N (1 : ℝ)
    R Z hZ Y DY hYw hDYw (by simpa only [interior_Icc] using hY) hRsum
  refine ⟨Q, Rt, hQweak, hRtw, hQtime, ?_⟩
  simpa only [interior_Icc] using hRt

theorem exists_local_second_weak_time_derivative_of_metric_divergence_equation
    {D : TimeInterval.RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I_hs M}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I_hs) (M := M) D g)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (α : M) {Ω Ω₀ : Set EuStd} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω)
    {c d : ℝ} (hac : a < c) (hdb : d < b) (hcd : c < d) :
    let μ := volume.restrict (Icc a b)
    let ν := μ.prod (volume.restrict Ω)
    let ρ := fun p : ℝ × EuStd => densityOnEuclid (I := I_hs) (g p.1) α p.2
    let A := fun i j (p : ℝ × EuStd) => weightedInvGramOnEuclid (I := I_hs) (g p.1) α i j p.2
    ∀ U : Lp ℝ 2 ν, ∀ K : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      ∀ F : ∀ m : ℕ, (Fin m → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν,
      (∀ i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
        (fun z => K i (t, z)) (fun z => U (t, z)) Ω) →
      (∀ m < 2, ∀ β i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
        (fun z => F (m + 1) (Fin.cons i β) (t, z)) (fun z => F m β (t, z)) Ω) →
      (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω →
        (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ i, ∑ j, ∫ p, A i j p * K i p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) -
            ∫ p, F 0 (fun i => Fin.elim0 i) p * φ p ∂ν) →
      let μ₀ := μ.restrict (Icc c d)
      let ν₀ := μ₀.prod (volume.restrict Ω₀)
      ∀ Ft : Lp ℝ 2 ν₀,
        (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Ioo c d ×ˢ Ω₀ →
          (∫ p, F 0 (fun i => Fin.elim0 i) p * fderiv ℝ φ p (1, 0) ∂ν₀) =
            -∫ p, Ft p * φ p ∂ν₀) →
        ∃ R Rt : Lp ℝ 2 ν₀,
          (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
            tsupport φ ⊆ Ioo c d ×ˢ Ω₀ →
            (∫ p, U p * fderiv ℝ φ p (1, 0) ∂ν₀) = -∫ p, R p * φ p ∂ν₀) ∧
          ∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
            tsupport φ ⊆ Ioo c d ×ˢ Ω₀ →
            (∫ p, R p * fderiv ℝ φ p (1, 0) ∂ν₀) = -∫ p, Rt p * φ p ∂ν₀ := by
  intro μ ν ρ A U K F hK hF hweak μ₀ ν₀ Ft hFt
  obtain ⟨Q, Rt, _, _, hQ, hRt⟩ :=
    exists_local_weak_partial_trees_of_second_time_derivative_of_metric_divergence_equation
      hG hab hreg α hΩ hΩc hΩs hΩ₀ hΩ₀Ω hac hdb hcd 0 U K F hK hF hweak
      (fun _ _ => Ft) (fun m hm => by omega) hFt
  exact ⟨Q 0 (fun i => Fin.elim0 i), Rt 0 (fun i => Fin.elim0 i), hQ, hRt⟩

theorem exists_local_weak_partial_trees_all_orders_of_metric_divergence_second_time_derivative
    {D : TimeInterval.RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I_hs M}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I_hs) (M := M) D g)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (α : M) {Ω Ω₀ : Set EuStd} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω)
    {c d : ℝ} (hac : a < c) (hdb : d < b) (hcd : c < d) :
    let μ := volume.restrict (Icc a b)
    let ν := μ.prod (volume.restrict Ω)
    let ρ := fun p : ℝ × EuStd => densityOnEuclid (I := I_hs) (g p.1) α p.2
    let A := fun i j (p : ℝ × EuStd) => weightedInvGramOnEuclid (I := I_hs) (g p.1) α i j p.2
    ∀ U : Lp ℝ 2 ν, ∀ K : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      ∀ F : ∀ m : ℕ, (Fin m → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν,
      (∀ i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
        (fun z => K i (t, z)) (fun z => U (t, z)) Ω) →
      (∀ m, ∀ β i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
        (fun z => F (m + 1) (Fin.cons i β) (t, z)) (fun z => F m β (t, z)) Ω) →
      (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω →
        (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ i, ∑ j, ∫ p, A i j p * K i p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) -
            ∫ p, F 0 (fun i => Fin.elim0 i) p * φ p ∂ν) →
      let μ₀ := μ.restrict (Icc c d)
      let ν₀ := μ₀.prod (volume.restrict Ω₀)
      ∀ Ft : ∀ m : ℕ, (Fin m → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν₀,
        (∀ m, ∀ β i, ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv i
          (fun z => Ft (m + 1) (Fin.cons i β) (t, z)) (fun z => Ft m β (t, z)) Ω₀) →
        (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Ioo c d ×ˢ Ω₀ →
          (∫ p, F 0 (fun i => Fin.elim0 i) p * fderiv ℝ φ p (1, 0) ∂ν₀) =
            -∫ p, Ft 0 (fun i => Fin.elim0 i) p * φ p ∂ν₀) →
        ∃ Q Rt : ∀ m : ℕ, (Fin m → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν₀,
          (∀ m, ∀ β i, ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv i
            (fun z => Q (m + 1) (Fin.cons i β) (t, z)) (fun z => Q m β (t, z)) Ω₀) ∧
          (∀ m, ∀ β i, ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv i
            (fun z => Rt (m + 1) (Fin.cons i β) (t, z)) (fun z => Rt m β (t, z)) Ω₀) ∧
          (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
            tsupport φ ⊆ Ioo c d ×ˢ Ω₀ →
            (∫ p, U p * fderiv ℝ φ p (1, 0) ∂ν₀) = -∫ p, Q 0 (fun i => Fin.elim0 i) p * φ p ∂ν₀) ∧
          ∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
            tsupport φ ⊆ Ioo c d ×ˢ Ω₀ →
            (∫ p, Q 0 (fun i => Fin.elim0 i) p * fderiv ℝ φ p (1, 0) ∂ν₀) = -∫ p, Rt 0 (fun i => Fin.elim0 i) p * φ p ∂ν₀ := by
  intro μ ν ρ A U K F hK hF hweak μ₀ ν₀ Ft hFtweak hFt
  obtain ⟨P, Q, _, _, hQweak, hQtime⟩ :=
    exists_local_weak_partial_trees_of_all_orders_of_metric_divergence_equation
      hG hab hreg α hΩ hΩc hΩs hΩ₀ hΩ₀Ω hac hdb hcd U K F hK hF hweak
  let e : Fin 0 → Fin (Module.finrank ℝ EuN) := fun i => Fin.elim0 i
  have hmem : ∀ᵐ p ∂ν₀, p ∈ Ioo c d ×ˢ Ω₀ := by
    have htime : μ₀ = volume.restrict (Ioo c d) := by
      change (volume.restrict (Icc a b)).restrict (Icc c d) = volume.restrict (Ioo c d)
      rw [Measure.restrict_restrict measurableSet_Icc,
        inter_eq_left.mpr (Icc_subset_Icc hac.le hdb.le)]
      exact Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
    change ∀ᵐ p ∂μ₀.prod (volume.restrict Ω₀), p ∈ Ioo c d ×ˢ Ω₀
    rw [htime]
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.prod hΩ₀.measurableSet)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (ae_restrict_mem hΩ₀.measurableSet).mono fun z hz => ⟨ht, hz⟩
  have hfinite (N : ℕ) :
      ∃ T : ∀ m : ℕ, (Fin m → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν₀,
        (∀ m < N, ∀ β i, ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv i
          (fun z => T (m + 1) (Fin.cons i β) (t, z)) (fun z => T m β (t, z)) Ω₀) ∧
        ∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Ioo c d ×ˢ Ω₀ →
          (∫ p, Q 0 e p * fderiv ℝ φ p (1, 0) ∂ν₀) = -∫ p, T 0 e p * φ p ∂ν₀ := by
    obtain ⟨R, T, _, hTw, hR, hT⟩ :=
      exists_local_weak_partial_trees_of_second_time_derivative_of_metric_divergence_equation
        hG hab hreg α hΩ hΩc hΩs hΩ₀ hΩ₀Ω hac hdb hcd N U K F hK
        (fun m _ β i => hF m β i) hweak Ft (fun m _ β i => hFtweak m β i) hFt
    have he : R 0 e = Q 0 e := Sobolev.lp_eq_of_weak_deriv_integral
      (isOpen_Ioo.prod hΩ₀) hmem (by norm_num) (1, 0) hR hQtime
    refine ⟨T, hTw, ?_⟩
    simpa only [← he] using hT
  choose T hTw hTtime using hfinite
  let S := T 0 0 e
  have hroot (N : ℕ) : T N 0 e = S := Sobolev.lp_eq_of_weak_deriv_integral
    (isOpen_Ioo.prod hΩ₀) hmem (by norm_num) (1, 0) (hTtime N) (hTtime 0)
  obtain ⟨Rt, hRt, hRtw⟩ := exists_lp_weak_partial_tree_of_finite_orders (by norm_num) hΩ₀ S
    (fun N => ⟨T N, by rw [hroot N], hTw N⟩)
  refine ⟨Q, Rt, hQweak, hRtw, hQtime, ?_⟩
  intro φ hφ hφc hφs
  refine (hTtime 0 φ hφ hφc hφs).trans ?_
  congr 1
  apply integral_congr_ae
  filter_upwards [hRt] with p hp
  rw [hp]

end DifferentialGeometry.Analysis.Parabolic
end

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

theorem exists_local_timeH1_weak_partial_trees_of_metric_divergence_equation
    {D : TimeInterval.RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I_hs M}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I_hs) (M := M) D g)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (α : M) {Ω Ω₀ : Set EuStd} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω)
    {c d : ℝ} (hac : a < c) (hdb : d < b) (hcd : c < d) :
    let μ := volume.restrict (Icc a b)
    let ν := μ.prod (volume.restrict Ω)
    let ρ := fun p : ℝ × EuStd => densityOnEuclid (I := I_hs) (g p.1) α p.2
    let A := fun i j (p : ℝ × EuStd) => weightedInvGramOnEuclid (I := I_hs) (g p.1) α i j p.2
    ∀ U : Lp ℝ 2 ν, ∀ K : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      ∀ F : ∀ m : ℕ, (Fin m → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν,
      (∀ i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
        (fun z => K i (t, z)) (fun z => U (t, z)) Ω) →
      (∀ m β i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
        (fun z => F (m + 1) (Fin.cons i β) (t, z)) (fun z => F m β (t, z)) Ω) →
      (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω →
        (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ i, ∑ j, ∫ p, A i j p * K i p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) -
            ∫ p, F 0 (fun i => Fin.elim0 i) p * φ p ∂ν) →
      let μ₀ := volume.restrict (Icc c d)
      let ν₀ := μ₀.prod (volume.restrict Ω₀)
      ∃ P Q : ∀ m : ℕ, (Fin m → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν₀,
        (P 0 (fun i => Fin.elim0 i) =ᵐ[ν₀] U) ∧
        (∀ m β i, ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv i
          (fun z => P (m + 1) (Fin.cons i β) (t, z)) (fun z => P m β (t, z)) Ω₀) ∧
        (∀ m β i, ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv i
          (fun z => Q (m + 1) (Fin.cons i β) (t, z)) (fun z => Q m β (t, z)) Ω₀) ∧
        ∀ m β, ∃ w : TimeSobolev.timeH1 (Lp ℝ 2 (volume.restrict Ω₀)) (d - c),
          ∀ᵐ t ∂TimeSobolev.timeMeasure (d - c),
            ((w.toFun t : EuStd → ℝ) =ᵐ[volume.restrict Ω₀] fun z => P m β (c + t, z)) ∧
            ((w.deriv t : EuStd → ℝ) =ᵐ[volume.restrict Ω₀] fun z => Q m β (c + t, z)) := by
  intro μ ν ρ A U K F hK hF hweak μ₀ ν₀
  have hμ₀ : μ.restrict (Icc c d) = μ₀ := by
    change (volume.restrict (Icc a b)).restrict (Icc c d) = volume.restrict (Icc c d)
    rw [Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc hac.le hdb.le)]
  have horder := exists_local_weak_partial_trees_of_all_orders_of_metric_divergence_equation
    hG hab hreg α hΩ hΩc hΩs hΩ₀ hΩ₀Ω hac hdb hcd U K F hK hF hweak
  dsimp only at horder
  rw [hμ₀] at horder
  obtain ⟨P, Q, hP, hPweak, hQweak, hQtime⟩ := horder
  have hroot (φ : ℝ × EuStd → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo c d ×ˢ Ω₀) :
      (∫ p, P 0 (fun i => Fin.elim0 i) p * fderiv ℝ φ p (1, 0) ∂ν₀) =
        -∫ p, Q 0 (fun i => Fin.elim0 i) p * φ p ∂ν₀ := by
    refine (integral_congr_ae ?_).trans (hQtime φ hφ hφc hφs)
    filter_upwards [hP] with p hp
    rw [hp]
  refine ⟨P, Q, hP, hPweak, hQweak, ?_⟩
  intro m β
  exact TimeSobolev.exists_timeH1_of_finite_weak_partial_trees hcd hΩ₀ m P Q
    (fun k _ γ i => hPweak k γ i) (fun k _ γ i => hQweak k γ i) hroot m le_rfl β

private theorem exists_timeH1_partial_tree_of_metric_divergence_equation
    {D : TimeInterval.RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I_hs M}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I_hs) (M := M) D g)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (α : M) {Ω Ω₀ : Set EuStd} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω)
    {c d : ℝ} (hac : a < c) (hdb : d < b) (hcd : c < d) :
    let μ := volume.restrict (Icc a b)
    let ν := μ.prod (volume.restrict Ω)
    let ρ := fun p : ℝ × EuStd => densityOnEuclid (I := I_hs) (g p.1) α p.2
    let A := fun i j (p : ℝ × EuStd) => weightedInvGramOnEuclid (I := I_hs) (g p.1) α i j p.2
    ∀ U : Lp ℝ 2 ν, ∀ K : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      ∀ F : ∀ m : ℕ, (Fin m → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν,
      (∀ i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
        (fun z => K i (t, z)) (fun z => U (t, z)) Ω) →
      (∀ m β i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
        (fun z => F (m + 1) (Fin.cons i β) (t, z)) (fun z => F m β (t, z)) Ω) →
      (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω →
        (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ i, ∑ j, ∫ p, A i j p * K i p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) -
            ∫ p, F 0 (fun i => Fin.elim0 i) p * φ p ∂ν) →
      ∃ W : ∀ m : ℕ, (Fin m → Fin (Module.finrank ℝ EuN)) →
          TimeSobolev.timeH1 (Lp ℝ 2 (volume.restrict Ω₀)) (d - c),
        (∀ᵐ t ∂TimeSobolev.timeMeasure (d - c),
          ((W 0 (fun i => Fin.elim0 i)).toFun t : EuStd → ℝ) =ᵐ[volume.restrict Ω₀]
            fun z => U (c + t, z)) ∧
        ∀ m β i, ∀ᵐ t ∂TimeSobolev.timeMeasure (d - c), DeGiorgi.HasWeakPartialDeriv i
          ((W (m + 1) (Fin.cons i β)).toFun t) ((W m β).toFun t) Ω₀ := by
  intro μ ν ρ A U K F hK hF hweak
  obtain ⟨P, Q, hP, hPweak, hQweak, htime⟩ :=
    exists_local_timeH1_weak_partial_trees_of_metric_divergence_equation
      hG hab hreg α hΩ hΩc hΩs hΩ₀ hΩ₀Ω hac hdb hcd U K F hK hF hweak
  choose W hW using htime
  have hshift : MeasurePreserving (fun t : ℝ => c + t)
      (TimeSobolev.timeMeasure (d - c)) (volume.restrict (Icc c d)) := by
    have h := (measurePreserving_add_right volume c).restrict_image_emb
      (Homeomorph.addRight c).isClosedEmbedding.measurableEmbedding (Icc (0 : ℝ) (d - c))
    simpa only [TimeSobolev.timeMeasure, image_add_const_Icc, zero_add, sub_add_cancel, add_comm c] using h
  have hWweak (m β i) : ∀ᵐ t ∂TimeSobolev.timeMeasure (d - c), DeGiorgi.HasWeakPartialDeriv i
      ((W (m + 1) (Fin.cons i β)).toFun t) ((W m β).toFun t) Ω₀ := by
    filter_upwards [hW m β, hW (m + 1) (Fin.cons i β),
      hshift.quasiMeasurePreserving.ae (hPweak m β i)] with t ht hc hw
    exact hw.congr_ae (Filter.EventuallyEq.symm ht.1) (Filter.EventuallyEq.symm hc.1)
  refine ⟨W, ?_, hWweak⟩
  filter_upwards [hW 0 (fun i => Fin.elim0 i),
    hshift.quasiMeasurePreserving.ae (Measure.ae_ae_of_ae_prod hP)] with t ht hu
  exact ht.1.trans hu

theorem exists_local_timeH1_with_smooth_spatial_slices_of_metric_divergence_equation
    {D : TimeInterval.RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I_hs M}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I_hs) (M := M) D g)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (α : M) {Ω Ω₀ : Set EuStd} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω)
    {c d : ℝ} (hac : a < c) (hdb : d < b) (hcd : c < d) :
    let μ := volume.restrict (Icc a b)
    let ν := μ.prod (volume.restrict Ω)
    let ρ := fun p : ℝ × EuStd => densityOnEuclid (I := I_hs) (g p.1) α p.2
    let A := fun i j (p : ℝ × EuStd) => weightedInvGramOnEuclid (I := I_hs) (g p.1) α i j p.2
    ∀ U : Lp ℝ 2 ν, ∀ K : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      ∀ F : ∀ m : ℕ, (Fin m → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν,
      (∀ i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
        (fun z => K i (t, z)) (fun z => U (t, z)) Ω) →
      (∀ m β i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
        (fun z => F (m + 1) (Fin.cons i β) (t, z)) (fun z => F m β (t, z)) Ω) →
      (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω →
        (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ i, ∑ j, ∫ p, A i j p * K i p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) -
            ∫ p, F 0 (fun i => Fin.elim0 i) p * φ p ∂ν) →
      ∃ w : TimeSobolev.timeH1 (Lp ℝ 2 (volume.restrict Ω₀)) (d - c),
        (∀ᵐ t ∂TimeSobolev.timeMeasure (d - c),
          (w.toFun t : EuStd → ℝ) =ᵐ[volume.restrict Ω₀] fun z => U (c + t, z)) ∧
        ∀ t ∈ Icc (0 : ℝ) (d - c), ∃ v : EuStd → ℝ,
          ContDiffOn ℝ (∞ : WithTop ℕ∞) v Ω₀ ∧
            (w.toFun t : EuStd → ℝ) =ᵐ[volume.restrict Ω₀] v := by
  intro μ ν ρ A U K F hK hF hweak
  obtain ⟨W, hW, hWweak⟩ := exists_timeH1_partial_tree_of_metric_divergence_equation
    hG hab hreg α hΩ hΩc hΩs hΩ₀ hΩ₀Ω hac hdb hcd U K F hK hF hweak
  exact ⟨W 0 (fun i => Fin.elim0 i), hW,
    TimeSobolev.exists_contDiffOn_ae_eq_toFun_of_weak_partial_tree (sub_pos.mpr hcd) hΩ₀ W hWweak⟩

theorem exists_local_timeH1_with_sobolev_continuity_of_metric_divergence_equation
    {D : TimeInterval.RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I_hs M}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I_hs) (M := M) D g)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (α : M) {Ω Ω₀ : Set EuStd} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω)
    {c d : ℝ} (hac : a < c) (hdb : d < b) (hcd : c < d) :
    let μ := volume.restrict (Icc a b)
    let ν := μ.prod (volume.restrict Ω)
    let ρ := fun p : ℝ × EuStd => densityOnEuclid (I := I_hs) (g p.1) α p.2
    let A := fun i j (p : ℝ × EuStd) => weightedInvGramOnEuclid (I := I_hs) (g p.1) α i j p.2
    ∀ U : Lp ℝ 2 ν, ∀ K : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      ∀ F : ∀ m : ℕ, (Fin m → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν,
      (∀ i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
        (fun z => K i (t, z)) (fun z => U (t, z)) Ω) →
      (∀ m β i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
        (fun z => F (m + 1) (Fin.cons i β) (t, z)) (fun z => F m β (t, z)) Ω) →
      (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω →
        (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ i, ∑ j, ∫ p, A i j p * K i p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) -
            ∫ p, F 0 (fun i => Fin.elim0 i) p * φ p ∂ν) →
      ∃ w : TimeSobolev.timeH1 (Lp ℝ 2 (volume.restrict Ω₀)) (d - c),
        (∀ᵐ t ∂TimeSobolev.timeMeasure (d - c),
          (w.toFun t : EuStd → ℝ) =ᵐ[volume.restrict Ω₀] fun z => U (c + t, z)) ∧
        ∀ N : ℕ,
          (∀ t ∈ Icc (0 : ℝ) (d - c), Sobolev.Euclidean.MemWkp N 2 (w.toFun t) Ω₀) ∧
          ∀ t₀ ∈ Icc (0 : ℝ) (d - c),
            Tendsto (fun t => (Sobolev.Euclidean.iteratedWeakSobolevNorm N 2
              (fun z => w.toFun t z - w.toFun t₀ z) Ω₀).toReal)
              (𝓝[Icc (0 : ℝ) (d - c)] t₀) (𝓝 0) := by
  intro μ ν ρ A U K F hK hF hweak
  obtain ⟨W, hW, hWweak⟩ := exists_timeH1_partial_tree_of_metric_divergence_equation
    hG hab hreg α hΩ hΩc hΩs hΩ₀ hΩ₀Ω hac hdb hcd U K F hK hF hweak
  refine ⟨W 0 (fun i => Fin.elim0 i), hW, fun N => ⟨?_, ?_⟩⟩
  · exact fun t ht => TimeSobolev.memWkp_toFun_of_weak_partial_tree
      (sub_pos.mpr hcd) hΩ₀ W hWweak t ht N
  · exact TimeSobolev.tendsto_wkpNorm_sub_toFun_of_weak_partial_tree
      (sub_pos.mpr hcd) hΩ₀ W hWweak N

omit [NeZero n] in
private theorem exists_contDiffOn_timeH1_of_second_spacetime_weak_deriv_of_measure_eq
    {c d : ℝ} (hcd : c < d) {Ω₀ : Set EuStd} (hΩ₀ : IsOpen Ω₀)
    {μ₀ : Measure ℝ} (hμ₀ : μ₀ = volume.restrict (Icc c d))
    (U R Rt : Lp ℝ 2 (μ₀.prod (volume.restrict Ω₀)))
    (hroot : ∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo c d ×ˢ Ω₀ →
      (∫ p, U p * fderiv ℝ φ p (1, 0) ∂μ₀.prod (volume.restrict Ω₀)) =
        -∫ p, R p * φ p ∂μ₀.prod (volume.restrict Ω₀))
    (hRt : ∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo c d ×ˢ Ω₀ →
      (∫ p, R p * fderiv ℝ φ p (1, 0) ∂μ₀.prod (volume.restrict Ω₀)) =
        -∫ p, Rt p * φ p ∂μ₀.prod (volume.restrict Ω₀)) :
    ∃ w : TimeSobolev.timeH1 (Lp ℝ 2 (volume.restrict Ω₀)) (d - c),
      ContDiffOn ℝ 1 w.toFun (Icc (0 : ℝ) (d - c)) ∧
      ∀ᵐ t ∂TimeSobolev.timeMeasure (d - c),
        (w.toFun t : EuStd → ℝ) =ᵐ[volume.restrict Ω₀] fun z => U (c + t, z) := by
  subst μ₀
  obtain ⟨w, v, hw, _, hc, _⟩ :=
    TimeSobolev.exists_contDiffOn_timeH1_of_second_spacetime_weak_deriv
      (ν := volume) hcd hΩ₀ U R Rt hroot hRt
  refine ⟨w, hc, ?_⟩
  filter_upwards [hw] with t ht
  exact ht.1

omit [NeZero n] in
private theorem exists_contDiffOn_timeH1_of_second_spacetime_weak_deriv_of_memLp
    {c d : ℝ} (hcd : c < d) {Ω₀ : Set EuStd} (hΩ₀ : IsOpen Ω₀)
    {μ₀ : Measure ℝ} (hμ₀ : μ₀ = volume.restrict (Icc c d))
    {U : ℝ × EuStd → ℝ} (hU : MemLp U 2 (μ₀.prod (volume.restrict Ω₀)))
    (R Rt : Lp ℝ 2 (μ₀.prod (volume.restrict Ω₀)))
    (hR : ∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo c d ×ˢ Ω₀ →
      (∫ p, U p * fderiv ℝ φ p (1, 0) ∂μ₀.prod (volume.restrict Ω₀)) =
        -∫ p, R p * φ p ∂μ₀.prod (volume.restrict Ω₀))
    (hRt : ∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo c d ×ˢ Ω₀ →
      (∫ p, R p * fderiv ℝ φ p (1, 0) ∂μ₀.prod (volume.restrict Ω₀)) =
        -∫ p, Rt p * φ p ∂μ₀.prod (volume.restrict Ω₀)) :
    ∃ w : TimeSobolev.timeH1 (Lp ℝ 2 (volume.restrict Ω₀)) (d - c),
      ContDiffOn ℝ 1 w.toFun (Icc (0 : ℝ) (d - c)) ∧
      ∀ᵐ t ∂TimeSobolev.timeMeasure (d - c),
        (w.toFun t : EuStd → ℝ) =ᵐ[volume.restrict Ω₀] fun z => U (c + t, z) := by
  have hU₀ : hU.toLp U =ᵐ[μ₀.prod (volume.restrict Ω₀)] U := hU.coeFn_toLp
  have hroot (φ : ℝ × EuStd → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo c d ×ˢ Ω₀) :
      (∫ p, hU.toLp U p * fderiv ℝ φ p (1, 0) ∂μ₀.prod (volume.restrict Ω₀)) =
        -∫ p, R p * φ p ∂μ₀.prod (volume.restrict Ω₀) := by
    refine (integral_congr_ae ?_).trans (hR φ hφ hφc hφs)
    exact hU₀.mono fun p hp => congrArg (fun x => x * fderiv ℝ φ p (1, 0)) hp
  obtain ⟨w, hc, hw⟩ :=
    exists_contDiffOn_timeH1_of_second_spacetime_weak_deriv_of_measure_eq
      (n := n) hcd hΩ₀ hμ₀ (hU.toLp U) R Rt hroot hRt
  have hshift : MeasurePreserving (fun t : ℝ => c + t)
      (TimeSobolev.timeMeasure (d - c)) μ₀ := by
    rw [hμ₀]
    have h := (measurePreserving_add_right volume c).restrict_image_emb
      (Homeomorph.addRight c).isClosedEmbedding.measurableEmbedding (Icc (0 : ℝ) (d - c))
    simpa only [TimeSobolev.timeMeasure, image_add_const_Icc, zero_add, sub_add_cancel,
      add_comm c] using h
  refine ⟨w, hc, ?_⟩
  exact hw.and (hshift.quasiMeasurePreserving.ae (Measure.ae_ae_of_ae_prod hU₀)) |>.mono
    fun _ h => h.1.trans h.2

theorem exists_local_contDiffOn_timeH1_of_metric_divergence_equation
    {D : TimeInterval.RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I_hs M}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I_hs) (M := M) D g)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (α : M) {Ω Ω₀ : Set EuStd} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω)
    {c d : ℝ} (hac : a < c) (hdb : d < b) (hcd : c < d) :
    let μ := volume.restrict (Icc a b)
    let ν := μ.prod (volume.restrict Ω)
    let ρ := fun p : ℝ × EuStd => densityOnEuclid (I := I_hs) (g p.1) α p.2
    let A := fun i j (p : ℝ × EuStd) => weightedInvGramOnEuclid (I := I_hs) (g p.1) α i j p.2
    ∀ U : Lp ℝ 2 ν, ∀ K : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      ∀ F : ∀ m : ℕ, (Fin m → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν,
      (∀ i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
        (fun z => K i (t, z)) (fun z => U (t, z)) Ω) →
      (∀ m < 2, ∀ β i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
        (fun z => F (m + 1) (Fin.cons i β) (t, z)) (fun z => F m β (t, z)) Ω) →
      (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω →
        (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ i, ∑ j, ∫ p, A i j p * K i p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) -
            ∫ p, F 0 (fun i => Fin.elim0 i) p * φ p ∂ν) →
      let μ₀ := μ.restrict (Icc c d)
      let ν₀ := μ₀.prod (volume.restrict Ω₀)
      ∀ Ft : Lp ℝ 2 ν₀,
        (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Ioo c d ×ˢ Ω₀ →
          (∫ p, F 0 (fun i => Fin.elim0 i) p * fderiv ℝ φ p (1, 0) ∂ν₀) =
            -∫ p, Ft p * φ p ∂ν₀) →
        ∃ w : TimeSobolev.timeH1 (Lp ℝ 2 (volume.restrict Ω₀)) (d - c),
          ContDiffOn ℝ 1 w.toFun (Icc (0 : ℝ) (d - c)) ∧
          ∀ᵐ t ∂TimeSobolev.timeMeasure (d - c),
            (w.toFun t : EuStd → ℝ) =ᵐ[volume.restrict Ω₀] fun z => U (c + t, z) := by
  intro μ ν ρ A U K F hK hF hweak μ₀ ν₀ Ft hFt
  obtain ⟨R, Rt, hR, hRt⟩ := exists_local_second_weak_time_derivative_of_metric_divergence_equation
    hG hab hreg α hΩ hΩc hΩs hΩ₀ hΩ₀Ω hac hdb hcd U K F hK hF hweak Ft hFt
  have hμ₀ : μ₀ = volume.restrict (Icc c d) := by
    change (volume.restrict (Icc a b)).restrict (Icc c d) = volume.restrict (Icc c d)
    rw [Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc hac.le hdb.le)]
  have hsub : Ω₀ ⊆ Ω := subset_closure.trans hΩ₀Ω
  have hmeasure : ν₀ ≤ ν :=
    Measure.prod_mono Measure.restrict_le_self (Measure.restrict_mono hsub le_rfl)
  exact exists_contDiffOn_timeH1_of_second_spacetime_weak_deriv_of_memLp
    (n := n) hcd hΩ₀ hμ₀ ((Lp.memLp U).mono_measure hmeasure) R Rt hR hRt

theorem exists_local_contDiffOn_timeH1_of_homogeneous_metric_divergence_equation
    {D : TimeInterval.RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I_hs M}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I_hs) (M := M) D g)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (α : M) {Ω Ω₀ : Set EuStd} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω)
    {c d : ℝ} (hac : a < c) (hdb : d < b) (hcd : c < d) :
    let μ := volume.restrict (Icc a b)
    let ν := μ.prod (volume.restrict Ω)
    let ρ := fun p : ℝ × EuStd => densityOnEuclid (I := I_hs) (g p.1) α p.2
    let A := fun i j (p : ℝ × EuStd) => weightedInvGramOnEuclid (I := I_hs) (g p.1) α i j p.2
    ∀ U : Lp ℝ 2 ν, ∀ K : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      (∀ i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
        (fun z => K i (t, z)) (fun z => U (t, z)) Ω) →
      (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω →
        (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ i, ∑ j, ∫ p, A i j p * K i p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν)) →
      ∃ w : TimeSobolev.timeH1 (Lp ℝ 2 (volume.restrict Ω₀)) (d - c),
        ContDiffOn ℝ 1 w.toFun (Icc (0 : ℝ) (d - c)) ∧
        ∀ᵐ t ∂TimeSobolev.timeMeasure (d - c),
          (w.toFun t : EuStd → ℝ) =ᵐ[volume.restrict Ω₀] fun z => U (c + t, z) := by
  intro μ ν ρ A U K hK hweak
  let μ₀ := μ.restrict (Icc c d)
  let ν₀ := μ₀.prod (volume.restrict Ω₀)
  let F : ∀ m : ℕ, (Fin m → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν := fun _ _ => 0
  have hzero : (0 : Lp ℝ 2 ν) =ᵐ[ν] (fun _ => 0) := Lp.coeFn_zero ℝ 2 ν
  have hF (m β i) : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
      (fun z => F (m + 1) (Fin.cons i β) (t, z)) (fun z => F m β (t, z)) Ω := by
    filter_upwards [Measure.ae_ae_of_ae_prod hzero] with t ht
    have hz : DeGiorgi.HasWeakPartialDeriv i (fun _ => 0) (fun _ => 0) Ω := by
      intro φ hφ hφc hφs
      simp
    exact hz.congr_ae (Filter.EventuallyEq.symm ht) (Filter.EventuallyEq.symm ht)
  have hsub : Ω₀ ⊆ Ω := subset_closure.trans hΩ₀Ω
  have hmeasure : ν₀ ≤ ν :=
    Measure.prod_mono Measure.restrict_le_self (Measure.restrict_mono hsub le_rfl)
  apply exists_local_contDiffOn_timeH1_of_metric_divergence_equation
    hG hab hreg α hΩ hΩc hΩs hΩ₀ hΩ₀Ω hac hdb hcd U K F hK
    (fun m _ β i => hF m β i) ?_ (0 : Lp ℝ 2 ν₀) ?_
  · intro φ hφ hφc hφs
    have hz : (∫ p, F 0 (fun i => Fin.elim0 i) p * φ p ∂ν) = 0 := by
      trans ∫ p, (0 : ℝ) ∂ν
      · apply integral_congr_ae
        filter_upwards [hzero] with p hp
        change (0 : Lp ℝ 2 ν) p * φ p = 0
        rw [hp, zero_mul]
      · exact integral_zero _ _
    rw [hz, sub_zero]
    exact hweak φ hφ hφc hφs
  · intro φ hφ hφc hφs
    have hz : (∫ p, F 0 (fun i => Fin.elim0 i) p * fderiv ℝ φ p (1, 0) ∂ν₀) = 0 := by
      trans ∫ p, (0 : ℝ) ∂ν₀
      · apply integral_congr_ae
        filter_upwards [hzero.filter_mono (ae_mono hmeasure)] with p hp
        change (0 : Lp ℝ 2 ν) p * fderiv ℝ φ p (1, 0) = 0
        rw [hp, zero_mul]
      · exact integral_zero _ _
    have hzt : (∫ p, (0 : Lp ℝ 2 ν₀) p * φ p ∂ν₀) = 0 := by
      trans ∫ p, (0 : ℝ) ∂ν₀
      · apply integral_congr_ae
        filter_upwards [Lp.coeFn_zero ℝ 2 ν₀] with p hp
        simp only [hp, Pi.zero_apply, zero_mul]
      · exact integral_zero _ _
    rw [hz, hzt, neg_zero]

end DifferentialGeometry.Analysis.Parabolic
