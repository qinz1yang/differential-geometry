module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Span.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.ConjugateHeat.Galerkin.Span
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.ConjugateHeat.WSpan
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.LowerBound
public import DifferentialGeometry.Analysis.Calculus.IntervalChaining

@[expose] public section

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

namespace DifferentialGeometry.RicciFlow.Entropy

noncomputable section

open _root_.Bundle Filter MeasureTheory Set DifferentialGeometry.Geometry.TensorField.Coordinates.Field

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Family
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {M : Type u}
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

local instance instMeasurableSpaceSpan : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem w_span_uniform
    [NeZero (Module.finrank Real E)] [I.Boundaryless]
    [BoundarylessManifold I M] [CompactSpace M]
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (hDim : Module.finrank Real E = 3)
    {a₀ a tauMax : Real} (ha₀a : a₀ < a) :
    ∃ L : Real, ∀ {b : Real}, a ≤ b →
      Set.Icc a₀ b ⊆ D.regular →
      ∀ t ∈ Set.Icc a b,
        ∀ {theta : Real}, 0 < theta → theta + (t - a) < tauMax →
        ∀ {v : M → Real}, ContMDiff I 𝓘(Real) ∞ v →
          (∀ x : M, 0 < v x) →
          (∫ x, v x ∂(Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M)
            (S.metric t))) = 1 →
          L ≤ flowW (I := I) (M := M) S t theta v := by
  classical
  obtain ⟨L, hL⟩ := w_density_lower (I := I) (M := M)
    (S.metric a) hDim tauMax
  refine ⟨L, ?_⟩
  intro b hab hreg
  obtain ⟨rho₀, hrho₀, _hrho₀_one, hspan⟩ :=
    gallim_span (I := I) (M := M) S hS hreg
  let r : Real := min rho₀ (a - a₀)
  have hr : 0 < r := lt_min hrho₀ (sub_pos.mpr ha₀a)
  have hr_rho : r ≤ rho₀ := min_le_left _ _
  have hr_gap : r ≤ a - a₀ := min_le_right _ _
  let delta : Real := r / 2
  have hdelta : 0 < delta := by
    simpa only [delta] using half_pos hr
  have hdelta_r : delta < r := by
    simpa only [delta] using half_lt_self hr
  let Good : Real → Prop := fun t =>
    ∀ theta : Real, 0 < theta → theta + (t - a) < tauMax →
      ∀ v : M → Real, ContMDiff I 𝓘(Real) ∞ v →
        (∀ x : M, 0 < v x) →
        (∫ x, v x ∂(Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M)
          (S.metric t))) = 1 →
        L ≤ flowW (I := I) (M := M) S t theta v
  have hbase : Good a := by
    dsimp only [Good]
    intro theta htheta hbudget v hv hpos hmass
    have hthetaMax : theta ∈ Set.Ioc (0 : Real) tauMax := by
      constructor
      · exact htheta
      · linarith
    have hbound := hL hthetaMax hv hpos hmass
    have hscalarA : S.scalar a =
        fun x => metricScalarAt (I := I) (M := M) (S.metric a) x := by
      funext x
      rw [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar_apply]
      rfl
    simpa only [flowW, hDim, hscalarA] using hbound
  have hstep (s t : Real) (hs : s ∈ Set.Icc a b)
      (ht : t ∈ Set.Icc a b) (hst : s ≤ t)
      (hgap : t - s ≤ delta) (hgood : Good s) : Good t := by
    dsimp only [Good] at hgood ⊢
    intro theta htheta hbudget v hv hpos hmass
    by_cases hstEq : s = t
    · subst t
      exact hgood theta htheta hbudget v hv hpos hmass
    have hqpos : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hst hstEq)
    let T : D.RegularTime :=
      ⟨t, hreg ⟨ha₀a.le.trans ht.1, ht.2⟩⟩
    have hT : (T : Real) ∈ Set.Icc a₀ b :=
      ⟨ha₀a.le.trans ht.1, ht.2⟩
    have hleft : a₀ ≤ (T : Real) - r := by
      change a₀ ≤ t - r
      linarith [ht.1, hr_gap]
    let zeta : C^∞⟮I, M; Real⟯ := ⟨v, hv⟩
    let u₀ : SmoothCcTensor (S.metric (T : Real)) 0 0 :=
      scalarCc (I := I) (M := M) (S.metric (T : Real)) zeta
    have hu₀ :
        TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) u₀.toSection = v := by
      change TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞))
          (scalarCc (I := I) (M := M) (S.metric (T : Real)) zeta).toSection =
        (zeta : M → Real)
      exact scalar0_scalarCc (I := I) (M := M)
        (S.metric (T : Real)) zeta
    obtain ⟨V, phi, ulim, hlim, hpot⟩ :=
      hspan T hT r hr hr_rho hleft u₀
    let u : Real → M → Real := fun q x =>
      scalarSpecSum (I := I) (M := M) (S.metric (T : Real))
        (fun i z => ulim z i) q x
    have hinit : ∀ x : M,
        0 < TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞))
          u₀.toSection x := by
      intro x
      rw [hu₀]
      exact hpos x
    have hposPath : ∀ q ∈ Set.Icc (0 : Real) r, ∀ x : M, 0 < u q x := by
      simpa only [u] using
        gallim_pos_on (I := I) (M := M) S hS hreg T hT hr hleft
          hlim hpot hinit
    have href : ∀ q ∈ Set.Icc (0 : Real) r,
        (T : Real) - q ∈ D.regular := by
      intro q hq
      apply hreg
      constructor <;> linarith [hq.1, hq.2, hT.1, hT.2, hleft]
    have hmassPath := heatpot_mass_on (I := I) (M := M)
      S hS T hr hpot href
    let q : Real := t - s
    have hqIcc : q ∈ Set.Icc (0 : Real) r := by
      constructor
      · exact hqpos.le
      · exact hgap.trans hdelta_r.le
    have hqIco : q ∈ Set.Ico (0 : Real) r :=
      ⟨hqpos.le, hgap.trans_lt hdelta_r⟩
    have htq : (T : Real) - q = s := by
      dsimp only [T, q]
      ring
    have hu0eq : u 0 = v := by
      dsimp only [u]
      rw [galerkinLim_initial (I := I) (M := M) hlim]
      exact hu₀
    have hmass0 :
        (∫ x, u 0 x ∂(volumeMeasureFamily (I := I) (M := M)
          (reverseFamily (I := I) (M := M)
            (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) (T : Real)) 0)) = 1 := by
      rw [hu0eq]
      simpa only [volumeMeasureFamily, metricFamilyForMeasure,
        riemannianMeasureFamily, reverseFamily, DifferentialGeometry.Geometry.Metric.Family.flowG, sub_zero,
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric] using hmass
    have hmassq :
        (∫ x, u q x ∂(Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M)
          (S.metric s))) = 1 := by
      have hm := (hmassPath q hqIcc).trans hmass0
      simpa only [volumeMeasureFamily, metricFamilyForMeasure,
        riemannianMeasureFamily, reverseFamily, DifferentialGeometry.Geometry.Metric.Family.flowG, htq,
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric] using hm
    have hsmoothq : ContMDiff I 𝓘(Real) ∞ (u q) := by
      exact hpot.sliceSmooth q hqIcc
    have hposq : ∀ x : M, 0 < u q x := hposPath q hqIcc
    have hthetaq : 0 < theta + q := add_pos_of_pos_of_nonneg htheta hqIco.1
    have hbudgetq : theta + q + (s - a) < tauMax := by
      have hqeq : q = t - s := rfl
      rw [hqeq]
      linarith
    have hlower : L ≤ flowW (I := I) (M := M) S s (theta + q) (u q) :=
      hgood (theta + q) hthetaq hbudgetq (u q) hsmoothq hposq hmassq
    have hW := gallim_w_lt (I := I) (M := M)
      hS hr hlim hpot href htheta hposPath q hqIco
    have hWflow :
        flowW (I := I) (M := M) S s (theta + q) (u q) ≤
          flowW (I := I) (M := M) S t theta v := by
      let G := reverseFamily (I := I) (M := M) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) (T : Real)
      have hGq : G.metric q = S.metric s := by
        change S.metric ((T : Real) - q) = S.metric s
        rw [htq]
      have hG0 : G.metric 0 = S.metric t := by
        change S.metric ((T : Real) - 0) = S.metric t
        rw [sub_zero, show (T : Real) = t from rfl]
      have hscalar0 : (fun x => S.scalar (T : Real) x) = S.scalar t := by
        rw [show (T : Real) = t from rfl]
      have hu0fun :
          (fun x => scalarSpecSum (I := I) (M := M) (S.metric (T : Real))
            (fun i z => ulim z i) 0 x) = v := hu0eq
      dsimp only [flowW, u]
      rw [hDim] at hW ⊢
      simpa only [G, hGq, hG0, volumeMeasureFamily, metricFamilyForMeasure,
        riemannianMeasureFamily, add_zero, sub_zero, htq, hscalar0, hu0fun] using hW
    exact hlower.trans hWflow
  have hchain := DifferentialGeometry.Analysis.prop_of_step_of_le_add_nat_mul
    (P := Good) hdelta hbase
    (fun s hs t ht hst hgap hgood => hstep s t hs ht hst hgap hgood)
  obtain ⟨N : Nat, hN⟩ := exists_nat_gt ((b - a) / delta)
  have hcover : b ≤ a + (N : Real) * delta := by
    have hmul : b - a < (N : Real) * delta :=
      (div_lt_iff₀ hdelta).mp hN
    linarith
  intro t ht theta htheta hbudget v hv hpos hmass
  have hgood := hchain N t ht (ht.2.trans hcover)
  exact hgood theta htheta hbudget v hv hpos hmass

theorem w_span
    [NeZero (Module.finrank Real E)] [I.Boundaryless]
    [BoundarylessManifold I M] [CompactSpace M]
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (hDim : Module.finrank Real E = 3)
    {a₀ a b tauMax : Real} (ha₀a : a₀ < a) (hab : a ≤ b)
    (hreg : Set.Icc a₀ b ⊆ D.regular) :
    ∃ L : Real, ∀ t ∈ Set.Icc a b,
      ∀ {theta : Real}, 0 < theta → theta + (t - a) < tauMax →
      ∀ {v : M → Real}, ContMDiff I 𝓘(Real) ∞ v →
        (∀ x : M, 0 < v x) →
        (∫ x, v x ∂(Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M)
          (S.metric t))) = 1 →
        L ≤ flowW (I := I) (M := M) S t theta v := by
  obtain ⟨L, hL⟩ := w_span_uniform (I := I) (M := M)
    (tauMax := tauMax) S hS hDim ha₀a
  exact ⟨L, hL (b := b) hab hreg⟩

end

end DifferentialGeometry.RicciFlow.Entropy
