import DifferentialGeometry.Geometry.Connection.OpenTarget
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BallCollar
import DifferentialGeometry.Geometry.Geodesic.CompleteGeodesic
import DifferentialGeometry.Geometry.Connection.GermInvariance
import DifferentialGeometry.Geometry.Geodesic.ParallelNormal
import DifferentialGeometry.Geometry.Geodesic.BallCollar

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic DifferentialGeometry.Geometry.Riemannian.Variation
open Set TopologicalSpace Manifold Filter
open scoped Manifold ContDiff Topology
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

theorem hgeo (H : FiniteVolumeHyperbolicModel.{u}) (U : Opens H.Carrier) {R : ℝ} (hR : 0 < R)
    (hU : ∀ y : H.Carrier, y ∈ riemannianBallOf H.metric H.basepoint (2 * R) → y ∈ U) (k : ℕ) :
    ∀ j < k, ∀ x ∈ ballLevel H U R k (j + 1),
      ∀ e : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) → TangentSpace (𝓡 3) x,
      (∀ i m, (H.metric.restrictOpen U).inner x (e i) (e m) = if i = m then 1 else 0) →
      ∀ a : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))),
        ∃ (γ : ℝ → U) (hγ0 : γ 0 = x)
          (P : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) → (r : ℝ) → TangentSpace (𝓡 3) (γ r)),
          (∀ i, P i 0 = hγ0.symm ▸ e i) ∧
          (∀ s ∈ Icc (0 : ℝ) (R / (k + 1)), γ s ∈ ballLevel H U R k j ∧
            ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) 2 γ s ∧
            HasGeodesicEquationAt (I := 𝓡 3) (H.metric.restrictOpen U) γ s ∧
            (∀ i, DifferentiableAt ℝ (chartRepAt (I := 𝓡 3) γ (P i) s) s) ∧
            (∀ i, covDerivAlong (I := 𝓡 3) (H.metric.restrictOpen U) γ (P i) s = 0) ∧
            (∀ i m, (H.metric.restrictOpen U).inner (γ s) (P i s) (P m s) = if i = m then 1 else 0) ∧
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ s) (1 : ℝ) = P a s) := by
  classical
  intro j hj x hx e he a
  set ρ : ℝ := R / ((k : ℝ) + 1) with hρdef
  have hρ : 0 < ρ := by positivity
  have hx' : riemannianEDistOf (I := 𝓡 3) H.metric H.basepoint (x : H.Carrier) <
      ENNReal.ofReal (2 * R - ((j + 1 : ℕ) : ℝ) * ρ) := by
    simpa [ballLevel, hρdef, riemannianBallOf] using hx
  obtain ⟨Γ, P, hΓsm, hΓ0, hP0, hΓgeo, hframe, hPdiff, hPpar, hPON, hdist⟩ :=
    exists_unit_speed_geodesic_parallel_frame_in_ball (I := 𝓡 3)
      H.metric H.complete H.basepoint (x : H.Carrier) (R := R) (ρ := ρ) (j := j) hρ
      hx' e he a
  have hbd : ∀ s ∈ Icc (0 : ℝ) ρ,
      Γ s ∈ riemannianBallOf H.metric H.basepoint (2 * R - (j : ℝ) * ρ) := by
    intro s hs
    simpa [riemannianBallOf] using hdist s hs
  have hΓU : ∀ s ∈ Icc (0 : ℝ) ρ, Γ s ∈ U := by
    intro s hs
    refine hU _ (riemannianBallOf_mono H.metric H.basepoint ?_ (hbd s hs))
    have : (0 : ℝ) ≤ j * ρ := by positivity
    linarith
  have hxU : (x : H.Carrier) ∈ U := x.2
  let γ : ℝ → U := fun s => if h : Γ s ∈ U then ⟨Γ s, h⟩ else x
  have hval : ∀ s, Γ s ∈ U → (γ s : H.Carrier) = Γ s := fun s h => by simp [γ, h]
  have hW : IsOpen {s : ℝ | Γ s ∈ U} := U.isOpen.preimage hΓsm.continuous
  have hev : ∀ s, Γ s ∈ U → (fun r => (γ r : H.Carrier)) =ᶠ[𝓝 s] Γ := fun s hs =>
    Filter.eventually_of_mem (hW.mem_nhds hs) (fun r hr => hval r hr)
  have hγ0 : γ 0 = x := Subtype.ext (by rw [hval 0 (by rw [hΓ0]; exact hxU), hΓ0])
  have hγcont : ∀ s, Γ s ∈ U → ContinuousAt γ s := fun s hs =>
    (Topology.IsInducing.subtypeVal.continuousAt_iff).mpr
      (hΓsm.continuous.continuousAt.congr (hev s hs).symm)
  have hgeoOn : IsGeodesicOn (I := 𝓡 3) (H.metric.restrictOpen U) γ {s : ℝ | Γ s ∈ U} :=
    (geodesicOn_open_iff (I := 𝓡 3) H.metric U γ _).mpr fun t ht =>
      hasGeodesicEquationAt_congr (hev t ht) (hΓgeo t)
  have hγsm : ∀ s, Γ s ∈ U → ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ s := fun s hs =>
    DifferentialGeometry.Geometry.contMDiffAt_of_isGeodesicAt
      (DifferentialGeometry.Geometry.isGeodesicAt_of_isGeodesicOn
        (H.metric.restrictOpen U) (hW.mem_nhds hs) hgeoOn
        (fun t ht => (hγcont t ht).continuousWithinAt))
  let Pγ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) →
      (r : ℝ) → TangentSpace (𝓡 3) (γ r) := fun i r => P i r
  refine ⟨γ, hγ0, Pγ, fun i => ?_, fun s hs => ?_⟩
  · have key : ∀ (y z : U) (h : y = z) (w : TangentSpace (𝓡 3) y),
        (h ▸ w : TangentSpace (𝓡 3) z) = w := by
      intro y z h w
      subst h
      rfl
    rw [key]
    exact hP0 i
  have hsU : Γ s ∈ U := hΓU s hs
  obtain ⟨_, _, hΓvel⟩ := hframe s hs
  refine ⟨?_, (hγsm s hsU).of_le (by norm_num), ?_, ?_, ?_, ?_, ?_⟩
  · change (γ s : H.Carrier) ∈ riemannianBallOf H.metric H.basepoint
      (2 * R - ((j : ℕ) : ℝ) * (R / (k + 1)))
    rw [hval s hsU]
    exact hbd s hs
  · exact hgeoOn.hasGeodesicEquationAt hsU
  · intro i
    exact ((chartRepAt_open U γ (fun r => P i r) s (hγcont s hsU)).trans
      (chartRepAt_congr (hev s hsU)
        (Filter.Eventually.of_forall fun _ => rfl))).differentiableAt_iff.mpr
      (hPdiff i s hs)
  · intro i
    have h1 := DifferentialGeometry.Geometry.covDerivAlong_restrictOpen H.metric U γ
      (fun r => P i r) s (hγcont s hsU)
    have h2 := covDerivAlong_congr (g := H.metric) (γ := Γ) (γ' := Subtype.val ∘ γ)
      (V := P i) (V' := fun r => P i r) (hev s hsU)
      (Filter.Eventually.of_forall fun _ => rfl)
    exact h1.trans (h2.trans (hPpar i s hs))
  · intro i m
    have h := hPON i m s hs
    have gen : ∀ (a b : H.Carrier) (hab : a = b) (w w' : EuclideanSpace ℝ (Fin 3)),
        H.metric.inner a w w' = H.metric.inner b w w' := by
      intro a b hab w w'
      subst hab
      rfl
    exact (gen _ _ (hval s hsU) _ _).trans h
  · have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ s :=
      (hγsm s hsU).mdifferentiableAt (by simp)
    have hc := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) (I'' := 𝓡 3) s
      (hasMFDerivAt_subtype_val (I := 𝓡 3) U (γ s)).mdifferentiableAt hmd
    have hΓ' : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Subtype.val ∘ γ) s =
        mfderiv 𝓘(ℝ, ℝ) (𝓡 3) Γ s := (hev s hsU).mfderiv_eq
    have h3 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) Γ s (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ s (1 : ℝ) := by
      rw [← hΓ', hc]
      exact mfderiv_subtype_val_apply (I := 𝓡 3) U (γ s) _
    exact h3.symm.trans hΓvel

theorem hCollar (H : FiniteVolumeHyperbolicModel.{u}) (U : Opens H.Carrier) {R : ℝ} (hR : 0 < R)
    (hU : ∀ y : H.Carrier, y ∈ riemannianBallOf H.metric H.basepoint (2 * R) → y ∈ U) (k : ℕ) :
    ∀ j < k, 0 < R / ((k : ℝ) + 1) ∧ ∀ x ∈ ballLevel H U R k (j + 1),
      ∀ e : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) → TangentSpace (𝓡 3) x,
      (∀ i m, (H.metric.restrictOpen U).inner x (e i) (e m) = if i = m then 1 else 0) →
      ∀ a : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))),
        ∃ (γ : ℝ → U) (hγ0 : γ 0 = x)
          (P : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) → (r : ℝ) → TangentSpace (𝓡 3) (γ r)),
          (∀ i, P i 0 = hγ0.symm ▸ e i) ∧
          (∀ s ∈ Icc (0 : ℝ) (R / ((k : ℝ) + 1)), γ s ∈ ballLevel H U R k j ∧
            ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) 2 γ s ∧
            HasGeodesicEquationAt (I := 𝓡 3) (H.metric.restrictOpen U) γ s ∧
            (∀ i, DifferentiableAt ℝ (chartRepAt (I := 𝓡 3) γ (P i) s) s) ∧
            (∀ i, covDerivAlong (I := 𝓡 3) (H.metric.restrictOpen U) γ (P i) s = 0) ∧
            (∀ i m, (H.metric.restrictOpen U).inner (γ s) (P i s) (P m s) = if i = m then 1 else 0) ∧
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ s) (1 : ℝ) = P a s) :=
  fun j hj => ⟨by positivity, hgeo H U hR hU k j hj⟩

end DifferentialGeometry.RicciFlow.LongTime
