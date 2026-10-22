import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.TimeSmoothingPatch_CX5
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.ForwardWindowDef_S45

set_option autoImplicit false

noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem mem_iff_of_fixed_S49 {X : Type*} (e : X → X) (he : Function.Injective e) {S : Set X}
    (hfix : ∀ p, p ∉ S → e p = p) {p : X} : e p ∈ S ↔ p ∈ S := by
  by_cases hp : p ∈ S
  · refine ⟨fun _ => hp, fun _ => ?_⟩
    by_contra h
    have h2 : e p = p := he (hfix _ h)
    exact h (by rw [h2]; exact hp)
  · rw [hfix p hp]

theorem isotopy_mem_ball_S49 (H : FiniteVolumeHyperbolicModel.{u}) (E : ℝ × H.Carrier → H.Carrier)
    {ρ : ℝ}
    (hinj : ∀ μ, Function.Injective fun p => E (μ, p))
    (hsupp : ∀ μ p, p ∉ riemannianBallOf H.metric H.basepoint ρ → E (μ, p) = p) (μ : ℝ) {r : ℝ}
    (hr : ρ ≤ r) {p : H.Carrier} (hp : p ∈ riemannianBallOf H.metric H.basepoint r) :
    E (μ, p) ∈ riemannianBallOf H.metric H.basepoint r := by
  by_cases h : p ∈ riemannianBallOf H.metric H.basepoint ρ
  · exact riemannianBallOf_mono _ _ hr
      ((mem_iff_of_fixed_S49 (fun q => E (μ, q)) (hinj μ) (hsupp μ)).2 h)
  · rw [hsupp μ p h]; exact hp

theorem exists_exhaustionIndex_S49 {ρ : ℕ → ℝ} (hlim : Tendsto ρ atTop atTop) (m : ℕ) :
    ∃ N : ℕ, ∀ j, N ≤ j → (m : ℝ) ≤ ρ j := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (eventually_ge_atTop (m : ℝ)))
  exact ⟨N, hN⟩

end DifferentialGeometry.RicciFlow.LongTime
