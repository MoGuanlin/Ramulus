module

public import DelaunayChains.MaximalChain.CapLocations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Side Set
open scoped Real

private theorem clockwise_advance (O : Disk) (a δ : ℝ) :
    O.arcPoint upper (a + δ) - O.center =
      Real.cos δ • (O.arcPoint upper a - O.center) -
      Real.sin δ • quarterTurn (O.arcPoint upper a - O.center) := by
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    simp [Disk.arcPoint, quarterTurn, x, y, Real.sin_add, Real.cos_add] <;> ring

def IsDirectMotion (e : Pt ≃ᵃⁱ[ℝ] Pt) : Prop :=
  ∀ v, e.linearIsometryEquiv (quarterTurn v) = quarterTurn (e.linearIsometryEquiv v)

theorem isDirectMotion_directAlign {d : Pt} (hd : ‖d‖ = 1) (S : Pt) :
    IsDirectMotion (directAlign hd S) :=
  rotateToAxis_quarter hd

theorem IsDirectMotion.arcPoint_upper {e : Pt ≃ᵃⁱ[ℝ] Pt} (he : IsDirectMotion e)
    (O : Disk) {l a : ℝ} (hl : e (O.arcPoint upper l) = (O.map e).arcPoint upper a) (θ : ℝ) :
    e (O.arcPoint upper θ) = (O.map e).arcPoint upper (a + (θ - l)) := by
  let D := O.map e
  have sub (p : Pt) : e.linearIsometryEquiv (p - O.center) = e p - D.center :=
    e.map_vsub p O.center
  have base : e.linearIsometryEquiv (O.arcPoint upper l - O.center) =
      D.arcPoint upper a - D.center := by rw [sub, hl]
  have shift (δ : ℝ) :
      e (O.arcPoint upper (l + δ)) = D.arcPoint upper (a + δ) := by
    apply (sub_left_inj (a := D.center)).mp
    rw [clockwise_advance D, ← sub, clockwise_advance, map_sub, map_smul, map_smul, he, base]
  simpa only [add_sub_cancel] using shift (θ - l)

theorem IsDirectMotion.arcPoint {e : Pt ≃ᵃⁱ[ℝ] Pt} (he : IsDirectMotion e)
    (O : Disk) (s : Side) {l a : ℝ}
    (hl : e (O.arcPoint s l) = (O.map e).arcPoint s a) (θ : ℝ) :
    e (O.arcPoint s θ) = (O.map e).arcPoint s (a + (θ - l)) := by
  cases s with
  | upper => exact he.arcPoint_upper O hl θ
  | lower =>
    rw [← (lower_lift _ _).1, ← (lower_lift _ _).1] at hl ⊢
    rw [he.arcPoint_upper O hl, show π - a + (π - θ - (π - l)) = π - (a + (θ - l)) by ring]

theorem directAlign_arcPoint {d : Pt} (hd : ‖d‖ = 1) (S : Pt) (O : Disk) {l a : ℝ}
    (hl : directAlign hd S (O.arcPoint upper l) = (O.map (directAlign hd S)).arcPoint upper a)
    (θ : ℝ) :
    directAlign hd S (O.arcPoint upper θ) =
      (O.map (directAlign hd S)).arcPoint upper (a + (θ - l)) :=
  (isDirectMotion_directAlign hd S).arcPoint_upper O hl θ

theorem arcPoint_add_turn (O : Disk) (θ : ℝ) :
    O.arcPoint upper (θ + 2 * π) = O.arcPoint upper θ := by
  simp only [Disk.arcPoint, Real.sin_add_two_pi, Real.cos_add_two_pi]

variable (O : Disk) (hw : |y O.center| < O.radius)

include hw

theorem clockwise_axis_sweep {δ : ℝ} (hδ : δ ∈ Icc 0 (2 * π))
    (he : O.arcPoint upper (-O.arcHalfAngle upper + δ) = axisRight O) :
    δ = 2 * O.arcHalfAngle upper := by
  obtain ⟨hp, hπ⟩ := (O.arcHalfAngle_spec upper hw).1
  have hcos : Real.cos ((-O.arcHalfAngle upper + δ) - O.arcHalfAngle upper) = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 O.radius_pos.ne')
    rw [← O.inner_arcPoint_sub upper, he, axisRight, O.inner_arcPoint_sub,
      sub_self, Real.cos_zero]
  have hz := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith only [hδ.1, hπ])
    (by linarith only [hδ.2, hp])).mp hcos
  linarith only [hz]

variable {l u θ : ℝ} (hs : u - l = 2 * O.arcHalfAngle upper)

include hs in
theorem upper_pos_of_sweep (hθ : θ ∈ Icc l u) :
    O.arcPos upper (O.arcPoint upper (-O.arcHalfAngle upper + (θ - l))) =
      -O.arcHalfAngle upper + (θ - l) := by
  have hπ := (O.arcHalfAngle_spec upper hw).1.2
  apply O.arcPos_arcPoint
  constructor <;> linarith only [hπ, hs, hθ.1, hθ.2]

include hs in
theorem lower_pos_of_sweep (hθ : θ ∈ Icc u (l + 2 * π)) :
    O.arcPos lower (O.arcPoint upper (-O.arcHalfAngle upper + (θ - l))) =
      π - (-O.arcHalfAngle upper + (θ - l)) := by
  have hp := (O.arcHalfAngle_spec upper hw).1.1
  have convert (a : ℝ) : O.arcPoint upper a = O.arcPoint lower (π - a) := by
    simpa only [sub_sub_cancel] using (lower_lift O (π - a)).1
  rw [convert]
  apply O.arcPos_arcPoint
  constructor <;> linarith only [hp, hs, hθ.1, hθ.2]

end DelaunayChains.MaximalChain
