import DelaunayChains.SaturatedGates.GatePencil

noncomputable section
namespace DelaunayChains.SaturatedGates
open ODEModel Real Set Side

@[ext] structure SignedChord where
  disk : Disk
  a : Pt
  b : Pt
  d : ℝ
  a_on : a ∈ disk.circle
  b_on : b ∈ disk.circle
  straddle : 0 < y a ∧ y b < 0
  signed : |d| = dist a b

namespace SignedChord

variable (G : SignedChord)

def contact : Pt := axisCrossing G.a G.b

theorem contact_axis : y G.contact = 0 :=
  axisCrossing_axis (G.straddle.2.trans G.straddle.1)

theorem contact_mem : G.contact ∈ openSegment ℝ G.a G.b :=
  axisCrossing_mem_openSegment G.straddle.1 G.straddle.2

theorem contact_interior : G.contact ∈ G.disk.openDisk :=
  openSegment_subset_ball_of_ne (Metric.sphere_subset_closedBall G.a_on)
    (Metric.sphere_subset_closedBall G.b_on)
    (fun he => (G.straddle.2.trans G.straddle.1).ne' (congrArg y he)) G.contact_mem

theorem height : y G.disk.center = G.disk.radius * sin (diskAngle G.disk) := by
  have hd := Metric.mem_ball.mp G.contact_interior
  rw [← sq_lt_sq₀ dist_nonneg G.disk.radius_pos.le, dist_sq_coordinates,
    G.contact_axis, zero_sub, neg_sq] at hd
  have hb : |y G.disk.center / G.disk.radius| < 1 := by
    rw [abs_div, abs_of_pos G.disk.radius_pos, div_lt_one G.disk.radius_pos]
    exact abs_lt_of_sq_lt_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans_lt hd)
      G.disk.radius_pos.le
  obtain ⟨hl, hr⟩ := abs_lt.mp hb
  rw [diskAngle, sin_arcsin hl.le hr.le, mul_div_cancel₀ _ G.disk.radius_pos.ne']

structure HasCoordinates (s : SignedState) (γ : ℝ) : Prop where
  angle : diskAngle G.disk = γ
  normal_mem : |s.φ| < L_pi2
  angle_mem : s.θ ∈ Ioo 0 π
  direction : G.a - G.b = dist G.a G.b • unitDirection (s.φ + π / 2)
  center : G.disk.center = midpoint ℝ G.a G.b +
    (G.disk.radius * cos s.θ) • unitDirection s.φ
  half : G.disk.radius * sin s.θ = dist G.a G.b / 2
  psi : s.φ + G.d / (2 * G.disk.radius) = s.ψ

private theorem endpoints_of_direction {a b : Pt} {φ : ℝ}
    (hd : a - b = dist a b • unitDirection (φ + π / 2)) :
    let M := midpoint ℝ a b
    let v := (dist a b / 2) • unitDirection (φ + π / 2)
    a = M + v ∧ b = M - v := by
  dsimp only
  rw [div_eq_inv_mul, ← smul_smul, ← hd, ← invOf_eq_inv, ← left_sub_midpoint (R := ℝ),
    add_sub_cancel, left_sub_midpoint, ← midpoint_sub_right (R := ℝ), sub_sub_cancel]
  exact ⟨rfl, rfl⟩

end SignedChord

namespace SignedState

variable {s : SignedState} {γ r : ℝ}

def modelDisk (γ x₀ : ℝ) (hr : 0 < r) : Disk := ⟨!₂[x₀, r * sin γ], r, hr⟩

def chordMid (s : SignedState) (O : Disk) : Pt :=
  O.center - (O.radius * cos s.θ) • unitDirection s.φ

def halfVector (s : SignedState) (O : Disk) : Pt :=
  (O.radius * sin s.θ) • unitDirection (s.φ + π / 2)

theorem chord_directions (s : SignedState) (O : Disk) :
    s.chordMid O + s.halfVector O = O.center + O.radius • unitDirection (π - s.θ + s.φ) ∧
    s.chordMid O - s.halfVector O = O.center + O.radius • unitDirection (π + s.θ + s.φ) := by
  constructor
  · rw [halfVector, chord_endpoint, chordMid, sub_add_cancel]
  · have he := chord_endpoint (s.chordMid O) O.radius (-s.θ) s.φ
    rw [sin_neg, mul_neg, neg_smul, ← sub_eq_add_neg, cos_neg, sub_neg_eq_add,
      chordMid, sub_add_cancel] at he
    exact he

theorem chord_on (s : SignedState) (O : Disk) :
    s.chordMid O + s.halfVector O ∈ O.circle ∧ s.chordMid O - s.halfVector O ∈ O.circle := by
  have on (t : ℝ) : O.center + O.radius • unitDirection t ∈ O.circle := by
    rw [Disk.mem_circle, dist_eq_norm, add_sub_cancel_left, norm_smul,
      norm_unitDirection, mul_one, norm_of_nonneg O.radius_pos.le]
  rw [(s.chord_directions O).1, (s.chord_directions O).2]
  exact ⟨on _, on _⟩

theorem chord_straddle_iff (O : Disk) (hy : y O.center = O.radius * sin γ)
    (hγ : γ ∈ Icc (-(π / 2)) (π / 2)) (hφ : |s.φ| < L_pi2) (ht : s.θ ∈ Ioo 0 π) :
    0 < y (s.chordMid O + s.halfVector O) ∧ y (s.chordMid O - s.halfVector O) < 0 ↔
      s.Valid γ := by
  rw [(s.chord_directions O).1, (s.chord_directions O).2, valid_iff_straddle hγ hφ ht]
  change 0 < y O.center + O.radius * sin (π - s.θ + s.φ) ∧
    y O.center + O.radius * sin (π + s.θ + s.φ) < 0 ↔ _
  rw [hy, show π - s.θ + s.φ = π - (s.θ - s.φ) by ring, sin_pi_sub,
    show π + s.θ + s.φ = s.θ + s.φ + π by ring, sin_add_pi, mul_neg, ← sub_eq_add_neg,
    ← neg_lt_iff_pos_add', ← mul_neg, sub_neg, mul_lt_mul_iff_of_pos_left O.radius_pos,
    mul_lt_mul_iff_of_pos_left O.radius_pos]

theorem Valid.chord_length (hs : s.Valid γ) (O : Disk) :
    let a := s.chordMid O + s.halfVector O
    let b := s.chordMid O - s.halfVector O
    midpoint ℝ a b = s.chordMid O ∧ dist a b = 2 * (O.radius * sin s.θ) :=
  pencil_chord (s.chordMid O) s.φ
    (mul_pos O.radius_pos (sin_pos_of_pos_of_lt_pi hs.bounds.2.2.1 hs.bounds.2.2.2))

def Valid.realize (hs : s.Valid γ) (x₀ : ℝ) (hr : 0 < r) : SignedChord where
  disk := modelDisk γ x₀ hr
  a := s.chordMid (modelDisk γ x₀ hr) + s.halfVector (modelDisk γ x₀ hr)
  b := s.chordMid (modelDisk γ x₀ hr) - s.halfVector (modelDisk γ x₀ hr)
  d := s.δ r
  a_on := (s.chord_on _).1
  b_on := (s.chord_on _).2
  straddle := (chord_straddle_iff _ rfl (Ioo_subset_Icc_self (abs_lt.mp hs.bounds.1))
    hs.bounds.2.1 hs.bounds.2.2).mpr hs
  signed := by
    rw [δ_eq, abs_mul, show |(if s.σ then (1 : ℝ) else -1)| = 1 by split <;> simp, one_mul]
    exact (congrArg abs (hs.chord_length (modelDisk γ x₀ hr)).2.symm).trans
      (abs_of_nonneg dist_nonneg)

theorem Valid.realize_coordinates (hs : s.Valid γ) (x₀ : ℝ) (hr : 0 < r) :
    (hs.realize x₀ hr).HasCoordinates s γ := by
  let O := modelDisk γ x₀ hr
  have hm : midpoint ℝ (hs.realize x₀ hr).a (hs.realize x₀ hr).b = s.chordMid O :=
    (hs.chord_length O).1
  have hd : dist (hs.realize x₀ hr).a (hs.realize x₀ hr).b = 2 * (O.radius * sin s.θ) :=
    (hs.chord_length O).2
  refine ⟨?_, hs.bounds.2.1, hs.bounds.2.2, ?_, ?_, ?_, ?_⟩
  · change arcsin (r * sin γ / r) = γ
    rw [mul_div_cancel_left₀ _ hr.ne', arcsin_sin (abs_lt.mp hs.bounds.1).1.le
      (abs_lt.mp hs.bounds.1).2.le]
  · change s.chordMid O + s.halfVector O - (s.chordMid O - s.halfVector O) = _
    rw [hd, sub_eq_add_neg (s.chordMid O), add_sub_add_left_eq_sub, sub_neg_eq_add, two_mul,
      add_smul, halfVector]
  · change O.center = midpoint ℝ _ _ + (O.radius * cos s.θ) • unitDirection s.φ
    rw [hm, chordMid, sub_add_cancel]
  · rw [hd, mul_div_cancel_left₀ _ two_ne_zero]
    rfl
  · change s.φ + 2 * r * (s.ψ - s.φ) / (2 * r) = s.ψ
    rw [mul_div_cancel_left₀ _ (mul_pos two_pos hr).ne', add_sub_cancel]

theorem Valid.realize_same_disk {t : SignedState} (hs : s.Valid γ) (ht : t.Valid γ)
    (x₀ : ℝ) (hr : 0 < r) : (hs.realize x₀ hr).disk = (ht.realize x₀ hr).disk := rfl

end SignedState

namespace SignedChord.HasCoordinates
open SignedState

variable {G : SignedChord} {s : SignedState} {γ : ℝ} (h : G.HasCoordinates s γ)
include h

theorem endpoints :
    G.a = s.chordMid G.disk + s.halfVector G.disk ∧
    G.b = s.chordMid G.disk - s.halfVector G.disk := by
  have hm : s.chordMid G.disk = midpoint ℝ G.a G.b := sub_eq_iff_eq_add.mpr h.center
  rw [hm, halfVector, h.half]
  exact endpoints_of_direction h.direction

theorem valid : s.Valid γ := by
  rw [← h.angle, ← chord_straddle_iff G.disk G.height (arcsin_mem_Icc _) h.normal_mem h.angle_mem,
    ← h.endpoints.1, ← h.endpoints.2]
  exact G.straddle

theorem difference : G.d = s.δ G.disk.radius := by
  rw [δ, ← h.psi, add_sub_cancel_left, mul_div_cancel₀ _ (mul_pos two_pos G.disk.radius_pos).ne']

theorem signed_difference :
    G.d = (if s.σ then 1 else -1) * dist G.a G.b := by
  rw [h.difference, δ_eq, h.half, mul_div_cancel₀ _ two_ne_zero]

theorem positions :
    arcFromLeft G.disk upper G.a = s.qPlus γ ∧ arcFromLeft G.disk lower G.b = s.qMinus γ := by
  obtain ⟨ha, hb⟩ := s.chord_directions G.disk
  rw [h.endpoints.1, h.endpoints.2, ha, hb,
    arcFromLeft_upper_direction _ h.angle_mem (abs_lt.mp h.normal_mem),
    arcFromLeft_lower_direction _ h.angle_mem (abs_lt.mp h.normal_mem), h.angle]
  exact ⟨rfl, rfl⟩

theorem unique {t : SignedState} {γ' : ℝ} (k : G.HasCoordinates t γ') :
    γ = γ' ∧ s = t := by
  have he := h.angle.symm.trans k.angle
  subst γ'
  have hu := h.positions.1.symm.trans k.positions.1
  have hl := h.positions.2.symm.trans k.positions.2
  simp only [qPlus, qMinus] at hu hl
  have ht : s.θ = t.θ := by linarith only [hu, hl]
  have hn : s.φ = t.φ := by linarith only [hu, hl]
  have hp : s.ψ = t.ψ := by rw [← h.psi, ← k.psi, hn]
  have hd : dist G.a G.b ≠ 0 := dist_ne_zero.mpr fun e =>
    (G.straddle.2.trans G.straddle.1).ne' (congrArg y e)
  have hs : s.σ = t.σ := by
    have hj := mul_right_cancel₀ hd (h.signed_difference.symm.trans k.signed_difference)
    revert hj
    cases s.σ <;> cases t.σ <;> norm_num
  exact ⟨rfl, by cases s; cases t; exact (SignedState.mk.injEq ..).mpr ⟨hs, hp, ht⟩⟩

theorem eq_realize : G = h.valid.realize (x G.disk.center) G.disk.radius_pos := by
  have ho : G.disk = modelDisk γ (x G.disk.center) G.disk.radius_pos := by
    have hc : G.disk.center = (!₂[x G.disk.center, G.disk.radius * sin γ] : Pt) := by
      apply PiLp.ext
      exact Fin.forall_fin_two.mpr ⟨rfl, h.angle ▸ G.height⟩
    unfold modelDisk
    exact congrArg (fun o => Disk.mk o G.disk.radius G.disk.radius_pos) hc
  apply SignedChord.ext ho
  · exact h.endpoints.1.trans (congrArg (fun O => s.chordMid O + s.halfVector O) ho)
  · exact h.endpoints.2.trans (congrArg (fun O => s.chordMid O - s.halfVector O) ho)
  · exact h.difference

end SignedChord.HasCoordinates

theorem SignedState.Valid.existsUnique_realization {s : SignedState} {γ r : ℝ}
    (hs : s.Valid γ) (x₀ : ℝ) (hr : 0 < r) :
    ∃! G : SignedChord, G.HasCoordinates s γ ∧ G.disk.radius = r ∧ x G.disk.center = x₀ := by
  refine ⟨hs.realize x₀ hr, ⟨hs.realize_coordinates x₀ hr, rfl, rfl⟩, ?_⟩
  rintro G ⟨h, rfl, rfl⟩
  exact h.eq_realize

namespace SignedChord
open SignedState

private theorem exists_direction (G : SignedChord) :
    ∃ φ ∈ Ioo (-(π / 2)) (π / 2), G.a - G.b = dist G.a G.b • unitDirection (φ + π / 2) := by
  let w : Pt := !₂[y G.a - y G.b, x G.b - x G.a]
  let φ := centerAngle 0 w
  refine ⟨φ, centerAngle_mem (sub_pos.mpr (G.straddle.2.trans G.straddle.1)), ?_⟩
  have hw : w = dist 0 w • unitDirection φ := by simpa using center_step 0 w
  have hx : y G.a - y G.b = dist 0 w * cos φ := congrArg x hw
  have hy : x G.b - x G.a = dist 0 w * sin φ := congrArg y hw
  have he : G.a - G.b = dist 0 w • unitDirection (φ + π / 2) := by
    apply PiLp.ext
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · change x G.a - x G.b = dist 0 w * cos (φ + π / 2)
      rw [cos_add_pi_div_two, mul_neg, ← hy, neg_sub]
    · change y G.a - y G.b = dist 0 w * sin (φ + π / 2)
      rw [sin_add_pi_div_two, hx]
  rw [dist_eq_norm G.a G.b, he, norm_smul, norm_unitDirection, mul_one,
    norm_of_nonneg dist_nonneg]

theorem existsUnique_coordinates (G : SignedChord) :
    ∃! s : SignedState, G.HasCoordinates s (diskAngle G.disk) := by
  obtain ⟨φ, hφ, hv⟩ := G.exists_direction
  have hh : 0 < dist G.a G.b / 2 := half_pos (dist_pos.mpr fun e =>
    (G.straddle.2.trans G.straddle.1).ne' (congrArg y e))
  obtain ⟨ha, hb⟩ := endpoints_of_direction hv
  obtain ⟨X, hX, _⟩ := (mem_pencil_iff (midpoint ℝ G.a G.b) hφ G.disk hh).mp
    ⟨ha ▸ G.a_on, hb ▸ G.b_on⟩
  have hr : X ^ 2 + (dist G.a G.b / 2) ^ 2 = G.disk.radius ^ 2 := by
    rw [hX]
    exact (sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))).symm
  obtain ⟨ht, hc, hs⟩ := chordAngle_spec hh hr
  obtain ⟨σ, hd⟩ : ∃ σ : Bool, G.d = (if σ then 1 else -1) * dist G.a G.b := by
    rcases le_or_gt 0 G.d with h | h
    · exact ⟨true, by simp [← G.signed, abs_of_nonneg h]⟩
    · exact ⟨false, by simp [← G.signed, abs_of_neg h]⟩
  let s := onPencil σ φ (chordAngle G.disk X)
  have h : G.HasCoordinates s (diskAngle G.disk) := by
    have hn : s.φ = φ := φ_onPencil
    refine ⟨rfl, hn.symm ▸ abs_lt.mpr hφ, ht, by rw [hn, hv], ?_, hs, ?_⟩
    · rw [hn, show G.disk.radius * cos s.θ = X from hc, hX]
      rfl
    · rw [hn]
      apply congrArg (φ + ·)
      apply (div_eq_iff (mul_pos two_pos G.disk.radius_pos).ne').mpr
      rw [hd, ← mul_div_cancel₀ (dist G.a G.b) two_ne_zero, ← hs]
      ring
  exact ⟨s, h, fun _ k => (k.unique h).2⟩

end SignedChord
end DelaunayChains.SaturatedGates
