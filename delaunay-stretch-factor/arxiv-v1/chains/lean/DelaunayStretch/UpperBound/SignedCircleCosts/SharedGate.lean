module

public import DelaunayStretch.UpperBound.SignedCircleCosts.Center
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.SignedCircleCosts
open Real Set Side Ladder

variable {O Q : Disk} {a b θ φ ψ e : ℝ}

theorem chordPoint_eq_affine (O : Disk) (θ φ t : ℝ) :
    chordPoint O θ φ t =
      ((1 + t) / 2) • tip O θ φ upper + ((1 - t) / 2) • tip O θ φ lower := by
  apply PiLp.ext
  rw [Fin.forall_fin_two]
  constructor <;> simp [tip, chordPoint] <;> ring

theorem tip_differences (O : Disk) (θ φ : ℝ) :
    y (tip O θ φ upper) - y (tip O θ φ lower) = 2 * halfWidth O θ * cos φ ∧
    x (tip O θ φ lower) - x (tip O θ φ upper) = 2 * halfWidth O θ * sin φ := by
  simp only [tip, x_chordPoint, y_chordPoint]
  constructor <;> ring

theorem Gate.dist_tips (h : Gate O θ φ) :
    dist (tip O θ φ upper) (tip O θ φ lower) = 2 * halfWidth O θ := by
  have hw : 0 ≤ halfWidth O θ :=
    mul_nonneg O.radius_pos.le (sin_nonneg_of_nonneg_of_le_pi h.angle.1 h.angle.2)
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg zero_le_two hw)).mp
  obtain ⟨hy, hx⟩ := tip_differences O θ φ
  rw [dist_sq_coordinates, hy, sub_sq_comm, hx, mul_pow _ (sin φ), mul_pow _ (cos φ),
    ← mul_add, sin_sq_add_cos_sq, mul_one]

theorem visitParam_eq_heights (O : Disk) (θ φ : ℝ) :
    visitParam O θ φ = -(y (tip O θ φ upper) + y (tip O θ φ lower)) /
      (y (tip O θ φ upper) - y (tip O θ φ lower)) := by
  rw [visitParam, ← mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
  simp only [tip, y_chordPoint]
  congr 1 <;> ring

variable {n : ℕ} {A : DiskChain n} {i : Fin (n + 2)} {j : Fin n}

structure GateAt (A : DiskChain n) (i : Fin (n + 2)) (O : Disk) (θ φ : ℝ) : Prop where
  gate : Gate O θ φ
  forward : |φ| < π / 2
  tips : ∀ s, tip O θ φ s = A.pos (tag i s)

def levelParam (A : DiskChain n) (i : Fin (n + 2)) : ℝ :=
  let p := A.pos (tag i upper)
  let q := A.pos (tag i lower)
  (-(y p + y q)) / (y p - y q)

def levelPrice (R : ODERootData) (A : DiskChain n) (i : Fin (n + 2)) (e : ℝ) : ℝ :=
  A.h i * R.g (e * levelParam A i)

@[simp] theorem levelPrice_zero (R : ODERootData) (A : DiskChain n) (e : ℝ) :
    levelPrice R A 0 e = 0 := by simp [levelPrice, DiskChain.h]

@[simp] theorem levelPrice_last (R : ODERootData) (A : DiskChain n) (e : ℝ) :
    levelPrice R A (Fin.last (n + 1)) e = 0 := by simp [levelPrice, DiskChain.h]

namespace GateAt

variable (h : GateAt A i O θ φ)
include h

theorem arcPos_eq (s : Side) : O.arcPos s (A.pos (tag i s)) = tipAngle θ φ s := by
  rw [← h.tips, tip_eq_arcPoint]
  apply O.arcPos_arcPoint
  obtain ⟨h₀, hπ⟩ := h.gate.angle
  obtain ⟨hl, hr⟩ := abs_lt.mp h.forward
  cases s <;> simp only [tipAngle, mem_Ioc] <;> constructor <;> linarith

theorem unique (k : GateAt A i O a ψ) : θ = a ∧ φ = ψ := by
  have he (s : Side) := (h.arcPos_eq s).symm.trans (k.arcPos_eq s)
  have hu := he upper
  have hl := he lower
  simp only [tipAngle] at hu hl
  constructor <;> linarith only [hu, hl]

theorem g_eq : A.g i = 2 * halfWidth O θ := by
  rw [DiskChain.g, ← h.tips, ← h.tips, h.gate.dist_tips]

theorem width_eq : halfWidth O θ = A.h i := by
  rw [DiskChain.h, h.g_eq, mul_div_cancel_left₀ _ two_ne_zero]

theorem param_eq : visitParam O θ φ = levelParam A i := by
  rw [visitParam_eq_heights, h.tips, h.tips]
  rfl

theorem visit_eq : visit O θ φ = A.contact i := by
  obtain ⟨u, v, _, _, huv, hp⟩ := A.contact_mem_G i
  have he : chordPoint O θ φ (u - v) = A.contact i := by
    rw [chordPoint_eq_affine, h.tips, h.tips, show (1 + (u - v)) / 2 = u by linarith,
      show (1 - (u - v)) / 2 = v by linarith]
    exact hp
  rw [← he]
  rcases h.gate with ⟨_, hs⟩ | ⟨hθ, _, _⟩
  · have hy : y (chordPoint O θ φ (u - v)) = 0 := by rw [he, A.axis]
    rw [hs.axis_iff.mp hy]
    rfl
  · rcases hθ with rfl | rfl <;> simp [visit, chordPoint, halfWidth]

theorem price_eq (R : ODERootData) (e : ℝ) : gatePrice R O θ φ e = levelPrice R A i e := by
  rw [gatePrice, h.width_eq, h.param_eq]
  rfl

theorem reversed_price_eq (R : ODERootData) (e : ℝ) :
    gatePrice R (reversed O) (π - θ) φ e = levelPrice R A i (-e) := by
  rw [gatePrice_reversed, h.price_eq]

end GateAt

namespace GateAt

variable (h : GateAt A j.castSucc.succ O θ φ)
include h

theorem proper_angle : θ ∈ Ioo 0 π := by
  rcases h.gate with ⟨ha, _⟩ | ⟨ha, _, _⟩
  · exact ha
  · have hg := A.g_pos j
    rw [h.g_eq] at hg
    rcases ha with rfl | rfl <;> simp [halfWidth] at hg

theorem normal_eq : A.normal j.castSucc.succ = !₂[cos φ, sin φ] := by
  obtain ⟨hy, hx⟩ := tip_differences O θ φ
  rw [h.tips, h.tips, ← h.g_eq] at hy hx
  simp only [DiskChain.normal, hy, hx]
  apply PiLp.ext
  rw [Fin.forall_fin_two]
  constructor <;> simp [inv_mul_cancel_left₀ (A.g_pos j).ne']

theorem direction_eq (k : GateAt A j.castSucc.succ Q a ψ) : φ = ψ := by
  apply injOn_sin (abs_le.mp h.forward.le) (abs_le.mp k.forward.le)
  exact congrArg y (h.normal_eq.symm.trans k.normal_eq)

end GateAt

private theorem arcPos_abs_add_lt {p q : Pt} (hp : p ∈ O.circle) (hq : q ∈ O.circle)
    (hup : 0 < y p) (hlo : y q < 0) :
    |O.arcPos upper p| + |O.arcPos lower q| < π := by
  have hu := O.height_arcPoint upper (O.arcPos upper p)
  have hl := O.height_arcPoint lower (O.arcPos lower q)
  rw [O.arcPoint_arcPos upper hp] at hu
  rw [O.arcPoint_arcPos lower hq] at hl
  simp only [Side.height] at hu hl
  have huπ : |O.arcPos upper p| ≤ π := Complex.abs_arg_le_pi _
  have hlπ : |O.arcPos lower q| ≤ π := Complex.abs_arg_le_pi _
  by_contra! h
  have hc := cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr hlπ) huπ (by linarith only [h])
  rw [cos_abs, cos_pi_sub, cos_abs] at hc
  linarith only [hu, hl, hup, hlo, mul_le_mul_of_nonneg_left hc O.radius_pos.le]

theorem exists_gateAt (A : DiskChain n) (j : Fin n) (O : Disk)
    (hon : ∀ s, A.pos (.gate j s) ∈ O.circle) :
    ∃ θ φ, GateAt A j.castSucc.succ O θ φ := by
  let u := O.arcPos upper (A.pos (.gate j upper))
  let v := O.arcPos lower (A.pos (.gate j lower))
  let θ := (π + u + v) / 2
  let φ := (v - u) / 2
  have hsum : |u| + |v| < π :=
    arcPos_abs_add_lt (hon upper) (hon lower) (A.straddle j).1 (A.straddle j).2
  have hb : θ ∈ Ioo 0 π ∧ |φ| < π / 2 := by
    rw [mem_Ioo, abs_lt]
    dsimp only [θ, φ]
    constructor <;> constructor <;>
      linarith only [hsum, le_abs_self u, neg_le_abs u, le_abs_self v, neg_le_abs v]
  have ht (s : Side) : tip O θ φ s = A.pos (tag j.castSucc.succ s) := by
    have he : tipAngle θ φ s = O.arcPos s (A.pos (.gate j s)) := by
      cases s <;> simp only [tipAngle, θ, φ, u, v] <;> ring
    rw [tip_eq_arcPoint, he, O.arcPoint_arcPos s (hon s), tag_gate]
  refine ⟨θ, φ, .proper hb.1 ?_, hb.2, ht⟩
  simpa only [Straddles, ht, tag_gate] using A.straddle j

theorem exists_adjacent_gates (A : DiskChain n) (j : Fin n) :
    ∃ b a φ, GateAt A j.castSucc.succ (A.disk j.castSucc) b φ ∧
      GateAt A j.castSucc.succ (A.disk j.succ) a φ := by
  obtain ⟨b, ψ, hl⟩ := exists_gateAt A j (A.disk j.castSucc) fun s => (A.gate_on j s).1
  obtain ⟨a, φ, hr⟩ := exists_gateAt A j (A.disk j.succ) fun s => (A.gate_on j s).2
  rw [hl.direction_eq hr] at hl
  exact ⟨b, a, φ, hl, hr⟩

def levelSign (A : DiskChain n) (i : Fin (n + 2)) : ℝ := A.d i / (2 * A.h i)

theorem abs_levelSign (hs : A.IsSigned) (j : Fin n) : |levelSign A j.castSucc.succ| = 1 := by
  rw [levelSign, DiskChain.h, mul_div_cancel₀ _ two_ne_zero, abs_div, hs.2 j,
    abs_of_pos (A.g_pos j), div_self (A.g_pos j).ne']

theorem GateAt.peak_price_sum {R : ODERootData} (C : UpperNumericCertificate R)
    (hl : GateAt A j.castSucc.succ O b ψ) (hr : GateAt A j.castSucc.succ Q a φ)
    (he : |e| = 1) :
    gatePrice R (reversed O) (π - b) ψ e + gatePrice R Q a φ e <
      -A.h j.castSucc.succ / 2000 := by
  rw [hl.reversed_price_eq, ← hr.price_eq, add_comm, ← hr.width_eq]
  exact gatePrice_opposite_sum C hr.gate hr.proper_angle he

end DelaunayStretch.SignedCircleCosts
