import DelaunayDirect.SignChanges.CornerGrid
import DelaunayDirect.SignChanges.InverseRun

namespace DelaunayDirect.SignChanges.Corner

open ExitInterval ProfileGrid InverseRun

deriving instance DecidableEq for Band

namespace Band

def den (a : Band) := one.add a.trig.2

def passes (q e i : Band) : ℕ → Band
  | 0 => i
  | n + 1 =>
    let a := passes q e i n
    let z := pt a.mid
    let u := ((q.sub z).sub z.trig.1).add e
    a.cut (z.add (u.divPos a.den))

def valid (q e i : Band) : ℕ → Bool
  | 0 => true
  | n + 1 => valid q e i n && (passes q e i n).den.divisor

def start : Band := ⟨0, 14631618052679⟩
def lower : Band := ⟨14631618052676, 14631618052679⟩
def upper : Band := ⟨40635864385043, 40635864385048⟩
def angle : Band := ⟨40634105166438, 40635864385048⟩

def centerBox (a : Band) : Band :=
  ⟨min upper.l (max lower.l a.mid), min upper.h (max lower.h a.mid)⟩
def q (a : Band) := (centerBox a).sub (centerBox a).trig.1
def d (a : Band) := (pt 0).join (a.sub (centerBox a))
def restartBox (a : Band) := ((passes a.q (pt 0) start 6).add a.d).cut start
def e (a : Band) := a.d.mul (a.join (centerBox a)).omc
def result (a : Band) := passes a.q a.e a.restartBox 2
def checked (a : Band) := valid a.q (pt 0) start 6 && valid a.q a.e a.restartBox 2

def sine (a : Band) := a.trig.1.cut ⟨13002123166183, 2 ^ 44⟩
def j (a b : Band) := ((one.sub a.trig.2).divPos b.den).cut ⟨0, 2 ^ 44⟩
def jp (a b : Band) := (a.sine.add (b.trig.1.mul (j a b).square)).divPos b.den

theorem box_sn (a : Band) : a.trig.1.box = a.box.sn := congrArg SinCos.s (pair_trig a)

theorem box_cs (a : Band) : a.trig.2.box = a.box.cs := congrArg SinCos.c (pair_trig a)

theorem box_den (a : Band) : a.den.box = (point 1).add a.box.cs := by
  rw [den, box_add, box_one, box_cs]

theorem box_passes (Q E I : Band) (n : ℕ) (h : valid Q E I n = true) :
    (passes Q E I n).box = InverseRun.loop Q.box E.box I.box n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [valid, Bool.and_eq_true] at h
    rw [passes, loop_succ]
    dsimp only
    rw [box_cut, box_add, box_divPos _ h.2, box_den, box_add, box_sub, box_sub, box_sn,
      box_mid, ih h.1]

theorem box_lower : lower.box = tBox := tBox_raw.symm
theorem box_upper : upper.box = fBox := fBox_raw.symm
theorem box_angle : angle.box = cA := cA_raw.symm

theorem box_zero : (pt 0).box = point 0 := by norm_num [box_pt, grid]

theorem box_start : start.box = initial := by
  rw [initial, tBox_raw]
  norm_num [start, box, hull, point, raw, grid]

theorem box_center (a : Band) : a.centerBox.box = testYBox a.box := by
  rw [testYBox, ← box_lower, ← box_upper, show a.box.mid = grid a.mid from mid_raw _ _]
  simp only [box, centerBox, raw, clamp, ProfileSearch.grid_strictMono.monotone.map_max,
    ProfileSearch.grid_strictMono.monotone.map_min]

theorem box_q (a : Band) : a.q.box = rhs a.box := by
  rw [q, box_sub, box_sn, box_center]; rfl

theorem box_d (a : Band) : a.d.box = displacement a.box := by
  rw [d, box_join, box_zero, box_sub, box_center]; rfl

theorem box_e (a : Band) : a.e.box = correction a.box := by
  rw [e, box_mul, box_d, box_omc, box_join, box_center]; rfl

theorem box_result {a : Band} (h : a.checked = true) : a.result.box = fFor a.box := by
  rw [checked, Bool.and_eq_true] at h
  rw [result, box_passes _ _ _ _ h.2, restartBox, box_cut, box_add, box_passes _ _ _ _ h.1,
    box_zero, box_start, box_d, box_e, box_q]
  rfl

theorem box_sine (a : Band) : a.sine.box = physicalS a.box := by
  have ha : box ⟨13002123166183, 2 ^ 44⟩ = aBox.hull (point 1) := by
    rw [aBox_raw]
    norm_num [box, raw, grid, hull, point]
  rw [sine, box_cut, box_sn, ha]; rfl

theorem box_j (a : Band) {b : Band} (h : b.den.divisor = true) (J₀ : ExitInterval) :
    (j a b).box = (exitRanges a.box b.box J₀).j := by
  have he : box ⟨0, 2 ^ 44⟩ = (point 0).hull (point 1) := by
    norm_num [box, raw, grid, hull, point]
  rw [j, box_cut, box_divPos _ h, box_sub, box_one, box_cs, box_den, he]; rfl

theorem box_jp (a : Band) {b : Band} (h : b.den.divisor = true) (J₀ : ExitInterval) :
    (jp a b).box = State.jp (exitRanges a.box b.box J₀) := by
  rw [jp, box_divPos _ h, box_add, box_sine, box_mul, box_sn, box_square, box_j _ h J₀, box_den]
  rfl

end Band

open Band

theorem fFor_cA_raw : fFor cA = raw 14629858853402 14631618052679 := by
  have h : angle.checked = true ∧ angle.result = ⟨14629858853402, 14631618052679⟩ := by
    decide +kernel
  rw [← box_angle, ← box_result h.1, h.2]; rfl

theorem fFor_tBox_raw : fFor tBox = raw 814893134798 814893134904 := by
  have h : lower.checked = true ∧ lower.result = ⟨814893134798, 814893134904⟩ := by
    decide +kernel
  rw [← box_lower, ← box_result h.1, h.2]; rfl

theorem j_and_jp_raw (J₀ : ExitInterval) :
    (exitRanges cA (fFor cA) J₀).j = raw 17590632289071 17592186044416 ∧
    State.jp (exitRanges cA (fFor cA) J₀) = raw 15535032137695 15538506530276 := by
  let b : Band := ⟨14629858853402, 14631618052679⟩
  have h : b.den.divisor = true ∧ j angle b = ⟨17590632289071, 17592186044416⟩ ∧
      jp angle b = ⟨15535032137695, 15538506530276⟩ := by
    unfold b
    decide +kernel
  rw [fFor_cA_raw, ← box_angle]
  exact ⟨(box_j angle h.1 J₀).symm.trans (congrArg Band.box h.2.1),
    (box_jp angle h.1 J₀).symm.trans (congrArg Band.box h.2.2)⟩

theorem jp_raw (J₀ : ExitInterval) :
    State.jp (exitRanges cA (fFor cA) J₀) = raw 15535032137695 15538506530276 :=
  (j_and_jp_raw J₀).2

theorem jp_checked : CornerJ (State.jp (exitRanges cA (fFor cA) (fFor tBox))).hi := by
  rw [jp_iff, jp_raw, raw, units_grid]
  decide

theorem checks_fFor (state : HCheck (exitRanges cA (fFor cA) (fFor tBox)) (gj cy .middle))
    (margins : ∀ i : Fin 32, CornerMarginTest
      (units (margin (box.face .middle (fFor cA) (fFor tBox) (slice i))).lo)) :
    Checks (fFor cA) (fFor tBox) := ⟨jp_checked, state, margins⟩

end DelaunayDirect.SignChanges.Corner
