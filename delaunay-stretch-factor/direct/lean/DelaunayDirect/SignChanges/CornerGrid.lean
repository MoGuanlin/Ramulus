import DelaunayDirect.SignChanges.CornerSlices

namespace DelaunayDirect.SignChanges.Corner.Band

open ExitInterval TrigPoint

def pt (z : ℤ) : Band := ⟨z, z⟩
def join (a b : Band) : Band := ⟨min a.l b.l, max a.h b.h⟩
def cut (a b : Band) : Band := ⟨max a.l b.l, min a.h b.h⟩
def mid (a : Band) := a.l + (a.h - a.l) / 2

def square (a : Band) : Band :=
  let l := max (max 0 a.l) (-a.h)
  let h := max (-a.l) a.h
  divide ⟨l * l, h * h⟩ (2 ^ 44)

def divisor (b : Band) : Bool := decide (0 < b.l ∧ b.l ≤ b.h)

def divPos (a b : Band) : Band :=
  ⟨a.l * 2 ^ 44 / (if 0 ≤ a.l then b.h else b.l),
    -(-(a.h * 2 ^ 44) / (if a.h ≤ 0 then b.h else b.l))⟩

def taylor (x : Band) (n : ℕ) : Band × Band :=
  let p := loop x.square.neg n (one, one)
  ((x.mul p.1).add error, p.2.add error)

def twiceAngle (p : Band × Band) : Band × Band :=
  ((p.1.add p.1).mul p.2, p.2.square.sub p.1.square)

def atPoint (m : ℤ) : Band × Band :=
  let j := (|m| + 2 ^ 36) / 2 ^ 37
  let t := taylor (pt (j * 2 ^ 33)) 9
  let p := twiceAngle (twiceAngle (twiceAngle (twiceAngle t)))
  let q := taylor (pt (|m| - j * 2 ^ 37)) 3
  let s := (p.1.mul q.2).add (p.2.mul q.1)
  (if m < 0 then s.neg else s, (p.2.mul q.2).sub (p.1.mul q.1))

def trig (a : Band) : Band × Band :=
  let p := atPoint a.mid
  if a.l = a.h then p else
    let r : Band := ⟨-(a.h - a.mid), a.h - a.mid⟩
    let ball : Band := ⟨-(2 ^ 44), 2 ^ 44⟩
    let shift (v : Band) := ((v.add r).cut ball).mul r
    ((p.1.add (shift p.2)).cut ball, (p.2.add (shift p.1)).cut ball)

def omc (a : Band) :=
  let s := (a.divide 2).trig.1.square
  s.add s

noncomputable section

def pair (p : Band × Band) : SinCos := ⟨p.1.box, p.2.box⟩

theorem box_pt (z : ℤ) : (pt z).box = point (grid z) := rfl

theorem box_one : one.box = point 1 := by norm_num [one, box, raw, point, grid]

theorem box_add (a b : Band) : (a.add b).box = a.box.add b.box := (add_raw _ _ _ _).symm

theorem box_sub (a b : Band) : (a.sub b).box = a.box.sub b.box := (sub_raw _ _ _ _).symm

theorem box_neg (a : Band) : a.neg.box = a.box.neg := by
  simp only [box, neg, raw, grid_neg, ExitInterval.neg]

theorem box_cut (a b : Band) : (a.cut b).box = a.box.inter b.box := by
  simp only [box, cut, raw, inter, ProfileSearch.grid_strictMono.monotone.map_max,
    ProfileSearch.grid_strictMono.monotone.map_min]

theorem box_join (a b : Band) : (a.join b).box = a.box.hull b.box := by
  simp only [box, join, raw, hull, ProfileSearch.grid_strictMono.monotone.map_max,
    ProfileSearch.grid_strictMono.monotone.map_min]

theorem box_mid (a : Band) : (pt a.mid).box = point a.box.mid := by
  rw [box_pt, box, mid_raw]; rfl

theorem box_divPos (a : Band) {b : Band} (h : b.divisor = true) :
    (a.divPos b).box = a.box.roundedDivPos b.box := by
  obtain ⟨hl, hu⟩ := of_decide_eq_true h
  exact (roundedDivPos_raw a.l a.h hl hu).symm

theorem box_square (a : Band) : a.square.box = a.box.square := by
  have eq (x : ℤ) : grid (x * x) / 2 ^ 44 = grid x ^ 2 := by
    simp only [grid, Int.cast_mul]; ring
  simp only [square, divide, box, ← divNat_raw _ _ (show 0 < 2 ^ 44 by decide)]
  simp only [divNat, Nat.cast_pow, Nat.cast_ofNat, raw, eq, grid_neg, ExitInterval.square,
    ProfileSearch.grid_strictMono.monotone.map_max, show grid 0 = 0 by norm_num [grid],
    absI, mag]

theorem box_update (a b : Band) {n : ℕ} (hn : 0 < n) :
    (update a b n).box = SmallSC.update a.box b.box n := by
  have hd (x : Band) : (x.divide n).box = x.box.divNat n := (divNat_raw _ _ hn).symm
  rw [update, box_add, box_one, hd, box_mul]; rfl

theorem pair_loop (a : Band) (n : ℕ) (p : Band × Band) :
    pair (loop a n p) = SmallSC.loop a.box n (pair p) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [loop, SmallSC.loop, ih]
    dsimp only [pair]
    rw [box_update _ _ (by positivity), box_update _ _ (by apply Nat.mul_pos <;> omega)]

theorem pair_taylor (a : Band) (n : ℕ) : pair (taylor a n) = smallsc a.box n := by
  have he : error.box = sym (grid 1) := by rw [error, box, raw, grid_neg]; rfl
  have hp := pair_loop a.square.neg n (one, one)
  simp only [pair, box_one, box_neg, box_square] at hp
  simp only [taylor, pair, box_add, box_mul, he, smallsc, SmallSC.polynomials, ← hp, widen]

theorem pair_twiceAngle (p : Band × Band) : pair (twiceAngle p) = (pair p).double := by
  simp only [twiceAngle, pair, box_mul, box_add, box_sub, box_square, SinCos.double]

theorem pair_atPoint (m : ℤ) : pair (atPoint m) = scpt smallsc m := by
  let j := index |m|
  have ht : (pt (j * 2 ^ 33)).box = tableInput j := by
    rw [tableInput_eq, box_pt]
    simp only [grid, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]; ring_nf
  have hp (p q : Band × Band) :
      pair (if m < 0 then ((p.1.mul q.2).add (p.2.mul q.1)).neg
        else (p.1.mul q.2).add (p.2.mul q.1), (p.2.mul q.2).sub (p.1.mul q.1)) =
      if m < 0 then ((pair p).add (pair q)).reflect else (pair p).add (pair q) := by
    split <;> simp only [pair, box_neg, box_add, box_sub, box_mul, SinCos.add, SinCos.reflect]
  unfold atPoint
  dsimp only
  rw [hp]
  simp only [pair_twiceAngle, pair_taylor, show (|m| + 2 ^ 36) / 2 ^ 37 = j by rfl,
    ht, box_pt]
  rfl

theorem pair_trig (a : Band) : pair a.trig = a.box.trig := by
  have hm : units a.box.mid = a.mid := by rw [box, mid_raw, units_grid]; rfl
  have ho : a.box.lo = a.box.hi ↔ a.l = a.h := ProfileSearch.grid_strictMono.injective.eq_iff
  have hr : box ⟨-(a.h - a.mid), a.h - a.mid⟩ = sym (a.box.hi - a.box.mid) := by
    rw [box, raw, grid_neg, grid_sub, box, mid_raw]; rfl
  have hb : box ⟨-(2 ^ 44), 2 ^ 44⟩ = sym 1 := by norm_num [box, raw, grid, sym]
  simp only [trig, ExitInterval.trig, sc, hm, ho, ← pair_atPoint]
  split
  · rfl
  · simp only [pair, box_cut, box_add, box_mul, hr, hb, SinCos.centered,
      SinCos.widenClip, widen]

theorem box_omc (a : Band) : a.omc.box = ProfileGrid.State.omega a.box := by
  have hh : (a.divide 2).box = a.box.half := (half_raw _ _).symm
  have hs := congrArg SinCos.s (pair_trig (a.divide 2))
  change (a.divide 2).trig.1.box = _ at hs
  rw [omc, box_add, box_square, hs, hh]; rfl

end

end DelaunayDirect.SignChanges.Corner.Band
