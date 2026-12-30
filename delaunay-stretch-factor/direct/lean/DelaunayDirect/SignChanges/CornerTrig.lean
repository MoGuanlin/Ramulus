import DelaunayDirect.SignChanges.ProfileRounding

namespace DelaunayDirect.SignChanges.Corner

open Real Set ExitInterval TrigPoint

structure Band where
  l : ℤ
  h : ℤ

namespace Band

def one : Band := ⟨2 ^ 44, 2 ^ 44⟩
def error : Band := ⟨-1, 1⟩
def rad : Band := ⟨-(2 ^ 36), 2 ^ 36⟩
def add (a b : Band) : Band := ⟨a.l + b.l, a.h + b.h⟩
def sub (a b : Band) : Band := ⟨a.l - b.h, a.h - b.l⟩
def neg (a : Band) : Band := ⟨-a.h, -a.l⟩
def divide (a : Band) (n : ℕ) : Band := ⟨a.l / n, -(-a.h / n)⟩
def mul (a b : Band) : Band :=
  let x := a.l * b.l
  let y := a.l * b.h
  let z := a.h * b.l
  let w := a.h * b.h
  divide ⟨min (min x y) (min z w), max (max x y) (max z w)⟩ (2 ^ 44)

def update (m a : Band) (n : ℕ) := one.add ((a.mul m).divide n)

def loop (m : Band) : ℕ → Band × Band → Band × Band
  | 0, p => p
  | j + 1, p =>
    let k := 2 * (j + 1)
    loop m j (update m p.1 (k * (k + 1)), update m p.2 (k * (k - 1)))

def small (x : Band) (n : ℕ) : Band × Band :=
  let p := loop (x.mul x).neg n (one, one)
  ((x.mul p.1).add error, p.2.add error)

def double (p : Band × Band) : Band × Band :=
  ((p.1.add p.1).mul p.2, (p.2.mul p.2).sub (p.1.mul p.1))

def center (j : ℤ) : Band × Band :=
  let x := j * 2 ^ 33
  let p := double (double (double (double (small ⟨x, x⟩ 9))))
  let q := small rad 3
  ((p.1.mul q.2).add (p.2.mul q.1), (p.2.mul q.2).sub (p.1.mul q.1))

def lookup (j : ℤ) : Band × Band := ((center j).1.add rad, (center j).2.add rad)

noncomputable section

def box (a : Band) := raw a.l a.h
def Bounds (a : Band) (I : ExitInterval) := I.lo ∈ a.box.carrier ∧ I.hi ∈ a.box.carrier
def Both (p : Band × Band) (s : SinCos) := p.1.Bounds s.s ∧ p.2.Bounds s.c

variable {a b : Band} {I J : ExitInterval} {p : Band × Band} {s : SinCos}

theorem Bounds.add (h : a.Bounds I) (k : b.Bounds J) : (a.add b).Bounds (I.add J) := by
  simp only [Bounds, box, Band.add, ← add_raw]
  exact ⟨mem_add h.1 k.1, mem_add h.2 k.2⟩

theorem Bounds.sub (h : a.Bounds I) (k : b.Bounds J) : (a.sub b).Bounds (I.sub J) := by
  simp only [Bounds, box, Band.sub, ← sub_raw]
  exact ⟨mem_sub h.1 k.2, mem_sub h.2 k.1⟩

theorem Bounds.neg (h : a.Bounds I) : a.neg.Bounds I.neg := by
  simp only [Bounds, box, Band.neg, raw, grid_neg]
  exact ⟨mem_neg h.2, mem_neg h.1⟩

private theorem rounded {x : ℝ} (hx : x ∈ I.carrier) :
    down x ∈ I.outward.carrier ∧ -down (-x) ∈ I.outward.carrier :=
  ⟨⟨down_mono hx.1, (down_le _).trans ((outward_covers _).subset hx).2⟩,
   ⟨((outward_covers _).subset hx).1.trans (le_neg.mpr (down_le _)),
    neg_le_neg (down_mono (neg_le_neg hx.2))⟩⟩

theorem Bounds.divide (h : a.Bounds I) {n : ℕ} (hn : 0 < n) :
    (a.divide n).Bounds (I.divNat n) := by
  have hd : (a.divide n).box = a.box.divNat n := (divNat_raw _ _ hn).symm
  rw [Bounds, hd]
  have hp := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have aux {x : ℝ} (hx : x ∈ a.box.carrier) :
      x / n ∈ (⟨a.box.lo / n, a.box.hi / n⟩ : ExitInterval).carrier :=
    ⟨div_le_div_of_nonneg_right hx.1 hp, div_le_div_of_nonneg_right hx.2 hp⟩
  exact ⟨(rounded (aux h.1)).1, (rounded (aux h.2)).2⟩

theorem box_mul (a b : Band) : (a.mul b).box = a.box.roundedMul b.box := by
  have hm : Monotone (fun x : ℝ => x / 2 ^ 44) := fun _ _ h =>
    div_le_div_of_nonneg_right h (by positivity)
  have eq (x y : ℤ) : grid (x * y) / 2 ^ 44 = grid x * grid y := by
    simp only [grid, Int.cast_mul]; ring
  simp only [mul, box, divide, ← divNat_raw _ _ (show 0 < 2 ^ 44 by decide)]
  simp only [divNat, raw, Nat.cast_pow, Nat.cast_ofNat, ProfileSearch.grid_strictMono.monotone.map_min,
    ProfileSearch.grid_strictMono.monotone.map_max, hm.map_min, hm.map_max, eq]
  rfl

theorem Bounds.mul (h : a.Bounds I) (k : b.Bounds J) : (a.mul b).Bounds (I.roundedMul J) := by
  rw [Bounds, box_mul]
  have hl := mem_mul h.1 k.1
  have hr := mem_mul h.1 k.2
  have sl := mem_mul h.2 k.1
  have sr := mem_mul h.2 k.2
  have mi {x y : ℝ} (hx : x ∈ (a.box.mul b.box).carrier) (hy : y ∈ (a.box.mul b.box).carrier) :
      min x y ∈ (a.box.mul b.box).carrier := ⟨le_min hx.1 hy.1, (min_le_left _ _).trans hx.2⟩
  have ma {x y : ℝ} (hx : x ∈ (a.box.mul b.box).carrier) (hy : y ∈ (a.box.mul b.box).carrier) :
      max x y ∈ (a.box.mul b.box).carrier := ⟨hx.1.trans (le_max_left _ _), max_le hx.2 hy.2⟩
  exact ⟨(rounded (mi (mi hl hr) (mi sl sr))).1, (rounded (ma (ma hl hr) (ma sl sr))).2⟩

theorem Bounds.square (h : a.Bounds I) : (a.mul a).Bounds I.square := by
  rw [Bounds, box_mul]
  have sqr {x : ℝ} (hx : x ∈ a.box.carrier) : x ^ 2 ∈ (a.box.mul a.box).carrier :=
    by rw [sq]; exact mem_mul hx hx
  have lo : I.absI.lo ^ 2 ∈ (a.box.mul a.box).carrier := by
    simp only [absI]
    rcases max_choice (max 0 I.lo) (-I.hi) with e | e
    · rw [e]
      rcases max_choice 0 I.lo with he | he
      · have hz : (0 : ℝ) ∈ a.box.carrier := ⟨h.1.1.trans ((le_max_right _ _).trans he.le),
          (neg_nonpos.mp ((le_max_right _ _).trans (e.le.trans he.le))).trans h.2.2⟩
        rw [he]; exact sqr hz
      · rw [he]; exact sqr h.1
    · rw [e, neg_sq]; exact sqr h.2
  have hi : I.absI.hi ^ 2 ∈ (a.box.mul a.box).carrier := by
    simp only [absI, mag]
    rcases max_choice (-I.lo) I.hi with e | e
    · rw [e, neg_sq]; exact sqr h.1
    · rw [e]; exact sqr h.2
  exact ⟨(rounded lo).1, (rounded hi).2⟩

theorem one_bounds : one.Bounds (point 1) := by
  norm_num [Bounds, one, box, carrier, raw, grid, point]

theorem Bounds.update (h : a.Bounds I) (k : b.Bounds J) {n : ℕ} (hn : 0 < n) :
    (Band.update a b n).Bounds (SmallSC.update I J n) :=
  one_bounds.add ((k.mul h).divide hn)

theorem loop_bounds (h : a.Bounds I) (k : Both p s) (n : ℕ) :
    Both (loop a n p) (SmallSC.loop I n s) := by
  induction n generalizing p s with
  | zero => exact k
  | succ n ih =>
    rw [loop, SmallSC.loop]
    exact ih ⟨h.update k.1 (by positivity), h.update k.2 (by apply Nat.mul_pos <;> omega)⟩

theorem Bounds.small (h : a.Bounds I) (n : ℕ) : Both (a.small n) (smallsc I n) := by
  have he : error.Bounds (sym (grid 1)) := by norm_num [Bounds, error, sym, box, carrier, raw, grid]
  have k := loop_bounds h.square.neg (p := (one, one)) (s := ⟨point 1, point 1⟩)
    ⟨one_bounds, one_bounds⟩ n
  exact ⟨(h.mul k.1).add he, k.2.add he⟩

theorem Both.double (h : Both p s) : Both (Band.double p) s.double :=
  ⟨(h.1.add h.1).mul h.2, h.2.square.sub h.1.square⟩

theorem center_bounds {m : ℤ} (hm : 0 ≤ m) :
    Both (center (index m)) (scpt smallsc m) := by
  let x := index m * 2 ^ 33
  have ht : Bounds ⟨x, x⟩ (tableInput (index m)) := by
    rw [tableInput_eq, show (index m : ℝ) / 2048 = grid x by
      simp only [x, grid, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]; ring]
    exact ⟨mem_point _, mem_point _⟩
  obtain ⟨hl, hu⟩ := residual_bounds m
  have hr : grid (residual m) ∈ rad.box.carrier :=
    ⟨ProfileSearch.grid_strictMono.monotone hl, ProfileSearch.grid_strictMono.monotone hu.le⟩
  have h := (ht.small 9).double.double.double.double
  have k := (show rad.Bounds (point (grid (residual m))) from ⟨hr, hr⟩).small 3
  simp only [scpt, abs_of_nonneg hm, hm.not_gt, ↓reduceIte]
  exact ⟨(h.1.mul k.2).add (h.2.mul k.1), (h.2.mul k.2).sub (h.1.mul k.1)⟩

private theorem correction {r x : ℝ} (hr : r ∈ Icc (0 : ℝ) (1 / 256))
    (hx : x ∈ (I.inter (sym 1)).carrier) :
    rad.Bounds ((I.inter (sym 1)).roundedMul (sym r)) := by
  have ho := hx.1.trans hx.2
  have hl : -1 ≤ (I.inter (sym 1)).lo := le_max_right _ _
  have hh : (I.inter (sym 1)).hi ≤ 1 := min_le_right _ _
  have hi : (I.inter (sym 1)).AbsBound 1 :=
    ⟨abs_le.mpr ⟨hl, ho.trans hh⟩, abs_le.mpr ⟨hl.trans ho, hh⟩⟩
  have hs : (sym r).AbsBound (1 / 256) := by
    simp only [AbsBound, sym, abs_neg, abs_of_nonneg hr.1, hr.2, and_self]
  have he : rad.box = sym (1 * (1 / 256)) := by norm_num [rad, box, raw, grid, sym]
  rw [Bounds, he]
  have h := hi.product hs (by norm_num [down, grid])
  exact ⟨abs_le.mp h.1, abs_le.mp h.2⟩

theorem covers {j : ℤ} (hg : I.OnGrid) (ho : I.lo ≤ I.hi)
    (hm : units I.mid ∈ Icc 0 (8 * 2 ^ 44)) (hj : index (units I.mid) = j)
    (hu : I.hi - I.mid ≤ 1 / 256) :
    (lookup j).1.box.Covers I.sn ∧ (lookup j).2.box.Covers I.cs := by
  have k := center_bounds hm.1
  rw [hj] at k
  have sub {a : Band} {D : ExitInterval} (hd : a.Bounds D) : a.box.Covers D := ⟨hd.1.1, hd.2.2⟩
  simp only [sn, cs, trig, sc]
  split
  · have hz : rad.Bounds (point 0) := by norm_num [Bounds, rad, box, carrier, raw, grid, point]
    have h (X : ExitInterval) : X.add (point 0) = X := by simp [ExitInterval.add, point]
    simpa only [h, lookup] using And.intro (sub (k.1.add hz)) (sub (k.2.add hz))
  · have hp := mem_scpt ((abs_of_nonneg hm.1).le.trans hm.2)
    rw [hg.mid_eq] at hp
    have hr : I.hi - I.mid ∈ Icc (0 : ℝ) (1 / 256) :=
      ⟨sub_nonneg.mpr (mid_spec ho).1.2, hu⟩
    have hw := hp.widenClip (x := I.mid) (r := I.hi - I.mid) (by rw [sub_self, abs_zero]; exact hr.1)
    have clip {a : Band} {D : ExitInterval} (hd : a.Bounds D) : a.box.Covers (D.inter (sym 1)) :=
      ⟨hd.1.1.trans (le_max_left _ _), (min_le_left _ _).trans hd.2.2⟩
    exact ⟨clip (k.1.add (correction hr hw.2)), clip (k.2.add (correction hr hw.1))⟩

end

end Band

end DelaunayDirect.SignChanges.Corner
