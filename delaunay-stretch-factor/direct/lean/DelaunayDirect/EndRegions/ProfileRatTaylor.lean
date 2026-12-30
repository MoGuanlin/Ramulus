import DelaunayDirect.EndRegions.ProfileRatObjective
import DelaunayDirect.EndRegions.ProfileRatRow
import DelaunayDirect.EndRegions.ProfileRatTrig

noncomputable section
namespace DelaunayDirect.EndRegions.ProfileRatSeries

open Function ProfileRatInterval Real Set
open scoped Pointwise

variable {J W Q D : Set ℝ} {v p a b : ProfileRatSeries} {V P : ℕ → Set ℝ}
    {x y d co si : ProfileRatInterval} {bits k : ℕ}

lemma Encloses.append (hv : Encloses v V k) (hx : W ⊆ (x.real : Set ℝ)) :
    Encloses (update v (k + 1) x) (update V (k + 1) W) (k + 1) := by
  intro i hi
  rcases hi.eq_or_lt with rfl | h
  · rwa [update_self, update_self]
  rw [update_of_ne h.ne, update_of_ne h.ne]
  exact hv i (Nat.le_of_lt_succ h)

def state (bits : ℕ) (v a b p : ProfileRatSeries) (k : ℕ) : ProfileRatSeries :=
  update v (k + 1) (divOrder bits (objective bits v a b p k) k)

theorem Encloses.state (hv : Encloses v V k) (hp : Encloses p P k)
    (ha : Encloses a (profileSeriesA profileRef J) k)
    (hb : Encloses b (profileSeriesB profileRef J) k)
    (hl : 0 < (p 0).fst) (hu : (p 0).snd < 1) (bits : ℕ) :
    Encloses (ProfileRatSeries.state bits v a b p k) (profileTaylorState profileRef J V P k)
      (k + 1) :=
  hv.append (divOrder_subset (hv.objective ha hb hp hl hu bits k le_rfl) bits k)

def coord (bits : ℕ) (v a b p : ProfileRatSeries) (d : ProfileRatInterval) (k : ℕ) :
    ProfileRatSeries :=
  let stat := stationary bits v a b (pad p k)
  update p (k + 1) (roundedQuot bits (-(stat (k + 1))) d)

@[simp] lemma coord_zero (bits : ℕ) (v a b p : ProfileRatSeries) (d : ProfileRatInterval) (k : ℕ) :
    coord bits v a b p d k 0 = p 0 := by
  simp [coord]

theorem Encloses.coord (hv : Encloses v V (k + 1)) (hp : Encloses p P k)
    (ha : Encloses a (profileSeriesA profileRef J) (k + 1))
    (hb : Encloses b (profileSeriesB profileRef J) (k + 1))
    (hl : 0 < (p 0).fst) (hu : (p 0).snd < 1)
    (hd : D ⊆ (d.real : Set ℝ)) (hd₀ : 0 < d.fst) (bits : ℕ) :
    Encloses (ProfileRatSeries.coord bits v a b p d k)
      (profileTaylorCoord profileRef J D V P k) (k + 1) := by
  have hs := hv.stationary_padded ha hb hp hl hu bits (k + 1) le_rfl
  exact hp.append (roundedQuot_subset (neg_subset hs) hd hd₀ bits)

def initial (x : ProfileRatInterval) (i : ℕ) : ProfileRatInterval :=
  if i = 0 then x else 0

lemma initial_encloses (hx : W ⊆ (x.real : Set ℝ)) :
    Encloses (initial x) (fun i => if i = 0 then W else {0}) 0 := by
  intro i hi
  obtain rfl := Nat.eq_zero_of_le_zero hi
  exact hx

def taylor (bits : ℕ) (a b : ProfileRatSeries) (x y d : ProfileRatInterval) :
    ℕ → ProfileRatSeries × ProfileRatSeries
  | 0 => (state bits (initial x) a b (initial y) 0, initial y)
  | k + 1 =>
    let prev := taylor bits a b x y d k
    let p := coord bits prev.1 a b prev.2 d k
    (state bits prev.1 a b p (k + 1), p)

@[simp] lemma taylor_coord_zero (bits : ℕ) (a b : ProfileRatSeries)
    (x y d : ProfileRatInterval) (k : ℕ) :
    (taylor bits a b x y d k).2 0 = y := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [taylor, coord_zero, ih]

theorem taylor_encloses (ha : Encloses a (profileSeriesA profileRef J) k)
    (hb : Encloses b (profileSeriesB profileRef J) k)
    (hx : W ⊆ (x.real : Set ℝ)) (hy : Q ⊆ (y.real : Set ℝ))
    (hl : 0 < y.fst) (hu : y.snd < 1) (hd : D ⊆ (d.real : Set ℝ))
    (hd₀ : 0 < d.fst) (bits : ℕ) :
    let rat := taylor bits a b x y d k
    let out := profileTaylorRanges profileRef J W Q D k
    Encloses rat.1 out.1 (k + 1) ∧ Encloses rat.2 out.2 k := by
  induction k with
  | zero =>
    have hp := initial_encloses hy
    exact ⟨(initial_encloses hx).state hp ha hb hl hu bits, hp⟩
  | succ k ih =>
    obtain ⟨hv, hp⟩ := ih (ha.restrict (Nat.le_succ k)) (hb.restrict (Nat.le_succ k))
    have hp' := hv.coord hp ha hb (by rwa [taylor_coord_zero]) (by rwa [taylor_coord_zero])
      hd hd₀ bits
    exact ⟨hv.state hp' ha hb (by rwa [coord_zero, taylor_coord_zero])
      (by rwa [coord_zero, taylor_coord_zero]) bits, hp'⟩

def coefficients (bits : ℕ) (co si x y : ProfileRatInterval) : ProfileRatSeries :=
  let a := trigA bits co si
  let b := trigB bits co si
  (taylor bits a b x y (divisor bits x (b 0) y) 13).1

theorem Guard.call (h : Guard bits x (refProduct bits si) y)
    (hc : cos '' J ⊆ (co.real : Set ℝ)) (hs : sin '' J ⊆ (si.real : Set ℝ))
    (hx : W ⊆ (x.real : Set ℝ)) (hy : Q ⊆ (y.real : Set ℝ)) :
    Encloses (coefficients bits co si x y) (profileTaylorCall J W Q) 14 := by
  obtain ⟨ha, hb⟩ := trig hc hs bits 13
  have ht := h.test hx (hb 0 (Nat.zero_le _)) hy
  exact (taylor_encloses ha hb hx hy h.1 h.2.1 ht.deriv h.2.2 bits).1

end DelaunayDirect.EndRegions.ProfileRatSeries
