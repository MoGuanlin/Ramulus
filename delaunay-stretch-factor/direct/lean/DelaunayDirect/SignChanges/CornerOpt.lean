import DelaunayDirect.SignChanges.CornerJ

namespace DelaunayDirect.SignChanges.Corner.Band

open ExitInterval ProfileRoot ProfileSearch

def numerator (A B W X : Band) :=
  let r := X.square
  let z := one.sub r
  let first := ((A.mul r).add (W.mul z)).mul z.square
  let last := (((X.add X).add X).sub (B.add B)).sub (r.mul X)
  first.add (((r.add r).mul X).mul last)

theorem box_numerator (A B W X : Band) :
    (numerator A B W X).box = fpNumBox A.box B.box W.box X.box := by
  simp only [numerator, box_add, box_mul, box_square, box_sub, box_one, fpNumBox]

def signAt (a b w i : ℤ) : Verdict :=
  let y := numerator (pt a) (pt b) (pt w) (pt i)
  if 0 < y.l then .pos else if y.h < 0 then .neg else .unclear

theorem signAt_eq (a b w : ℤ) : signAt a b w = test (grid a) (grid b) (grid w) := by
  funext i
  have hp (x : ℤ) : 0 < grid x ↔ 0 < x := by simp [grid]
  have hn (x : ℤ) : grid x < 0 ↔ x < 0 := by
    rw [← show grid 0 = 0 by simp [grid], grid_strictMono.lt_iff_lt]
  simp only [test, fpTest, ← box_pt, ← box_numerator]
  simp only [box, raw, hp, hn, signAt]

def probes (t : ℤ → Verdict) (J : Bracket) : ℕ → ℤ → Option Bracket
  | 0, _ => none
  | n + 1, s =>
    if s < J.hi - J.lo then
      if Opposite t (J.clip s) then some (J.clip s) else probes t J n (s * 2)
    else some J

theorem probes_eq {t : ℤ → Verdict} {J K : Bracket} {n : ℕ} {s : ℤ}
    (hs : 0 < s) (h : probes t J n s = some K) : probe t J s hs = K := by
  induction n generalizing s with
  | zero => cases h
  | succ n ih =>
    rw [probes] at h
    rw [probe]
    split_ifs at h ⊢ <;> first | exact Option.some.inj h | exact ih (by omega) h

def search (t : ℤ → Verdict) : ℕ → Bracket → Option Bracket
  | 0, _ => none
  | n + 1, J =>
    if 1 < J.hi - J.lo then
      match t J.mid with
      | .pos => search t n ⟨J.mid, J.hi⟩
      | .neg => search t n ⟨J.lo, J.mid⟩
      | .unclear => probes t J 45 2
    else some J

theorem search_eq {t : ℤ → Verdict} {n : ℕ} {J K : Bracket}
    (h : search t n J = some K) : bisect t J = K := by
  induction n generalizing J with
  | zero => cases h
  | succ n ih =>
    rw [search] at h
    rw [bisect]
    by_cases hw : 1 < J.hi - J.lo
    · rw [ite_eq_left hw] at h
      rw [dite_eq_left hw]
      cases he : t J.mid <;> rw [he] at h
      · exact ih h
      · exact ih h
      · exact probes_eq (by decide) h
    · rw [dite_eq_right hw]
      exact Option.some.inj ((ite_eq_right hw).symm.trans h)

def optimize (A B W : Band) : Option Band :=
  let l := signAt A.l B.h W.l
  let u := signAt A.h B.l W.h
  if Opposite l initial ∧ Opposite u initial then
    match search l 45 initial, search u 45 initial with
    | some i, some j => some ⟨i.lo, j.hi⟩
    | _, _ => none
  else none

theorem optimize_eq {A B W X : Band} (h : optimize A B W = some X) :
    ProfileSearch.Checks A.box B.box W.box ∧ opt A.box B.box W.box = X.box := by
  simp only [optimize, signAt_eq] at h
  split at h
  next hs =>
    refine ⟨⟨initial_iff.mp hs.1, initial_iff.mp hs.2⟩, ?_⟩
    split at h
    next i j hi hj =>
      obtain rfl := Option.some.inj h
      simp only [opt, box, raw, bound, search_eq hi, search_eq hj]
    next => cases h
  next => cases h

end DelaunayDirect.SignChanges.Corner.Band
