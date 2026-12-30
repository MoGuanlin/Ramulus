import DelaunayDirect.EndRegions.ProfileRatSeries

noncomputable section
namespace DelaunayDirect.EndRegions.ProfileRatSeries

open NonemptyInterval ProfileRatInterval Set
open scoped Pointwise

variable {v a b p : ProfileRatSeries} {V A B P : ℕ → Set ℝ} {k n : ℕ}

theorem denominators (hl : 0 < (p 0).fst) (hu : (p 0).snd < 1) :
    let q := mul p p
    let d := constant 1 - q
    0 < (p 0).fst ∧ 0 < (q 0).fst ∧ 0 < (d 0).fst ∧ 0 < (mul d d 0).fst := by
  intro q d
  have square {s : ProfileRatSeries} (h : 0 < (s 0).fst) : 0 < (mul s s 0).fst := by
    have hs : 0 < (s 0).real.fst := Rat.cast_pos.mpr h
    have hm := ProfileInterval.mul_fst_pos hs hs
    rw [← real_mul, ← mul_zero] at hm
    exact Rat.cast_pos.mp hm
  have hp : (p 0).real.snd < 1 := by
    change ((p 0).snd : ℝ) < 1
    exact_mod_cast hu
  have hd : 0 < (d 0).fst := by
    have he : (d 0).real = 1 - ProfileInterval.mul (p 0).real (p 0).real := by
      change ((1 : ProfileRatInterval) - mul p p 0).real = _
      rw [real_sub, real_one, mul_zero, real_mul]
    have hm := ProfileInterval.denom_pos (Rat.cast_pos.mpr hl) hp
    rw [← he] at hm
    exact Rat.cast_pos.mp hm
  exact ⟨hl, square hl, hd, square hd⟩

def objective (bits : ℕ) (v a b p : ProfileRatSeries) : ProfileRatSeries :=
  let one := constant 1
  let q := mul p p
  let d := one - q
  let u := mul v (p + div bits one p)
  let w := mul p (one + a)
  (fun i => half (u i)) - (fun i => half (w i)) + div bits (mul q (b - p)) d

def stationary (bits : ℕ) (v a b p : ProfileRatSeries) : ProfileRatSeries :=
  let one := constant 1
  let q := mul p p
  let d := one - q
  let u := mul v (one - div bits one q)
  let w := (fun i => ProfileRatInterval.mul (pure 2) (b i)) -
    (fun i => ProfileRatInterval.mul (pure 3) (p i)) + mul p q
  (fun i => half (u i)) - (fun i => half ((one + a) i)) + div bits (mul p w) (mul d d)

lemma Encloses.one (n : ℕ) :
    Encloses (ProfileRatSeries.constant 1) (profileSeriesConst 1) n := by
  simpa only [Rat.cast_one] using Encloses.constant 1 n

theorem Encloses.objective (hv : Encloses v V n) (ha : Encloses a A n)
    (hb : Encloses b B n) (hp : Encloses p P n)
    (hl : 0 < (p 0).fst) (hu : (p 0).snd < 1) (bits : ℕ) :
    Encloses (ProfileRatSeries.objective bits v a b p) (profileSeriesHRange V A B P) n := by
  obtain ⟨hp₀, _, hd₀, _⟩ := denominators hl hu
  have h₁ := Encloses.one n
  have hq := hp.mul hp
  have hu' := (hv.mul (hp.add (h₁.div hp hp₀ bits))).half
  have hw := (hp.mul (h₁.add ha)).half
  exact (hu'.sub hw).add ((hq.mul (hb.sub hp)).div (h₁.sub hq) hd₀ bits)

theorem Encloses.stationary (hv : Encloses v V n) (ha : Encloses a A n)
    (hb : Encloses b B n) (hp : Encloses p P n)
    (hl : 0 < (p 0).fst) (hu : (p 0).snd < 1) (bits : ℕ) :
    Encloses (ProfileRatSeries.stationary bits v a b p) (profileSeriesHpRange V A B P) n := by
  obtain ⟨_, hq₀, _, hd₂⟩ := denominators hl hu
  have h₁ := Encloses.one n
  have hq := hp.mul hp
  have hd := h₁.sub hq
  have hu' := (hv.mul (h₁.sub (h₁.div hq hq₀ bits))).half
  have hw := ((hb.scale 2).sub (hp.scale 3)).add (hp.mul hq)
  simp only [Rat.cast_ofNat] at hw
  exact (hu'.sub (h₁.add ha).half).add ((hp.mul hw).div (hd.mul hd) hd₂ bits)

theorem Encloses.stationary_padded (hv : Encloses v V (k + 1)) (ha : Encloses a A (k + 1))
    (hb : Encloses b B (k + 1)) (hp : Encloses p P k)
    (hl : 0 < (p 0).fst) (hu : (p 0).snd < 1) (bits : ℕ) :
    Encloses (ProfileRatSeries.stationary bits v a b (ProfileRatSeries.pad p k))
      (profileSeriesHpRange V A B (profileSeriesPrefix P k)) (k + 1) :=
  hv.stationary ha hb (hp.pad _) (by rwa [pad_zero]) (by rwa [pad_zero]) bits

end DelaunayDirect.EndRegions.ProfileRatSeries
