import DelaunayDirect.EndRegions.ProfileSeriesArithmetic
import DelaunayDirect.EndRegions.ProfileTaylorCoefficients

noncomputable section
namespace DelaunayDirect.EndRegions

open Real Set
open scoped Pointwise

variable {A B P V : ℕ → Set ℝ} {a b f g : ℝ → ℝ} {k n : ℕ}

theorem profileSeries_denominators (hP : P 0 ⊆ Ioo (0 : ℝ) 1) :
    let q := profileSeriesMul P P
    let d := profileSeriesConst 1 - q
    0 ∉ P 0 ∧ 0 ∉ q 0 ∧ 0 ∉ d 0 ∧ 0 ∉ profileSeriesMul d d 0 := by
  intro q d
  have hs {S : ℕ → Set ℝ} (hS : S 0 ⊆ Ioo (0 : ℝ) 1) :
      profileSeriesMul S S 0 ⊆ Ioo (0 : ℝ) 1 := by
    rw [profileSeriesMul_zero]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have hx' := hS hx
    have hy' := hS hy
    exact ⟨mul_pos hx'.1 hy'.1, (mul_lt_of_lt_one_right hx'.1 hy'.2).trans hx'.2⟩
  have hq : q 0 ⊆ Ioo (0 : ℝ) 1 := hs hP
  have hd : d 0 ⊆ Ioo (0 : ℝ) 1 := by
    change {1} - q 0 ⊆ Ioo (0 : ℝ) 1
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [mem_singleton_iff.mp hx]
    exact ⟨sub_pos.mpr (hq hy).2, sub_lt_self _ (hq hy).1⟩
  have guard {S : Set ℝ} (h : S ⊆ Ioo (0 : ℝ) 1) : 0 ∉ S :=
    fun hz => (lt_irrefl 0) (h hz).1
  exact ⟨guard hP, guard hq, guard hd, guard (hs hd)⟩

def profileSeriesHRange (V A B P : ℕ → Set ℝ) : ℕ → Set ℝ :=
  let one := profileSeriesConst 1
  let q := profileSeriesMul P P
  let d := one - q
  let u := profileSeriesMul V (P + profileSeriesDiv one P)
  let w := profileSeriesMul P (one + A)
  (fun i => u i / {2}) - (fun i => w i / {2}) + profileSeriesDiv (profileSeriesMul q (B - P)) d

def profileSeriesHpRange (V A B P : ℕ → Set ℝ) : ℕ → Set ℝ :=
  let one := profileSeriesConst 1
  let q := profileSeriesMul P P
  let d := one - q
  let u := profileSeriesMul V (one - profileSeriesDiv one q)
  let w := (fun i => {2} * B i) - (fun i => {3} * P i) + profileSeriesMul P q
  (fun i => u i / {2}) - (fun i => (one + A) i / {2}) +
    profileSeriesDiv (profileSeriesMul P w) (profileSeriesMul d d)

theorem IsProfileSeries.objective (hv : IsProfileSeries f V n)
    (ha : IsProfileSeries a A n) (hb : IsProfileSeries b B n) (hp : IsProfileSeries g P n)
    (hP : P 0 ⊆ Ioo (0 : ℝ) 1) :
    IsProfileSeries (fun τ => profileH (f τ) (a τ) (b τ) (g τ))
      (profileSeriesHRange V A B P) n := by
  obtain ⟨hp₀, _, hd₀, _⟩ := profileSeries_denominators hP
  have one := IsProfileSeries.const 1 n
  have hq := hp.mul hp
  have hu := (hv.mul (hp.add (one.div hp hp₀))).div_const 2
  have hw := (hp.mul (one.add ha)).div_const 2
  simp only [profileH, pow_two]
  exact (hu.sub hw).add ((hq.mul (hb.sub hp)).div (one.sub hq) hd₀)

theorem IsProfileSeries.stationary (hv : IsProfileSeries f V n)
    (ha : IsProfileSeries a A n) (hb : IsProfileSeries b B n) (hp : IsProfileSeries g P n)
    (hP : P 0 ⊆ Ioo (0 : ℝ) 1) :
    IsProfileSeries (fun τ => profileHp (f τ) (a τ) (b τ) (g τ))
      (profileSeriesHpRange V A B P) n := by
  obtain ⟨_, hq₀, _, hd₂⟩ := profileSeries_denominators hP
  have one := IsProfileSeries.const 1 n
  have hq := hp.mul hp
  have hd := one.sub hq
  have hu := (hv.mul (one.sub (one.div hq hq₀))).div_const 2
  have hw := ((hb.const_mul 2).sub (hp.const_mul 3)).add (hp.mul hq)
  simp only [profileHp, pow_succ' _ 2, pow_two]
  exact (hu.sub ((one.add ha).div_const 2)).add ((hp.mul hw).div (hd.mul hd) hd₂)

variable {r : ℝ} {J : Set ℝ}

def profileSeriesSinCos (J : Set ℝ) : ℕ → Set ℝ × Set ℝ
  | 0 => (sin '' J, cos '' J)
  | k + 1 =>
    let z := profileSeriesSinCos J k
    (z.2 / {(k + 1 : ℝ)}, -z.1 / {(k + 1 : ℝ)})

theorem profileCoeff_sin_cos_mem (hr : r ∈ J) (k : ℕ) :
    profileCoeff univ 0 (fun τ => sin (r + τ)) k ∈ (profileSeriesSinCos J k).1 ∧
    profileCoeff univ 0 (fun τ => cos (r + τ)) k ∈ (profileSeriesSinCos J k).2 := by
  induction k with
  | zero =>
    rw [profileCoeff_zero, profileCoeff_zero, add_zero, profileSeriesSinCos]
    exact ⟨mem_image_of_mem sin hr, mem_image_of_mem cos hr⟩
  | succ k ih =>
    have hs : deriv (fun τ => sin (r + τ)) = fun τ => cos (r + τ) := by
      funext τ
      rw [deriv_comp_const_add, Real.deriv_sin]
    have hc : deriv (fun τ => cos (r + τ)) = fun τ => -sin (r + τ) := by
      funext τ
      rw [deriv_comp_const_add, Real.deriv_cos]
    have hn : profileCoeff univ 0 (fun τ => -sin (r + τ)) k =
        -profileCoeff univ 0 (fun τ => sin (r + τ)) k := by
      rw [profileCoeff_univ, profileCoeff_univ, iteratedDeriv_fun_neg, mul_neg]
    rw [profileCoeff_succ, profileCoeff_succ, derivWithin_univ, derivWithin_univ, hs, hc,
      hn, profileSeriesSinCos]
    exact ⟨Set.div_mem_div ih.2 (mem_singleton _),
      Set.div_mem_div (Set.neg_mem_neg.mpr ih.1) (mem_singleton _)⟩

def profileSeriesA (c : ℝ) (J : Set ℝ) (k : ℕ) : Set ℝ := {c} * (profileSeriesSinCos J k).2
def profileSeriesB (c : ℝ) (J : Set ℝ) (k : ℕ) : Set ℝ := {c} * (profileSeriesSinCos J k).1

theorem profileSeries_trig (c : ℝ) (hr : r ∈ J) (n : ℕ) :
    IsProfileSeries (fun τ => c * cos (r + τ)) (profileSeriesA c J) n ∧
    IsProfileSeries (fun τ => c * sin (r + τ)) (profileSeriesB c J) n := by
  have ha : IsProfileSeries (fun τ => cos (r + τ)) (fun i => (profileSeriesSinCos J i).2) n :=
    ⟨by fun_prop, fun i _ => (profileCoeff_sin_cos_mem hr i).2⟩
  have hb : IsProfileSeries (fun τ => sin (r + τ)) (fun i => (profileSeriesSinCos J i).1) n :=
    ⟨by fun_prop, fun i _ => (profileCoeff_sin_cos_mem hr i).1⟩
  exact ⟨ha.const_mul c, hb.const_mul c⟩

variable {v p : ℕ → ℝ}

theorem profileTimeH_coeff_mem (c : ℝ) (hr : r ∈ J)
    (hv : ∀ i ≤ k, v i ∈ V i) (hp : ∀ i ≤ k, p i ∈ P i) (hP : P 0 ⊆ Ioo (0 : ℝ) 1) :
    profileSeriesCoeff (profileTimeH c) r v p k k ∈
      profileSeriesHRange V (profileSeriesA c J) (profileSeriesB c J) P k := by
  obtain ⟨ha, hb⟩ := profileSeries_trig c hr k
  exact ((IsProfileSeries.poly hv).objective ha hb (.poly hp) hP).coeff k le_rfl

theorem profileTimeHp_coeff_mem (c : ℝ) (hr : r ∈ J)
    (hv : ∀ i ≤ n, v i ∈ V i) (hp : ∀ i ≤ k, p i ∈ P i) (hP : P 0 ⊆ Ioo (0 : ℝ) 1) :
    profileSeriesCoeff (profileTimeHp c) r v p n k ∈
      profileSeriesHpRange V (profileSeriesA c J) (profileSeriesB c J)
        (profileSeriesPrefix P k) n := by
  obtain ⟨ha, hb⟩ := profileSeries_trig c hr n
  have h₀ : profileSeriesPrefix P k 0 ⊆ Ioo (0 : ℝ) 1 := by
    simpa [profileSeriesPrefix] using hP
  exact ((IsProfileSeries.poly hv).stationary ha hb (.poly_prefix hp _) h₀).coeff _ le_rfl

end DelaunayDirect.EndRegions
