import DelaunayDirect.SignChanges.CornerAngles

namespace DelaunayDirect.SignChanges

open DirectModel Real Set ExitInterval ProfileGrid

noncomputable section

namespace ExitInterval

def frac (I : ExitInterval) (i n : ℕ) :=
  (point I.lo).add ((scale i (point (I.hi - I.lo))).divNat n)

def sectionBox (I : ExitInterval) (i n : ℕ) :=
  (I.frac i n).hull (I.frac (i + 1) n)

variable {I : ExitInterval} {n : ℕ} {t : ℝ}

theorem frac_raw (l h : ℤ) (i : ℕ) (hn : 0 < n) :
    (raw l h).frac i n =
      raw (l + (h - l) * i / n) (l + -(-((h - l) * i) / n)) := by
  have hs : scale i (point ((raw l h).hi - (raw l h).lo)) =
      raw ((h - l) * i) ((h - l) * i) := by
    simp only [scale, not_lt.mpr (Nat.cast_nonneg (α := ℝ) i), ↓reduceIte,
      point, raw, ← grid_sub]
    simp only [grid, Int.cast_mul, Int.cast_natCast, div_mul_eq_mul_div]
  rw [frac, hs, divNat_raw _ _ hn]
  exact add_raw l l _ _

theorem mem_frac (I : ExitInterval) (i : ℕ) (hn : 0 < n) :
    I.lo + (I.hi - I.lo) * i / n ∈ (I.frac i n).carrier := by
  rw [mul_comm (I.hi - I.lo)]
  exact mem_add (mem_point _) (mem_divNat (mem_scale _ (mem_point _)) hn)

theorem sectionBox_covers (I : ExitInterval) (i : ℕ) (hn : 0 < n) :
    Icc (I.lo + (I.hi - I.lo) * i / n) (I.lo + (I.hi - I.lo) * (↑(i + 1) : ℝ) / n) ⊆
      (I.sectionBox i n).carrier :=
  Icc_subset_uIcc.trans (hull_covers (I.mem_frac i hn) (I.mem_frac (i + 1) hn))

theorem sectionBox_shared (I : ExitInterval) (i n : ℕ) :
    (I.frac (i + 1) n).carrier ⊆
      (I.sectionBox i n).carrier ∩ (I.sectionBox (i + 1) n).carrier :=
  subset_inter (Icc_subset_Icc (min_le_right _ _) (le_max_right _ _))
    (Icc_subset_Icc (min_le_left _ _) (le_max_left _ _))

theorem exists_sectionBox (hn : 0 < n) (ht : t ∈ I.carrier) :
    ∃ i : Fin n, t ∈ (I.sectionBox i.val n).carrier := by
  let cut (j : ℕ) := I.lo + (I.hi - I.lo) * j / n
  have last : t ≤ cut (n - 1 + 1) := by
    rw [Nat.sub_add_cancel hn]
    simpa only [cut, mul_div_cancel_right₀ _ ((Nat.cast_pos (α := ℝ)).mpr hn).ne',
      add_sub_cancel] using ht.2
  have hex : ∃ j : ℕ, t ≤ cut (j + 1) := ⟨_, last⟩
  let i := Nat.find hex
  have hi : i ≤ n - 1 := Nat.find_min' hex last
  refine ⟨⟨i, by omega⟩, I.sectionBox_covers i hn ⟨?_, Nat.find_spec hex⟩⟩
  change cut i ≤ t
  by_cases hz : i = 0
  · simpa [hz, cut] using ht.1
  · have h := lt_of_not_ge (Nat.find_min hex (show i - 1 < i by omega))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at h
    exact h.le

def gridDivPos (l h a b : ℤ) :=
  raw (l * 2 ^ 44 / (if 0 ≤ l then b else a))
    (-(-(h * 2 ^ 44) / (if h ≤ 0 then b else a)))

theorem roundedDivPos_raw (l h : ℤ) {a b : ℤ} (ha : 0 < a) (hab : a ≤ b) :
    (raw l h).roundedDivPos (raw a b) = gridDivPos l h a b := by
  have hd (z m : ℤ) (hm : 0 < m) : down (grid z / grid m) = grid (z * 2 ^ 44 / m) := by
    rw [← down_grid_div _ _ hm]
    have hn : (2 : ℝ) ^ 44 ≠ 0 := by positivity
    simp only [grid, div_div_div_cancel_right₀ hn, Int.cast_mul, Int.cast_pow,
      Int.cast_ofNat, mul_div_cancel_right₀ _ hn]
  have hz : grid 0 = 0 := by norm_num [grid]
  have hl : 0 ≤ grid l ↔ 0 ≤ l := by rw [← hz, ProfileSearch.grid_strictMono.le_iff_le]
  have hh : grid h ≤ 0 ↔ h ≤ 0 := by rw [← hz, ProfileSearch.grid_strictMono.le_iff_le]
  simp only [roundedDivPos, divPos, outward, raw, gridDivPos, hl, hh]
  split_ifs <;> rw [hd _ _ (by omega), ← neg_div, ← grid_neg, hd _ _ (by omega),
    neg_mul, grid_neg]

end ExitInterval

namespace Corner

def slice (i : Fin 32) := cornerTime.sectionBox i.val 32

theorem slice_raw (i : Fin 32) :
    slice i = raw (36345456367763 + 228698418578 * i.val / 32)
      (36345456367763 - (-(228698418578 * (i.val + 1 : ℤ)) / 32)) := by
  rw [slice, cornerTime_raw, sectionBox, frac_raw _ _ _ (by decide),
    frac_raw _ _ _ (by decide)]
  simp only [hull, raw, ← ProfileSearch.grid_strictMono.monotone.map_min,
    ← ProfileSearch.grid_strictMono.monotone.map_max, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  congr 2 <;> omega

theorem slice_grid (i : Fin 32) : MiddleGrid (slice i) ∧ cornerTime.Covers (slice i) := by
  have h : cornerTime.Covers (slice i) := by
    rw [cornerTime_raw, slice_raw]
    simp only [Covers, raw, ProfileSearch.grid_strictMono.le_iff_le]
    omega
  exact ⟨⟨⟨_, _, slice_raw i⟩, cornerTime_grid.bounds.1.trans h.1,
    h.2.trans cornerTime_grid.bounds.2⟩, h⟩

theorem slice_shared (i : Fin 31) :
    (cornerTime.frac (i.val + 1) 32).carrier ⊆
      (slice i.castSucc).carrier ∩ (slice i.succ).carrier :=
  cornerTime.sectionBox_shared i.val 32

theorem slice_valid (i : Fin 32) :
    let I := slice i
    0 ≤ cornerTime.widthUnits * (i.val : ℤ) ∧
      cornerTime.widthUnits * (i.val + 1 : ℤ) < 2 ^ 62 ∧
      -(2 ^ 62) < units I.lo ∧ units I.lo < units I.hi ∧ units I.hi < 2 ^ 62 := by
  simp only [slice_raw, cornerTime_raw, widthUnits, raw, units_grid]
  norm_num
  omega

theorem slice_cover {t : ℝ} : t ∈ cornerTime.carrier ↔ ∃ i, t ∈ (slice i).carrier :=
  ⟨exists_sectionBox (by decide : 0 < 32), fun ⟨i, h⟩ => (slice_grid i).2.subset h⟩

def HCheck (x : Exit) (g : Jet) :=
  CornerHTest (units (State.Dy x g).lo) (units (State.DA x g).hi)

theorem state_grid (x : Exit) (g : Jet) :
    (State.Dy x g).OnGrid ∧ (State.DA x g).OnGrid := by
  have twiceSub (U V X Y : ExitInterval) :
      ((U.roundedMul V).sub (X.roundedMul Y)).twice.OnGrid := by
    have h : ((U.roundedMul V).sub (X.roundedMul Y)).OnGrid :=
      (OnGrid.outward _).sub (OnGrid.outward _)
    exact h.add h
  exact ⟨twiceSub _ _ _ _, twiceSub _ _ _ _⟩

theorem hCheck_iff (x : Exit) (g : Jet) :
    HCheck x g ↔ (rat 18 10).hi < (State.Dy x g).lo ∧ (State.DA x g).hi < 1 := by
  obtain ⟨⟨l, h, ey⟩, ⟨a, b, ea⟩⟩ := state_grid x g
  rw [HCheck, CornerHTest, ey, ea, rat_raw _ (by decide),
    ← show grid 17592186044416 = 1 by norm_num [grid]]
  simp only [raw, units_grid, ProfileSearch.grid_strictMono.lt_iff_lt]
  norm_num

variable {x : Exit} {g : Jet} {e : Face} {c s z a b d v : ℝ}

theorem HCheck.bounds (h : HCheck x g) :
    18 / 10 < (State.Dy x g).lo ∧ (State.DA x g).hi < 1 := by
  have ht : (18 : ℝ) / 10 ∈ (rat 18 10).carrier := by simpa using mem_rat 18 10
  obtain ⟨hy, ha⟩ := (hCheck_iff x g).mp h
  exact ⟨ht.2.trans_lt hy, ha⟩

def ratio (e : Face) := e.E0y.roundedDivPos (State.Dy e.x e.g)
def coef (e : Face) := e.E0A.neg.add ((ratio e).roundedMul (State.DA e.x e.g))
def err (e : Face) := cBox.roundedMul (e.Z0.add ((ratio e).roundedMul e.state.φ.s))

def margin (e : Face) :=
  (coef e).add ((scale 72 ((err e).minI (point 0))).roundedMul eps)

theorem margin_iff (e : Face) :
    CornerMarginTest (units (margin e).lo) ↔ 0 < (margin e).lo := by
  have hg : (margin e).OnGrid :=
    (e.partials_grid.1.neg.add (OnGrid.outward _)).add (OnGrid.outward _)
  exact hg.pos_iff.symm

theorem ratio_raw (h : HCheck e.x e.g) (hb : b ∈ (State.Dy e.x e.g).carrier) :
    ratio e = gridDivPos (units e.E0y.lo) (units e.E0y.hi)
      (units (State.Dy e.x e.g).lo) (units (State.Dy e.x e.g).hi) := by
  obtain ⟨l, u, hv⟩ := e.partials_grid.2.1
  obtain ⟨p, q, hy⟩ := (state_grid e.x e.g).1
  have ho := hb.1.trans hb.2
  have hp : 31665934879949 < units (State.Dy e.x e.g).lo := h.1
  rw [hy] at ho hp
  simp only [ratio, hv, hy, raw, units_grid, ProfileSearch.grid_strictMono.le_iff_le] at ho hp ⊢
  exact roundedDivPos_raw l u (by omega : 0 < p) ho

theorem mem_ratio (h : HCheck e.x e.g) (hv : v ∈ e.E0y.carrier)
    (hb : b ∈ (State.Dy e.x e.g).carrier) :
    v / b ∈ (ratio e).carrier :=
  mem_roundedDivPos hv hb (lt_trans (by norm_num) h.bounds.1)

theorem mem_margin (h : HCheck e.x e.g)
    (hc : c ∈ cBox.carrier) (hs : s ∈ e.state.φ.s.carrier) (hz : z ∈ e.Z0.carrier)
    (ha : a ∈ (State.DA e.x e.g).carrier) (hb : b ∈ (State.Dy e.x e.g).carrier)
    (hd : d ∈ e.E0A.carrier) (hv : v ∈ e.E0y.carrier) :
    -d + v / b * a + min (c * (z + v / b * s)) 0 * 72 * cornerEps ∈ (margin e).carrier := by
  have hq := mem_ratio h hv hb
  have hcoef := mem_add (mem_neg hd) (mem_roundedMul hq ha)
  have he := mem_roundedMul hc (mem_add hz (mem_roundedMul hq hs))
  have hn := mem_scale 72 (mem_minI he (mem_point 0))
  rw [mul_comm (72 : ℝ)] at hn
  exact mem_add hcoef (mem_roundedMul hn mem_eps)

theorem slopes (h : HCheck e.x e.g) (test : CornerMarginTest (units (margin e).lo)) :
    ∀ c ∈ cBox.carrier, ∀ s ∈ e.state.φ.s.carrier, ∀ z ∈ e.Z0.carrier,
    ∀ a ∈ (State.DA e.x e.g).carrier, ∀ b ∈ (State.Dy e.x e.g).carrier,
    ∀ d ∈ e.E0A.carrier, ∀ v ∈ e.E0y.carrier, CornerSlopes c s z a b d v := by
  intro c hc s hs z hz a ha b hb d hd v hv
  exact ⟨h.bounds.1.trans_le hb.1, ha.2.trans_lt h.bounds.2,
    ((margin_iff e).mp test).trans_le (mem_margin h hc hs hz ha hb hd hv).1⟩

structure Checks (J J₀ : ExitInterval) : Prop where
  jp : CornerJ (State.jp (exitRanges cA J J₀)).hi
  state : HCheck (exitRanges cA J J₀) (gj cy .middle)
  margins : ∀ i : Fin 32, CornerMarginTest (units (margin (box.face .middle J J₀ (slice i))).lo)

end Corner

variable {M : MatchingRootBounds} {P : ProfileBounds M} {D : Candidates}
  {f : ℝ → ℝ} {m : ExitMode} {B : OuterBox} {w : FacePoint} {W : Set ℝ}
  {I J J₀ : ExitInterval} {u t l r r₁ : ℝ}

local notation "T" => r0_of M.a0
local notation "F" => (π - T)

namespace Corner

theorem Region.timeTest (h : Region M w.A w.y w.φ t) (hw : OuterData M P .middle w u)
    (hf : IsExitInverse T f) (run : GridInverse cA J) (atCut : GridInverse tBox J₀)
    (hs : Steps) (hc : CurvatureChecks) (ha : StartAngleChecks) (checks : Checks J J₀)
    (hr : T ≤ r₁) (hb : D.b = P.beta_ext T) (hG : D.G T = profileG P T)
    (price : let σ := min D.b (π - t)
             σ ∈ Icc T D.b → D.X σ = Icc (T + sin (min σ D.b)) (F + sin T) ∧
               FrozenPrice P r₁ σ (D.k σ)) :
    TimeTest M P D w t := by
  obtain ⟨i, ht⟩ := slice_cover.mp h.mem_time
  exact h.timeTest_of_frozen hw hf run atCut hs hc (slice_grid i).1 ht checks.jp ha hr hb hG
    price (slopes (e := box.face .middle J J₀ (slice i)) checks.state (checks.margins i))

end Corner

theorem TimeLeaf.corner_grid (hw : OuterData M P m w u) (hB : B.Contains w)
    (hf : IsExitInverse T f) (run : GridInverse Corner.cA J) (atCut : GridInverse tBox J₀)
    (hs : Steps) (hc : CurvatureChecks) (ha : StartAngleChecks) (checks : Corner.Checks J J₀)
    (hr : T ≤ r₁) (hb : D.b = P.beta_ext T) (hG : D.G T = profileG P T)
    (price : ∀ σ ∈ Icc T D.b, D.X σ = Icc (T + sin (min σ D.b)) (F + sin T) ∧
      FrozenPrice P r₁ σ (D.k σ))
    (hbox : Icc l r ⊆ I.carrier)
    (test : let Q := I.trimTime B.angles
            Q.lo ≤ Q.hi → Corner.Guard m B.angles B.exits B.orientations I) :
    TimeLeaf M P D w u l r := by
  refine .sign fun t ht hphys => ?_
  obtain ⟨rfl, h⟩ := Corner.region_of_time hw hB (hbox ht) hphys.2 test
  exact h.timeTest hw hf run atCut hs hc ha checks hr hb hG (price _)

theorem TimeCover.corner_grid (hf : IsExitInverse T f)
    (run : GridInverse Corner.cA J) (atCut : GridInverse tBox J₀)
    (hs : Steps) (hc : CurvatureChecks) (ha : StartAngleChecks) (checks : Corner.Checks J J₀)
    (hr : T ≤ r₁) (hb : D.b = P.beta_ext T) (hG : D.G T = profileG P T)
    (price : ∀ σ ∈ Icc T D.b, D.X σ = Icc (T + sin (min σ D.b)) (F + sin T) ∧
      FrozenPrice P r₁ σ (D.k σ))
    (hl : I.lo ≤ l) (hu : r ≤ I.hi)
    (test : let Q := I.trimTime B.angles
            Q.lo ≤ Q.hi → Corner.Guard m B.angles B.exits B.orientations I) :
    TimeCover B.Ahi (fun i j => ∀ x u, OuterData M P m x u → B.Contains x →
      u ∈ W → TimeLeaf M P D x u i j) l r := by
  by_cases above : B.Ahi < I.lo
  · exact .above (above.trans_le hl)
  exact .leaf fun _ _ hw hB _ => TimeLeaf.corner_grid hw hB hf run atCut hs hc ha checks
    hr hb hG price (Icc_subset_Icc hl ((min_le_left _ _).trans hu)) test

end

end DelaunayDirect.SignChanges
