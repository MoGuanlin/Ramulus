import DelaunayDirect.SignChanges.OuterTests
import DelaunayDirect.SignChanges.MinimizerCover

namespace DelaunayDirect.SignChanges

open DirectModel Real Set

noncomputable section

structure OuterBox where
  Alo : ℝ
  Ahi : ℝ
  ylo : ℝ
  yhi : ℝ
  φlo : ℝ
  φhi : ℝ

structure OuterBox.Contains (B : OuterBox) (x : FacePoint) : Prop where
  angle : x.A ∈ Icc B.Alo B.Ahi
  exit : x.y ∈ Icc B.ylo B.yhi
  orientation : x.φ ∈ Icc B.φlo B.φhi

inductive OuterSplit (B : OuterBox) : OuterBox → OuterBox → Prop where
  | angle {c : ℝ} (hc : c ∈ Icc B.Alo B.Ahi) :
      OuterSplit B {B with Ahi := c} {B with Alo := c}
  | exit {c : ℝ} (hc : c ∈ Icc B.ylo B.yhi) :
      OuterSplit B {B with yhi := c} {B with ylo := c}
  | orientation {c : ℝ} (hc : c ∈ Icc B.φlo B.φhi) :
      OuterSplit B {B with φhi := c} {B with φlo := c}

theorem OuterSplit.locate {B L R : OuterBox} {x : FacePoint}
    (s : OuterSplit B L R) (hx : B.Contains x) : L.Contains x ∨ R.Contains x := by
  obtain ⟨ha, hy, hp⟩ := hx
  cases s with
  | @angle c =>
    rcases le_total x.A c with h | h
    · exact .inl ⟨⟨ha.1, h⟩, hy, hp⟩
    · exact .inr ⟨⟨h, ha.2⟩, hy, hp⟩
  | @exit c =>
    rcases le_total x.y c with h | h
    · exact .inl ⟨ha, ⟨hy.1, h⟩, hp⟩
    · exact .inr ⟨ha, ⟨h, hy.2⟩, hp⟩
  | @orientation c =>
    rcases le_total x.φ c with h | h
    · exact .inl ⟨ha, hy, ⟨hp.1, h⟩⟩
    · exact .inr ⟨ha, hy, ⟨h, hp.2⟩⟩

theorem TimeCover.mono {a l r : ℝ} {p q : ℝ → ℝ → Prop} (tree : TimeCover a p l r)
    (imp : ∀ i j, p i j → q i j) : TimeCover a q l r := by
  induction tree with
  | above h => exact .above h
  | leaf h => exact .leaf (imp _ _ h)
  | split hm _ _ ihl ihr => exact .split hm ihl ihr

variable (M : MatchingRootBounds) (P : ProfileBounds M)
local notation "T" => r0_of M.a0
local notation "F" => (π - T)
local notation "C" => M.C_circ

structure OuterData (m : ExitMode) (x : FacePoint) (u : ℝ) : Prop where
  angle : x.A ∈ Icc T F
  exit : x.f ∈ Ioc 0 T
  equation : x.f + sin x.f = x.A - sin x.A
  orientation : x.φ ∈ Icc 0 π
  height : |u| ≤ sin x.φ
  slope : ModeSlope C T P.R_zero F P.V_ext m x.y x.G x.g x.gg

inductive OuterCover (D : Candidates) (m : ExitMode) : OuterBox → Set ℝ → Prop where
  | start {B : OuterBox} {s : ℝ}
      (bound : ∀ p ∈ Icc B.φlo B.φhi, |sin p| ≤ s)
      (next : OuterCover D m B (Icc (-s) s)) : OuterCover D m B univ
  | empty {B : OuterBox} {U : Set ℝ} (h : U = ∅ ∨ B.yhi < B.ylo) : OuterCover D m B U
  | height {B : OuterBox} {U : Set ℝ} (r : HeightRanges)
      (bound : ∀ x u, OuterData M P m x u → B.Contains x → u ∈ U → r.Encloses C x u)
      (next : OuterCover D m B (U ∩ r.keep)) : OuterCover D m B U
  | exclude {B : OuterBox} {U : Set ℝ} (r : CenterRanges)
      (bound : ∀ x u, OuterData M P m x u → B.Contains x → u ∈ U → r.Encloses M P m x)
      (test : ∀ y ∈ Icc B.ylo B.yhi, ∀ v ∈ r.D, ∀ d ∈ r.Y, v + d * (y - r.ym) ≠ 0) :
      OuterCover D m B U
  | tighten {B : OuterBox} {U : Set ℝ} {l h : ℝ} (r : CenterRanges)
      (bound : ∀ x u, OuterData M P m x u → B.Contains x → u ∈ U → r.Encloses M P m x)
      (safe : 0 ∉ r.Y) (narrow : ∀ v ∈ r.D, ∀ d ∈ r.Y, r.ym - v / d ∈ Icc l h)
      (next : OuterCover D m {B with ylo := max B.ylo l, yhi := min B.yhi h} U) :
      OuterCover D m B U
  | time {B : OuterBox} {U : Set ℝ}
      (tree : TimeCover B.Ahi (fun i j => ∀ x u, OuterData M P m x u → B.Contains x →
        u ∈ U → TimeLeaf M P D x u i j) T B.Ahi) : OuterCover D m B U
  | split {B L R : OuterBox} {U : Set ℝ} (s : OuterSplit B L R)
      (left : OuterCover D m L univ) (right : OuterCover D m R univ) : OuterCover D m B U

variable {M P} {D : Candidates} {m : ExitMode} {x : FacePoint} {u : ℝ}

theorem OuterCover.locate {B : OuterBox} {U : Set ℝ} (tree : OuterCover M P D m B U)
    (hx : OuterData M P m x u) (hs : x.stationary C u) (hB : B.Contains x) (hu : u ∈ U) :
    ∃ hi, x.A ≤ hi ∧ TimeCover hi (TimeLeaf M P D x u) T hi := by
  have hT : 0 < T := by linarith [M.hr0_bounds.1]
  have hA := sin_pos_of_pos_of_lt_pi (hT.trans_le hx.angle.1)
    (hx.angle.2.trans_lt (sub_lt_self π hT))
  induction tree with
  | start bound _ ih =>
    exact ih hB (abs_le.mp (hx.height.trans ((le_abs_self _).trans (bound _ hB.orientation))))
  | empty h =>
    rcases h with rfl | he
    · exact (notMem_empty _ hu).elim
    · exact (he.not_ge (hB.exit.1.trans hB.exit.2)).elim
  | height r bound _ ih =>
    exact ih hB ⟨hu, r.mem_keep (bound x u hx hB hu) hA hx.height hs⟩
  | exclude r bound test =>
    obtain ⟨v, hv, d, hd, hz, _⟩ := (bound x u hx hB hu).mem_keep hs
    exact (test _ hB.exit v hv d hd hz).elim
  | tighten r bound safe narrow _ ih =>
    obtain ⟨v, hv, d, hd, _, he⟩ := (bound x u hx hB hu).mem_keep hs
    have hy := hB.exit
    have hn := narrow v hv d hd
    rw [← he safe] at hn
    exact ih ⟨hB.angle, ⟨max_le hy.1 hn.1, le_min hy.2 hn.2⟩, hB.orientation⟩ hu
  | time times => exact ⟨_, hB.angle.2, times.mono fun _ _ leaf => leaf x u hx hB hu⟩
  | split s _ _ ihl ihr =>
    rcases s.locate hB with hl | hr
    · exact ihl hl (mem_univ _)
    · exact ihr hr (mem_univ _)

def sliceCut (a b : ℝ) (i : ℕ) := a + (b - a) * i / 8

theorem exists_slice {a b A : ℝ} (ha : A ∈ Icc a b) :
    ∃ i : Fin 8, A ∈ Icc (sliceCut a b i.val) (sliceCut a b (i.val + 1)) := by
  have aux (n : ℕ) (hr : A ≤ sliceCut a b (n + 1)) :
      ∃ i : Fin (n + 1), A ∈ Icc (sliceCut a b i.val) (sliceCut a b (i.val + 1)) := by
    induction n with
    | zero => exact ⟨0, by simpa [sliceCut] using ha.1, hr⟩
    | succ n ih =>
      rcases le_total A (sliceCut a b (n + 1)) with hl | hl
      · obtain ⟨i, hi⟩ := ih hl
        exact ⟨i.castSucc, hi⟩
      · exact ⟨Fin.last (n + 1), hl, hr⟩
  exact aux 7 (by norm_num [sliceCut]; linarith [ha.2])

variable (M P D) in
def DelayedCover : Prop :=
  ∃ a b : ℝ, a ≤ T ∧ F ≤ b ∧ ∀ m : ExitMode, ∀ i : Fin 8, ∃ B : OuterBox,
    Icc (sliceCut a b i.val) (sliceCut a b (i.val + 1)) ⊆ Icc B.Alo B.Ahi ∧
    m.yRange T F ⊆ Icc B.ylo B.yhi ∧ Icc 0 π ⊆ Icc B.φlo B.φhi ∧
    OuterCover M P D m B univ

theorem DelayedCover.locate (cover : DelayedCover M P D) (hx : OuterData M P m x u)
    (hs : x.stationary C u) :
    ∃ hi, x.A ≤ hi ∧ TimeCover hi (TimeLeaf M P D x u) T hi := by
  obtain ⟨a, b, ha, hb, roots⟩ := cover
  obtain ⟨i, hi⟩ := exists_slice (Icc_subset_Icc ha hb hx.angle)
  obtain ⟨B, hA, hy, hφ, tree⟩ := roots m i
  have hR : P.R_zero ∈ Icc T F :=
    ⟨by linarith [P.hR_bounds.1, M.hr0_bounds.2],
      by linarith [P.hR_bounds.2, M.hr0_bounds.2, pi_gt_three]⟩
  exact tree.locate hx hs ⟨hA hi, hy (hx.slope.y_mem hR), hφ hx.orientation⟩ (mem_univ _)

theorem delayed_nonneg {t L : ℝ} {I₀ : ℝ → ℝ} (cover : DelayedCover M P D)
    (ht : t ∈ Icc T x.A) (hF : x.A ≤ F)
    (hf : x.f ∈ Ioc 0 T) (he : x.f + sin x.f = x.A - sin x.A)
    (hφ : x.φ ∈ Icc 0 π) (hu : |u| ≤ sin x.φ)
    (hg : ExitSlope C T P.R_zero F P.V_ext x.y x.G x.g x.gg)
    (hs : x.stationary C u) (hb : T ≤ D.b)
    (htrial : AntitoneOn I₀ (Icc T F)) (hwin : I₀ t < L)
    (hexit : ∀ Y ∈ Icc T F, L ≤ D.L x C u Y)
    (hW : ∀ τ ∈ Icc T (π - D.b), ∃ z ≤ I₀ τ, IsLeast (D.W C x.φ u τ '' D.X τ) z)
    (hr : ∀ σ ∈ Icc T D.b, IsLeast (D.W C x.φ (-u) σ '' D.X σ) (-I₀ (π - σ))) :
    0 ≤ x.E C t := by
  obtain ⟨mode, slope⟩ := hg
  have hx : OuterData M P mode x u := ⟨⟨ht.1.trans ht.2, hF⟩, hf, he, hφ, hu, slope⟩
  obtain ⟨hi, ha, tree⟩ := cover.locate hx hs
  exact via_time tree ht ha hF hu hs hb htrial hwin hexit hW hr

end

end DelaunayDirect.SignChanges
