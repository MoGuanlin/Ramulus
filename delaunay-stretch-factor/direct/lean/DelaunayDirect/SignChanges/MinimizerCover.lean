import DelaunayDirect.SignChanges.CandidateRange

namespace DelaunayDirect.SignChanges

open DirectModel Real Set

noncomputable section

def GapSegment.atX {w : FacePoint} {u z : ℝ} (S : GapSegment w u z) (z' : ℝ) :
    GapSegment w u z' :=
  ⟨S.A₀, S.φ₀, S.u₀, S.z₀, S.f, S.hf, S.hs, S.df⟩

inductive MinimizerCover (D : Candidates) (w : FacePoint) (T C u Y v : ℝ)
    (x k' : ℝ → ℝ) : ℝ → ℝ → Prop where
  | positive {l r : ℝ} (hl : T < l)
      (slope : ∀ a ∈ Icc l r ∩ Icc T (π - T), 0 < tiltedSlope C w.φ u v (x a) (k' (x a))) :
      MinimizerCover D w T C u Y v x k' l r
  | negative {l r : ℝ} (hr : r < π - T)
      (slope : ∀ a ∈ Icc l r ∩ Icc T (π - T), tiltedSlope C w.φ u v (x a) (k' (x a)) < 0) :
      MinimizerCover D w T C u Y v x k' l r
  | centered {l r c g : ℝ} (hc : c ∈ Icc l r ∩ Icc T (π - T))
      (S : GapSegment w u (x c)) (he : S.z₀ = x c)
      (bound : ∀ a ∈ Icc l r ∩ Icc T (π - T), ∀ q ∈ Ioo (0 : ℝ) 1,
        (S.atX (x a)).gapForm D C Y g v 1 k' q ≤ 0) :
      MinimizerCover D w T C u Y v x k' l r
  | split {l r m : ℝ} (hm : m ∈ Icc l r)
      (left : MinimizerCover D w T C u Y v x k' l m)
      (right : MinimizerCover D w T C u Y v x k' m r) :
      MinimizerCover D w T C u Y v x k' l r

variable {D : Candidates} {w : FacePoint} {u l r : ℝ} {x k' : ℝ → ℝ}

namespace MinimizerCover

variable {T C Y v : ℝ}

theorem gap_at_min (cover : MinimizerCover D w T C u Y v x k' l r)
    (hx : Parametrizes D T v x) (hk : ∀ z ∈ D.X v, HasDerivWithinAt (D.k v) (k' z) (D.X v) z)
    (hC : C ≠ 0) (hs : 0 < sin v) {a : ℝ} (ha : a ∈ Icc T (π - T)) (hp : a ∈ Icc l r)
    (hm : IsMinOn (D.W C w.φ u v) (D.X v) (x a)) :
    D.gap w C u Y v 1 (x a) ≤ 0 := by
  have signs := hx.min_slope hs ha (hk _ (hx.mapsTo ha)) hm
  induction cover with
  | positive hl slope =>
    exact ((slope a ⟨hp, ha⟩).not_ge (signs.1 (hl.trans_le hp.1))).elim
  | negative hr slope =>
    exact ((slope a ⟨hp, ha⟩).not_ge (signs.2 (hp.2.trans_lt hr))).elim
  | @centered l r c g hc S he bound =>
    have sub : Icc l r ∩ Icc T (π - T) ⊆ Icc T (π - T) := inter_subset_right
    have hb := bound a ⟨hp, ha⟩
    have hmem : a ∈ Icc l r ∩ Icc T (π - T) := ⟨hp, ha⟩
    rw [Icc_inter_Icc] at sub hc hmem
    have hi := (hx.mapsTo.mono_left sub).image_subset
    exact (S.atX (x a)).lower_gap hC (hx.continuous.mono sub)
      ⟨c, hc, he.symm⟩ (mem_image_of_mem x hmem) hi (fun z hz => hk z (hi hz)) hb
  | @split l r m _ _ _ ihl ihr =>
    rcases le_total a m with h | h
    · exact ihl ⟨hp.1, h⟩
    · exact ihr ⟨h, hp.2⟩

theorem all_min (cover : MinimizerCover D w T C u Y v x k' l r)
    (hbox : Icc T (π - T) ⊆ Icc l r) (hx : Parametrizes D T v x)
    (hk : ∀ z ∈ D.X v, HasDerivWithinAt (D.k v) (k' z) (D.X v) z)
    (hC : C ≠ 0) (hs : 0 < sin v) :
    ∀ z ∈ D.X v, IsMinOn (D.W C w.φ u v) (D.X v) z → D.gap w C u Y v 1 z ≤ 0 := by
  intro z hz hm
  rw [← hx.image] at hz
  obtain ⟨a, ha, rfl⟩ := hz
  exact cover.gap_at_min hx hk hC hs ha (hbox ha) hm

end MinimizerCover

def upperProbe (left : ℝ → Bool) : ℕ → ℝ → ℝ → ℝ
  | 0, a, b => (a + b) / 2
  | n + 1, a, b =>
    let m := (a + b) / 2
    if left m then upperProbe left n a m else upperProbe left n m b

theorem upperProbe_mem (left : ℝ → Bool) (n : ℕ) {a b : ℝ} (hab : a ≤ b) :
    upperProbe left n a b ∈ Icc a b := by
  induction n generalizing a b with
  | zero => exact ⟨by rw [upperProbe]; linarith, by rw [upperProbe]; linarith⟩
  | succ n ih =>
    have hl : a ≤ (a + b) / 2 := by linarith
    have hr : (a + b) / 2 ≤ b := by linarith
    simp only [upperProbe]
    split
    · exact Icc_subset_Icc le_rfl hr (ih hl)
    · exact Icc_subset_Icc hl le_rfl (ih hr)

variable {M : MatchingRootBounds} {P : ProfileBounds M}
local notation "T" => r0_of M.a0
local notation "C" => M.C_circ

theorem TimeLeaf.lower_of_cover {m lo hi : ℝ} (hb : T ≤ D.b) (hr : r ≤ π - D.b)
    (hx : Parametrizes D T (max T r) x)
    (hk : ∀ z ∈ D.X (max T r), HasDerivWithinAt (D.k (max T r)) (k' z) (D.X (max T r)) z)
    (hbox : Icc T (π - T) ⊆ Icc lo hi)
    (cover : MinimizerCover D w T C u (testY T m) (max T r) x k' lo hi) :
    TimeLeaf M P D w u l r := by
  have hC : C ≠ 0 := by
    have h := M.hC_lo
    unfold C_lo15 at h
    linarith
  exact .lower_of_gap hb hr (cover.all_min hbox hx hk hC (Candidates.sin_tau_pos hb hr))

theorem TimeLeaf.upper_of_param {m a g : ℝ} (hb : D.b ∈ Ico T π)
    (hx : Parametrizes D T (D.σ T r) x) (ha : a ∈ Icc T (π - T))
    (S : GapSegment w u (x a)) (he : S.z₀ = x a)
    (hgap : ∀ q ∈ Ioo (0 : ℝ) 1, S.gapForm D C (testY T m) g (D.σ T r) (-1) k' q ≤ 0) :
    TimeLeaf M P D w u l r :=
  .upper_of_centered S hb (hx.mapsTo ha) he hgap

end

end DelaunayDirect.SignChanges
