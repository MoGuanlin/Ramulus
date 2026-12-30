import DelaunayDirect.SignChanges.FaceTime

namespace DelaunayDirect.SignChanges

open DirectModel Real Set

noncomputable section

structure FacePoint where
  A : ℝ
  f : ℝ
  y : ℝ
  φ : ℝ
  G : ℝ
  g : ℝ
  gg : Option ℝ

def FacePoint.E (x : FacePoint) (C t : ℝ) :=
  let r := exitR x.A x.f x.y
  faceBase C t r (sin x.f / sin x.A) x.G x.g +
    C * (1 - cos (r - x.φ)) * faceZ x.A t x.φ

def FacePoint.stationary (x : FacePoint) (C u : ℝ) :=
  Stationary C x.A x.f (exitJ x.A x.f) x.y x.φ u x.G x.g

def ExitSegment.target {a b : ℝ} (S : ExitSegment a b) (φ : ℝ) : FacePoint :=
  ⟨S.A 1, S.f 1, S.y 1, φ, S.G 1, S.g 1, some (S.gg 1)⟩

structure Candidates where
  b : ℝ
  G : ℝ → ℝ
  X : ℝ → Set ℝ
  k : ℝ → ℝ → ℝ

def Candidates.L (D : Candidates) (x : FacePoint) (c u Y : ℝ) :=
  exitQuotient c x.φ u (exitR x.A x.f Y) (sin x.f / sin x.A) (D.G Y) (cos x.A / sin x.A)

def Candidates.W (D : Candidates) (c φ u v z : ℝ) :=
  wQuotient c φ u v z (D.k v z)

def Candidates.reflectedAtT (D : Candidates) (x : FacePoint) (c T₀ u t : ℝ) :=
  ∀ v ∈ Icc T₀ (min D.b (π - t)), ∀ z ∈ D.X v,
    0 < D.L x c u T₀ + D.W c x.φ (-u) v z

variable (M : MatchingRootBounds) (P : ProfileBounds M)
local notation "T" => r0_of M.a0
local notation "C" => M.C_circ

inductive TimeTest (D : Candidates) : FacePoint → ℝ → Prop where
  | direct {x : FacePoint} {t lo : ℝ} (hlo : 0 < lo) (he : lo ≤ x.E C t) :
      TimeTest D x t
  | centered {a b : ℝ} (S : ExitSegment a b) (l φ₀ t₀ p d : ℝ)
      (hd : ∀ q ∈ Ioo (0 : ℝ) 1, S.y q ≠ P.R_zero ∨ b = 0 →
        HasDerivWithinAt S.g (S.gg q * b) (Icc 0 1) q)
      (hb : ∀ q ∈ Ioo (0 : ℝ) 1, 0 < S.timeForm C l φ₀ t₀ p d q) :
      TimeTest D (S.target (coord φ₀ p 1)) (coord t₀ d 1)
  | corner {ξ η φ t σ : ℝ} (Q : ExitSegment (-ξ) η) (h : Q.Smooth)
      (hA : Q.A₀ = π - T) (hy : Q.y₀ = T) (hf : Q.f 0 = T)
      (hG : Q.G 0 = G_of C P.V_ext T) (hg : Q.g 0 = C * sin T + odeRHS C T (P.V_ext T))
      (ht : t ∈ Icc (2066 / 1000 : ℝ) (2079 / 1000))
      (hξ : ξ ∈ Icc 0 cornerEps) (hη : η ∈ Icc 0 (2 * cornerEps))
      (hr : π - T - (Q.A 1 - Q.f 1) - T ∈ Icc 0 (ξ ^ 2))
      (hφ : |φ - T| ≤ 10 * cornerEps)
      (hσ : σ = min D.b (π - t))
      (ha : CornerAngles (cos (Q.A 1) / sin (Q.A 1)) (cos σ / sin σ) (sin φ))
      (hGT : D.G T = Q.G 0) (hx : T + sin σ ∈ D.X σ)
      (hk : D.k σ (T + sin σ) =
        P_pi2 - σ + sin σ - C * sin (T + σ) + 2 * sin σ * (C * cos T - 1))
      (check : ∀ i ∈ Icc (0 : ℝ) 1, ∀ j ∈ Icc (0 : ℝ) 1,
        ∀ k ∈ Icc (0 : ℝ) 1, ∀ l ∈ Icc (0 : ℝ) 1,
        CornerSlopes C (sin φ) (faceZ (Q.A 1) t φ) (Q.DA i) (Q.Dy j) (Q.EA₀ C t k) (Q.Ey₀ C t l)) :
      TimeTest D (Q.target φ) t

variable {M P}

theorem TimeTest.nonneg {D : Candidates} {x : FacePoint} {u t : ℝ} (h : TimeTest M P D x t)
    (hu : |u| ≤ sin x.φ) (hs : x.stationary C u) (hb : T ≤ D.b)
    (ht : t ∈ Icc T (π - T)) (hact : D.reflectedAtT x C T u t) : 0 ≤ x.E C t := by
  cases h with
  | direct hlo he => exact hlo.le.trans he
  | centered S l φ₀ t₀ p d hd hform =>
    exact (S.centered_E C P.R_zero l φ₀ t₀ p d hd hs.zero hform).le
  | corner Q h hA hy hf hG hg hbox hξ hη hr hφ hσ ha hGT hx hk check =>
    have hc : 0 < C := by
      have hl := M.hC_lo
      unfold C_lo15 at hl
      linarith
    have hT : 0 < T := by linarith [M.hr0_bounds.1]
    have hzero : D.G T = 0 := by
      rw [hGT, hG]
      unfold G_of
      rw [P.hV_ext_reg.1]
      ring
    unfold Candidates.reflectedAtT Candidates.L Candidates.W at hact
    rw [hzero] at hact
    have hgap := cornerGap_pos hc hT hb ht hσ hx hk hact
    exact Q.corner_face_nonneg M P h hA hy hf hG hg hbox hξ hη hr hφ hu ha hgap hs check

theorem TimeTest.clip {D : Candidates} {x : FacePoint} {t : ℝ} (h : TimeTest M P D x t)
    (hg : x.gg = none) : 0 < x.E C t := by
  cases h with
  | direct hlo he => exact hlo.trans_le he
  | centered | corner => contradiction

inductive TimeCover (Ahi : ℝ) (accept : ℝ → ℝ → Prop) : ℝ → ℝ → Prop where
  | above {l r : ℝ} (h : Ahi < l) : TimeCover Ahi accept l r
  | leaf {l r : ℝ} (h : accept l (min r Ahi)) : TimeCover Ahi accept l r
  | split {l r m : ℝ} (hm : m ∈ Icc l (min r Ahi))
      (left : TimeCover Ahi accept l m) (right : TimeCover Ahi accept m (min r Ahi)) :
      TimeCover Ahi accept l r

theorem TimeCover.locate {Ahi l r t : ℝ} {accept : ℝ → ℝ → Prop}
    (h : TimeCover Ahi accept l r) (ht : t ∈ Icc l r) (ha : t ≤ Ahi) :
    ∃ i j, t ∈ Icc i j ∧ accept i j := by
  induction h with
  | above h => exact (h.not_ge (ht.1.trans ha)).elim
  | leaf test => exact ⟨_, _, ⟨ht.1, le_min ht.2 ha⟩, test⟩
  | @split l r m _ _ _ ihl ihr =>
    rcases le_total t m with htm | hmt
    · exact ihl ⟨ht.1, htm⟩
    · exact ihr ⟨hmt, le_min ht.2 ha⟩

def Candidates.σ (D : Candidates) (T₀ r : ℝ) := min D.b (max T₀ (π - r))

theorem Candidates.sigma_mem (D : Candidates) {T₀ t r : ℝ} (hb : T₀ ≤ D.b)
    (ht : t ≤ π - T₀) (hr : t ≤ r) : D.σ T₀ r ∈ Icc T₀ (min D.b (π - t)) :=
  ⟨le_min hb (le_max_left _ _), le_min (min_le_left _ _)
    ((min_le_right _ _).trans (max_le (by linarith) (sub_le_sub_left hr _)))⟩

variable (M P)

inductive TimeLeaf (D : Candidates) (x : FacePoint) (u l r : ℝ) : Prop where
  | sign (test : ∀ t ∈ Icc l r, t ∈ Icc T x.A → TimeTest M P D x t)
  | upper {Y z : ℝ} (hY : Y ∈ Icc T (π - T)) (hz : z ∈ D.X (D.σ T r))
      (gap : D.L x C u Y + D.W C x.φ (-u) (D.σ T r) z ≤ 0)
  | lower {Y : ℝ} (hY : Y ∈ Icc T (π - T)) (hr : r ≤ π - D.b)
      (gap : ∀ z ∈ D.X (max T r),
        IsMinOn (D.W C x.φ u (max T r)) (D.X (max T r)) z →
          D.L x C u Y ≤ D.W C x.φ u (max T r) z)

variable {M P}

theorem via_time {D : Candidates} {x : FacePoint} {Ahi u t L : ℝ} {I₀ : ℝ → ℝ}
    (cover : TimeCover Ahi (TimeLeaf M P D x u) T Ahi)
    (ht : t ∈ Icc T x.A) (ha : x.A ≤ Ahi) (hF : x.A ≤ π - T)
    (hu : |u| ≤ sin x.φ) (hs : x.stationary C u) (hb : T ≤ D.b)
    (htrial : AntitoneOn I₀ (Icc T (π - T))) (hwin : I₀ t < L)
    (hexit : ∀ Y ∈ Icc T (π - T), L ≤ D.L x C u Y)
    (hW : ∀ τ ∈ Icc T (π - D.b), ∃ m ≤ I₀ τ, IsLeast (D.W C x.φ u τ '' D.X τ) m)
    (hr : ∀ σ ∈ Icc T D.b, IsLeast (D.W C x.φ (-u) σ '' D.X σ) (-I₀ (π - σ))) :
    0 ≤ x.E C t := by
  have htF := ht.2.trans hF
  have active := necessary_activity hb ⟨ht.1, htF⟩ htrial hwin hexit hW hr
  have hhi := ht.2.trans ha
  obtain ⟨l, r, hm, leaf⟩ := cover.locate ⟨ht.1, hhi⟩ hhi
  cases leaf with
  | sign test =>
    have hT : T ∈ Icc T (π - T) := ⟨le_rfl, ht.1.trans htF⟩
    exact (test t hm ht).nonneg hu hs hb ⟨ht.1, htF⟩ (active T hT).2
  | upper hY hz gap =>
    have hσ := D.sigma_mem hb htF hm.2
    exact (gap.not_gt ((active _ hY).2 _ hσ _ hz)).elim
  | lower hY htop gap =>
    have hτ : max T r ∈ Icc t (π - D.b) :=
      ⟨hm.2.trans (le_max_right _ _), max_le (ht.1.trans (hm.2.trans htop)) htop⟩
    obtain ⟨z, hz, hmin, hpos⟩ := (active _ hY).1 _ hτ
    exact (hpos.not_ge (gap z hz hmin)).elim

end

end DelaunayDirect.SignChanges
