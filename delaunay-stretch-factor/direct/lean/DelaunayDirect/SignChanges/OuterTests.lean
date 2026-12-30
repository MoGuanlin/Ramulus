import DelaunayDirect.SignChanges.TimeCover

namespace DelaunayDirect.SignChanges

open DirectModel Real Set

noncomputable section

structure HeightRanges where
  yf : Set ℝ
  H : Set ℝ
  N : Set ℝ
  product : Set ℝ
  ct : Set ℝ
  hh : Set ℝ
  quotient : Set ℝ
  recovered : Set ℝ

namespace HeightRanges

variable (B : HeightRanges)

def Encloses (C : ℝ) (x : FacePoint) (u : ℝ) : Prop :=
  let n := stationN C x.f x.y x.g
  let c := cos (exitR x.A x.f x.y - x.φ)
  let h := cos x.A * cos x.φ + sin x.A * u
  x.y + x.f ∈ B.yf ∧ stationH C x.A x.f (exitJ x.A x.f) x.y x.φ x.G x.g ∈ B.H ∧
    n ∈ B.N ∧ h * c ∈ B.product ∧ c ∈ B.ct ∧ h ∈ B.hh ∧
    (0 ∉ B.ct → n / c ∈ B.quotient ∧
      ∀ v ∈ B.quotient ∩ Icc (-1) 1, (v - cos x.A * cos x.φ) / sin x.A ∈ B.recovered)

def keep : Set ℝ :=
  {u | (∃ v ∈ B.yf, v ≤ π) ∧ 0 ∈ B.H ∧ (B.N ∩ B.product).Nonempty ∧
    (0 ∉ B.ct → (B.quotient ∩ B.hh).Nonempty ∧
      (B.quotient ∩ Icc (-1) 1).Nonempty ∧ u ∈ B.recovered)}

theorem mem_keep {C u : ℝ} {x : FacePoint} (hb : B.Encloses C x u)
    (ha : 0 < sin x.A) (hu : |u| ≤ sin x.φ) (hs : x.stationary C u) : u ∈ B.keep := by
  obtain ⟨hy, hz, hn, hp, hc, hh, hdiv⟩ := hb
  refine ⟨⟨_, hy, hs.feasible⟩, hs.zero ▸ hz, ⟨_, hn, hs.product.symm ▸ hp⟩, ?_⟩
  intro hct
  have hne : cos (exitR x.A x.f x.y - x.φ) ≠ 0 := fun he => hct (he ▸ hc)
  obtain ⟨hq, hrec⟩ := hdiv hct
  obtain ⟨hball, he⟩ := hs.height ha hu hne
  refine ⟨⟨_, hq, ?_⟩, ⟨_, hq, hball⟩, he.symm ▸ hrec _ ⟨hq, hball⟩⟩
  rwa [hs.product, mul_div_cancel_right₀ _ hne]

theorem discard {U : Set ℝ}
    (fail : (∀ v ∈ B.yf, π < v) ∨ 0 ∉ B.H ∨ Disjoint B.N B.product ∨
      (0 ∉ B.ct ∧ (Disjoint B.quotient B.hh ∨ Disjoint B.quotient (Icc (-1) 1) ∨
        Disjoint B.recovered U))) : U ∩ B.keep = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro u ⟨hu, ⟨v, hv, hπ⟩, hz, ⟨n, hn, hp⟩, hdiv⟩
  rcases fail with h | h | h | ⟨hc, h⟩
  · exact (h v hv).not_ge hπ
  · exact h hz
  · exact disjoint_left.mp h hn hp
  · obtain ⟨⟨_, hq, hh⟩, ⟨_, hq', hb⟩, hrec⟩ := hdiv hc
    rcases h with h | h | h
    · exact disjoint_left.mp h hq hh
    · exact disjoint_left.mp h hq' hb
    · exact disjoint_left.mp h hrec hu

end HeightRanges

structure CenterRanges where
  ym : ℝ
  D : Set ℝ
  Y : Set ℝ
  hD : Convex ℝ D
  hY : Convex ℝ Y

namespace CenterRanges

variable (B : CenterRanges) (M : MatchingRootBounds) (P : ProfileBounds M)
local notation "T" => r0_of M.a0
local notation "C" => M.C_circ

inductive Encloses (m : ExitMode) : FacePoint → Prop where
  | segment {a b : ℝ} (S : ExitSegment a b) (φ₀ p : ℝ)
      (smooth : m ≠ .clip) (ha : S.A₀ ∈ Icc T (π - T))
      (hy : S.y₀ ∈ m.yRange T (π - T)) (hm : S.y₀ = B.ym)
      (hd : ∀ q ∈ Ioo (0 : ℝ) 1, S.y q ≠ P.R_zero ∨ b = 0 →
        HasDerivWithinAt S.g (S.gg q * b) (Icc 0 1) q)
      (hb : ∀ q ∈ Ioo (0 : ℝ) 1,
        S.H C (coord φ₀ p) 0 + S.HA C (coord φ₀ p q) q * a +
          S.Hφ C (coord φ₀ p q) q * p ∈ B.D ∧ S.Hy C (coord φ₀ p q) q ∈ B.Y) :
      Encloses m (S.target (coord φ₀ p 1))

def keep : Set ℝ :=
  {y | ∃ h ∈ B.D, ∃ d ∈ B.Y, h + d * (y - B.ym) = 0 ∧
    (0 ∉ B.Y → y = B.ym - h / d)}

variable {B M P}

theorem Encloses.mem_keep {m : ExitMode} {x : FacePoint} {u : ℝ}
    (he : B.Encloses M P m x) (hs : x.stationary C u) : x.y ∈ B.keep := by
  cases he with
  | @segment a b S φ₀ p _ _ _ hm hd hb =>
    obtain ⟨h, hh, d, hd', hz, hdiv⟩ := S.centered_H C P.R_zero φ₀ p B.hD B.hY hd hs.zero hb
    have hdelta : S.y 1 - B.ym = b := by simp [ExitSegment.y, coord, hm]
    exact ⟨h, hh, d, hd', by change h + d * (S.y 1 - B.ym) = 0; rwa [hdelta],
      fun hn => (hdiv (fun e => hn (e ▸ hd'))).trans (by rw [hm])⟩

end CenterRanges

end

end DelaunayDirect.SignChanges
