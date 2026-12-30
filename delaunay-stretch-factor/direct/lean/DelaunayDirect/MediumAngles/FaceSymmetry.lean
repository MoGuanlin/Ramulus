import DelaunayDirect.MediumAngles.PolynomialFace

namespace DelaunayDirect.MediumAngles

open DirectModel Real Set

noncomputable section

variable {p q : PhysState} {α h t a c : ℝ}

theorem closedFace_of_step (hp : p.IsPriced) (hq : q.IsPriced) (hf : IsFaceStep p q)
    (ha : q.alpha = p.alpha) : ClosedFace p q :=
  ⟨hp.isClosedPriced, hq.isClosedPriced, hf.2.2.1, ha.symm, hf.2.2.2⟩

theorem ClosedFace.t_le (hf : ClosedFace p q) : q.t ≤ p.t :=
  sub_nonneg.mp ((abs_nonneg _).trans hf.2.2.2.2)

theorem e_eq_sin_of_nonneg (hp : p.IsClosedPriced) (he : 0 ≤ p.e) : p.e = sin p.t :=
  (abs_of_nonneg he).symm.trans ((closedPriced_iff p).mp hp).2

theorem facePoint_closed (ht : t ∈ faceTimes α h) : (facePoint α h t).IsClosedPriced :=
  (closedPriced_iff _).mpr ⟨ht, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi ht.2.1.1 ht.2.1.2)⟩

theorem facePoint_eq (he : p.e = sin p.t) : facePoint p.alpha p.h p.t = p := by
  rw [facePoint, PhysState.alpha, ← he, add_sub_cancel_right]

theorem positive_face_le_of_mono {a c : ℝ} {K : PhysState → ℝ}
    (hm : ∀ α h, MonotoneOn (fun t => K (facePoint α h t)) (Icc a c ∩ faceTimes α h))
    (hf : ClosedFace p q) (hp : p.t ≤ c) (hq : a ≤ q.t)
    (ep : p.e = sin p.t) (eq : q.e = sin q.t) : K q ≤ K p := by
  have ht := hf.t_le
  obtain ⟨hp', hq', hh, ha, _⟩ := hf
  have mem {s : PhysState} (hs : s.IsClosedPriced) (he : s.e = sin s.t) :
      s.t ∈ faceTimes s.alpha s.h := by
    change ClosedAngles (s.alpha - sin s.t) s.t s.h
    rw [PhysState.alpha, ← he, add_sub_cancel_right]
    exact ((closedPriced_iff s).mp hs).1
  have hm' := hm p.alpha p.h ⟨⟨hq, ht.trans hp⟩, by rw [ha, hh]; exact mem hq' eq⟩
    ⟨⟨hq.trans ht, hp⟩, mem hp' ep⟩ ht
  dsimp only at hm'
  rwa [facePoint_eq ep, ha, hh, facePoint_eq eq] at hm'

theorem signed_face_le_of_mono {C : ℝ} {K : PhysState → ℝ}
    (hm : ∀ α h, MonotoneOn (fun t => K (facePoint α h t)) (Icc a c ∩ faceTimes α h))
    (hs : ∀ {x : PhysState}, x.IsClosedPriced → x.t ∈ Icc a c → 0 ≤ x.e →
      signedPrice C K x = K x)
    (hf : ClosedFace p q) (hp : p.t ≤ c) (hq : a ≤ q.t) (he : 0 ≤ p.e * q.e) :
    signedPrice C K q ≤ signedPrice C K p := by
  have pos {x y : PhysState} (f : ClosedFace x y) (hx : x.t ≤ c) (hy : a ≤ y.t)
      (ex : 0 ≤ x.e) (ey : 0 ≤ y.e) : signedPrice C K y ≤ signedPrice C K x := by
    rw [hs f.1 ⟨hy.trans f.t_le, hx⟩ ex, hs f.2.1 ⟨hy, f.t_le.trans hx⟩ ey]
    exact positive_face_le_of_mono hm f hx hy (e_eq_sin_of_nonneg f.1 ex)
      (e_eq_sin_of_nonneg f.2.1 ey)
  rcases mul_nonneg_iff.mp he with h | h
  · exact pos hf hp hq h.1 h.2
  rw [← signedPrice_reflect C p, ← signedPrice_reflect C q]
  exact pos (reflect_face hf) hp hq (neg_nonneg.mpr h.1) (neg_nonneg.mpr h.2)

theorem mem_faceTimes_supplement (ht : t ∈ faceTimes α h) : π - t ∈ faceTimes α (-h) := by
  have hs := supplement_closed (facePoint_closed ht)
  rw [supplement_facePoint] at hs
  exact ((closedPriced_iff _).mp hs).1

theorem monotoneOn_face_supplement {K K' : PhysState → ℝ}
    (hk : ∀ x, K' x = -K (supplement x))
    (hm : MonotoneOn (fun t => K (facePoint α (-h) t)) (Icc a c ∩ faceTimes α (-h))) :
    MonotoneOn (fun t => K' (facePoint α h t)) (Icc (π - c) (π - a) ∩ faceTimes α h) := by
  have hs : MapsTo (fun t => π - t) (Icc (π - c) (π - a) ∩ faceTimes α h)
      (Icc a c ∩ faceTimes α (-h)) := fun _ ht =>
    ⟨⟨le_sub_comm.mp ht.1.2, sub_le_comm.mp ht.1.1⟩, mem_faceTimes_supplement ht.2⟩
  intro x hx y hy hxy
  dsimp only
  rw [hk, hk, neg_le_neg_iff, supplement_facePoint, supplement_facePoint]
  exact hm (hs hy) (hs hx) (sub_le_sub_left hxy π)

end

end DelaunayDirect.MediumAngles
