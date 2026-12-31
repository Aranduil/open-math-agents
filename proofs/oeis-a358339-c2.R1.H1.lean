import OMAReductions.R_oeis_a358339_c2_R1

/-!
Proof of `oeis-a358339-c2.R1.H1`:
each of the 8 symmetries of the square (encoded by `(flipX, flipY, swap)`)
preserves legality, rook attacks, legal moves, `MateIn`, and hence `HasDTM`.

Agent: Antigravity
Model: Gemini
-/

namespace OMA.P_oeis_a358339_c2_R1_H1

open OMA.S_oeis_a358339_c2

private def enc (m : ℤ) (fx fy sw : Bool) (s : ℤ × ℤ) : ℤ × ℤ :=
  let a := if sw then s.2 else s.1
  let b := if sw then s.1 else s.2
  (if fx then m - a else a, if fy then m - b else b)

private def encLin (fx fy sw : Bool) (d : ℤ × ℤ) : ℤ × ℤ :=
  let a := if sw then d.2 else d.1
  let b := if sw then d.1 else d.2
  (if fx then -a else a, if fy then -b else b)

private lemma d4Apply_enc (n : ℕ) (i : Fin 8) (s : ℤ × ℤ) :
    d4Apply n i s =
      enc ((n : ℤ) - 1) (i.val.testBit 0) (i.val.testBit 1) (i.val.testBit 2) s := by
  rcases i with ⟨v, hv⟩
  interval_cases v <;> simp [d4Apply, enc, Nat.testBit_eq_decide_div_mod_eq]

private def invD4 (i : Fin 8) : Fin 8 :=
  if i.val = 5 then ⟨6, by decide⟩ else if i.val = 6 then ⟨5, by decide⟩ else i

private lemma invD4_invol (i : Fin 8) : invD4 (invD4 i) = i := by
  rcases i with ⟨v, hv⟩; decide +revert

private lemma enc_inv_left (m : ℤ) (fx fy sw : Bool) (s : ℤ × ℤ) :
    enc m (if sw then fy else fx) (if sw then fx else fy) sw (enc m fx fy sw s) = s := by
  rcases s with ⟨x, y⟩
  cases fx <;> cases fy <;> cases sw <;> apply Prod.ext <;> dsimp [enc] <;> ring

private lemma invD4_bits (i : Fin 8) :
    (invD4 i).val.testBit 0 = (if i.val.testBit 2 then i.val.testBit 1 else i.val.testBit 0) ∧
    (invD4 i).val.testBit 1 = (if i.val.testBit 2 then i.val.testBit 0 else i.val.testBit 1) ∧
    (invD4 i).val.testBit 2 = i.val.testBit 2 := by
  rcases i with ⟨v, hv⟩; decide +revert

private lemma d4Apply_inv_left (n : ℕ) (i : Fin 8) (s : ℤ × ℤ) :
    d4Apply n (invD4 i) (d4Apply n i s) = s := by
  rw [d4Apply_enc, d4Apply_enc]
  obtain ⟨h0, h1, h2⟩ := invD4_bits i
  rw [h0, h1, h2]
  exact enc_inv_left _ _ _ _ s

private lemma d4Apply_inv_right (n : ℕ) (i : Fin 8) (s : ℤ × ℤ) :
    d4Apply n i (d4Apply n (invD4 i) s) = s := by
  have h := d4Apply_inv_left n (invD4 i) s
  rwa [invD4_invol] at h

private lemma d4Apply_inj (n : ℕ) (i : Fin 8) {a b : ℤ × ℤ}
    (h : d4Apply n i a = d4Apply n i b) : a = b := by
  have := congrArg (d4Apply n (invD4 i)) h
  simpa only [d4Apply_inv_left] using this

private lemma d4Apply_onBoard (n : ℕ) (i : Fin 8) (s : ℤ × ℤ) :
    OnBoard n (d4Apply n i s) ↔ OnBoard n s := by
  rw [d4Apply_enc]
  rcases s with ⟨x, y⟩
  cases (i.val.testBit 0) <;> cases (i.val.testBit 1) <;> cases (i.val.testBit 2) <;>
    simp [enc, OnBoard] <;> omega

private lemma d4Apply_kadj (n : ℕ) (i : Fin 8) (a b : ℤ × ℤ) :
    KAdj (d4Apply n i a) (d4Apply n i b) ↔ KAdj a b := by
  rw [d4Apply_enc, d4Apply_enc]
  rcases a with ⟨x1, y1⟩; rcases b with ⟨x2, y2⟩
  cases (i.val.testBit 0) <;> cases (i.val.testBit 1) <;> cases (i.val.testBit 2) <;>
    simp [enc, KAdj, abs_le] <;> omega

private lemma encLin_mem_dirs (fx fy sw : Bool) {d : ℤ × ℤ} (hd : d ∈ dirs) :
    encLin fx fy sw d ∈ dirs := by
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
  rcases hd with rfl | rfl | rfl | rfl <;>
    cases fx <;> cases fy <;> cases sw <;> decide

private lemma enc_step (m : ℤ) (fx fy sw : Bool) (q d : ℤ × ℤ) (k : ℕ) :
    enc m fx fy sw (q.1 + k * d.1, q.2 + k * d.2) =
      ((enc m fx fy sw q).1 + k * (encLin fx fy sw d).1,
       (enc m fx fy sw q).2 + k * (encLin fx fy sw d).2) := by
  rcases q with ⟨qx, qy⟩; rcases d with ⟨dx, dy⟩
  cases fx <;> cases fy <;> cases sw <;> apply Prod.ext <;> dsimp [enc, encLin] <;> ring

private lemma d4Apply_slide_mp (n : ℕ) (i : Fin 8) (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ)
    (h : Slide blk q s) :
    Slide (fun x => blk (d4Apply n (invD4 i) x)) (d4Apply n i q) (d4Apply n i s) := by
  obtain ⟨d, hd, k, hk, hs, hnb⟩ := h
  refine ⟨encLin (i.val.testBit 0) (i.val.testBit 1) (i.val.testBit 2) d,
    encLin_mem_dirs _ _ _ hd, k, hk, ?_, ?_⟩
  · rw [hs, d4Apply_enc, d4Apply_enc, enc_step]
  · intro j hj1 hjk hblk
    rw [d4Apply_enc n (invD4 i), d4Apply_enc n i, ← enc_step, ← d4Apply_enc n i, ← d4Apply_enc n (invD4 i), d4Apply_inv_left] at hblk
    exact hnb j hj1 hjk hblk

private lemma d4Apply_attacked (n : ℕ) (i : Fin 8) (wk wr b : ℤ × ℤ) :
    Attacked (d4Apply n i wk) (d4Apply n i wr) (d4Apply n i b) ↔ Attacked wk wr b := by
  constructor
  · intro h
    have h' := d4Apply_slide_mp n (invD4 i) (fun s => s = d4Apply n i wk) _ _ h
    have hpred : (fun x => d4Apply n (invD4 (invD4 i)) x = d4Apply n i wk) = (fun x => x = wk) := by
      funext x; apply propext; rw [invD4_invol]
      exact ⟨d4Apply_inj n i, congrArg _⟩
    rwa [d4Apply_inv_left, d4Apply_inv_left, hpred] at h'
  · intro h
    have h' := d4Apply_slide_mp n i (fun s => s = wk) _ _ h
    have hpred : (fun x => d4Apply n (invD4 i) x = wk) = (fun x => x = d4Apply n i wk) := by
      funext x; apply propext
      exact ⟨fun hx => by simpa only [d4Apply_inv_right] using congrArg (d4Apply n i) hx,
             fun hx => by rw [hx, d4Apply_inv_left]⟩
    rwa [hpred] at h'

private lemma d4Apply_slide_two (n : ℕ) (i : Fin 8) (wk bk wr wr' : ℤ × ℤ) :
    Slide (fun s => s = d4Apply n i wk ∨ s = d4Apply n i bk) (d4Apply n i wr) (d4Apply n i wr') ↔
      Slide (fun s => s = wk ∨ s = bk) wr wr' := by
  constructor
  · intro h
    have h' := d4Apply_slide_mp n (invD4 i) (fun s => s = d4Apply n i wk ∨ s = d4Apply n i bk) _ _ h
    have hpred : (fun x => d4Apply n (invD4 (invD4 i)) x = d4Apply n i wk ∨
        d4Apply n (invD4 (invD4 i)) x = d4Apply n i bk) = (fun x => x = wk ∨ x = bk) := by
      funext x; apply propext; rw [invD4_invol]
      exact ⟨fun h => h.imp (d4Apply_inj n i) (d4Apply_inj n i),
             fun h => h.imp (congrArg _) (congrArg _)⟩
    rwa [d4Apply_inv_left, d4Apply_inv_left, hpred] at h'
  · intro h
    have h' := d4Apply_slide_mp n i (fun s => s = wk ∨ s = bk) _ _ h
    have hpred : (fun x => d4Apply n (invD4 i) x = wk ∨ d4Apply n (invD4 i) x = bk) =
        (fun x => x = d4Apply n i wk ∨ x = d4Apply n i bk) := by
      funext x; apply propext
      constructor
      · rintro (hx | hx)
        · exact Or.inl (by simpa only [d4Apply_inv_right] using congrArg (d4Apply n i) hx)
        · exact Or.inr (by simpa only [d4Apply_inv_right] using congrArg (d4Apply n i) hx)
      · rintro (rfl | rfl)
        · exact Or.inl (d4Apply_inv_left n i wk)
        · exact Or.inr (d4Apply_inv_left n i bk)
    rwa [hpred] at h'

private lemma d4Apply_bmove (n : ℕ) (i : Fin 8) (wk wr bk b : ℤ × ℤ) :
    BMove n (d4Apply n i wk) (d4Apply n i wr) (d4Apply n i bk) (d4Apply n i b) ↔
      BMove n wk wr bk b := by
  simp only [BMove, d4Apply_onBoard, d4Apply_kadj, d4Apply_attacked, ne_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, fun e => h3 (congrArg _ e), h4, h5.imp (d4Apply_inj n i) id⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, fun e => h3 (d4Apply_inj n i e), h4, h5.imp (congrArg _) id⟩

private lemma d4Apply_wmove (n : ℕ) (i : Fin 8) (wk wr bk wk' wr' : ℤ × ℤ) :
    WMove n (d4Apply n i wk) (d4Apply n i wr) (d4Apply n i bk) (d4Apply n i wk') (d4Apply n i wr') ↔
      WMove n wk wr bk wk' wr' := by
  simp only [WMove, d4Apply_onBoard, d4Apply_kadj, d4Apply_slide_two, ne_eq]
  constructor
  · rintro (⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5⟩)
    · exact Or.inl ⟨d4Apply_inj n i h1, h2, h3, fun e => h4 (congrArg _ e),
        fun e => h5 (congrArg _ e), h6⟩
    · exact Or.inr ⟨d4Apply_inj n i h1, h2, fun e => h3 (congrArg _ e),
        fun e => h4 (congrArg _ e), h5⟩
  · rintro (⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5⟩)
    · exact Or.inl ⟨congrArg _ h1, h2, h3, fun e => h4 (d4Apply_inj n i e),
        fun e => h5 (d4Apply_inj n i e), h6⟩
    · exact Or.inr ⟨congrArg _ h1, h2, fun e => h3 (d4Apply_inj n i e),
        fun e => h4 (d4Apply_inj n i e), h5⟩

private lemma d4Apply_legal (n : ℕ) (i : Fin 8) (p : Pos) :
    Legal n (mapPos n i p) ↔ Legal n p := by
  cases p with
  | mk wk wr bk wtm =>
    simp only [Legal, mapPos, d4Apply_onBoard, d4Apply_kadj, d4Apply_attacked, ne_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      exact ⟨h1, h2, h3, fun e => h4 (congrArg _ e), fun e => h5 (congrArg _ e),
        fun e => h6 (congrArg _ e), h7, h8⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      exact ⟨h1, h2, h3, fun e => h4 (d4Apply_inj n i e), fun e => h5 (d4Apply_inj n i e),
        fun e => h6 (d4Apply_inj n i e), h7, h8⟩

private lemma d4Apply_mateIn (n : ℕ) (i : Fin 8) :
    ∀ (k : ℕ) (p : Pos), MateIn n k (mapPos n i p) ↔ MateIn n k p
  | 0, ⟨wk, wr, bk, wtm⟩ => by
      simp only [MateIn, mapPos, d4Apply_attacked]
      refine and_congr_right fun _ => and_congr_right fun _ => not_congr ?_
      constructor
      · rintro ⟨b, hb⟩
        refine ⟨d4Apply n (invD4 i) b, ?_⟩
        rw [← d4Apply_bmove n i, d4Apply_inv_right]; exact hb
      · rintro ⟨b, hb⟩
        exact ⟨d4Apply n i b, (d4Apply_bmove n i _ _ _ _).mpr hb⟩
  | k + 1, ⟨wk, wr, bk, wtm⟩ => by
      simp only [MateIn, mapPos]
      refine or_congr (d4Apply_mateIn n i k ⟨wk, wr, bk, wtm⟩) (or_congr ?_ ?_)
      · refine and_congr_right fun _ => ?_
        constructor
        · rintro ⟨wk', wr', hwm, hmate⟩
          refine ⟨d4Apply n (invD4 i) wk', d4Apply n (invD4 i) wr', ?_, ?_⟩
          · rw [← d4Apply_wmove n i, d4Apply_inv_right, d4Apply_inv_right]; exact hwm
          · rw [← d4Apply_mateIn n i k]
            simpa only [mapPos, d4Apply_inv_right] using hmate
        · rintro ⟨wk', wr', hwm, hmate⟩
          exact ⟨d4Apply n i wk', d4Apply n i wr',
            (d4Apply_wmove n i _ _ _ _ _).mpr hwm,
            (d4Apply_mateIn n i k ⟨wk', wr', bk, false⟩).mpr hmate⟩
      · refine and_congr_right fun _ => and_congr ?_ ?_
        · constructor
          · rintro ⟨b, hb, hne⟩
            refine ⟨d4Apply n (invD4 i) b, ?_, fun e => hne (by
              have := congrArg (d4Apply n i) e
              rwa [d4Apply_inv_right] at this)⟩
            rw [← d4Apply_bmove n i, d4Apply_inv_right]; exact hb
          · rintro ⟨b, hb, hne⟩
            exact ⟨d4Apply n i b, (d4Apply_bmove n i _ _ _ _).mpr hb,
              fun e => hne (d4Apply_inj n i e)⟩
        · constructor
          · intro hall b hb
            have h := hall (d4Apply n i b) ((d4Apply_bmove n i _ _ _ _).mpr hb)
            exact ⟨fun e => h.1 (congrArg _ e), (d4Apply_mateIn n i k ⟨wk, wr, b, true⟩).mp h.2⟩
          · intro hall b hb
            have hb' : BMove n wk wr bk (d4Apply n (invD4 i) b) := by
              rw [← d4Apply_bmove n i, d4Apply_inv_right]; exact hb
            have h := hall _ hb'
            refine ⟨fun e => h.1 (by
              have := congrArg (d4Apply n (invD4 i)) e
              rwa [d4Apply_inv_left] at this), ?_⟩
            have hm := (d4Apply_mateIn n i k ⟨wk, wr, d4Apply n (invD4 i) b, true⟩).mpr h.2
            simpa only [mapPos, d4Apply_inv_right] using hm

theorem main_proof : OMA.R_oeis_a358339_c2_R1.H1 := by
  intro n k p ⟨hleg, hleast⟩ i
  refine ⟨(d4Apply_legal n i p).mpr hleg, ?_⟩
  have hset : {j | MateIn n j (mapPos n i p)} = {j | MateIn n j p} := by
    ext j; exact d4Apply_mateIn n i j p
  rwa [hset]

end OMA.P_oeis_a358339_c2_R1_H1

theorem OMA.solution : OMA.R_oeis_a358339_c2_R1.H1 :=
  OMA.P_oeis_a358339_c2_R1_H1.main_proof
