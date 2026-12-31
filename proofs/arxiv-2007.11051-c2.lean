import OMAStatements.S_arxiv_2007_11051_c2
import Mathlib

/-!
Draconian sequences of outerplane graphs: the count form of Conjecture 36 of Davis and Chen,
arXiv:2007.11051.

Plan. For a set `s` of vertices, `Dr G s` is the finite set of draconian sequences of the part of
`G` on `s`.
* `rec_two`: if `w` has exactly the two neighbours `u, v` in the rest `H` and every tight set of
  `H` has `w`-defect at most one, then `D(G) = 2 D(H + uv) + D(H)`. `outer_tight` and `tight_ear`
  supply the condition for a corner `w` with no edge crossing `uv`; only here the drawing is used.
* `rec_one`: a vertex of degree one doubles the count. `Dr_of_not_conn`: it is zero if `s` is not
  connected.
* `exists_ear` finds such a corner `w`; `faces_erase`, `faces_tri`, `faces_sub` say how the bounded
  faces change.
* `core`: `D(G) * 2 ^ f = 2 ^ (n - 1) * (product of the face sizes)` for connected `G` with `f`
  bounded faces, together with Euler's formula, by induction.
* `ns_count`: the formula for a part without cut vertex. `blk_prod`: the count is multiplicative
  over blocks.
* `final` carries this over to the definitions of the statement.
-/

namespace OMA.P_arxiv_2007_11051_c2

open OMA.S_arxiv_2007_11051_c2
open Finset
open scoped Classical

section base
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def Nb (G : SimpleGraph V) (s I : Finset V) : Finset V :=
  s.filter fun y => ∃ x ∈ I, x = y ∨ G.Adj x y

noncomputable def Dr (G : SimpleGraph V) (s : Finset V) : Finset (V → ℤ) :=
  (Fintype.piFinset fun x => if x ∈ s then Icc (0:ℤ) s.card else {0}).filter fun a =>
    ∑ x ∈ s, a x = s.card - 1 ∧
      ∀ I, I ⊆ s → I.Nonempty → ∑ x ∈ I, a x ≤ ((Nb G s I).card : ℤ) - 1

lemma mem_Dr (G : SimpleGraph V) (s : Finset V) (hs : 1 ≤ s.card) (a : V → ℤ) :
    a ∈ Dr G s ↔ (∀ x, x ∉ s → a x = 0) ∧ ∑ x ∈ s, a x = s.card - 1 ∧
      ∀ I, I ⊆ s → I.Nonempty → ∑ x ∈ I, a x ≤ ((Nb G s I).card : ℤ) - 1 := by
  unfold Dr
  rw [mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun x hx => ?_, h2, h3⟩
    have := h1 x
    rw [if_neg hx] at this
    simpa using this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun x => ?_, h2, h3⟩
    by_cases hx : x ∈ s
    · rw [if_pos hx, mem_Icc]
      rcases Nat.eq_or_lt_of_le hs with h1s | hs
      · obtain ⟨y, rfl⟩ := card_eq_one.1 h1s.symm
        rw [mem_singleton] at hx
        subst hx
        simp only [sum_singleton, card_singleton, Nat.cast_one, sub_self] at h2
        rw [h2]; simp
      have hne : (s.erase x).Nonempty := by
        rw [← card_pos, card_erase_of_mem hx]; omega
      have e1 := h3 (s.erase x) (erase_subset _ _) hne
      have e2 := add_sum_erase s a hx
      have e3 : (Nb G s (s.erase x)).card ≤ s.card := card_le_card (filter_subset _ _)
      have e4 := h3 {x} (by simpa using hx) (by simp)
      have e5 : (Nb G s {x}).card ≤ s.card := card_le_card (filter_subset _ _)
      rw [sum_singleton] at e4
      have e3' : ((Nb G s (s.erase x)).card : ℤ) ≤ s.card := by exact_mod_cast e3
      have e5' : ((Nb G s {x}).card : ℤ) ≤ s.card := by exact_mod_cast e5
      constructor <;> linarith
    · rw [if_neg hx, h1 x hx]; simp

lemma forall_insert (S : Finset V) (x : V) (P : Finset V → Prop) :
    (∀ I, I ⊆ insert x S → I.Nonempty → P I) ↔
      (∀ I, I ⊆ S → I.Nonempty → P I) ∧ ∀ I, I ⊆ S → P (insert x I) := by
  constructor
  · intro h
    exact ⟨fun I hI hn => h I (hI.trans (subset_insert _ _)) hn,
      fun I hI => h _ (insert_subset_insert _ hI) (insert_nonempty _ _)⟩
  · rintro ⟨h1, h2⟩ I hI hn
    by_cases hx : x ∈ I
    · have := h2 (I.erase x) (by
        intro y hy
        have := hI (mem_of_mem_erase hy)
        rcases mem_insert.1 this with h | h
        · exact absurd h (ne_of_mem_erase hy)
        · exact h)
      rwa [insert_erase hx] at this
    · refine h1 I (fun y hy => ?_) hn
      rcases mem_insert.1 (hI hy) with h | h
      · exact absurd (h ▸ hy) hx
      · exact h

lemma forall_insert' (S : Finset V) (x : V) (P : Finset V → Prop) :
    (∀ I, I ⊆ insert x S → P I) ↔
      (∀ I, I ⊆ S → P I) ∧ ∀ I, I ⊆ S → P (insert x I) := by
  constructor
  · intro h
    exact ⟨fun I hI => h I (hI.trans (subset_insert _ _)),
      fun I hI => h _ (insert_subset_insert _ hI)⟩
  · rintro ⟨h1, h2⟩ I hI
    by_cases hx : x ∈ I
    · have := h2 (I.erase x) (by
        intro y hy
        have := hI (mem_of_mem_erase hy)
        rcases mem_insert.1 this with h | h
        · exact absurd h (ne_of_mem_erase hy)
        · exact h)
      rwa [insert_erase hx] at this
    · refine h1 I (fun y hy => ?_)
      rcases mem_insert.1 (hI hy) with h | h
      · exact absurd (h ▸ hy) hx
      · exact h

noncomputable def ind (p : Prop) : ℤ := if p then 1 else 0
lemma ind_le (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> simp
lemma ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> simp
lemma ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  unfold ind; split_ifs with h1 h2 <;> simp; exact h2 (h h1)

lemma c_congr {G G' : SimpleGraph V} (S J : Finset V)
    (h : ∀ x, ∀ y ∈ S, G'.Adj x y ↔ G.Adj x y) : ((Nb G' S J).card : ℤ) = (Nb G S J).card := by
  congr 2
  ext y
  simp only [Nb, mem_filter]
  refine and_congr_right fun hy => exists_congr fun x => and_congr_right fun _ => ?_
  rw [h x y hy]

/-- `J` covers `y` -/
def cov (G : SimpleGraph V) (J : Finset V) (y : V) : Prop := ∃ x ∈ J, x = y ∨ G.Adj x y

lemma card_Nb_insert (G : SimpleGraph V) (S J : Finset V) (y : V) (hy : y ∉ S) :
    ((Nb G (insert y S) J).card : ℤ) =
      (Nb G S J).card + ind (cov G J y) := by
  unfold Nb ind cov
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp [hy])]; push_cast; rfl
  · simp

/-- restriction to `S` -/
noncomputable def rs (S : Finset V) (a : V → ℤ) : V → ℤ := fun x => if x ∈ S then a x else 0

noncomputable def E (u v w : V) (b : V → ℤ) (t r j : ℤ) : V → ℤ := fun x =>
  if x = u then t else if x = v then r else if x = w then j else b x

lemma fib (S : Finset V) (u v w : V) (huv : u ≠ v) (T j lo hi : ℤ) (A : Finset (V → ℤ))
    (b : V → ℤ)
    (h : ∀ a, (a ∈ A ∧ rs S a = b) ↔ ∃ t, (lo ≤ t ∧ t ≤ hi) ∧ a = E u v w b t (T - t) j) :
    (A.filter fun a => rs S a = b).card = (hi + 1 - lo).toNat := by
  have : (A.filter fun a => rs S a = b) = (Icc lo hi).image fun t => E u v w b t (T - t) j := by
    ext a
    rw [mem_filter, h a, mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨t, mem_Icc.2 ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨t, mem_Icc.1 ht, rfl⟩
  rw [this, card_image_of_injective, Int.card_Icc]
  intro t t' h
  have := congrFun h u
  simpa [E] using this

section two
variable (G : SimpleGraph V) (S : Finset V) (u v w : V)
  (hu : u ∉ S) (hv : v ∉ S) (huv : u ≠ v) (hw : w ∉ S) (hwu : w ≠ u) (hwv : w ≠ v)

noncomputable def c (J : Finset V) : ℤ := (Nb G S J).card

include hu hv huv in
lemma mem_two (b : V → ℤ) (hb : ∀ x, x ∉ S → b x = 0) (t r : ℤ) (hww : w ∉ S) (hwu : w ≠ u) (hwv : w ≠ v) :
    E u v w b t r 0 ∈ Dr G (insert u (insert v S)) ↔
      t + r = S.card + 1 - ∑ x ∈ S, b x ∧
      (∀ I, I ⊆ S → I.Nonempty →
        ∑ x ∈ I, b x ≤ c G S I + ind (cov G I u) + ind (cov G I v) - 1) ∧
      (∀ I, I ⊆ S → t + ∑ x ∈ I, b x ≤ c G S (insert u I) + ind (cov G (insert u I) v)) ∧
      (∀ I, I ⊆ S → r + ∑ x ∈ I, b x ≤ c G S (insert v I) + ind (cov G (insert v I) u)) ∧
      (∀ I, I ⊆ S → t + r + ∑ x ∈ I, b x ≤ c G S (insert u (insert v I)) + 1) := by
  have hu' : u ∉ insert v S := by simp [huv, hu]
  have hcard : (insert u (insert v S)).card = S.card + 2 := by
    rw [card_insert_of_notMem hu', card_insert_of_notMem hv]
  rw [mem_Dr _ _ (by omega), forall_insert, forall_insert, forall_insert', hcard]
  have sE : ∀ I, I ⊆ S → ∑ x ∈ I, E u v w b t r 0 x = ∑ x ∈ I, b x := by
    intro I hI
    refine sum_congr rfl fun x hx => ?_
    have hxS := hI hx
    unfold E
    rw [if_neg (by rintro rfl; exact hu hxS), if_neg (by rintro rfl; exact hv hxS),
      if_neg (by rintro rfl; exact hww hxS)]
  have sv : ∀ I, I ⊆ S → ∑ x ∈ insert v I, E u v w b t r 0 x = r + ∑ x ∈ I, b x := by
    intro I hI
    rw [sum_insert (fun h => hv (hI h)), sE I hI]
    simp [E, huv.symm]
  have su : ∀ I, I ⊆ S → ∑ x ∈ insert u I, E u v w b t r 0 x = t + ∑ x ∈ I, b x := by
    intro I hI
    rw [sum_insert (fun h => hu (hI h)), sE I hI]
    simp [E]
  have suv : ∀ I, I ⊆ S → ∑ x ∈ insert u (insert v I), E u v w b t r 0 x = t + r + ∑ x ∈ I, b x := by
    intro I hI
    rw [sum_insert (by simp only [mem_insert, not_or]; exact ⟨huv, fun h => hu (hI h)⟩), sv I hI]
    simp [E]; ring
  have cN : ∀ J, ((Nb G (insert u (insert v S)) J).card : ℤ) =
      c G S J + ind (cov G J v) + ind (cov G J u) := by
    intro J
    rw [card_Nb_insert _ _ _ _ hu', card_Nb_insert _ _ _ _ hv]; rfl
  have i1 : ∀ J, ind (cov G (insert u J) u) = 1 := fun J => if_pos ⟨u, by simp, Or.inl rfl⟩
  have i2 : ∀ J, ind (cov G (insert v J) v) = 1 := fun J => if_pos ⟨v, by simp, Or.inl rfl⟩
  have i3 : ∀ J, ind (cov G (insert u (insert v J)) v) = 1 :=
    fun J => if_pos ⟨v, by simp, Or.inl rfl⟩
  have h0 : ∀ x, x ∉ insert u (insert v S) → E u v w b t r 0 x = 0 := by
    intro x hx
    simp only [mem_insert, not_or] at hx
    unfold E
    rw [if_neg hx.1, if_neg hx.2.1]
    split_ifs
    · rfl
    · exact hb x hx.2.2
  rw [suv S subset_rfl]
  push_cast
  constructor
  · rintro ⟨-, h1, ⟨h2, h3⟩, h4, h5⟩
    refine ⟨by linarith, fun I hI hn => ?_, fun I hI => ?_, fun I hI => ?_, fun I hI => ?_⟩
    · have := h2 I hI hn; rw [sE I hI, cN] at this; linarith
    · have := h4 I hI; rw [su I hI, cN, i1] at this; linarith
    · have := h3 I hI; rw [sv I hI, cN, i2] at this; linarith
    · have := h5 I hI; rw [suv I hI, cN, i1, i3] at this; linarith
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h0, by linarith, ⟨fun I hI hn => ?_, fun I hI => ?_⟩, fun I hI => ?_, fun I hI => ?_⟩
    · have := h2 I hI hn; rw [sE I hI, cN]; linarith
    · have := h4 I hI; rw [sv I hI, cN, i2]; linarith
    · have := h3 I hI; rw [su I hI, cN, i1]; linarith
    · have := h5 I hI; rw [suv I hI, cN, i1, i3]; linarith

include hu hv huv in
/-- three added vertices, `w` adjacent exactly to `u` and `v` -/
lemma mem_three (b : V → ℤ) (hb : ∀ x, x ∉ S → b x = 0) (t r j : ℤ) (hww : w ∉ S)
    (hwu : w ≠ u) (hwv : w ≠ v)
    (hN : ∀ x ∈ insert u (insert v S), G.Adj w x ↔ x = u ∨ x = v) :
    E u v w b t r j ∈ Dr G (insert w (insert u (insert v S))) ↔
      t + r + j = S.card + 2 - ∑ x ∈ S, b x ∧
      (∀ I, I ⊆ S → I.Nonempty →
        ∑ x ∈ I, b x ≤ c G S I + ind (cov G I u) + ind (cov G I v) - 1) ∧
      (∀ I, I ⊆ S → t + ∑ x ∈ I, b x ≤ c G S (insert u I) + ind (cov G (insert u I) v) + 1) ∧
      (∀ I, I ⊆ S → r + ∑ x ∈ I, b x ≤ c G S (insert v I) + ind (cov G (insert v I) u) + 1) ∧
      (∀ I, I ⊆ S → t + r + ∑ x ∈ I, b x ≤ c G S (insert u (insert v I)) + 2) ∧
      (∀ I, I ⊆ S → j + ∑ x ∈ I, b x ≤ c G S I + 2) ∧
      (∀ I, I ⊆ S → t + j + ∑ x ∈ I, b x ≤ c G S (insert u I) + 2) ∧
      (∀ I, I ⊆ S → r + j + ∑ x ∈ I, b x ≤ c G S (insert v I) + 2) ∧
      (∀ I, I ⊆ S → t + r + j + ∑ x ∈ I, b x ≤ c G S (insert u (insert v I)) + 2) := by
  have hu' : u ∉ insert v S := by simp [huv, hu]
  have hw' : w ∉ insert u (insert v S) := by simp [hwu, hwv, hww]
  have hcard : (insert w (insert u (insert v S))).card = S.card + 3 := by
    rw [card_insert_of_notMem hw', card_insert_of_notMem hu', card_insert_of_notMem hv]
  rw [mem_Dr _ _ (by omega), forall_insert, forall_insert, forall_insert, forall_insert',
    forall_insert', forall_insert', forall_insert', hcard]
  have sE : ∀ I, I ⊆ S → ∑ x ∈ I, E u v w b t r j x = ∑ x ∈ I, b x := by
    intro I hI
    refine sum_congr rfl fun x hx => ?_
    have hxS := hI hx
    unfold E
    rw [if_neg (by rintro rfl; exact hu hxS), if_neg (by rintro rfl; exact hv hxS),
      if_neg (by rintro rfl; exact hww hxS)]
  have sv : ∀ I, I ⊆ S → ∑ x ∈ insert v I, E u v w b t r j x = r + ∑ x ∈ I, b x := by
    intro I hI
    rw [sum_insert (fun h => hv (hI h)), sE I hI]
    simp [E, huv.symm]
  have su : ∀ I, I ⊆ S → ∑ x ∈ insert u I, E u v w b t r j x = t + ∑ x ∈ I, b x := by
    intro I hI
    rw [sum_insert (fun h => hu (hI h)), sE I hI]
    simp [E]
  have suv : ∀ I, I ⊆ S → ∑ x ∈ insert u (insert v I), E u v w b t r j x = t + r + ∑ x ∈ I, b x := by
    intro I hI
    rw [sum_insert (by simp only [mem_insert, not_or]; exact ⟨huv, fun h => hu (hI h)⟩), sv I hI]
    simp [E]; ring
  have sw : ∀ J, J ⊆ insert u (insert v S) → ∑ x ∈ insert w J, E u v w b t r j x =
      j + ∑ x ∈ J, E u v w b t r j x := by
    intro J hJ
    rw [sum_insert (fun h => hw' (hJ h))]
    simp [E, hwu, hwv]
  have cN : ∀ J, ((Nb G (insert w (insert u (insert v S))) J).card : ℤ) =
      c G S J + ind (cov G J v) + ind (cov G J u) + ind (cov G J w) := by
    intro J
    rw [card_Nb_insert _ _ _ _ hw', card_Nb_insert _ _ _ _ hu', card_Nb_insert _ _ _ _ hv]; rfl
  have i1 : ∀ J, ind (cov G (insert u J) u) = 1 := fun J => if_pos ⟨u, by simp, Or.inl rfl⟩
  have i2 : ∀ J, ind (cov G (insert v J) v) = 1 := fun J => if_pos ⟨v, by simp, Or.inl rfl⟩
  have i3 : ∀ J, ind (cov G (insert u (insert v J)) v) = 1 :=
    fun J => if_pos ⟨v, by simp, Or.inl rfl⟩
  have awu : G.Adj w u := (hN u (by simp)).2 (Or.inl rfl)
  have awv : G.Adj w v := (hN v (by simp)).2 (Or.inr rfl)
  have k1 : ∀ J, ind (cov G (insert w J) u) = 1 := fun J => if_pos ⟨w, by simp, Or.inr awu⟩
  have k2 : ∀ J, ind (cov G (insert w J) v) = 1 := fun J => if_pos ⟨w, by simp, Or.inr awv⟩
  have k3 : ∀ J, ind (cov G (insert w J) w) = 1 := fun J => if_pos ⟨w, by simp, Or.inl rfl⟩
  have k4 : ∀ J, ind (cov G (insert u J) w) = 1 := fun J => if_pos ⟨u, by simp, Or.inr awu.symm⟩
  have k5 : ∀ J, ind (cov G (insert v J) w) = 1 := fun J => if_pos ⟨v, by simp, Or.inr awv.symm⟩
  have k6 : ∀ I, I ⊆ S → ind (cov G I w) = 0 := by
    intro I hI
    refine if_neg ?_
    rintro ⟨x, hx, h | h⟩
    · exact hww (h ▸ hI hx)
    · have := (hN x (by simp [hI hx])).1 h.symm
      rcases this with rfl | rfl
      · exact hu (hI hx)
      · exact hv (hI hx)
  have cw : ∀ J, c G S (insert w J) = c G S J := by
    intro J
    unfold c Nb
    congr 2
    refine filter_congr fun y hy => ?_
    constructor
    · rintro ⟨x, hx, h⟩
      rcases mem_insert.1 hx with rfl | hx
      · rcases h with rfl | h
        · exact absurd hy hww
        · have := (hN y (by simp [hy])).1 h
          rcases this with rfl | rfl
          · exact absurd hy hu
          · exact absurd hy hv
      · exact ⟨x, hx, h⟩
    · rintro ⟨x, hx, h⟩; exact ⟨x, by simp [hx], h⟩
  have h0 : ∀ x, x ∉ insert w (insert u (insert v S)) → E u v w b t r j x = 0 := by
    intro x hx
    simp only [mem_insert, not_or] at hx
    unfold E
    rw [if_neg hx.2.1, if_neg hx.2.2.1, if_neg hx.1]
    exact hb x hx.2.2.2
  have q1 : ∀ I, I ⊆ S → I ⊆ insert u (insert v S) := fun I hI x hx => by simp [hI hx]
  have q2 : ∀ I, I ⊆ S → insert v I ⊆ insert u (insert v S) := fun I hI x hx => by
    rcases mem_insert.1 hx with h | h
    · simp [h]
    · simp [hI h]
  have q3 : ∀ I, I ⊆ S → insert u I ⊆ insert u (insert v S) := fun I hI x hx => by
    rcases mem_insert.1 hx with h | h
    · simp [h]
    · simp [hI h]
  have q4 : ∀ I, I ⊆ S → insert u (insert v I) ⊆ insert u (insert v S) := fun I hI =>
    insert_subset_insert _ (insert_subset_insert _ hI)
  rw [sw _ subset_rfl, suv S subset_rfl]
  push_cast
  constructor
  · rintro ⟨-, h1, ⟨⟨h2, h3⟩, h4, h5⟩, ⟨h6, h7⟩, h8, h9⟩
    refine ⟨by linarith, fun I hI hn => ?_, fun I hI => ?_, fun I hI => ?_, fun I hI => ?_,
      fun I hI => ?_, fun I hI => ?_, fun I hI => ?_, fun I hI => ?_⟩
    · have := h2 I hI hn; rw [sE I hI, cN, k6 I hI] at this; linarith
    · have := h4 I hI; rw [su I hI, cN, i1, k4] at this; linarith
    · have := h3 I hI; rw [sv I hI, cN, i2, k5] at this; linarith
    · have := h5 I hI; rw [suv I hI, cN, i1, i3, k4] at this; linarith
    · have := h6 I hI; rw [sw _ (q1 I hI), sE I hI, cN, k1, k2, k3, cw] at this; linarith
    · have := h8 I hI; rw [sw _ (q3 I hI), su I hI, cN, k1, k2, k3, cw] at this; linarith
    · have := h7 I hI; rw [sw _ (q2 I hI), sv I hI, cN, k1, k2, k3, cw] at this; linarith
    · have := h9 I hI; rw [sw _ (q4 I hI), suv I hI, cN, k1, k2, k3, cw] at this; linarith
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨h0, by linarith, ⟨⟨fun I hI hn => ?_, fun I hI => ?_⟩, fun I hI => ?_, fun I hI => ?_⟩,
      ⟨fun I hI => ?_, fun I hI => ?_⟩, fun I hI => ?_, fun I hI => ?_⟩
    · have := h2 I hI hn; rw [sE I hI, cN, k6 I hI]; linarith
    · have := h4 I hI; rw [sv I hI, cN, i2, k5]; linarith
    · have := h3 I hI; rw [su I hI, cN, i1, k4]; linarith
    · have := h5 I hI; rw [suv I hI, cN, i1, i3, k4]; linarith
    · have := h6 I hI; rw [sw _ (q1 I hI), sE I hI, cN, k1, k2, k3, cw]; linarith
    · have := h8 I hI; rw [sw _ (q2 I hI), sv I hI, cN, k1, k2, k3, cw]; linarith
    · have := h7 I hI; rw [sw _ (q3 I hI), su I hI, cN, k1, k2, k3, cw]; linarith
    · have := h9 I hI; rw [sw _ (q4 I hI), suv I hI, cN, k1, k2, k3, cw]; linarith


noncomputable def mn (f : Finset V → ℤ) : ℤ := S.powerset.inf' (powerset_nonempty S) f

lemma le_mn (f : Finset V → ℤ) (t : ℤ) : t ≤ mn S f ↔ ∀ I, I ⊆ S → t ≤ f I := by
  unfold mn; rw [Finset.le_inf'_iff]; simp

lemma mn_ex (f : Finset V → ℤ) : ∃ I, I ⊆ S ∧ mn S f = f I := by
  obtain ⟨I, hI, h⟩ := Finset.exists_mem_eq_inf' (s := S.powerset) (powerset_nonempty S) f
  exact ⟨I, mem_powerset.1 hI, h⟩

lemma mn_le (f : Finset V → ℤ) (I : Finset V) (hI : I ⊆ S) : mn S f ≤ f I :=
  (le_mn S f _).1 le_rfl I hI

lemma submod (I J : Finset V) :
    c G S (insert u (insert v (I ∪ J))) + c G S (I ∩ J) ≤ c G S (insert u I) + c G S (insert v J) := by
  have h1 : Nb G S (insert u (insert v (I ∪ J))) ⊆ Nb G S (insert u I) ∪ Nb G S (insert v J) := by
    intro y hy
    simp only [Nb, mem_union, mem_filter, mem_insert] at hy ⊢
    obtain ⟨hyS, x, hx, h⟩ := hy
    rcases hx with hx | hx | hx | hx
    · exact Or.inl ⟨hyS, x, Or.inl hx, h⟩
    · exact Or.inr ⟨hyS, x, Or.inl hx, h⟩
    · exact Or.inl ⟨hyS, x, Or.inr hx, h⟩
    · exact Or.inr ⟨hyS, x, Or.inr hx, h⟩
  have h2 : Nb G S (I ∩ J) ⊆ Nb G S (insert u I) ∩ Nb G S (insert v J) := by
    intro y hy
    simp only [Nb, mem_inter, mem_filter, mem_insert] at hy ⊢
    obtain ⟨hyS, x, hx, h⟩ := hy
    exact ⟨⟨hyS, x, Or.inr hx.1, h⟩, ⟨hyS, x, Or.inr hx.2, h⟩⟩
  have := card_union_add_card_inter (Nb G S (insert u I)) (Nb G S (insert v J))
  have a1 := card_le_card h1
  have a2 := card_le_card h2
  unfold c
  exact_mod_cast (by omega : (Nb G S (insert u (insert v (I ∪ J)))).card + (Nb G S (I ∩ J)).card ≤
    (Nb G S (insert u I)).card + (Nb G S (insert v J)).card)

lemma eq_E (a b : V → ℤ) (h0 : ∀ x, x ∉ insert w (insert u (insert v S)) → a x = 0)
    (hr : rs S a = b) : a = E u v w b (a u) (a v) (a w) := by
  funext x
  unfold E
  split_ifs with h1 h2 h3
  · rw [h1]
  · rw [h2]
  · rw [h3]
  · rw [← hr]; unfold rs
    split_ifs with h4
    · rfl
    · exact h0 x (by simp [h1, h2, h3, h4])

include hu hv hw in
lemma rs_E (b : V → ℤ) (hb : ∀ x, x ∉ S → b x = 0) (t r j : ℤ) : rs S (E u v w b t r j) = b := by
  funext x
  unfold rs E
  split_ifs with h1 h2 h3 h4
  · exact absurd (h2 ▸ h1) hu
  · exact absurd (h3 ▸ h1) hv
  · exact absurd (h4 ▸ h1) hw
  · rfl
  · exact (hb x h1).symm

/-- the conditions on `b` shared by all counts -/
def Good (b : V → ℤ) : Prop :=
  (∀ I, I ⊆ S → I.Nonempty →
        ∑ x ∈ I, b x ≤ c G S I + ind (cov G I u) + ind (cov G I v) - 1) ∧
  (∀ I, I ⊆ S → S.card - ∑ x ∈ S, b x + ∑ x ∈ I, b x ≤ c G S (insert u (insert v I)))

/-- a tight set covering `u` and `v` -/
def Tight (b : V → ℤ) : Prop :=
  ∃ I, I ⊆ S ∧ cov G I u ∧ cov G I v ∧ ∑ x ∈ I, b x = c G S I + 1

noncomputable def K (b : V → ℤ) : ℤ := S.card - ∑ x ∈ S, b x
noncomputable def xx (b : V → ℤ) : ℤ := mn S fun I => c G S (insert u I) - ∑ x ∈ I, b x
noncomputable def XX (b : V → ℤ) : ℤ :=
  mn S fun I => c G S (insert u I) + ind (cov G (insert u I) v) - ∑ x ∈ I, b x

include hu hv huv hw hwu hwv in
lemma card_H (b : V → ℤ) (hb : ∀ x, x ∉ S → b x = 0) (hg : Good G S u v b) :
    ((Dr G (insert u (insert v S))).filter fun a => rs S a = b).card =
      (XX G S u v b + XX G S v u b - K S b).toNat := by
  have hcard : 2 ≤ (insert u (insert v S)).card := by
    rw [card_insert_of_notMem (by simp [huv, hu]), card_insert_of_notMem hv]; omega
  have hwn : w ∉ insert u (insert v S) := by simp [hw, hwu, hwv]
  rw [fib S u v w huv (K S b + 1) 0 (K S b + 1 - XX G S v u b) (XX G S u v b)]
  · congr 1; ring
  intro a
  constructor
  · rintro ⟨ha, hr⟩
    have h0 := ((mem_Dr _ _ (by omega) _).1 ha).1
    have e := eq_E S u v w a b (fun x hx => h0 x (fun h => hx (mem_insert_of_mem h))) hr
    rw [h0 w hwn] at e
    rw [e] at ha
    obtain ⟨h1, h2, h3, h4, h5⟩ := (mem_two G S u v w hu hv huv b hb _ _ hw hwu hwv).1 ha
    refine ⟨a u, ⟨?_, ?_⟩, ?_⟩
    · have : a v ≤ XX G S v u b := (le_mn _ _ _).2 fun I hI => by have := h4 I hI; linarith
      unfold K; linarith
    · exact (le_mn _ _ _).2 fun I hI => by have := h3 I hI; linarith
    · have : K S b + 1 - a u = a v := by unfold K; linarith
      rw [this]; exact e
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    refine ⟨(mem_two G S u v w hu hv huv b hb _ _ hw hwu hwv).2 ⟨by unfold K; ring, hg.1, ?_, ?_, ?_⟩,
      rs_E S u v w hu hv hw b hb _ _ _⟩
    · intro I hI; have := (le_mn _ _ _).1 h2 I hI; linarith
    · intro I hI
      have := (le_mn S _ (K S b + 1 - t)).1 (by unfold XX at h1; linarith) I hI; linarith
    · intro I hI; have := hg.2 I hI; unfold K; linarith

include hu hv huv hw hwu hwv in
lemma card_H' (b : V → ℤ) (hb : ∀ x, x ∉ S → b x = 0) (hg : Good G S u v b) :
    ((Dr (G ⊔ SimpleGraph.edge u v) (insert u (insert v S))).filter fun a => rs S a = b).card =
      (xx G S u b + xx G S v b + 2 - K S b).toNat := by
  have hcard : 2 ≤ (insert u (insert v S)).card := by
    rw [card_insert_of_notMem (by simp [huv, hu]), card_insert_of_notMem hv]; omega
  have hwn : w ∉ insert u (insert v S) := by simp [hw, hwu, hwv]
  have aS : ∀ x, ∀ y ∈ S, (G ⊔ SimpleGraph.edge u v).Adj x y ↔ G.Adj x y := by
    intro x y hy
    simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
    constructor
    · rintro (h | ⟨⟨-, rfl⟩ | ⟨-, rfl⟩, -⟩)
      · exact h
      · exact absurd hy hv
      · exact absurd hy hu
    · exact Or.inl
  have cS : ∀ J, c (G ⊔ SimpleGraph.edge u v) S J = c G S J := by
    exact fun J => c_congr S J aS
  have co : ∀ I, I ⊆ S → ∀ z, (cov (G ⊔ SimpleGraph.edge u v) I z ↔ cov G I z) := by
    intro I hI z
    unfold cov
    refine exists_congr fun x => and_congr_right fun hx => or_congr_right ?_
    rw [SimpleGraph.adj_comm, aS z x (hI hx), SimpleGraph.adj_comm]
  have aa : (G ⊔ SimpleGraph.edge u v).Adj u v := by
    simp [SimpleGraph.edge_adj, huv]
  have k1 : ∀ J, ind (cov (G ⊔ SimpleGraph.edge u v) (insert u J) v) = 1 :=
    fun J => if_pos ⟨u, by simp, Or.inr aa⟩
  have k2 : ∀ J, ind (cov (G ⊔ SimpleGraph.edge u v) (insert v J) u) = 1 :=
    fun J => if_pos ⟨v, by simp, Or.inr aa.symm⟩
  rw [fib S u v w huv (K S b + 1) 0 (K S b + 1 - (xx G S v b + 1)) (xx G S u b + 1)]
  · congr 1; ring
  intro a
  constructor
  · rintro ⟨ha, hr⟩
    have h0 := ((mem_Dr _ _ (by omega) _).1 ha).1
    have e := eq_E S u v w a b (fun x hx => h0 x (fun h => hx (mem_insert_of_mem h))) hr
    rw [h0 w hwn] at e
    rw [e] at ha
    obtain ⟨h1, h2, h3, h4, h5⟩ := (mem_two _ S u v w hu hv huv b hb _ _ hw hwu hwv).1 ha
    simp only [cS, k1, k2] at h3 h4
    refine ⟨a u, ⟨?_, ?_⟩, ?_⟩
    · have : a v - 1 ≤ xx G S v b := (le_mn _ _ _).2 fun I hI => by have := h4 I hI; linarith
      unfold K; linarith
    · have : a u - 1 ≤ xx G S u b := (le_mn _ _ _).2 fun I hI => by have := h3 I hI; linarith
      linarith
    · have : K S b + 1 - a u = a v := by unfold K; linarith
      rw [this]; exact e
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    refine ⟨(mem_two _ S u v w hu hv huv b hb _ _ hw hwu hwv).2 ⟨by unfold K; ring, ?_, ?_, ?_, ?_⟩,
      rs_E S u v w hu hv hw b hb _ _ _⟩
    · intro I hI hn; have := hg.1 I hI hn
      rw [cS]
      simp only [co I hI]; exact this
    · intro I hI
      have := (le_mn S _ (t - 1)).1 (by unfold xx at h2; linarith) I hI
      rw [cS, k1]; linarith
    · intro I hI
      have := (le_mn S _ (K S b - t)).1 (by unfold xx at h1; linarith) I hI
      rw [cS, k2]; linarith
    · intro I hI; have := hg.2 I hI; rw [cS]; unfold K; linarith

section G3
variable (hN : ∀ x ∈ insert u (insert v S), G.Adj w x ↔ x = u ∨ x = v)
include hu hv huv hw hwu hwv hN

lemma card_G_aux (b : V → ℤ) (hb : ∀ x, x ∉ S → b x = 0) (j lo hi : ℤ)
    (h : ∀ t r, E u v w b t r j ∈ Dr G (insert w (insert u (insert v S))) ↔
      t + r = K S b + 2 - j ∧ lo ≤ t ∧ t ≤ hi) :
    ((Dr G (insert w (insert u (insert v S)))).filter fun a => rs S a = b ∧ a w = j).card =
      (hi + 1 - lo).toNat := by
  have hcard : 2 ≤ (insert w (insert u (insert v S))).card := by
    rw [card_insert_of_notMem (by simp [hw, hwu, hwv]), card_insert_of_notMem (by simp [huv, hu]),
      card_insert_of_notMem hv]; omega
  have := fib S u v w huv (K S b + 2 - j) j lo hi
    ((Dr G (insert w (insert u (insert v S)))).filter fun a => a w = j) b (by
      intro a
      rw [mem_filter]
      constructor
      · rintro ⟨⟨ha, hj⟩, hr⟩
        have h0 := ((mem_Dr _ _ (by omega) _).1 ha).1
        have e := eq_E S u v w a b h0 hr
        rw [hj] at e
        rw [e] at ha
        obtain ⟨h1, h2⟩ := (h _ _).1 ha
        refine ⟨a u, h2, ?_⟩
        rw [show K S b + 2 - j - a u = a v by linarith]; exact e
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨(h _ _).2 ⟨by ring, ht⟩, by simp [E, hwu, hwv]⟩, rs_E S u v w hu hv hw b hb _ _ _⟩)
  rw [← this, filter_filter]
  congr 1
  ext a
  simp only [mem_filter]
  tauto

lemma card_G (b : V → ℤ) (hb : ∀ x, x ∉ S → b x = 0) (hg : Good G S u v b) :
    ((Dr G (insert w (insert u (insert v S)))).filter fun a => rs S a = b).card =
      (XX G S u v b + XX G S v u b - K S b + 1).toNat + (xx G S u b + xx G S v b + 2 - K S b).toNat
      + if Tight G S u v b then 0 else (xx G S u b + xx G S v b + 1 - K S b).toNat := by
  have hcard : 2 ≤ (insert w (insert u (insert v S))).card := by
    rw [card_insert_of_notMem (by simp [hw, hwu, hwv]), card_insert_of_notMem (by simp [huv, hu]),
      card_insert_of_notMem hv]; omega
  have M := fun t r j => mem_three G S u v w hu hv huv b hb t r j hw hwu hwv hN
  have cS : c G S (insert u (insert v S)) ≤ S.card := by
    unfold c; exact_mod_cast card_le_card (filter_subset _ _)
  have cov0 : ∀ z, ¬ cov G ∅ z := by rintro z ⟨x, hx, -⟩; simp at hx
  have c0 : c G S ∅ = 0 := by unfold c Nb; simp
  -- split by the value at `w`
  have hsplit : ((Dr G (insert w (insert u (insert v S)))).filter fun a => rs S a = b).card =
      ∑ j ∈ ({0, 1, 2} : Finset ℤ),
        ((Dr G (insert w (insert u (insert v S)))).filter fun a => rs S a = b ∧ a w = j).card := by
    rw [card_eq_sum_card_fiberwise (f := fun a => a w) (t := ({0, 1, 2} : Finset ℤ))]
    · refine sum_congr rfl fun j _ => ?_
      rw [filter_filter]
    · intro a ha
      rw [mem_coe, mem_filter] at ha
      obtain ⟨ha, hr⟩ := ha
      have h0 := ((mem_Dr _ _ (by omega) _).1 ha).1
      rw [eq_E S u v w a b h0 hr] at ha
      obtain ⟨h1, -, -, -, h5, h6, -⟩ := (M _ _ _).1 ha
      have h6 := h6 ∅ (by simp)
      have h5 := h5 S subset_rfl
      rw [c0, sum_empty] at h6
      have : 0 ≤ a w := by linarith
      have : a w ≤ 2 := by linarith
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
  rw [hsplit, sum_insert (by simp), sum_insert (by simp), sum_singleton, ← add_assoc]
  congr 1
  · congr 1
    · rw [card_G_aux G S u v w hu hv huv hw hwu hwv hN b hb 0 (K S b + 2 - (XX G S v u b + 1))
        (XX G S u v b + 1)]
      · congr 1; ring
      intro t r
      rw [M]
      constructor
      · rintro ⟨h1, h2, h3, h4, -⟩
        refine ⟨by unfold K; linarith, ?_, ?_⟩
        · have : r - 1 ≤ XX G S v u b := (le_mn _ _ _).2 fun I hI => by have := h4 I hI; linarith
          unfold K; linarith
        · have : t - 1 ≤ XX G S u v b := (le_mn _ _ _).2 fun I hI => by have := h3 I hI; linarith
          linarith
      · rintro ⟨h1, h2, h3⟩
        have e3 := (le_mn S _ (t - 1)).1 (by unfold XX at h3; linarith)
        have e4 := (le_mn S _ (r - 1)).1 (by unfold XX at h2; linarith)
        unfold K at h1
        refine ⟨by linarith, hg.1, fun I hI => ?_, fun I hI => ?_, fun I hI => ?_, fun I hI => ?_,
          fun I hI => ?_, fun I hI => ?_, fun I hI => ?_⟩
        · have := e3 I hI; linarith
        · have := e4 I hI; linarith
        · have := hg.2 I hI; linarith
        · rcases I.eq_empty_or_nonempty with rfl | hn
          · rw [c0]; simp
          · have := hg.1 I hI hn; have := ind_le (cov G I u); have := ind_le (cov G I v); linarith
        · have := e3 I hI; have := ind_le (cov G (insert u I) v); linarith
        · have := e4 I hI; have := ind_le (cov G (insert v I) u); linarith
        · have := hg.2 I hI; linarith
    · rw [card_G_aux G S u v w hu hv huv hw hwu hwv hN b hb 1 (K S b + 1 - (xx G S v b + 1))
        (xx G S u b + 1)]
      · congr 1; ring
      intro t r
      rw [M]
      constructor
      · rintro ⟨h1, h2, -, -, -, -, h3, h4, -⟩
        refine ⟨by unfold K; linarith, ?_, ?_⟩
        · have : r - 1 ≤ xx G S v b := (le_mn _ _ _).2 fun I hI => by have := h4 I hI; linarith
          unfold K; linarith
        · have : t - 1 ≤ xx G S u b := (le_mn _ _ _).2 fun I hI => by have := h3 I hI; linarith
          linarith
      · rintro ⟨h1, h2, h3⟩
        have e3 := (le_mn S _ (t - 1)).1 (by unfold xx at h3; linarith)
        have e4 := (le_mn S _ (r - 1)).1 (by unfold xx at h2; linarith)
        unfold K at h1
        refine ⟨by linarith, hg.1, fun I hI => ?_, fun I hI => ?_, fun I hI => ?_, fun I hI => ?_,
          fun I hI => ?_, fun I hI => ?_, fun I hI => ?_⟩
        · have := e3 I hI; have := ind_nonneg (cov G (insert u I) v); linarith
        · have := e4 I hI; have := ind_nonneg (cov G (insert v I) u); linarith
        · have := hg.2 I hI; linarith
        · rcases I.eq_empty_or_nonempty with rfl | hn
          · rw [c0]; simp
          · have := hg.1 I hI hn; have := ind_le (cov G I u); have := ind_le (cov G I v); linarith
        · have := e3 I hI; linarith
        · have := e4 I hI; linarith
        · have := hg.2 I hI; linarith
  · split_ifs with hT
    · rw [card_eq_zero, filter_eq_empty_iff]
      rintro a ha ⟨hr, hj⟩
      have h0 := ((mem_Dr _ _ (by omega) _).1 ha).1
      rw [eq_E S u v w a b h0 hr, hj] at ha
      obtain ⟨I, hI, -, -, h⟩ := hT
      have := ((M _ _ _).1 ha).2.2.2.right.right.left I hI
      linarith
    · rw [card_G_aux G S u v w hu hv huv hw hwu hwv hN b hb 2 (K S b - xx G S v b) (xx G S u b)]
      · congr 1; ring
      intro t r
      rw [M]
      constructor
      · rintro ⟨h1, h2, -, -, -, -, h3, h4, -⟩
        refine ⟨by unfold K; linarith, ?_, ?_⟩
        · have : r ≤ xx G S v b := (le_mn _ _ _).2 fun I hI => by have := h4 I hI; linarith
          unfold K; linarith
        · exact (le_mn _ _ _).2 fun I hI => by have := h3 I hI; linarith
      · rintro ⟨h1, h2, h3⟩
        have e3 := (le_mn S _ t).1 h3
        have e4 := (le_mn S _ r).1 (by unfold xx at h2; linarith)
        unfold K at h1
        refine ⟨by linarith, hg.1, fun I hI => ?_, fun I hI => ?_, fun I hI => ?_, fun I hI => ?_,
          fun I hI => ?_, fun I hI => ?_, fun I hI => ?_⟩
        · have := e3 I hI; have := ind_nonneg (cov G (insert u I) v); linarith
        · have := e4 I hI; have := ind_nonneg (cov G (insert v I) u); linarith
        · have := hg.2 I hI; linarith
        · rcases I.eq_empty_or_nonempty with rfl | hn
          · rw [c0]; simp
          · have h7 := hg.1 I hI hn
            by_contra h8
            rw [not_le] at h8
            have h9 := ind_le (cov G I u); have h10 := ind_le (cov G I v)
            refine hT ⟨I, hI, ?_, ?_, by omega⟩
            · by_contra hc
              rw [show ind (cov G I u) = 0 from if_neg hc] at h7; omega
            · by_contra hc
              rw [show ind (cov G I v) = 0 from if_neg hc] at h7; omega
        · have := e3 I hI; linarith
        · have := e4 I hI; linarith
        · have := hg.2 I hI; linarith

lemma good_of_G (a : V → ℤ) (ha : a ∈ Dr G (insert w (insert u (insert v S)))) :
    Good G S u v (rs S a) := by
  have hcard : 2 ≤ (insert w (insert u (insert v S))).card := by
    rw [card_insert_of_notMem (by simp [hw, hwu, hwv]), card_insert_of_notMem (by simp [huv, hu]),
      card_insert_of_notMem hv]; omega
  have h0 := ((mem_Dr _ _ (by omega) _).1 ha).1
  rw [eq_E S u v w a _ h0 rfl] at ha
  obtain ⟨h1, h2, -, -, -, -, -, -, h9⟩ := (mem_three G S u v w hu hv huv (rs S a)
    (fun x hx => if_neg hx) _ _ _ hw hwu hwv hN).1 ha
  exact ⟨h2, fun I hI => by have := h9 I hI; linarith⟩

omit hN in
lemma good_of_H (a : V → ℤ) (ha : a ∈ Dr G (insert u (insert v S))) :
    Good G S u v (rs S a) := by
  have hcard : 2 ≤ (insert u (insert v S)).card := by
    rw [card_insert_of_notMem (by simp [huv, hu]), card_insert_of_notMem hv]; omega
  have hwn : w ∉ insert u (insert v S) := by simp [hw, hwu, hwv]
  have h0 := ((mem_Dr _ _ (by omega) _).1 ha).1
  rw [eq_E S u v w a _ (fun x hx => h0 x (fun h => hx (mem_insert_of_mem h))) rfl, h0 w hwn] at ha
  obtain ⟨h1, h2, -, -, h5⟩ := (mem_two G S u v w hu hv huv (rs S a)
    (fun x hx => if_neg hx) _ _ hw hwu hwv).1 ha
  exact ⟨h2, fun I hI => by have := h5 I hI; linarith⟩

omit hN in
lemma good_of_H' (a : V → ℤ) (ha : a ∈ Dr (G ⊔ SimpleGraph.edge u v) (insert u (insert v S))) :
    Good G S u v (rs S a) := by
  have h := good_of_H (G ⊔ SimpleGraph.edge u v) S u v w hu hv huv hw hwu hwv a ha
  have aS : ∀ x, ∀ y ∈ S, (G ⊔ SimpleGraph.edge u v).Adj x y ↔ G.Adj x y := by
    intro x y hy
    simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
    constructor
    · rintro (h | ⟨⟨-, rfl⟩ | ⟨-, rfl⟩, -⟩)
      · exact h
      · exact absurd hy hv
      · exact absurd hy hu
    · exact Or.inl
  have cS : ∀ J, c (G ⊔ SimpleGraph.edge u v) S J = c G S J := by
    exact fun J => c_congr S J aS
  have co : ∀ I, I ⊆ S → ∀ z, (cov (G ⊔ SimpleGraph.edge u v) I z ↔ cov G I z) := by
    intro I hI z
    unfold cov
    refine exists_congr fun x => and_congr_right fun hx => or_congr_right ?_
    rw [SimpleGraph.adj_comm, aS z x (hI hx), SimpleGraph.adj_comm]
  refine ⟨fun I hI hn => ?_, fun I hI => ?_⟩
  · have := h.1 I hI hn; rw [cS] at this; simpa only [co I hI] using this
  · have := h.2 I hI; rwa [cS] at this

omit hw hwu hwv hN in
lemma X_nonneg (b : V → ℤ) (hg : Good G S u v b) : K S b ≤ XX G S u v b + XX G S v u b := by
  obtain ⟨I, hI, h1⟩ := mn_ex S fun I => c G S (insert u I) + ind (cov G (insert u I) v) - ∑ x ∈ I, b x
  obtain ⟨J, hJ, h2⟩ := mn_ex S fun I => c G S (insert v I) + ind (cov G (insert v I) u) - ∑ x ∈ I, b x
  unfold XX K
  rw [h1, h2]
  have s1 := submod G S u v I J
  have s2 := hg.2 (I ∪ J) (union_subset hI hJ)
  have s3 := sum_union_inter (s₁ := I) (s₂ := J) (f := b)
  have p1 := ind_nonneg (cov G (insert u I) v)
  have p2 := ind_nonneg (cov G (insert v J) u)
  rcases (I ∩ J).eq_empty_or_nonempty with h | h
  · rw [h] at s1 s3
    have c0 : c G S ∅ = 0 := by unfold c Nb; simp
    rw [c0] at s1
    rw [sum_empty] at s3
    linarith
  · have s4 := hg.1 _ (inter_subset_left.trans hI) h
    have q1 : ind (cov G (I ∩ J) v) ≤ ind (cov G (insert u I) v) := ind_mono (by
      rintro ⟨x, hx, h⟩; exact ⟨x, mem_insert_of_mem (mem_inter.1 hx).1, h⟩)
    have q2 : ind (cov G (I ∩ J) u) ≤ ind (cov G (insert v J) u) := ind_mono (by
      rintro ⟨x, hx, h⟩; exact ⟨x, mem_insert_of_mem (mem_inter.1 hx).2, h⟩)
    linarith

omit hw hwu hwv hN in
lemma w_ge (b : V → ℤ) (hg : Good G S u v b) : K S b - 1 ≤ xx G S u b + xx G S v b := by
  obtain ⟨I, hI, h1⟩ := mn_ex S fun I => c G S (insert u I) - ∑ x ∈ I, b x
  obtain ⟨J, hJ, h2⟩ := mn_ex S fun I => c G S (insert v I) - ∑ x ∈ I, b x
  unfold xx K
  rw [h1, h2]
  have s1 := submod G S u v I J
  have s2 := hg.2 (I ∪ J) (union_subset hI hJ)
  have s3 := sum_union_inter (s₁ := I) (s₂ := J) (f := b)
  rcases (I ∩ J).eq_empty_or_nonempty with h | h
  · rw [h] at s1 s3
    have c0 : c G S ∅ = 0 := by unfold c Nb; simp
    rw [c0] at s1
    rw [sum_empty] at s3
    linarith
  · have s4 := hg.1 _ (inter_subset_left.trans hI) h
    have := ind_le (cov G (I ∩ J) u)
    have := ind_le (cov G (I ∩ J) v)
    linarith

/-- The recurrence at a vertex `w` with exactly two neighbours. -/
theorem rec_two
    (hL : ∀ b, (∀ x, x ∉ S → b x = 0) → Good G S u v b → Tight G S u v b →
      xx G S u b + xx G S v b ≤ K S b - 1) :
    (Dr G (insert w (insert u (insert v S)))).card =
      2 * (Dr (G ⊔ SimpleGraph.edge u v) (insert u (insert v S))).card +
        (Dr G (insert u (insert v S))).card := by
  set A := Dr G (insert w (insert u (insert v S))) with hA
  set B := Dr (G ⊔ SimpleGraph.edge u v) (insert u (insert v S)) with hB
  set C := Dr G (insert u (insert v S)) with hC
  set T := (A ∪ B ∪ C).image (rs S) with hT
  rw [card_eq_sum_card_fiberwise (s := A) (f := rs S) (t := T)
      (fun a ha => mem_coe.2 (mem_image_of_mem _ (by simp [mem_coe.1 ha]))),
    card_eq_sum_card_fiberwise (s := B) (f := rs S) (t := T)
      (fun a ha => mem_coe.2 (mem_image_of_mem _ (by simp [mem_coe.1 ha]))),
    card_eq_sum_card_fiberwise (s := C) (f := rs S) (t := T)
      (fun a ha => mem_coe.2 (mem_image_of_mem _ (by simp [mem_coe.1 ha]))),
    mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun b hbT => ?_
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hbT
  have hb : ∀ x, x ∉ S → rs S a x = 0 := fun x hx => if_neg hx
  have hg : Good G S u v (rs S a) := by
    rcases mem_union.1 ha with h | h
    · rcases mem_union.1 h with h | h
      · exact good_of_G G S u v w hu hv huv hw hwu hwv hN a h
      · exact good_of_H' G S u v w hu hv huv hw hwu hwv a h
    · exact good_of_H G S u v w hu hv huv hw hwu hwv a h
  rw [hA, hB, hC, card_G G S u v w hu hv huv hw hwu hwv hN _ hb hg,
    card_H' G S u v w hu hv huv hw hwu hwv _ hb hg, card_H G S u v w hu hv huv hw hwu hwv _ hb hg]
  have h1 := X_nonneg G S u v hu hv huv _ hg
  have h2 := w_ge G S u v hu hv huv _ hg
  split_ifs with ht
  · have := hL _ hb hg ht
    omega
  · omega

end G3

include hu hv huv in
lemma cN' (J : Finset V) : ((Nb G (insert u (insert v S)) J).card : ℤ) =
      c G S J + ind (cov G J u) + ind (cov G J v) := by
  rw [card_Nb_insert _ _ _ _ (by simp [huv, hu]), card_Nb_insert _ _ _ _ hv]; unfold c; ring

include hu hv huv in
/-- The only place where the drawing is used. -/
theorem outer_tight (κ : V → ℤ) (hinj : Function.Injective κ)
    (hvS : ∀ x ∈ S, κ v < κ x) (huS : ∀ x ∈ S, κ x < κ u)
    (hnc : ∀ a b c d, a ∈ insert u (insert v S) → b ∈ insert u (insert v S) →
      c ∈ insert u (insert v S) → d ∈ insert u (insert v S) →
      κ a < κ b → κ b < κ c → κ c < κ d → ¬ (G.Adj a c ∧ G.Adj b d))
    (b : V → ℤ) (hg : Good G S u v b) (ht : Tight G S u v b) :
    xx G S u b + xx G S v b ≤ K S b - 1 := by
  obtain ⟨I, hI, hcu, hcv, hβ⟩ := ht
  have iS : ∀ {x}, x ∈ S → x ∈ insert u (insert v S) := fun h => by simp [h]
  have iu : u ∈ insert u (insert v S) := by simp
  have iv : v ∈ insert u (insert v S) := by simp
  have nadj : ∀ {z}, z ∉ S → cov G I z → ∃ x ∈ I, G.Adj x z := by
    rintro z hz ⟨x, hx, h | h⟩
    · exact absurd (hI hx) (h ▸ hz)
    · exact ⟨x, hx, h⟩
  obtain ⟨i, hiI, hiu⟩ := nadj hu hcu
  obtain ⟨j0, hj0I, hj0v⟩ := nadj hv hcv
  obtain ⟨j, hj, hjmax⟩ := exists_max_image (I.filter fun x => G.Adj x v) κ
    ⟨j0, mem_filter.2 ⟨hj0I, hj0v⟩⟩
  obtain ⟨hjI, hjv⟩ := mem_filter.1 hj
  have hjmax' : ∀ x ∈ I, G.Adj x v → κ x ≤ κ j := fun x hx h => hjmax x (mem_filter.2 ⟨hx, h⟩)
  -- a tight set is linked
  have linked : ∀ I1 I2, I1 ⊆ I → I2 ⊆ I → I1.Nonempty → I2.Nonempty → I1 ∪ I2 = I →
      Disjoint I1 I2 → ∃ y ∈ insert u (insert v S), cov G I1 y ∧ cov G I2 y := by
    intro I1 I2 h1 h2 n1 n2 hun hdis
    by_contra hcon
    push Not at hcon
    have d : Disjoint (Nb G (insert u (insert v S)) I1) (Nb G (insert u (insert v S)) I2) := by
      rw [disjoint_left]
      intro y hy hy'
      exact hcon y (mem_filter.1 hy).1 (mem_filter.1 hy).2 (mem_filter.1 hy').2
    have sub : Nb G (insert u (insert v S)) I1 ∪ Nb G (insert u (insert v S)) I2 ⊆
        Nb G (insert u (insert v S)) I := by
      intro y hy
      rcases mem_union.1 hy with h | h
      · obtain ⟨h3, x, hx, h4⟩ := mem_filter.1 h
        exact mem_filter.2 ⟨h3, x, h1 hx, h4⟩
      · obtain ⟨h3, x, hx, h4⟩ := mem_filter.1 h
        exact mem_filter.2 ⟨h3, x, h2 hx, h4⟩
    have e := card_le_card sub
    rw [card_union_of_disjoint d] at e
    have e' : ((Nb G (insert u (insert v S)) I1).card : ℤ) + (Nb G (insert u (insert v S)) I2).card
      ≤ (Nb G (insert u (insert v S)) I).card := by exact_mod_cast e
    rw [cN' G S u v hu hv huv, cN' G S u v hu hv huv, cN' G S u v hu hv huv,
      show ind (cov G I u) = 1 from if_pos hcu, show ind (cov G I v) = 1 from if_pos hcv] at e'
    have g1 := hg.1 I1 (h1.trans hI) n1
    have g2 := hg.1 I2 (h2.trans hI) n2
    have := sum_union (f := b) hdis
    rw [hun] at this
    linarith
  set Jv := I ∪ S.filter fun q => κ q < κ j with hJv
  set Ju := I ∪ S.filter fun q => κ j < κ q with hJu
  have hJvS : Jv ⊆ S := union_subset hI (filter_subset _ _)
  have hJuS : Ju ⊆ S := union_subset hI (filter_subset _ _)
  have hun : Ju ∪ Jv = S := by
    apply subset_antisymm (union_subset hJuS hJvS)
    intro x hx
    rcases lt_trichotomy (κ x) (κ j) with h | h | h
    · simp [hJv, hx, h]
    · simp [hJv, hinj h, hjI]
    · simp [hJu, hx, h]
  have hin : Ju ∩ Jv = I := by
    ext x
    simp only [hJu, hJv, mem_inter, mem_union, mem_filter]
    constructor
    · rintro ⟨h | h, h' | h'⟩
      · exact h
      · exact h
      · exact h'
      · exact absurd h.2 (not_lt.2 h'.2.le)
    · exact fun h => ⟨Or.inl h, Or.inl h⟩
  -- the key inclusion
  have key : Nb G S (insert u Ju) ∩ Nb G S (insert v Jv) ⊆ Nb G S I := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_inter.1 hx
    obtain ⟨hxS, y, hy, hyx⟩ := mem_filter.1 h1
    obtain ⟨-, z, hz, hzx⟩ := mem_filter.1 h2
    by_contra hcon
    have hxI : ¬ cov G I x := fun h => hcon (mem_filter.2 ⟨hxS, h⟩)
    have hyI : y ∉ I := fun h => hxI ⟨y, h, hyx⟩
    have hzI : z ∉ I := fun h => hxI ⟨z, h, hzx⟩
    have hy' : y = u ∨ (y ∈ S ∧ κ j < κ y) := by
      rcases mem_insert.1 hy with h | h
      · exact Or.inl h
      · rcases mem_union.1 h with h | h
        · exact absurd h hyI
        · exact Or.inr (mem_filter.1 h)
    have hz' : z = v ∨ (z ∈ S ∧ κ z < κ j) := by
      rcases mem_insert.1 hz with h | h
      · exact Or.inl h
      · rcases mem_union.1 h with h | h
        · exact absurd h hzI
        · exact Or.inr (mem_filter.1 h)
    have hjS := hI hjI
    have hyj : κ j < κ y := by
      rcases hy' with rfl | h
      · exact huS j hjS
      · exact h.2
    have hys : y ∈ insert u (insert v S) := by
      rcases hy' with rfl | h
      · exact iu
      · exact iS h.1
    rcases lt_trichotomy (κ x) (κ j) with hlt | heq | hgt
    · -- `x` before `j`
      have hax : G.Adj x y := by
        rcases hyx with rfl | h
        · exact absurd hlt (not_lt.2 hyj.le)
        · exact h.symm
      exact hnc v x j y iv (iS hxS) (iS hjS) hys (hvS x hxS) hlt hyj ⟨hjv.symm, hax⟩
    · exact hxI ⟨j, hjI, Or.inl (hinj heq).symm⟩
    · rcases hz' with rfl | ⟨hzS, hzj⟩
      · -- the edge from `v` to `x`
        have hax : G.Adj z x := by
          rcases hzx with rfl | h
          · exact absurd hxS hv
          · exact h
        have hiS := hI hiI
        have hix : κ x < κ i := by
          rcases lt_trichotomy (κ i) (κ x) with h | h | h
          · exact absurd ⟨hax, hiu⟩ (hnc z i x u iv (iS hiS) (iS hxS) iu (hvS i hiS) h (huS x hxS))
          · exact absurd ⟨i, hiI, Or.inl (hinj h)⟩ hxI
          · exact h
        obtain ⟨m, hm, ⟨p, hp, hpm⟩, ⟨q, hq, hqm⟩⟩ := linked (I.filter fun a => κ a < κ x)
          (I.filter fun a => κ x < κ a) (filter_subset _ _) (filter_subset _ _)
          ⟨j, mem_filter.2 ⟨hjI, hgt⟩⟩ ⟨i, mem_filter.2 ⟨hiI, hix⟩⟩ (by
            ext a
            simp only [mem_union, mem_filter]
            constructor
            · rintro (h | h) <;> exact h.1
            · intro h
              rcases lt_trichotomy (κ a) (κ x) with h' | h' | h'
              · exact Or.inl ⟨h, h'⟩
              · exact absurd ⟨a, h, Or.inl (hinj h')⟩ hxI
              · exact Or.inr ⟨h, h'⟩) (by
            rw [disjoint_left]
            intro a h1 h2
            exact absurd (mem_filter.1 h1).2 (not_lt.2 (mem_filter.1 h2).2.le))
        obtain ⟨hpI, hpx⟩ := mem_filter.1 hp
        obtain ⟨hqI, hqx⟩ := mem_filter.1 hq
        have hpS := hI hpI
        have hqS := hI hqI
        rcases lt_trichotomy (κ m) (κ x) with h | h | h
        · -- `m` before `x`: then `m = v`
          have haq : G.Adj m q := by
            rcases hqm with rfl | h'
            · exact absurd h (not_lt.2 hqx.le)
            · exact h'.symm
          by_cases hmv : m = z
          · rw [hmv] at haq
            have := hjmax' q hqI haq.symm
            linarith
          · have hzm : κ z < κ m := by
              rcases mem_insert.1 hm with rfl | hm
              · exact absurd h (not_lt.2 (huS x hxS).le)
              · rcases mem_insert.1 hm with h' | h'
                · exact absurd h' hmv
                · exact hvS m h'
            exact hnc z m x q iv hm (iS hxS) (iS hqS) hzm h hqx ⟨hax, haq⟩
        · exact hxI ⟨p, hpI, hinj h ▸ hpm⟩
        · have hap : G.Adj p m := by
            rcases hpm with rfl | h'
            · exact absurd h (not_lt.2 hpx.le)
            · exact h'
          exact hnc z p x m iv (iS hpS) (iS hxS) hm (hvS p hpS) hpx h ⟨hax, hap⟩
      · have hax : G.Adj z x := by
          rcases hzx with rfl | h
          · exact absurd hgt (not_lt.2 hzj.le)
          · exact h
        exact hnc v z j x iv (iS hzS) (iS hjS) (iS hxS) (hvS z hzS) hzj hgt ⟨hjv.symm, hax⟩
  have k1 := card_le_card key
  have k2 := card_union_add_card_inter (Nb G S (insert u Ju)) (Nb G S (insert v Jv))
  have k3 : (Nb G S (insert u Ju) ∪ Nb G S (insert v Jv)).card ≤ S.card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have k4 : c G S (insert u Ju) + c G S (insert v Jv) ≤ S.card + c G S I := by
    unfold c
    exact_mod_cast (by omega : (Nb G S (insert u Ju)).card + (Nb G S (insert v Jv)).card ≤
      S.card + (Nb G S I).card)
  have k5 := sum_union_inter (s₁ := Ju) (s₂ := Jv) (f := b)
  rw [hun, hin] at k5
  have l1 := mn_le S (fun I => c G S (insert u I) - ∑ x ∈ I, b x) Ju hJuS
  have l2 := mn_le S (fun I => c G S (insert v I) - ∑ x ∈ I, b x) Jv hJvS
  unfold xx K
  linarith

end two

end base

section conn
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- connectedness of the part of `G` on `s`, by cuts -/
def Conn (G : SimpleGraph V) (s : Finset V) : Prop :=
  ∀ A, A ⊆ s → A.Nonempty → (∀ x ∈ A, ∀ y ∈ s, G.Adj x y → y ∈ A) → A = s

lemma Dr_of_not_conn (G : SimpleGraph V) (s : Finset V) (h : ¬ Conn G s) : Dr G s = ∅ := by
  unfold Conn at h
  push Not at h
  obtain ⟨A, hA, hne, hcl, hAs⟩ := h
  have hs : 1 ≤ s.card := le_trans (card_pos.2 hne) (card_le_card hA)
  rw [eq_empty_iff_forall_notMem]
  intro a ha
  obtain ⟨-, h1, h2⟩ := (mem_Dr _ _ hs _).1 ha
  have hB : (s \ A).Nonempty := by
    rw [sdiff_nonempty]; exact fun h => hAs (subset_antisymm hA h)
  have e1 := h2 A hA hne
  have e2 := h2 (s \ A) sdiff_subset hB
  have c1 : (Nb G s A).card ≤ A.card := by
    refine card_le_card fun y hy => ?_
    obtain ⟨hy, x, hx, h⟩ := mem_filter.1 hy
    rcases h with rfl | h
    · exact hx
    · exact hcl x hx y hy h
  have c2 : (Nb G s (s \ A)).card ≤ (s \ A).card := by
    refine card_le_card fun y hy => ?_
    obtain ⟨hy, x, hx, h⟩ := mem_filter.1 hy
    rcases h with rfl | h
    · exact hx
    · refine mem_sdiff.2 ⟨hy, fun hyA => (mem_sdiff.1 hx).2 (hcl y hyA x (mem_sdiff.1 hx).1 h.symm)⟩
  have e3 := sum_sdiff (f := a) hA
  have e4 := card_sdiff_add_card_eq_card hA
  have c1' : ((Nb G s A).card : ℤ) ≤ A.card := by exact_mod_cast c1
  have c2' : ((Nb G s (s \ A)).card : ℤ) ≤ (s \ A).card := by exact_mod_cast c2
  have e4' : ((s \ A).card : ℤ) + A.card = s.card := by exact_mod_cast e4
  linarith

/-- a vertex `w` whose only neighbour is `u` -/
theorem rec_one (G : SimpleGraph V) (s : Finset V) (u w : V) (hu : u ∈ s) (hw : w ∉ s)
    (hN : ∀ x ∈ s, G.Adj w x ↔ x = u) :
    (Dr G (insert w s)).card = 2 * (Dr G s).card := by
  have hs : 1 ≤ s.card := card_pos.2 ⟨u, hu⟩
  have hwu : w ≠ u := fun h => hw (h ▸ hu)
  have hc : (insert w s).card = s.card + 1 := card_insert_of_notMem hw
  have cu : ∀ I, u ∈ I → ind (cov G I u) = 1 := fun I h => if_pos ⟨u, h, Or.inl rfl⟩
  have N1 : ∀ I, I ⊆ s → ((Nb G (insert w s) I).card : ℤ) = (Nb G s I).card + ind (u ∈ I) := by
    intro I hI
    rw [card_Nb_insert _ _ _ _ hw]
    congr 1
    have : cov G I w ↔ u ∈ I := by
      constructor
      · rintro ⟨x, hx, h | h⟩
        · exact absurd (h ▸ hI hx) hw
        · exact ((hN x (hI hx)).1 h.symm) ▸ hx
      · exact fun h => ⟨u, h, Or.inr ((hN u hu).2 rfl).symm⟩
    exact congrArg ind (propext this)
  have N2 : ∀ I, I ⊆ s → ((Nb G (insert w s) (insert w I)).card : ℤ) =
      (Nb G s I).card + 1 - ind (cov G I u) + 1 := by
    intro I hI
    rw [card_Nb_insert _ _ _ _ hw]
    congr 1
    · have e1 : Nb G s (insert w I) = insert u (Nb G s I) := by
        ext y
        simp only [Nb, mem_filter, mem_insert]
        constructor
        · rintro ⟨hy, x, rfl | hx, h⟩
          · rcases h with rfl | h
            · exact absurd hy hw
            · exact Or.inl ((hN y hy).1 h)
          · exact Or.inr ⟨hy, x, hx, h⟩
        · rintro (rfl | ⟨hy, x, hx, h⟩)
          · exact ⟨hu, w, Or.inl rfl, Or.inr ((hN y hu).2 rfl)⟩
          · exact ⟨hy, x, Or.inr hx, h⟩
      rw [e1]
      by_cases h : cov G I u
      · have hm : u ∈ Nb G s I := mem_filter.2 ⟨hu, h⟩
        rw [insert_eq_of_mem hm, show ind (cov G I u) = 1 from if_pos h]; ring
      · have hm : u ∉ Nb G s I := fun h' => h (mem_filter.1 h').2
        rw [card_insert_of_notMem hm,
          show ind (cov G I u) = 0 from if_neg h]; push_cast; ring
    · exact if_pos ⟨w, by simp, Or.inl rfl⟩
  have M : ∀ a, a ∈ Dr G (insert w s) ↔ (∀ x, x ∉ insert w s → a x = 0) ∧
      a w + ∑ x ∈ s, a x = s.card ∧
      (∀ I, I ⊆ s → I.Nonempty → ∑ x ∈ I, a x ≤ ((Nb G s I).card : ℤ) + ind (u ∈ I) - 1) ∧
      ∀ I, I ⊆ s → a w + ∑ x ∈ I, a x ≤ ((Nb G s I).card : ℤ) + 1 - ind (cov G I u) := by
    intro a
    rw [mem_Dr _ _ (by omega), forall_insert, sum_insert hw, hc]
    push_cast
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, by linarith, fun I hI hn => ?_, fun I hI => ?_⟩
      · have := h3 I hI hn; rwa [N1 I hI] at this
      · have := h4 I hI; rw [N2 I hI, sum_insert (fun h => hw (hI h))] at this; linarith
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, by linarith, fun I hI hn => ?_, fun I hI => ?_⟩
      · rw [N1 I hI]; exact h3 I hI hn
      · rw [N2 I hI, sum_insert (fun h => hw (hI h))]; have := h4 I hI; linarith
  have Ms := fun a => mem_Dr G s hs a
  have nb0 : ((Nb G s ∅).card : ℤ) = 0 := by unfold Nb; simp
  have cov0 : ind (cov G ∅ u) = 0 := if_neg (by rintro ⟨x, hx, -⟩; simp at hx)
  rw [card_eq_sum_card_fiberwise (f := fun a => a w) (t := ({0, 1} : Finset ℤ)),
    sum_insert (by simp), sum_singleton, two_mul]
  · congr 1
    · refine card_nbij' (fun a => Function.update a u (a u - 1))
        (fun a => Function.update a u (a u + 1)) ?_ ?_ ?_ ?_
      · intro a ha
        obtain ⟨ha, h0⟩ := mem_filter.1 (mem_coe.1 ha)
        obtain ⟨h1, h2, h3, h4⟩ := (M a).1 ha
        have S1 : ∀ I, ∑ x ∈ I, Function.update a u (a u - 1) x = ∑ x ∈ I, a x - ind (u ∈ I) := by
          intro I
          by_cases h : u ∈ I
          · rw [sum_update_of_mem h, show ind (u ∈ I) = 1 from if_pos h, sdiff_singleton_eq_erase,
              ← add_sum_erase I a h]; ring
          · rw [sum_update_of_notMem h, show ind (u ∈ I) = 0 from if_neg h]; ring
        rw [mem_coe]; dsimp only; rw [Ms]
        refine ⟨fun x hx => ?_, ?_, fun I hI hn => ?_⟩
        · have hxu : x ≠ u := fun h => hx (h ▸ hu)
          rw [Function.update_of_ne hxu]
          by_cases hxw : x = w
          · rw [hxw]; exact h0
          · exact h1 x (by simp [hxw, hx])
        · rw [S1, show ind (u ∈ s) = 1 from if_pos hu]; linarith
        · rw [S1]; have := h3 I hI hn; linarith
      · intro a ha
        obtain ⟨h1, h2, h3⟩ := (Ms a).1 (mem_coe.1 ha)
        have S1 : ∀ I, ∑ x ∈ I, Function.update a u (a u + 1) x = ∑ x ∈ I, a x + ind (u ∈ I) := by
          intro I
          by_cases h : u ∈ I
          · rw [sum_update_of_mem h, show ind (u ∈ I) = 1 from if_pos h, sdiff_singleton_eq_erase,
              ← add_sum_erase I a h]; ring
          · rw [sum_update_of_notMem h, show ind (u ∈ I) = 0 from if_neg h]; ring
        have hw0 : Function.update a u (a u + 1) w = 0 := by
          rw [Function.update_of_ne hwu]; exact h1 w hw
        rw [mem_coe, mem_filter]; dsimp only; rw [M]
        refine ⟨⟨fun x hx => ?_, ?_, fun I hI hn => ?_, fun I hI => ?_⟩, hw0⟩
        · simp only [mem_insert, not_or] at hx
          rw [Function.update_of_ne (by rintro rfl; exact hx.2 hu)]; exact h1 x hx.2
        · rw [hw0, S1, show ind (u ∈ s) = 1 from if_pos hu]; linarith
        · rw [S1]; have := h3 I hI hn; linarith
        · rw [hw0, S1]
          rcases I.eq_empty_or_nonempty with rfl | hn
          · rw [nb0, cov0]; simp [ind]
          · have := h3 I hI hn
            by_cases h : u ∈ I
            · rw [cu I h, show ind (u ∈ I) = 1 from if_pos h]; linarith
            · have := ind_le (cov G I u)
              rw [show ind (u ∈ I) = 0 from if_neg h]; linarith
      · intro a _; simp
      · intro a _; simp
    · refine card_nbij' (fun a => Function.update a w 0) (fun a => Function.update a w 1) ?_ ?_ ?_ ?_
      · intro a ha
        obtain ⟨ha, h0⟩ := mem_filter.1 (mem_coe.1 ha)
        obtain ⟨h1, h2, h3, h4⟩ := (M a).1 ha
        have S1 : ∀ I, I ⊆ s → ∑ x ∈ I, Function.update a w 0 x = ∑ x ∈ I, a x :=
          fun I hI => sum_update_of_notMem (fun h => hw (hI h)) _ _
        rw [mem_coe]; dsimp only; rw [Ms]
        refine ⟨fun x hx => ?_, ?_, fun I hI hn => ?_⟩
        · by_cases hxw : x = w
          · rw [hxw]; simp
          · rw [Function.update_of_ne hxw]; exact h1 x (by simp [hxw, hx])
        · rw [S1 s subset_rfl]; linarith
        · rw [S1 I hI]
          by_cases h : u ∈ I
          · have := h4 I hI; rw [cu I h] at this; linarith
          · have := h3 I hI hn; rw [show ind (u ∈ I) = 0 from if_neg h] at this; linarith
      · intro a ha
        obtain ⟨h1, h2, h3⟩ := (Ms a).1 (mem_coe.1 ha)
        have S1 : ∀ I, I ⊆ s → ∑ x ∈ I, Function.update a w 1 x = ∑ x ∈ I, a x :=
          fun I hI => sum_update_of_notMem (fun h => hw (hI h)) _ _
        have hw0 : Function.update a w 1 w = 1 := by simp
        rw [mem_coe, mem_filter]; dsimp only; rw [M]
        refine ⟨⟨fun x hx => ?_, ?_, fun I hI hn => ?_, fun I hI => ?_⟩, hw0⟩
        · simp only [mem_insert, not_or] at hx
          rw [Function.update_of_ne hx.1]; exact h1 x hx.2
        · rw [hw0, S1 s subset_rfl]; linarith
        · rw [S1 I hI]; have := h3 I hI hn; have := ind_nonneg (u ∈ I); linarith
        · rw [hw0, S1 I hI]
          rcases I.eq_empty_or_nonempty with rfl | hn
          · rw [nb0, cov0]; simp
          · have := h3 I hI hn; have := ind_le (cov G I u); linarith
      · intro a ha
        obtain ⟨ha, h0⟩ := mem_filter.1 (mem_coe.1 ha)
        simp [← h0]
      · intro a ha
        have := ((Ms a).1 (mem_coe.1 ha)).1 w hw
        simp [← this]
  · intro a ha
    obtain ⟨h1, h2, h3, h4⟩ := (M a).1 (mem_coe.1 ha)
    have e1 := h4 ∅ (by simp)
    rw [nb0, cov0, sum_empty] at e1
    have e2 := h3 s subset_rfl ⟨u, hu⟩
    have e3 : ((Nb G s s).card : ℤ) ≤ s.card := by exact_mod_cast card_le_card (filter_subset _ _)
    rw [show ind (u ∈ s) = 1 from if_pos hu] at e2
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega

/-- removing a vertex with neighbours among `u`, `v` and joining `u` and `v` keeps connectedness -/
lemma conn_remove (G : SimpleGraph V) (T : Finset V) (u v w : V) (hw : w ∈ T) (huv : u ≠ v)
    (hN : ∀ x ∈ T, G.Adj w x → x = u ∨ x = v) (h : Conn G T) :
    Conn (G ⊔ SimpleGraph.edge u v) (T.erase w) := by
  intro A hA hne hcl
  have hwA : w ∉ A := fun h => by simpa using hA h
  have aa : (G ⊔ SimpleGraph.edge u v).Adj u v := by simp [SimpleGraph.edge_adj, huv]
  by_cases hc : u ∈ A ∨ v ∈ A
  · have := h (insert w A) (insert_subset hw (hA.trans (erase_subset _ _))) (insert_nonempty _ _) (by
      intro x hx y hy hxy
      by_cases hyw : y = w
      · simp [hyw]
      · refine mem_insert_of_mem ?_
        rcases mem_insert.1 hx with rfl | hx
        · have hy' : y ∈ T.erase x := mem_erase.2 ⟨hyw, hy⟩
          rcases hN y hy hxy with rfl | rfl
          · rcases hc with hc | hc
            · exact hc
            · exact hcl _ hc _ hy' aa.symm
          · rcases hc with hc | hc
            · exact hcl _ hc _ hy' aa
            · exact hc
        · exact hcl x hx y (mem_erase.2 ⟨hyw, hy⟩) (Or.inl hxy))
    rw [← this, erase_insert hwA]
  · push Not at hc
    have := h A (hA.trans (erase_subset _ _)) hne (by
      intro x hx y hy hxy
      by_cases hyw : y = w
      · subst hyw
        rcases hN x (mem_of_mem_erase (hA hx)) hxy.symm with rfl | rfl
        · exact absurd hx hc.1
        · exact absurd hx hc.2
      · exact hcl x hx y (mem_erase.2 ⟨hyw, hy⟩) (Or.inl hxy))
    exact absurd (this ▸ hw) hwA

end conn

section faces
variable {V : Type*} [Fintype V] [LinearOrder V]

/-- no two edges between points of `s` cross -/
def NC (G : SimpleGraph V) (s : Finset V) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, ∀ d ∈ s, a < b → b < c → c < d → ¬ (G.Adj a c ∧ G.Adj b d)

lemma NC.mono {G : SimpleGraph V} {s t : Finset V} (h : NC G t) (hst : s ⊆ t) : NC G s :=
  fun a ha b hb c hc d hd => h a (hst ha) b (hst hb) c (hst hc) d (hst hd)

def Face (G : SimpleGraph V) (F : Finset V) : Prop :=
  3 ≤ F.card ∧ ∀ x ∈ F, ∀ y ∈ F, x < y →
    (G.Adj x y ↔ (∀ z ∈ F, ¬ (x < z ∧ z < y)) ∨ (∀ z ∈ F, x ≤ z ∧ z ≤ y))

noncomputable def faces (G : SimpleGraph V) (s : Finset V) : Finset (Finset V) :=
  s.powerset.filter (Face G)

lemma mem_faces {G : SimpleGraph V} {s F : Finset V} : F ∈ faces G s ↔ F ⊆ s ∧ Face G F := by
  simp [faces]

/-- the next corner below or the last corner -/
lemma Face.nbrs {G : SimpleGraph V} {F : Finset V} (h : Face G F) {w : V} (hw : w ∈ F) :
    ∃ p ∈ F, ∃ q ∈ F, p ≠ q ∧ G.Adj w p ∧ G.Adj w q := by
  obtain ⟨h3, h⟩ := h
  have hne : F.Nonempty := ⟨w, hw⟩
  have two : ∀ a b : V, ∃ z ∈ F, z ≠ a ∧ z ≠ b := by
    intro a b
    by_contra hcon
    push Not at hcon
    have : F ⊆ {a, b} := fun z hz => by
      by_cases h : z = a
      · simp [h]
      · simp [hcon z hz h]
    have := card_le_card this
    have := card_le_two (a := a) (b := b)
    omega
  -- lower neighbour
  by_cases h1 : (F.filter (· < w)).Nonempty
  · have hp := max'_mem _ h1
    set p := (F.filter (· < w)).max' h1
    obtain ⟨hpF, hpw⟩ := mem_filter.1 hp
    have ap : G.Adj p w := (h p hpF w hw hpw).2 (Or.inl fun z hz hzz =>
      absurd (le_max' _ z (mem_filter.2 ⟨hz, hzz.2⟩)) (not_le.2 hzz.1))
    by_cases h2 : (F.filter (w < ·)).Nonempty
    · have hq := min'_mem _ h2
      set q := (F.filter (w < ·)).min' h2
      obtain ⟨hqF, hqw⟩ := mem_filter.1 hq
      have aq : G.Adj w q := (h w hw q hqF hqw).2 (Or.inl fun z hz hzz =>
        absurd (min'_le _ z (mem_filter.2 ⟨hz, hzz.1⟩)) (not_le.2 hzz.2))
      exact ⟨p, hpF, q, hqF, (hpw.trans hqw).ne, ap.symm, aq⟩
    · -- `w` is the largest
      have hmax : ∀ z ∈ F, z ≤ w := fun z hz => not_lt.1 fun hh => h2 ⟨z, mem_filter.2 ⟨hz, hh⟩⟩
      have hm := min'_mem F hne
      set m := F.min' hne with hmdef
      have hmle : ∀ z ∈ F, m ≤ z := fun z hz => min'_le _ z hz
      have hmw : m < w := lt_of_le_of_lt (hmle p hpF) hpw
      have am : G.Adj m w := (h m hm w hw hmw).2 (Or.inr fun z hz => ⟨hmle z hz, hmax z hz⟩)
      refine ⟨p, hpF, m, hm, ?_, ap.symm, am.symm⟩
      intro hpm
      obtain ⟨z, hz, hz1, hz2⟩ := two m w
      have h3 : z < w := lt_of_le_of_ne (hmax z hz) hz2
      have h4 : z ≤ p := le_max' _ z (mem_filter.2 ⟨hz, h3⟩)
      exact hz1 (le_antisymm (hpm ▸ h4) (hmle z hz))
  · have hmin : ∀ z ∈ F, w ≤ z := fun z hz => not_lt.1 fun hh => h1 ⟨z, mem_filter.2 ⟨hz, hh⟩⟩
    obtain ⟨z0, hz0, hz0w, -⟩ := two w w
    have h2 : (F.filter (w < ·)).Nonempty :=
      ⟨z0, mem_filter.2 ⟨hz0, lt_of_le_of_ne (hmin z0 hz0) (Ne.symm hz0w)⟩⟩
    have hq := min'_mem _ h2
    set q := (F.filter (w < ·)).min' h2
    obtain ⟨hqF, hqw⟩ := mem_filter.1 hq
    have aq : G.Adj w q := (h w hw q hqF hqw).2 (Or.inl fun z hz hzz =>
      absurd (min'_le _ z (mem_filter.2 ⟨hz, hzz.1⟩)) (not_le.2 hzz.2))
    have hm := max'_mem F hne
    set m := F.max' hne with hmdef
    have hmle : ∀ z ∈ F, z ≤ m := fun z hz => le_max' _ z hz
    have hmw : w < m := lt_of_lt_of_le hqw (hmle q hqF)
    have am : G.Adj w m := (h w hw m hm hmw).2 (Or.inr fun z hz => ⟨hmin z hz, hmle z hz⟩)
    refine ⟨q, hqF, m, hm, ?_, aq, am⟩
    intro hpm
    obtain ⟨z, hz, hz1, hz2⟩ := two m w
    have h3 : w < z := lt_of_le_of_ne (hmin z hz) (Ne.symm hz2)
    have h4 : q ≤ z := min'_le _ z (mem_filter.2 ⟨hz, h3⟩)
    exact hz1 (le_antisymm (hmle z hz) (hpm ▸ h4))

/-- some vertex has its neighbours among its two neighbours in the order -/
lemma exists_ear (G : SimpleGraph V) (s : Finset V) (hs : 3 ≤ s.card) (hnc : NC G s) :
    ∃ u ∈ s, ∃ w ∈ s, ∃ v ∈ s, u < w ∧ w < v ∧ (∀ z ∈ s, z ≤ u ∨ z = w ∨ v ≤ z) ∧
      ∀ x ∈ s, G.Adj w x → x = u ∨ x = v := by
  -- between consecutive points
  have cons : ∀ w ∈ s, (∃ a ∈ s, a < w) → (∃ b ∈ s, w < b) →
      ∃ u ∈ s, ∃ v ∈ s, u < w ∧ w < v ∧ (∀ z ∈ s, z ≤ u ∨ z = w ∨ v ≤ z) := by
    rintro w hw ⟨a, ha, haw⟩ ⟨b, hb, hwb⟩
    have h1 : (s.filter (· < w)).Nonempty := ⟨a, mem_filter.2 ⟨ha, haw⟩⟩
    have h2 : (s.filter (w < ·)).Nonempty := ⟨b, mem_filter.2 ⟨hb, hwb⟩⟩
    refine ⟨_, (mem_filter.1 (max'_mem _ h1)).1, _, (mem_filter.1 (min'_mem _ h2)).1,
      (mem_filter.1 (max'_mem _ h1)).2, (mem_filter.1 (min'_mem _ h2)).2, fun z hz => ?_⟩
    rcases lt_trichotomy z w with h | h | h
    · exact Or.inl (le_max' _ z (mem_filter.2 ⟨hz, h⟩))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (min'_le _ z (mem_filter.2 ⟨hz, h⟩)))
  let P := (s ×ˢ s).filter fun p => G.Adj p.1 p.2 ∧ ∃ z ∈ s, p.1 < z ∧ z < p.2
  -- it is enough to find `w` in the middle with only short edges
  suffices h : ∃ w ∈ s, (∃ a ∈ s, a < w) ∧ (∃ b ∈ s, w < b) ∧
      ∀ x ∈ s, G.Adj w x → (∀ z ∈ s, ¬ (w < z ∧ z < x)) ∧ ∀ z ∈ s, ¬ (x < z ∧ z < w) by
    obtain ⟨w, hw, ha, hb, h⟩ := h
    obtain ⟨u, hu, v, hv, huw, hwv, hc⟩ := cons w hw ha hb
    refine ⟨u, hu, w, hw, v, hv, huw, hwv, hc, fun x hx hax => ?_⟩
    obtain ⟨h1, h2⟩ := h x hx hax
    rcases hc x hx with h3 | h3 | h3
    · left
      rcases h3.lt_or_eq with h4 | h4
      · exact absurd ⟨h4, huw⟩ (h2 u hu)
      · exact h4
    · exact absurd (h3 ▸ hax) (G.loopless.irrefl _)
    · right
      rcases h3.lt_or_eq with h4 | h4
      · exact absurd ⟨hwv, h4⟩ (h1 v hv)
      · exact h4.symm
  by_cases hP : P.Nonempty
  · obtain ⟨⟨x, y⟩, hxy, hmin⟩ := exists_min_image P
      (fun p => (s.filter fun z => p.1 < z ∧ z < p.2).card) hP
    obtain ⟨hxys, hadj, w, hw, hxw, hwy⟩ := mem_filter.1 hxy
    obtain ⟨hx, hy⟩ := mem_product.1 hxys
    simp only at hadj hxw hwy hx hy
    refine ⟨w, hw, ⟨x, hx, hxw⟩, ⟨y, hy, hwy⟩, fun q hq hwq => ?_⟩
    have hq1 : x ≤ q := by
      by_contra hc
      rw [not_le] at hc
      exact hnc q hq x hx w hw y hy hc hxw hwy ⟨hwq.symm, hadj⟩
    have hq2 : q ≤ y := by
      by_contra hc
      rw [not_le] at hc
      exact hnc x hx w hw y hy q hq hxw hwy hc ⟨hadj, hwq⟩
    constructor
    · intro z hz hzz
      have := hmin (w, q) (mem_filter.2 ⟨mem_product.2 ⟨hw, hq⟩, hwq, z, hz, hzz⟩)
      refine absurd (card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩)) (not_lt.2 this)
      · intro a ha
        simp only [mem_filter] at ha ⊢
        exact ⟨ha.1, hxw.trans ha.2.1, ha.2.2.trans_le hq2⟩
      · intro he
        have : w ∈ s.filter fun z => x < z ∧ z < y := mem_filter.2 ⟨hw, hxw, hwy⟩
        have hh := he ▸ this
        simp only [mem_filter] at hh
        exact lt_irrefl _ hh.2.1
    · intro z hz hzz
      have := hmin (q, w) (mem_filter.2 ⟨mem_product.2 ⟨hq, hw⟩, hwq.symm, z, hz, hzz⟩)
      refine absurd (card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩)) (not_lt.2 this)
      · intro a ha
        simp only [mem_filter] at ha ⊢
        exact ⟨ha.1, lt_of_le_of_lt hq1 ha.2.1, ha.2.2.trans hwy⟩
      · intro he
        have : w ∈ s.filter fun z => x < z ∧ z < y := mem_filter.2 ⟨hw, hxw, hwy⟩
        have hh := he ▸ this
        simp only [mem_filter] at hh
        exact lt_irrefl _ hh.2.2
  · have hne : s.Nonempty := card_pos.1 (by omega)
    obtain ⟨w, hw⟩ : ((s.erase (s.min' hne)).erase (s.max' hne)).Nonempty := by
      rw [← card_pos]
      have h1 := pred_card_le_card_erase (s := s) (a := s.min' hne)
      have h2 := pred_card_le_card_erase (s := s.erase (s.min' hne)) (a := s.max' hne)
      omega
    obtain ⟨h1, h2⟩ := mem_erase.1 hw
    obtain ⟨h2, h3⟩ := mem_erase.1 h2
    refine ⟨w, h3, ⟨_, min'_mem s hne, lt_of_le_of_ne (min'_le _ _ h3) (Ne.symm h2)⟩,
      ⟨_, max'_mem s hne, lt_of_le_of_ne (le_max' _ _ h3) h1⟩, fun x hx hax => ⟨?_, ?_⟩⟩
    · intro z hz hzz
      exact hP ⟨(w, x), mem_filter.2 ⟨mem_product.2 ⟨h3, hx⟩, hax, z, hz, hzz⟩⟩
    · intro z hz hzz
      exact hP ⟨(x, w), mem_filter.2 ⟨mem_product.2 ⟨hx, h3⟩, hax.symm, z, hz, hzz⟩⟩

/-- faces do not use a vertex with fewer than two neighbours -/
lemma faces_erase (G : SimpleGraph V) (s : Finset V) (u w : V)
    (hN : ∀ x ∈ s, G.Adj w x → x = u) : faces G s = faces G (s.erase w) := by
  ext F
  rw [mem_faces, mem_faces, and_congr_left_iff]
  intro hF
  constructor
  · intro h x hx
    refine mem_erase.2 ⟨?_, h hx⟩
    rintro rfl
    obtain ⟨p, hp, q, hq, hpq, h1, h2⟩ := hF.nbrs hx
    exact hpq ((hN p (h hp) h1).trans (hN q (h hq) h2).symm)
  · exact fun h => h.trans (erase_subset _ _)

section ear
variable (G : SimpleGraph V) (s : Finset V) (u v w : V) (hu : u ∈ s) (hw : w ∈ s) (hv : v ∈ s)
  (huw : u < w) (hwv : w < v) (hc : ∀ z ∈ s, z ≤ u ∨ z = w ∨ v ≤ z)
  (hN : ∀ x ∈ s, G.Adj w x ↔ x = u ∨ x = v)
include hu hw hv huw hwv hc hN

omit hu hw hv huw hwv hc in
lemma face_uv {F : Finset V} (hF : Face G F) (hFs : F ⊆ s) (hwF : w ∈ F) : u ∈ F ∧ v ∈ F := by
  obtain ⟨p, hp, q, hq, hpq, h1, h2⟩ := hF.nbrs hwF
  rcases (hN p (hFs hp)).1 h1 with rfl | rfl <;> rcases (hN q (hFs hq)).1 h2 with rfl | rfl
  · exact absurd rfl hpq
  · exact ⟨hp, hq⟩
  · exact ⟨hq, hp⟩
  · exact absurd rfl hpq

/-- a triangular ear -/
lemma faces_tri (h : G.Adj u v) :
    faces G s = insert {u, w, v} (faces G (s.erase w)) ∧
      ({u, w, v} : Finset V) ∉ faces G (s.erase w) := by
  have huv := huw.trans hwv
  have aw := (hN u hu).2 (Or.inl rfl)
  have av := (hN v hv).2 (Or.inr rfl)
  constructor
  · ext F
    rw [mem_insert, mem_faces, mem_faces]
    constructor
    · rintro ⟨hFs, hF⟩
      by_cases hwF : w ∈ F
      · left
        obtain ⟨huF, hvF⟩ := face_uv G s u v w hN hF hFs hwF
        rcases (hF.2 u huF v hvF huv).1 h with h1 | h1
        · exact absurd ⟨huw, hwv⟩ (h1 w hwF)
        · ext z
          simp only [mem_insert, mem_singleton]
          constructor
          · intro hz
            rcases hc z (hFs hz) with h2 | h2 | h2
            · exact Or.inl (le_antisymm h2 (h1 z hz).1)
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (le_antisymm (h1 z hz).2 h2))
          · rintro (rfl | rfl | rfl) <;> assumption
      · exact Or.inr ⟨fun x hx => mem_erase.2 ⟨fun hh => hwF (hh ▸ hx), hFs hx⟩, hF⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · refine ⟨by intro z; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl | rfl) <;> assumption, ?_, ?_⟩
        · rw [card_eq_three.2 ⟨u, w, v, huw.ne, huv.ne, hwv.ne, rfl⟩]
        · intro x hx y hy hxy
          simp only [mem_insert, mem_singleton] at hx hy
          have e : ∀ z ∈ ({u, w, v} : Finset V), z = u ∨ z = w ∨ z = v := by
            intro z hz; simpa using hz
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
            first
            | exact absurd hxy (lt_irrefl _)
            | exact absurd hxy (not_lt.2 huw.le)
            | exact absurd hxy (not_lt.2 huv.le)
            | exact absurd hxy (not_lt.2 hwv.le)
            | skip
          · refine iff_of_true aw.symm (Or.inl fun z hz hzz => ?_)
            rcases e z hz with rfl | rfl | rfl
            · exact lt_irrefl _ hzz.1
            · exact lt_irrefl _ hzz.2
            · exact absurd hzz.2 (not_lt.2 hwv.le)
          · refine iff_of_true h (Or.inr fun z hz => ?_)
            rcases e z hz with rfl | rfl | rfl
            · exact ⟨le_rfl, hxy.le⟩
            · exact ⟨huw.le, hwv.le⟩
            · exact ⟨hxy.le, le_rfl⟩
          · refine iff_of_true av (Or.inl fun z hz hzz => ?_)
            rcases e z hz with rfl | rfl | rfl
            · exact absurd hzz.1 (not_lt.2 huw.le)
            · exact lt_irrefl _ hzz.1
            · exact lt_irrefl _ hzz.2
      · exact ⟨h1.trans (erase_subset _ _), h2⟩
  · rw [mem_faces]
    rintro ⟨h1, -⟩
    have := h1 (show w ∈ ({u, w, v} : Finset V) by simp)
    simp at this

omit hu hw hv huw hwv hc hN in
lemma edge_adj_iff (huv : u ≠ v) (x y : V) : (G ⊔ SimpleGraph.edge u v).Adj x y ↔
    G.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  constructor
  · rintro (h | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, -⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
  · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩
    · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, huv.symm⟩

omit hw hN in
/-- `u` and `v` are neighbours in the order of `s \ {w}`, so a new edge `uv` crosses nothing -/
lemma NC_edge (hnc : NC G s) : NC (G ⊔ SimpleGraph.edge u v) (s.erase w) := by
  have huv := huw.trans hwv
  have hc' : ∀ z ∈ s.erase w, z ≤ u ∨ v ≤ z := by
    intro z hz
    obtain ⟨h1, h2⟩ := mem_erase.1 hz
    rcases hc z h2 with h | h | h
    · exact Or.inl h
    · exact absurd h h1
    · exact Or.inr h
  intro a ha b hb c hcc d hd hab hbc hcd
  rw [edge_adj_iff G u v huv.ne, edge_adj_iff G u v huv.ne]
  rintro ⟨h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, h2 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact hnc a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) c (mem_of_mem_erase hcc) d
      (mem_of_mem_erase hd) hab hbc hcd ⟨h1, h2⟩
  · rcases hc' c hcc with h | h
    · exact absurd hbc (not_lt.2 h)
    · exact absurd hcd (not_lt.2 h)
  · exact absurd (hbc.trans hcd) (not_lt.2 huv.le)
  · rcases hc' b hb with h | h
    · exact absurd hab (not_lt.2 h)
    · exact absurd hbc (not_lt.2 h)
  · exact lt_irrefl _ hab
  · exact lt_irrefl _ hbc
  · exact absurd (hab.trans hbc) (not_lt.2 huv.le)
  · first
    | exact absurd (hab.trans hbc) (not_lt.2 huv.le)
    | exact absurd (hbc.trans hcd) (not_lt.2 huv.le)
    | exact absurd hab (not_lt.2 huv.le)
    | exact absurd hbc (not_lt.2 huv.le)
    | exact lt_irrefl _ hab
  · first
    | exact absurd (hab.trans hbc) (not_lt.2 huv.le)
    | exact absurd (hbc.trans hcd) (not_lt.2 huv.le)
    | exact absurd hab (not_lt.2 huv.le)
    | exact lt_irrefl _ hab

/-- the new faces after `uv` is added -/
lemma faces_sub (h : ¬ G.Adj u v) :
    faces (G ⊔ SimpleGraph.edge u v) (s.erase w) =
      faces G (s.erase w) ∪ (faces (G ⊔ SimpleGraph.edge u v) (s.erase w)).filter
        (fun F => u ∈ F ∧ v ∈ F) ∧
    Disjoint (faces G (s.erase w)) ((faces (G ⊔ SimpleGraph.edge u v) (s.erase w)).filter
        (fun F => u ∈ F ∧ v ∈ F)) ∧
    faces G s = faces G (s.erase w) ∪ ((faces (G ⊔ SimpleGraph.edge u v) (s.erase w)).filter
        (fun F => u ∈ F ∧ v ∈ F)).image (insert w) ∧
    Disjoint (faces G (s.erase w)) (((faces (G ⊔ SimpleGraph.edge u v) (s.erase w)).filter
        (fun F => u ∈ F ∧ v ∈ F)).image (insert w)) := by
  have huv := huw.trans hwv
  have hc' : ∀ z ∈ s.erase w, z ≤ u ∨ v ≤ z := by
    intro z hz
    obtain ⟨h1, h2⟩ := mem_erase.1 hz
    rcases hc z h2 with h | h | h
    · exact Or.inl h
    · exact absurd h h1
    · exact Or.inr h
  have ea := edge_adj_iff G u v huv.ne
  -- faces of `G` do not contain both
  have nb : ∀ F, F ⊆ s.erase w → Face G F → ¬ (u ∈ F ∧ v ∈ F) := by
    rintro F hFs hF ⟨h1, h2⟩
    refine h ((hF.2 u h1 v h2 huv).2 (Or.inl fun z hz hzz => ?_))
    rcases hc' z (hFs hz) with h3 | h3
    · exact absurd hzz.1 (not_lt.2 h3)
    · exact absurd hzz.2 (not_lt.2 h3)
  have same : ∀ F, F ⊆ s.erase w → ¬ (u ∈ F ∧ v ∈ F) →
      (Face G F ↔ Face (G ⊔ SimpleGraph.edge u v) F) := by
    intro F hFs hF
    unfold Face
    refine and_congr_right fun _ => forall₂_congr fun x hx => forall₂_congr fun y hy => ?_
    refine imp_congr_right fun _ => ?_
    have : (G ⊔ SimpleGraph.edge u v).Adj x y ↔ G.Adj x y := by
      rw [ea]
      constructor
      · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact h
        · exact absurd ⟨hx, hy⟩ hF
        · exact absurd ⟨hy, hx⟩ hF
      · exact Or.inl
    rw [this]
  -- the correspondence `F ↦ insert w F`
  have ins : ∀ F, F ⊆ s.erase w → u ∈ F → v ∈ F →
      (Face G (insert w F) ↔ Face (G ⊔ SimpleGraph.edge u v) F) := by
    intro F hFs huF hvF
    have hwF : w ∉ F := fun h => by simpa using hFs h
    have hcF : ∀ z ∈ F, z ≤ u ∨ v ≤ z := fun z hz => hc' z (hFs hz)
    have card3 : Face G (insert w F) → 3 ≤ F.card := by
      intro hF
      have h1 := hF.1
      rw [card_insert_of_notMem hwF] at h1
      by_contra hlt
      have h2 : F.card = 2 := by omega
      have h3 : F = {u, v} := (eq_of_subset_of_card_le
        (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
        (by rw [card_pair huv.ne]; omega)).symm
      refine h ((hF.2 u (by simp [huF]) v (by simp [hvF]) huv).2 (Or.inr fun z hz => ?_))
      rw [h3] at hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨huw.le, hwv.le⟩
      · exact ⟨le_rfl, huv.le⟩
      · exact ⟨huv.le, le_rfl⟩
    have main : 3 ≤ F.card → (Face G (insert w F) ↔ Face (G ⊔ SimpleGraph.edge u v) F) := by
      intro h3
      obtain ⟨z0, hz0, hz0uv⟩ : ∃ z ∈ F, ¬ (u ≤ z ∧ z ≤ v) := by
        by_contra hcon
        push Not at hcon
        have : F ⊆ {u, v} := fun z hz => by
          have h4 := hcon z hz
          rcases hcF z hz with h5 | h5
          · simp [le_antisymm h5 h4.1]
          · simp [le_antisymm h4.2 h5]
        have := card_le_card this
        have := card_le_two (a := u) (b := v)
        omega
      have key : ∀ x ∈ F, ∀ y ∈ F, x < y →
          ((G.Adj x y ↔ (∀ z ∈ insert w F, ¬ (x < z ∧ z < y)) ∨
            (∀ z ∈ insert w F, x ≤ z ∧ z ≤ y)) ↔
          ((G ⊔ SimpleGraph.edge u v).Adj x y ↔
            (∀ z ∈ F, ¬ (x < z ∧ z < y)) ∨ (∀ z ∈ F, x ≤ z ∧ z ≤ y))) := by
        intro x hx y hy hxy
        by_cases hxy' : x = u ∧ y = v
        · obtain ⟨rfl, rfl⟩ := hxy'
          refine iff_of_true (iff_of_false h ?_) (iff_of_true ((ea _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
            (Or.inl fun z hz hzz => ?_))
          · rintro (h4 | h4)
            · exact h4 w (mem_insert_self _ _) ⟨huw, hwv⟩
            · exact hz0uv (h4 z0 (mem_insert_of_mem hz0))
          · rcases hcF z hz with h3 | h3
            · exact absurd hzz.1 (not_lt.2 h3)
            · exact absurd hzz.2 (not_lt.2 h3)
        · have e1 : (G ⊔ SimpleGraph.edge u v).Adj x y ↔ G.Adj x y := by
            rw [ea]
            constructor
            · rintro (h | h | ⟨rfl, rfl⟩)
              · exact h
              · exact absurd h hxy'
              · exact absurd hxy (not_lt.2 huv.le)
            · exact Or.inl
          have e2 : (∀ z ∈ insert w F, ¬ (x < z ∧ z < y)) ↔ ∀ z ∈ F, ¬ (x < z ∧ z < y) := by
            constructor
            · exact fun hh z hz => hh z (mem_insert_of_mem hz)
            · intro hh z hz
              rcases mem_insert.1 hz with rfl | hz
              · rintro ⟨h4, h5⟩
                have h6 : x ≤ u := (hcF x hx).resolve_right fun h7 =>
                  absurd (h4.trans hwv) (not_lt.2 h7)
                have h7 : v ≤ y := (hcF y hy).resolve_left fun h7 =>
                  absurd (huw.trans h5) (not_lt.2 h7)
                rcases h6.lt_or_eq with h8 | h8
                · exact hh u huF ⟨h8, huw.trans h5⟩
                · rcases h7.lt_or_eq with h9 | h9
                  · exact hh v hvF ⟨h4.trans hwv, h9⟩
                  · exact hxy' ⟨h8, h9.symm⟩
              · exact hh z hz
          have e3 : (∀ z ∈ insert w F, x ≤ z ∧ z ≤ y) ↔ ∀ z ∈ F, x ≤ z ∧ z ≤ y := by
            constructor
            · exact fun hh z hz => hh z (mem_insert_of_mem hz)
            · intro hh z hz
              rcases mem_insert.1 hz with rfl | hz
              · exact ⟨(hh u huF).1.trans huw.le, hwv.le.trans (hh v hvF).2⟩
              · exact hh z hz
          rw [e1, e2, e3]
      constructor
      · intro hF
        exact ⟨h3, fun x hx y hy hxy => (key x hx y hy hxy).1
          (hF.2 x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hxy)⟩
      · intro hF
        refine ⟨h3.trans (card_le_card (subset_insert _ _)), fun x hx0 y hy0 hxy => ?_⟩
        rcases mem_insert.1 hx0 with rfl | hx
        · rcases mem_insert.1 hy0 with rfl | hy
          · exact absurd hxy (lt_irrefl _)
          · -- `x = w`
            have hvy : v ≤ y := (hcF y hy).resolve_left fun h7 =>
              absurd (huw.trans hxy) (not_lt.2 h7)
            rw [hN y (mem_of_mem_erase (hFs hy))]
            constructor
            · rintro (rfl | rfl)
              · exact absurd hxy (not_lt.2 huw.le)
              · refine Or.inl fun z hz hzz => ?_
                rcases mem_insert.1 hz with rfl | hz
                · exact lt_irrefl _ hzz.1
                · rcases hcF z hz with h8 | h8
                  · exact absurd (huw.trans hzz.1) (not_lt.2 h8)
                  · exact absurd hzz.2 (not_lt.2 h8)
            · rintro (h8 | h8)
              · right
                by_contra hne
                exact h8 v (mem_insert_of_mem hvF) ⟨hwv, lt_of_le_of_ne hvy (Ne.symm hne)⟩
              · exact absurd (h8 u (mem_insert_of_mem huF)).1 (not_le.2 huw)
        · rcases mem_insert.1 hy0 with rfl | hy
          · have hvy : x ≤ u := (hcF x hx).resolve_right fun h7 =>
              absurd (hxy.trans hwv) (not_lt.2 h7)
            rw [SimpleGraph.adj_comm, hN x (mem_of_mem_erase (hFs hx))]
            constructor
            · rintro (rfl | rfl)
              · refine Or.inl fun z hz hzz => ?_
                rcases mem_insert.1 hz with rfl | hz
                · exact lt_irrefl _ hzz.2
                · rcases hcF z hz with h8 | h8
                  · exact absurd hzz.1 (not_lt.2 h8)
                  · exact absurd (hzz.2.trans hwv) (not_lt.2 h8)
              · exact absurd hxy (not_lt.2 hwv.le)
            · rintro (h8 | h8)
              · left
                by_contra hne
                exact h8 u (mem_insert_of_mem huF) ⟨lt_of_le_of_ne hvy hne, huw⟩
              · exact absurd (h8 v (mem_insert_of_mem hvF)).2 (not_le.2 hwv)
          · exact (key x hx y hy hxy).2 (hF.2 x hx y hy hxy)
    exact ⟨fun hF => (main (card3 hF)).1 hF, fun hF => (main hF.1).2 hF⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext F
    rw [mem_union, mem_filter, mem_faces, mem_faces]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hF : u ∈ F ∧ v ∈ F
      · exact Or.inr ⟨⟨h1, h2⟩, hF⟩
      · exact Or.inl ⟨h1, (same F h1 hF).2 h2⟩
    · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, -⟩)
      · exact ⟨h1, (same F h1 (nb F h1 h2)).1 h2⟩
      · exact ⟨h1, h2⟩
  · rw [disjoint_left]
    intro F h1 h2
    rw [mem_faces] at h1
    exact nb F h1.1 h1.2 (mem_filter.1 h2).2
  · ext F
    rw [mem_union, mem_image, mem_faces, mem_faces]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hwF : w ∈ F
      · right
        obtain ⟨h3, h4⟩ := face_uv G s u v w hN h2 h1 hwF
        have h5 : F.erase w ⊆ s.erase w := erase_subset_erase _ h1
        have h6 : u ∈ F.erase w := mem_erase.2 ⟨huw.ne, h3⟩
        have h7 : v ∈ F.erase w := mem_erase.2 ⟨hwv.ne', h4⟩
        refine ⟨F.erase w, mem_filter.2 ⟨mem_faces.2 ⟨h5, ?_⟩, h6, h7⟩, insert_erase hwF⟩
        rw [← ins _ h5 h6 h7, insert_erase hwF]; exact h2
      · exact Or.inl ⟨fun x hx => mem_erase.2 ⟨fun hh => hwF (hh ▸ hx), h1 hx⟩, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨F', hF', rfl⟩)
      · exact ⟨h1.trans (erase_subset _ _), h2⟩
      · obtain ⟨h1, h2, h3⟩ := mem_filter.1 hF'
        obtain ⟨h4, h5⟩ := mem_faces.1 h1
        exact ⟨insert_subset hw (h4.trans (erase_subset _ _)), (ins _ h4 h2 h3).2 h5⟩
  · rw [disjoint_left]
    intro F h1 h2
    obtain ⟨F', -, rfl⟩ := mem_image.1 h2
    have := (mem_faces.1 h1).1 (mem_insert_self w F')
    simp at this

end ear
end faces

section core
variable {V : Type*} [Fintype V] [LinearOrder V]

lemma next_adj {G : SimpleGraph V} {F : Finset V} (hF : Face G F) {x y0 : V} (hx : x ∈ F)
    (hy0 : y0 ∈ F) (hxy : x < y0) : ∃ y ∈ F, x < y ∧ y ≤ y0 ∧ G.Adj x y := by
  have h2 : (F.filter (x < ·)).Nonempty := ⟨y0, mem_filter.2 ⟨hy0, hxy⟩⟩
  have hq := min'_mem _ h2
  set q := (F.filter (x < ·)).min' h2
  obtain ⟨hqF, hqw⟩ := mem_filter.1 hq
  exact ⟨q, hqF, hqw, min'_le _ _ (mem_filter.2 ⟨hy0, hxy⟩),
    (hF.2 x hx q hqF hqw).2 (Or.inl fun z hz hzz =>
      absurd (min'_le _ z (mem_filter.2 ⟨hz, hzz.1⟩)) (not_le.2 hzz.2))⟩

/-- if joining `u` and `v` is needed for connectedness, no face contains both -/
lemma no_face_of_cut (G : SimpleGraph V) (s : Finset V) (u v : V) (hu : u ∈ s) (hv : v ∈ s)
    (huv : u < v) (h1 : Conn (G ⊔ SimpleGraph.edge u v) s) (h2 : ¬ Conn G s) (F : Finset V)
    (hFs : F ⊆ s) (hF : Face (G ⊔ SimpleGraph.edge u v) F) (huF : u ∈ F) (hvF : v ∈ F)
    (hc : ∀ z ∈ s, z ≤ u ∨ v ≤ z) : False := by
  have ea := edge_adj_iff G u v huv.ne
  -- a closed set that separates `u` from `v`
  obtain ⟨A, hcl, huA, hvA⟩ : ∃ A : Finset V, (∀ x ∈ A, ∀ y ∈ s, G.Adj x y → y ∈ A) ∧
      u ∈ A ∧ v ∉ A := by
    unfold Conn at h2
    push Not at h2
    obtain ⟨A, hA, hne, hcl, hAs⟩ := h2
    by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
    · exfalso
      refine hAs (h1 A hA hne fun x hx y hy hxy => ?_)
      rcases (ea x y).1 hxy with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcl x hx y hy h
      · exact hvA
      · exact huA
    · exact ⟨A, hcl, huA, hvA⟩
    · refine ⟨s \ A, fun x hx y hy hxy => mem_sdiff.2 ⟨hy, fun hyA => ?_⟩,
        mem_sdiff.2 ⟨hu, huA⟩, fun h => (mem_sdiff.1 h).2 hvA⟩
      exact (mem_sdiff.1 hx).2 (hcl y hyA x (mem_sdiff.1 hx).1 hxy.symm)
    · exfalso
      refine hAs (h1 A hA hne fun x hx y hy hxy => ?_)
      rcases (ea x y).1 hxy with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcl x hx y hy h
      · exact absurd hx huA
      · exact absurd hx hvA
  -- everything up to `u` is in `A`
  have low : ∀ x ∈ F, x ≤ u → x ∈ A := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x0, hx0, hx0u, hx0A⟩ := hcon
    have hne : (F.filter fun x => x ≤ u ∧ x ∉ A).Nonempty := ⟨x0, mem_filter.2 ⟨hx0, hx0u, hx0A⟩⟩
    have hm := max'_mem _ hne
    set x := (F.filter fun x => x ≤ u ∧ x ∉ A).max' hne
    obtain ⟨hxF, hxu, hxA⟩ := mem_filter.1 hm
    have hlt : x < u := lt_of_le_of_ne hxu (by rintro h; exact hxA (h ▸ huA))
    obtain ⟨y, hyF, hxy, hyu, hadj⟩ := next_adj hF hxF huF hlt
    have hyA : y ∈ A := by
      by_contra hyA
      exact absurd (le_max' _ y (mem_filter.2 ⟨hyF, hyu, hyA⟩)) (not_le.2 hxy)
    rcases (ea x y).1 hadj with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact hxA (hcl y hyA x (hFs hxF) h.symm)
    · exact hlt.ne h
    · exact absurd hlt (not_lt.2 (h ▸ huv.le))
  have hne : F.Nonempty := ⟨u, huF⟩
  have hMA : F.max' hne ∈ A := by
    have hm := min'_mem F hne
    have hM := max'_mem F hne
    have h3 : F.min' hne ≤ u := min'_le _ _ huF
    have h4 : v ≤ F.max' hne := le_max' _ _ hvF
    have hadj := (hF.2 _ hm _ hM (h3.trans_lt (huv.trans_le h4))).2
      (Or.inr fun z hz => ⟨min'_le _ z hz, le_max' _ z hz⟩)
    rcases (ea _ _).1 hadj with h | ⟨h5, h6⟩ | ⟨h5, h6⟩
    · exact hcl _ (low _ hm h3) _ (hFs hM) h
    · exfalso
      have : F ⊆ {u, v} := fun z hz => by
        have h7 := min'_le _ z hz
        have h8 := le_max' _ z hz
        rw [h5] at h7; rw [h6] at h8
        rcases hc z (hFs hz) with h9 | h9
        · simp [le_antisymm h9 h7]
        · simp [le_antisymm h8 h9]
      have h9 := card_le_card this
      have h10 := card_le_two (a := u) (b := v)
      have := hF.1
      omega
    · exact absurd (h5 ▸ h3) (not_le.2 huv)
  have high : ∀ x ∈ F, v ≤ x → x ∈ A := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x0, hx0, hx0u, hx0A⟩ := hcon
    have hne' : (F.filter fun x => v ≤ x ∧ x ∉ A).Nonempty := ⟨x0, mem_filter.2 ⟨hx0, hx0u, hx0A⟩⟩
    have hm := max'_mem _ hne'
    set x := (F.filter fun x => v ≤ x ∧ x ∉ A).max' hne'
    obtain ⟨hxF, hxu, hxA⟩ := mem_filter.1 hm
    have hlt : x < F.max' hne := lt_of_le_of_ne (le_max' _ _ hxF) (by
      rintro h; exact hxA (h ▸ hMA))
    obtain ⟨y, hyF, hxy, -, hadj⟩ := next_adj hF hxF (max'_mem F hne) hlt
    have hyA : y ∈ A := by
      by_contra hyA
      exact absurd (le_max' _ y (mem_filter.2 ⟨hyF, hxu.trans hxy.le, hyA⟩)) (not_le.2 hxy)
    rcases (ea x y).1 hadj with h | ⟨h, -⟩ | ⟨h, h'⟩
    · exact hxA (hcl y hyA x (hFs hxF) h.symm)
    · exact absurd hxu (not_le.2 (h ▸ huv))
    · rw [h, h'] at hxy; exact absurd hxy (not_lt.2 huv.le)
  exact hvA (high v hvF le_rfl)

/-- twice the number of edges inside `s` -/
noncomputable def E2 (G : SimpleGraph V) (s : Finset V) : ℕ := ∑ x ∈ s, (s.filter (G.Adj x)).card

lemma E2_insert (G : SimpleGraph V) (s : Finset V) (w : V) (hw : w ∉ s) :
    E2 G (insert w s) = E2 G s + 2 * (s.filter (G.Adj w)).card := by
  unfold E2
  rw [sum_insert hw]
  have h1 : (insert w s).filter (G.Adj w) = s.filter (G.Adj w) := by
    rw [filter_insert, if_neg (G.loopless.irrefl w)]
  have h2 : ∀ x ∈ s, ((insert w s).filter (G.Adj x)).card =
      (s.filter (G.Adj x)).card + if G.Adj w x then 1 else 0 := by
    intro x hx
    rw [filter_insert]
    by_cases h : G.Adj x w
    · rw [if_pos h, if_pos h.symm, card_insert_of_notMem (by simp [hw])]
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]; rfl
  rw [h1, sum_congr rfl h2, sum_add_distrib, card_filter]
  ring

noncomputable def nbs (G : SimpleGraph V) (s : Finset V) (x : V) : Finset V := s.filter (G.Adj x)

lemma mem_nbs {G : SimpleGraph V} {s : Finset V} {x y : V} :
    y ∈ nbs G s x ↔ y ∈ s ∧ G.Adj x y := by simp [nbs]

lemma E2_eq (G : SimpleGraph V) (s : Finset V) : E2 G s = ∑ x ∈ s, (nbs G s x).card := rfl

lemma E2_edge (G : SimpleGraph V) (s : Finset V) (u v : V) (hu : u ∈ s) (hv : v ∈ s) (huv : u ≠ v)
    (h : ¬ G.Adj u v) : E2 (G ⊔ SimpleGraph.edge u v) s = E2 G s + 2 := by
  have h' : ¬ G.Adj v u := fun h' => h h'.symm
  have h2 : ∀ x ∈ s, (nbs (G ⊔ SimpleGraph.edge u v) s x).card =
      (nbs G s x).card + ((if x = u then 1 else 0) + if x = v then 1 else 0) := by
    intro x hx
    by_cases hxu : x = u
    · subst hxu
      have : nbs (G ⊔ SimpleGraph.edge x v) s x = insert v (nbs G s x) := by
        ext y
        rw [mem_insert, mem_nbs, mem_nbs, edge_adj_iff G x v huv]
        constructor
        · rintro ⟨hy, h | ⟨-, h⟩ | ⟨h, -⟩⟩
          · exact Or.inr ⟨hy, h⟩
          · exact Or.inl h
          · exact absurd h huv
        · rintro (rfl | ⟨hy, h⟩)
          · exact ⟨hv, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
          · exact ⟨hy, Or.inl h⟩
      rw [this, card_insert_of_notMem (fun hh => h (mem_nbs.1 hh).2), if_pos rfl, if_neg huv]
    · by_cases hxv : x = v
      · subst hxv
        have : nbs (G ⊔ SimpleGraph.edge u x) s x = insert u (nbs G s x) := by
          ext y
          rw [mem_insert, mem_nbs, mem_nbs, edge_adj_iff G u x huv]
          constructor
          · rintro ⟨hy, h | ⟨h, -⟩ | ⟨-, h⟩⟩
            · exact Or.inr ⟨hy, h⟩
            · exact absurd h hxu
            · exact Or.inl h
          · rintro (rfl | ⟨hy, h⟩)
            · exact ⟨hu, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
            · exact ⟨hy, Or.inl h⟩
        rw [this, card_insert_of_notMem (fun hh => h' (mem_nbs.1 hh).2), if_neg hxu, if_pos rfl]
      · have : nbs (G ⊔ SimpleGraph.edge u v) s x = nbs G s x := by
          ext y
          rw [mem_nbs, mem_nbs, edge_adj_iff G u v huv]
          simp [hxu, hxv]
        rw [this, if_neg hxu, if_neg hxv]; rfl
  rw [E2_eq, E2_eq, sum_congr rfl h2, sum_add_distrib, sum_add_distrib, sum_ite_eq' s u,
    sum_ite_eq' s v, if_pos hu, if_pos hv]

lemma NC.congr_edge {G : SimpleGraph V} {u v : V} (h : G.Adj u v) : G ⊔ SimpleGraph.edge u v = G := by
  ext x y
  rw [edge_adj_iff G u v h.ne]
  constructor
  · rintro (h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact h'
    · exact h
    · exact h.symm
  · exact Or.inl

/-- rotate the order so that `v` comes first and `u` last -/
lemma tight_ear (G : SimpleGraph V) (s : Finset V) (u v w : V) (hu : u ∈ s) (hv : v ∈ s)
    (huw : u < w) (hwv : w < v) (hc : ∀ z ∈ s, z ≤ u ∨ z = w ∨ v ≤ z) (hnc : NC G s)
    (b : V → ℤ) (hg : Good G (((s.erase w).erase u).erase v) u v b)
    (ht : Tight G (((s.erase w).erase u).erase v) u v b) :
    xx G (((s.erase w).erase u).erase v) u b + xx G (((s.erase w).erase u).erase v) v b ≤
      K (((s.erase w).erase u).erase v) b - 1 := by
  have huv := huw.trans hwv
  obtain ⟨r, hr⟩ : ∃ r : V ↪o ℕ, True :=
    ⟨(Fintype.orderIsoFinOfCardEq V rfl).symm.toOrderEmbedding.trans (Fin.valOrderEmb _), trivial⟩
  set M : ℤ := (∑ x : V, (r x : ℤ)) + 1 with hM
  have hrM : ∀ x, (r x : ℤ) < M := fun x => by
    have := single_le_sum (f := fun x => (r x : ℤ)) (fun i _ => by positivity) (mem_univ x)
    linarith
  have hr0 : ∀ x, (0:ℤ) ≤ r x := fun x => by positivity
  have hlt : ∀ x y, x < y ↔ (r x : ℤ) < r y := fun x y => by
    rw [Nat.cast_lt]; exact (r.lt_iff_lt).symm
  have hS : ∀ x ∈ ((s.erase w).erase u).erase v, x ∈ s ∧ (x < u ∨ v < x) := by
    intro x hx
    simp only [mem_erase] at hx
    refine ⟨hx.2.2.2, ?_⟩
    rcases hc x hx.2.2.2 with h | h | h
    · exact Or.inl (lt_of_le_of_ne h hx.2.1)
    · exact absurd h hx.2.2.1
    · exact Or.inr (lt_of_le_of_ne h (Ne.symm hx.1))
  have hins : ∀ x ∈ insert u (insert v (((s.erase w).erase u).erase v)), x ∈ s := by
    intro x hx
    simp only [mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · exact hu
    · exact hv
    · exact (hS x hx).1
  refine outer_tight G _ u v (by simp [huv.ne]) (by simp) huv.ne
    (fun x => if v ≤ x then (r x : ℤ) else r x + M) ?_ ?_ ?_ ?_ b hg ht
  · intro x y hxy
    beta_reduce at hxy
    have := hrM x; have := hrM y; have := hr0 x; have := hr0 y
    have h : (r x : ℤ) = r y := by split_ifs at hxy <;> linarith
    exact r.injective (by exact_mod_cast h)
  · intro x hx
    have := hrM v; have := hr0 x
    simp only [le_refl, if_true]
    rcases (hS x hx).2 with h | h
    · rw [if_neg (not_le.2 (h.trans huv))]; linarith
    · rw [if_pos h.le]; exact (hlt _ _).1 h
  · intro x hx
    have := hrM x; have := hr0 u
    beta_reduce
    rw [if_neg (not_le.2 huv)]
    rcases (hS x hx).2 with h | h
    · rw [if_neg (not_le.2 (h.trans huv))]; have := (hlt _ _).1 h; linarith
    · rw [if_pos h.le]; linarith
  · intro a b c d ha hb hcc hd h1 h2 h3
    have ha := hins a ha; have hb := hins b hb; have hcc := hins c hcc; have hd := hins d hd
    have A1 := hrM a; have A2 := hrM b; have A3 := hrM c; have A4 := hrM d
    have B1 := hr0 a; have B2 := hr0 b; have B3 := hr0 c; have B4 := hr0 d
    beta_reduce at h1 h2 h3
    have hv1 := hlt a v; have hv2 := hlt b v; have hv3 := hlt c v; have hv4 := hlt d v
    rintro ⟨e1, e2⟩
    split_ifs at h1 h2 h3 with k1 k2 k3 k4 k4 k3 k4 k4 k2 k3 k4 k4 k3 k4 k4 <;> first
      | linarith
      | exact hnc a ha b hb c hcc d hd ((hlt _ _).2 (by linarith)) ((hlt _ _).2 (by linarith))
          ((hlt _ _).2 (by linarith)) ⟨e1, e2⟩
      | (rw [not_le] at *
         exact hnc d hd a ha b hb c hcc (lt_of_lt_of_le (by assumption) (by assumption))
          ((hlt _ _).2 (by linarith)) ((hlt _ _).2 (by linarith)) ⟨e2.symm, e1⟩)
      | (rw [not_le] at *
         exact hnc c hcc d hd a ha b hb ((hlt _ _).2 (by linarith))
          (lt_of_lt_of_le (by assumption) (by assumption)) ((hlt _ _).2 (by linarith)) ⟨e1.symm, e2.symm⟩)
      | (rw [not_le] at *
         exact hnc b hb c hcc d hd a ha ((hlt _ _).2 (by linarith)) ((hlt _ _).2 (by linarith))
          (lt_of_lt_of_le (by assumption) (by assumption)) ⟨e2, e1.symm⟩)

lemma faces_small (G : SimpleGraph V) (s : Finset V) (hs : s.card ≤ 2) : faces G s = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro F hF
  obtain ⟨h1, h2⟩ := mem_faces.1 hF
  have := card_le_card h1
  have := h2.1
  omega

lemma Dr_singleton (G : SimpleGraph V) (y : V) : (Dr G {y}).card = 1 := by
  rw [card_eq_one]
  refine ⟨fun _ => 0, ?_⟩
  ext a
  rw [mem_Dr _ _ (by simp), mem_singleton]
  constructor
  · rintro ⟨h1, h2, -⟩
    funext x
    by_cases h : x = y
    · subst h; simpa using h2
    · exact h1 x (by simpa using h)
  · rintro rfl
    refine ⟨fun _ _ => rfl, by simp, fun I hI hn => ?_⟩
    obtain ⟨x, hx⟩ := hn
    have : 1 ≤ (Nb G {y} I).card := card_pos.2 ⟨x, mem_filter.2 ⟨hI hx, x, hx, Or.inl rfl⟩⟩
    simp only [sum_const_zero]
    have : (1:ℤ) ≤ (Nb G {y} I).card := by exact_mod_cast this
    linarith

theorem core (n : ℕ) : ∀ (s : Finset V) (G : SimpleGraph V), s.card = n + 1 → NC G s → Conn G s →
    (Dr G s).card * 2 ^ (faces G s).card = 2 ^ n * ∏ F ∈ faces G s, F.card ∧
      E2 G s = 2 * n + 2 * (faces G s).card := by
  induction n with
  | zero =>
    intro s G hs hnc hco
    obtain ⟨y, rfl⟩ := card_eq_one.1 hs
    rw [faces_small G {y} (by simp), Dr_singleton]
    simp [E2]
  | succ n ih =>
    intro s G hs hnc hco
    -- the step at a vertex with one neighbour
    have step1 : ∀ u ∈ s, ∀ w ∈ s, w ≠ u → (∀ x ∈ s, G.Adj w x ↔ x = u) →
        (Dr G s).card * 2 ^ (faces G s).card = 2 ^ (n + 1) * ∏ F ∈ faces G s, F.card ∧
        E2 G s = 2 * (n + 1) + 2 * (faces G s).card := by
      intro u hu w hw hwu hN
      have hu' : u ∈ s.erase w := mem_erase.2 ⟨hwu.symm, hu⟩
      have hco' : Conn G (s.erase w) := by
        intro A hA hne hcl
        have hwA : w ∉ A := fun h => by simpa using hA h
        by_cases huA : u ∈ A
        · have := hco (insert w A) (insert_subset hw (hA.trans (erase_subset _ _)))
            (insert_nonempty _ _) (by
              intro x hx y hy hxy
              by_cases hyw : y = w
              · simp [hyw]
              · rcases mem_insert.1 hx with rfl | hx
                · rw [(hN y hy).1 hxy]; exact mem_insert_of_mem huA
                · exact mem_insert_of_mem (hcl x hx y (mem_erase.2 ⟨hyw, hy⟩) hxy))
          rw [← this, erase_insert hwA]
        · have := hco A (hA.trans (erase_subset _ _)) hne (by
            intro x hx y hy hxy
            by_cases hyw : y = w
            · subst hyw
              exact absurd ((hN x (mem_of_mem_erase (hA hx))).1 hxy.symm ▸ hx) huA
            · exact hcl x hx y (mem_erase.2 ⟨hyw, hy⟩) hxy)
          exact absurd (this ▸ hw) hwA
      obtain ⟨h1, h2⟩ := ih (s.erase w) G (by rw [card_erase_of_mem hw]; omega)
        (hnc.mono (erase_subset _ _)) hco'
      have hr := rec_one G (s.erase w) u w hu' (by simp)
        (fun x hx => hN x (mem_of_mem_erase hx))
      have he := E2_insert G (s.erase w) w (by simp)
      have hd : (s.erase w).filter (G.Adj w) = {u} := by
        ext x
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hx, h⟩; exact (hN x (mem_of_mem_erase hx)).1 h
        · rintro rfl; exact ⟨hu', (hN x hu).2 rfl⟩
      rw [hd, card_singleton, insert_erase hw] at he
      rw [insert_erase hw] at hr
      rw [faces_erase G s u w (fun x hx h => (hN x hx).1 h), hr, he, h2]
      refine ⟨?_, by ring⟩
      rw [mul_assoc, h1]; ring
    by_cases hs3 : 3 ≤ s.card
    · obtain ⟨u, hu, w, hw, v, hv, huw, hwv, hc, hNw⟩ := exists_ear G s hs3 hnc
      have huv := huw.trans hwv
      by_cases hau : G.Adj w u
      swap
      · -- only `v` can be a neighbour
        have hN : ∀ x ∈ s, G.Adj w x → x = v := fun x hx h => (hNw x hx h).resolve_left
          (fun h' => hau (h' ▸ h))
        by_cases hav : G.Adj w v
        · exact step1 v hv w hw hwv.ne fun x hx => ⟨hN x hx, fun h => h ▸ hav⟩
        · exfalso
          have := hco {w} (by simpa using hw) (by simp) (by
            intro x hx y hy hxy
            rw [mem_singleton] at hx; subst hx
            exact absurd (hN y hy hxy ▸ hxy) hav)
          rw [← this] at hs3; simp at hs3
      by_cases hav : G.Adj w v
      swap
      · exact step1 u hu w hw huw.ne' fun x hx => ⟨fun h => (hNw x hx h).resolve_right
          (fun h' => hav (h' ▸ h)), fun h => h ▸ hau⟩
      have hN : ∀ x ∈ s, G.Adj w x ↔ x = u ∨ x = v := fun x hx =>
        ⟨hNw x hx, by rintro (rfl | rfl) <;> assumption⟩
      have hu' : u ∈ s.erase w := mem_erase.2 ⟨huw.ne, hu⟩
      have hv' : v ∈ s.erase w := mem_erase.2 ⟨hwv.ne', hv⟩
      set S := ((s.erase w).erase u).erase v with hS
      have hsS : insert u (insert v S) = s.erase w := by
        rw [hS, insert_erase (mem_erase.2 ⟨huv.ne', hv'⟩), insert_erase hu']
      have hr := rec_two G S u v w (by simp [hS, huv.ne]) (by simp [hS]) huv.ne (by simp [hS])
        huw.ne' hwv.ne (by
          intro x hx; rw [hsS] at hx; exact hN x (mem_of_mem_erase hx))
        (fun b _ hg ht => tight_ear G s u v w hu hv huw hwv hc hnc b hg ht)
      rw [hsS, insert_erase hw] at hr
      have hs' : (s.erase w).card = n + 1 := by rw [card_erase_of_mem hw]; omega
      have hco' : Conn (G ⊔ SimpleGraph.edge u v) (s.erase w) :=
        conn_remove G s u v w hw huv.ne hNw hco
      have hnc' := NC_edge G s u v w hu hv huw hwv hc hnc
      obtain ⟨h1, h2⟩ := ih _ _ hs' hnc' hco'
      have he := E2_insert G (s.erase w) w (by simp)
      have hd : (s.erase w).filter (G.Adj w) = {u, v} := by
        ext x
        simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hx, h⟩; exact (hN x (mem_of_mem_erase hx)).1 h
        · rintro (rfl | rfl)
          · exact ⟨hu', hau⟩
          · exact ⟨hv', hav⟩
      rw [hd, card_pair huv.ne, insert_erase hw] at he
      by_cases hadj : G.Adj u v
      · rw [NC.congr_edge hadj] at hr h1 h2
        obtain ⟨f1, f2⟩ := faces_tri G s u v w hu hw hv huw hwv hc hN hadj
        have c3 : ({u, w, v} : Finset V).card = 3 :=
          card_eq_three.2 ⟨u, w, v, huw.ne, huv.ne, hwv.ne, rfl⟩
        rw [f1, card_insert_of_notMem f2, prod_insert f2, c3, hr, he, h2]
        refine ⟨?_, by ring⟩
        rw [pow_succ, pow_succ]
        linear_combination 6 * h1
      · obtain ⟨g1, g2, g3, g4⟩ := faces_sub G s u v w hu hw hv huw hwv hc hN hadj
        have ee := E2_edge G (s.erase w) u v hu' hv' huv.ne hadj
        set Q := (faces (G ⊔ SimpleGraph.edge u v) (s.erase w)).filter
          (fun F => u ∈ F ∧ v ∈ F) with hQ
        have wF : ∀ F ∈ Q, w ∉ F := fun F hF h => by
          have := (mem_faces.1 (mem_filter.1 hF).1).1 h; simp at this
        have hinj : Set.InjOn (insert w) (Q : Set (Finset V)) := by
          intro F1 h1 F2 h2 h
          have h : insert w F1 = insert w F2 := h
          rw [← erase_insert (wF F1 h1), h, erase_insert (wF F2 h2)]
        rw [g1, card_union_of_disjoint g2, prod_union g2] at h1
        rw [g1, card_union_of_disjoint g2] at h2
        rw [g3, card_union_of_disjoint g4, prod_union g4, card_image_of_injOn hinj,
          prod_image hinj, hr, he]
        by_cases hH : Conn G (s.erase w)
        · obtain ⟨k1, k2⟩ := ih _ G hs' (hnc.mono (erase_subset _ _)) hH
          have q1 : Q.card = 1 := by omega
          obtain ⟨F, hF⟩ := card_eq_one.1 q1
          rw [hF] at h1 ⊢
          have wF' := wF F (by rw [hF]; simp)
          rw [card_singleton, prod_singleton] at *
          rw [card_insert_of_notMem wF']
          refine ⟨?_, by omega⟩
          rw [pow_succ] at h1 ⊢
          rw [pow_succ]
          linear_combination 2 * h1 + 2 * k1
        · have q1 : Q = ∅ := by
            rw [eq_empty_iff_forall_notMem]
            intro F hF
            obtain ⟨a1, a2, a3⟩ := mem_filter.1 hF
            obtain ⟨a4, a5⟩ := mem_faces.1 a1
            refine no_face_of_cut G (s.erase w) u v hu' hv' huv hco' hH F a4 a5 a2 a3 fun z hz => ?_
            obtain ⟨a6, a7⟩ := mem_erase.1 hz
            rcases hc z a7 with h | h | h
            · exact Or.inl h
            · exact absurd h a6
            · exact Or.inr h
          rw [q1] at h1 h2 ⊢
          simp only [card_empty, prod_empty, add_zero, mul_one, Dr_of_not_conn G _ hH] at h1 h2 ⊢
          refine ⟨?_, by omega⟩
          rw [pow_succ]
          linear_combination 2 * h1
    · -- two vertices
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (show s.card = 2 by omega)
      have hadj : G.Adj a b := by
        by_contra h
        have := hco {a} (by simp) (by simp) (by
          intro x hx y hy hxy
          rw [mem_singleton] at hx; subst hx
          simp only [mem_insert, mem_singleton] at hy ⊢
          rcases hy with rfl | rfl
          · rfl
          · exact absurd hxy h)
        have hb : b ∈ ({a} : Finset V) := by rw [this]; simp
        exact hab (mem_singleton.1 hb).symm
      refine step1 a (by simp) b (by simp) hab.symm fun x hx => ?_
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact iff_of_true hadj.symm rfl
      · exact iff_of_false (G.loopless.irrefl _) hab.symm

end core

section blocks
variable {V : Type*} [Fintype V] [LinearOrder V]

def NS (G : SimpleGraph V) (B : Finset V) : Prop :=
  2 ≤ B.card ∧ Conn G B ∧ ∀ x ∈ B, Conn G (B.erase x)

lemma sum_sub_two (G : SimpleGraph V) (T : Finset (Finset V)) (h : ∀ F ∈ T, Face G F) :
    ∑ F ∈ T, (F.card - 2) = ∑ F ∈ T, (F.card - 3) + T.card := by
  rw [card_eq_sum_ones, ← sum_add_distrib]
  refine sum_congr rfl fun F hF => ?_
  have := (h F hF).1
  omega

theorem ns_euler (n : ℕ) : ∀ (s : Finset V) (G : SimpleGraph V), s.card = n + 2 → NC G s → NS G s →
    s.card = 2 + ∑ F ∈ faces G s, (F.card - 2) := by
  induction n with
  | zero =>
    intro s G hs _ _
    rw [faces_small G s (by omega), sum_empty]; omega
  | succ n ih =>
    intro s G hs hnc ⟨_, hco, hdel⟩
    obtain ⟨u, hu, w, hw, v, hv, huw, hwv, hc, hNw⟩ := exists_ear G s (by omega) hnc
    have huv := huw.trans hwv
    have two : ∀ p ∈ s, ∀ q ∈ s, w ≠ q → (∀ x ∈ s, G.Adj w x → x = p ∨ x = q) → G.Adj w p := by
      intro p hp q hq hwq hN
      by_contra hcon
      have := hdel q hq {w} (by simpa using ⟨hwq, hw⟩) (by simp) (by
        intro x hx y hy hxy
        rw [mem_singleton] at hx; subst hx
        obtain ⟨h1, h2⟩ := mem_erase.1 hy
        rcases hN y h2 hxy with rfl | rfl
        · exact absurd hxy hcon
        · exact absurd rfl h1)
      have h3 := card_erase_of_mem hq
      rw [← this, card_singleton] at h3
      omega
    have hau := two u hu v hv hwv.ne hNw
    have hav := two v hv u hu huw.ne' fun x hx h => (hNw x hx h).symm
    have hN : ∀ x ∈ s, G.Adj w x ↔ x = u ∨ x = v := fun x hx =>
      ⟨hNw x hx, by rintro (rfl | rfl) <;> assumption⟩
    have hu' : u ∈ s.erase w := mem_erase.2 ⟨huw.ne, hu⟩
    have hv' : v ∈ s.erase w := mem_erase.2 ⟨hwv.ne', hv⟩
    have hs' : (s.erase w).card = n + 2 := by rw [card_erase_of_mem hw]; omega
    have hco' : Conn (G ⊔ SimpleGraph.edge u v) (s.erase w) :=
      conn_remove G s u v w hw huv.ne hNw hco
    have hnc' := NC_edge G s u v w hu hv huw hwv hc hnc
    have hns : NS (G ⊔ SimpleGraph.edge u v) (s.erase w) := by
      refine ⟨by omega, hco', fun x hx => ?_⟩
      obtain ⟨h1, h2⟩ := mem_erase.1 hx
      rw [erase_right_comm]
      exact conn_remove G (s.erase x) u v w (mem_erase.2 ⟨Ne.symm h1, hw⟩) huv.ne
        (fun y hy h => hNw y (mem_of_mem_erase hy) h) (hdel x h2)
    have h1 := ih _ _ hs' hnc' hns
    by_cases hadj : G.Adj u v
    · rw [NC.congr_edge hadj] at h1
      obtain ⟨f1, f2⟩ := faces_tri G s u v w hu hw hv huw hwv hc hN hadj
      have c3 : ({u, w, v} : Finset V).card = 3 :=
        card_eq_three.2 ⟨u, w, v, huw.ne, huv.ne, hwv.ne, rfl⟩
      rw [f1, sum_insert f2, c3]
      omega
    · obtain ⟨g1, g2, g3, g4⟩ := faces_sub G s u v w hu hw hv huw hwv hc hN hadj
      have ee := E2_edge G (s.erase w) u v hu' hv' huv.ne hadj
      obtain ⟨-, k1⟩ := core (n + 1) _ _ hs' hnc' hco'
      obtain ⟨-, k2⟩ := core (n + 1) _ G hs' (hnc.mono (erase_subset _ _)) (hdel w hw)
      set Q := (faces (G ⊔ SimpleGraph.edge u v) (s.erase w)).filter
        (fun F => u ∈ F ∧ v ∈ F) with hQ
      have wF : ∀ F ∈ Q, w ∉ F := fun F hF h => by
        have := (mem_faces.1 (mem_filter.1 hF).1).1 h; simp at this
      have hinj : Set.InjOn (insert w) (Q : Set (Finset V)) := by
        intro F1 h1 F2 h2 h
        have h : insert w F1 = insert w F2 := h
        rw [← erase_insert (wF F1 h1), h, erase_insert (wF F2 h2)]
      rw [g1, card_union_of_disjoint g2] at k1
      rw [g1, sum_union g2] at h1
      rw [g3, sum_union g4, sum_image hinj]
      have q1 : Q.card = 1 := by omega
      obtain ⟨F, hF⟩ := card_eq_one.1 q1
      have hFQ : F ∈ Q := by rw [hF]; simp
      have h3 := (mem_faces.1 (mem_filter.1 hFQ).1).2.1
      rw [hF, sum_singleton] at h1 ⊢
      rw [card_insert_of_notMem (wF F hFQ)]
      omega

/-- the formula for a part without cut vertex -/
theorem ns_count (G : SimpleGraph V) (s : Finset V) (hnc : NC G s) (hns : NS G s) :
    (Dr G s).card = 2 ^ (1 + ∑ F ∈ faces G s, (F.card - 3)) * ∏ F ∈ faces G s, F.card := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hns.1
  have h1 := ns_euler n s G (by omega) hnc hns
  obtain ⟨h2, -⟩ := core (n + 1) s G (by omega) hnc hns.2.1
  rw [sum_sub_two G _ (fun F hF => (mem_faces.1 hF).2)] at h1
  have h3 : n + 1 = 1 + ∑ F ∈ faces G s, (F.card - 3) + (faces G s).card := by omega
  rw [h3, pow_add _ _ (faces G s).card] at h2
  have : 0 < 2 ^ (faces G s).card := by positivity
  refine Nat.eq_of_mul_eq_mul_right this ?_
  rw [h2]; ring

lemma face_conn {G : SimpleGraph V} {F : Finset V} (hF : Face G F) (x : V) :
    Conn G (F.erase x) := by
  -- one direction along a segment that misses `x`
  have seg : ∀ A : Finset V, (∀ y ∈ A, ∀ z ∈ F.erase x, G.Adj y z → z ∈ A) →
      ∀ y ∈ F, ∀ z ∈ F, y ≤ z → ¬ (y ≤ x ∧ x ≤ z) → y ∈ A → z ∈ A := by
    intro A hcl y hy z hz hyz hx hyA
    have hne : (F.filter fun t => y ≤ t ∧ t ≤ z ∧ t ∈ A).Nonempty :=
      ⟨y, mem_filter.2 ⟨hy, le_rfl, hyz, hyA⟩⟩
    have hm := max'_mem _ hne
    set t := (F.filter fun t => y ≤ t ∧ t ≤ z ∧ t ∈ A).max' hne
    obtain ⟨htF, h1, h2, h3⟩ := mem_filter.1 hm
    rcases h2.lt_or_eq with h4 | h4
    · obtain ⟨t', ht', h5, h6, h7⟩ := next_adj hF htF hz h4
      have h8 : t' ∈ A := hcl t h3 t' (mem_erase.2 ⟨by
        rintro rfl; exact hx ⟨h1.trans h5.le, h6⟩, ht'⟩) h7
      exact absurd (le_max' _ t' (mem_filter.2 ⟨ht', h1.trans h5.le, h6, h8⟩)) (not_le.2 h5)
    · exact h4 ▸ h3
  have hne : F.Nonempty := card_pos.1 (by have := hF.1; omega)
  have hm := min'_mem F hne
  have hM := max'_mem F hne
  have hmM : F.min' hne < F.max' hne := min'_lt_max'_of_card F (by have := hF.1; omega)
  have hadj := (hF.2 _ hm _ hM hmM).2 (Or.inr fun z hz => ⟨min'_le _ z hz, le_max' _ z hz⟩)
  -- a closed set that contains a point contains everything
  have all : ∀ A : Finset V, (∀ y ∈ A, ∀ z ∈ F.erase x, G.Adj y z → z ∈ A) → A ⊆ F.erase x →
      ∀ y ∈ A, ∀ z ∈ F.erase x, z ∈ A := by
    intro A hcl hA y hyA z hz
    have hcl' : ∀ y ∈ F.erase x \ A, ∀ z ∈ F.erase x, G.Adj y z → z ∈ F.erase x \ A := by
      intro y hy z hz h
      refine mem_sdiff.2 ⟨hz, fun hzA => (mem_sdiff.1 hy).2 (hcl z hzA y (mem_sdiff.1 hy).1 h.symm)⟩
    have seg' : ∀ y ∈ F.erase x, ∀ z ∈ F.erase x, y ≤ z → ¬ (y ≤ x ∧ x ≤ z) → z ∈ A → y ∈ A := by
      intro y hy z hz hyz hx hzA
      by_contra hyA
      exact (mem_sdiff.1 (seg _ hcl' y (mem_of_mem_erase hy) z (mem_of_mem_erase hz) hyz hx
        (mem_sdiff.2 ⟨hy, hyA⟩))).2 hzA
    have hy := hA hyA
    obtain ⟨hyx, hyF⟩ := mem_erase.1 hy
    obtain ⟨hzx, hzF⟩ := mem_erase.1 hz
    -- go down to the minimum and up to the maximum
    have a1 : ∀ p ∈ F.erase x, ∀ q ∈ F.erase x, p < x → x < q → (p ∈ A ↔ q ∈ A) := by
      intro p hp q hq hpx hxq
      have b1 : F.min' hne ≤ p := min'_le _ _ (mem_of_mem_erase hp)
      have b2 : q ≤ F.max' hne := le_max' _ _ (mem_of_mem_erase hq)
      have m1 : F.min' hne ∈ F.erase x := mem_erase.2 ⟨(b1.trans_lt hpx).ne, hm⟩
      have m2 : F.max' hne ∈ F.erase x := mem_erase.2 ⟨(hxq.trans_le b2).ne', hM⟩
      constructor
      · intro h
        exact seg' q hq _ m2 b2 (fun h => absurd h.1 (not_le.2 hxq))
          (hcl _ (seg' _ m1 p hp b1 (fun h => absurd h.2 (not_le.2 hpx)) h) _ m2 hadj)
      · intro h
        exact seg A hcl _ hm p (mem_of_mem_erase hp) b1 (fun h => absurd h.2 (not_le.2 hpx))
          (hcl _ (seg A hcl q (mem_of_mem_erase hq) _ hM b2 (fun h => absurd h.1 (not_le.2 hxq)) h)
            _ m1 hadj.symm)
    rcases lt_or_gt_of_ne hyx with h1 | h1 <;> rcases lt_or_gt_of_ne hzx with h2 | h2
    · rcases le_total y z with h | h
      · exact seg A hcl y hyF z hzF h (fun h => absurd h.2 (not_le.2 h2)) hyA
      · exact seg' z hz y hy h (fun h => absurd h.2 (not_le.2 h1)) hyA
    · exact (a1 y hy z hz h1 h2).1 hyA
    · exact (a1 z hz y hy h2 h1).2 hyA
    · rcases le_total y z with h | h
      · exact seg A hcl y hyF z hzF h (fun h => absurd h.1 (not_le.2 h1)) hyA
      · exact seg' z hz y hy h (fun h => absurd h.1 (not_le.2 h2)) hyA
  intro A hA hne' hcl
  obtain ⟨y, hy⟩ := hne'
  exact subset_antisymm hA fun z hz => all A hcl hA y hy z hz

noncomputable def blk (G : SimpleGraph V) (s : Finset V) : Finset (Finset V) :=
  s.powerset.filter fun B => NS G B ∧ ∀ C, C ⊆ s → NS G C → B ⊆ C → C = B

lemma mem_blk {G : SimpleGraph V} {s B : Finset V} :
    B ∈ blk G s ↔ B ⊆ s ∧ NS G B ∧ ∀ C, C ⊆ s → NS G C → B ⊆ C → C = B := by simp [blk]

/-- a side of a cut vertex is connected -/
lemma side_conn (G : SimpleGraph V) (s A : Finset V) (x : V) (hx : x ∈ s) (hco : Conn G s)
    (hA : A ⊆ s.erase x) (hcl : ∀ y ∈ A, ∀ z ∈ s.erase x, G.Adj y z → z ∈ A) :
    Conn G (insert x A) := by
  have hxA : x ∉ A := fun h => by simpa using hA h
  intro B hB hne hclB
  by_cases hxB : x ∈ B
  · have := hco (B ∪ (s \ A)) (by
      intro y hy
      rcases mem_union.1 hy with h | h
      · rcases mem_insert.1 (hB h) with rfl | h
        · exact hx
        · exact mem_of_mem_erase (hA h)
      · exact (mem_sdiff.1 h).1) ⟨x, by simp [hxB]⟩ (by
      intro y hy z hz hyz
      by_cases hzA : z ∈ A
      · refine mem_union_left _ ?_
        rcases mem_union.1 hy with h | h
        · exact hclB y h z (mem_insert_of_mem hzA) hyz
        · obtain ⟨h1, h2⟩ := mem_sdiff.1 h
          by_cases hyx : y = x
          · subst hyx; exact hclB y hxB z (mem_insert_of_mem hzA) hyz
          · exact absurd (hcl z hzA y (mem_erase.2 ⟨hyx, h1⟩) hyz.symm) h2
      · exact mem_union_right _ (mem_sdiff.2 ⟨hz, hzA⟩))
    refine subset_antisymm hB fun y hy => ?_
    rcases mem_insert.1 hy with rfl | hy
    · exact hxB
    · have : y ∈ B ∪ (s \ A) := by rw [this]; exact mem_of_mem_erase (hA hy)
      rcases mem_union.1 this with h | h
      · exact h
      · exact absurd hy (mem_sdiff.1 h).2
  · have hBA : B ⊆ A := fun y hy => (mem_insert.1 (hB hy)).resolve_left (by
      rintro rfl; exact hxB hy)
    have := hco B (hBA.trans (hA.trans (erase_subset _ _))) hne (by
      intro y hy z hz hyz
      by_cases hzx : z = x
      · subst hzx; exact hclB y hy z (mem_insert_self _ _) hyz
      · exact hclB y hy z (mem_insert_of_mem (hcl y (hBA hy) z (mem_erase.2 ⟨hzx, hz⟩) hyz)) hyz)
    exact absurd (this ▸ hx) hxB

/-- a set that stays connected without `x` lies on one side of the cut vertex `x` -/
lemma one_side (G : SimpleGraph V) (s A : Finset V) (x : V)
    (hcl : ∀ y ∈ A, ∀ z ∈ s.erase x, G.Adj y z → z ∈ A) (B : Finset V) (hB : B ⊆ s)
    (hco : Conn G (B.erase x)) : B ⊆ insert x A ∨ B ⊆ s \ A ∪ {x} := by
  by_cases hne : ((B.erase x).filter (· ∈ A)).Nonempty
  · left
    have := hco _ (filter_subset _ _) hne (by
      intro y hy z hz hyz
      refine mem_filter.2 ⟨hz, hcl y (mem_filter.1 hy).2 z ?_ hyz⟩
      exact mem_erase.2 ⟨(mem_erase.1 hz).1, hB (mem_erase.1 hz).2⟩)
    intro y hy
    by_cases hyx : y = x
    · simp [hyx]
    · have h : y ∈ B.erase x := mem_erase.2 ⟨hyx, hy⟩
      rw [← this] at h
      exact mem_insert_of_mem (mem_filter.1 h).2
  · right
    intro y hy
    by_cases hyx : y = x
    · simp [hyx]
    · refine mem_union_left _ (mem_sdiff.2 ⟨hB hy, fun h => hne ⟨y, mem_filter.2 ⟨mem_erase.2 ⟨hyx, hy⟩, h⟩⟩⟩)

theorem blk_prod (n : ℕ) : ∀ (s : Finset V) (G : SimpleGraph V), s.card = n + 1 → NC G s →
    Conn G s → (Dr G s).card = ∏ B ∈ blk G s, (Dr G B).card := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s G hs hnc hco
    by_cases h0 : n = 0
    · subst h0
      obtain ⟨y, rfl⟩ := card_eq_one.1 hs
      have : blk G {y} = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro B hB
        obtain ⟨h1, h2, -⟩ := mem_blk.1 hB
        have := card_le_card h1
        have := h2.1
        rw [card_singleton] at *; omega
      rw [this, Dr_singleton, prod_empty]
    by_cases hns : NS G s
    · have : blk G s = {s} := by
        ext B
        rw [mem_blk, mem_singleton]
        constructor
        · rintro ⟨h1, -, h3⟩; exact (h3 s subset_rfl hns h1).symm
        · rintro rfl; exact ⟨subset_rfl, hns, fun C h1 _ h2 => subset_antisymm h1 h2⟩
      rw [this, prod_singleton]
    -- a cut vertex
    obtain ⟨x, hx, hcut⟩ : ∃ x ∈ s, ¬ Conn G (s.erase x) := by
      by_contra hcon
      push Not at hcon
      exact hns ⟨by omega, hco, hcon⟩
    unfold Conn at hcut
    push Not at hcut
    obtain ⟨A, hA, hne, hcl, hAs⟩ := hcut
    set A' := s.erase x \ A with hA'
    have hcl' : ∀ y ∈ A', ∀ z ∈ s.erase x, G.Adj y z → z ∈ A' := by
      intro y hy z hz h
      exact mem_sdiff.2 ⟨hz, fun hzA => (mem_sdiff.1 hy).2 (hcl z hzA y (mem_sdiff.1 hy).1 h.symm)⟩
    have hne' : A'.Nonempty := by
      rw [hA', sdiff_nonempty]; exact fun h => hAs (subset_antisymm hA h)
    have hxA : x ∉ A := fun h => by simpa using hA h
    have hxA' : x ∉ A' := fun h => by simp [hA'] at h
    have hcards : A.card + A'.card = n := by
      have h1 := card_sdiff_add_card_eq_card hA
      have h2 := card_erase_of_mem hx
      rw [hA']; omega
    have p1 := card_pos.2 hne
    have p2 := card_pos.2 hne'
    have c1 : (insert x A).card = A.card + 1 := card_insert_of_notMem hxA
    have c2 : (insert x A').card = A'.card + 1 := card_insert_of_notMem hxA'
    have s1 : insert x A ⊆ s := insert_subset hx (hA.trans (erase_subset _ _))
    have s2 : insert x A' ⊆ s := insert_subset hx (sdiff_subset.trans (erase_subset _ _))
    have co1 := side_conn G s A x hx hco hA hcl
    have co2 := side_conn G s A' x hx hco sdiff_subset hcl'
    -- the two sides share only `x`
    have inter : ∀ B : Finset V, B ⊆ insert x A → B ⊆ insert x A' → B.card ≤ 1 := by
      intro B h1 h2
      refine (card_le_card (t := {x}) fun y hy => ?_).trans (by simp)
      rcases mem_insert.1 (h1 hy) with h | h
      · simp [h]
      · rcases mem_insert.1 (h2 hy) with h' | h'
        · simp [h']
        · exact absurd h (mem_sdiff.1 h').2
    have side : ∀ B : Finset V, B ⊆ s → Conn G (B.erase x) → B ⊆ insert x A ∨ B ⊆ insert x A' := by
      intro B hB hcoB
      refine (one_side G s A x hcl B hB hcoB).imp_right fun h y hy => ?_
      by_cases hyx : y = x
      · simp [hyx]
      · refine mem_insert_of_mem (mem_sdiff.2 ⟨mem_erase.2 ⟨hyx, hB hy⟩, ?_⟩)
        rcases mem_union.1 (h hy) with h | h
        · exact (mem_sdiff.1 h).2
        · exact absurd (mem_singleton.1 h) hyx
    have sideNS : ∀ B : Finset V, B ⊆ s → NS G B → B ⊆ insert x A ∨ B ⊆ insert x A' := by
      intro B hB h
      refine side B hB ?_
      by_cases hxB : x ∈ B
      · exact h.2.2 x hxB
      · rw [erase_eq_of_notMem hxB]; exact h.2.1
    -- faces
    have hf : faces G s = faces G (insert x A) ∪ faces G (insert x A') := by
      ext F
      rw [mem_union, mem_faces, mem_faces, mem_faces]
      constructor
      · rintro ⟨h1, h2⟩
        exact (side F h1 (face_conn h2 x)).imp (fun h => ⟨h, h2⟩) (fun h => ⟨h, h2⟩)
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1.trans s1, h2⟩
        · exact ⟨h1.trans s2, h2⟩
    have hfd : Disjoint (faces G (insert x A)) (faces G (insert x A')) := by
      rw [disjoint_left]
      intro F h1 h2
      obtain ⟨h3, h4⟩ := mem_faces.1 h1
      have := inter F h3 (mem_faces.1 h2).1
      have := h4.1
      omega
    -- blocks
    have hb : blk G s = blk G (insert x A) ∪ blk G (insert x A') := by
      ext B
      rw [mem_union, mem_blk, mem_blk, mem_blk]
      constructor
      · rintro ⟨h1, h2, h3⟩
        rcases sideNS B h1 h2 with h | h
        · exact Or.inl ⟨h, h2, fun C hC => h3 C (hC.trans s1)⟩
        · exact Or.inr ⟨h, h2, fun C hC => h3 C (hC.trans s2)⟩
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
        · refine ⟨h1.trans s1, h2, fun C hC hCn hBC => ?_⟩
          rcases sideNS C hC hCn with h | h
          · exact h3 C h hCn hBC
          · have := inter B h1 (hBC.trans h); have := h2.1; omega
        · refine ⟨h1.trans s2, h2, fun C hC hCn hBC => ?_⟩
          rcases sideNS C hC hCn with h | h
          · have := inter B (hBC.trans h) h1; have := h2.1; omega
          · exact h3 C h hCn hBC
    have hbd : Disjoint (blk G (insert x A)) (blk G (insert x A')) := by
      rw [disjoint_left]
      intro B h1 h2
      obtain ⟨h3, h4, -⟩ := mem_blk.1 h1
      have := inter B h3 (mem_blk.1 h2).1
      have := h4.1
      omega
    rw [hb, prod_union hbd, ← ih A.card (by omega) _ G c1 (hnc.mono s1) co1,
      ← ih A'.card (by omega) _ G c2 (hnc.mono s2) co2]
    obtain ⟨e, -⟩ := core n s G hs hnc hco
    obtain ⟨e1, -⟩ := core _ _ G c1 (hnc.mono s1) co1
    obtain ⟨e2, -⟩ := core _ _ G c2 (hnc.mono s2) co2
    rw [hf, card_union_of_disjoint hfd, prod_union hfd, ← hcards] at e
    have : 0 < 2 ^ ((faces G (insert x A)).card + (faces G (insert x A')).card) := by positivity
    refine Nat.eq_of_mul_eq_mul_right this ?_
    rw [e, pow_add, pow_add]
    calc _ = (2 ^ A.card * ∏ F ∈ faces G (insert x A), F.card) *
          (2 ^ A'.card * ∏ F ∈ faces G (insert x A'), F.card) := by ring
      _ = _ := by rw [← e1, ← e2]; ring

end blocks

section bridge
variable {V : Type*} [Fintype V] [LinearOrder V]

lemma conn_iff (G : SimpleGraph V) (s : Finset V) (hs : s.Nonempty) :
    (G.induce (s : Set V)).Connected ↔ Conn G s := by
  constructor
  · intro h A hA hne hcl
    obtain ⟨x, hx⟩ := hne
    refine subset_antisymm hA fun y hy => ?_
    obtain ⟨p⟩ := h.preconnected ⟨x, hA hx⟩ ⟨y, hy⟩
    have : ∀ (a b : (s : Set V)), (G.induce (s : Set V)).Walk a b → (a : V) ∈ A → (b : V) ∈ A := by
      intro a b p
      induction p with
      | nil => exact id
      | cons hadj _ ih => exact fun ha => ih (hcl _ ha _ (Subtype.coe_prop _) hadj)
    exact this _ _ p hx
  · intro h
    obtain ⟨x, hx⟩ := hs
    haveI : Nonempty (s : Set V) := ⟨⟨x, hx⟩⟩
    have key : s.filter (fun y => ∃ hy : y ∈ s, (G.induce (s : Set V)).Reachable ⟨x, hx⟩ ⟨y, hy⟩) = s := by
      refine h _ (filter_subset _ _) ⟨x, mem_filter.2 ⟨hx, hx, SimpleGraph.Reachable.refl _⟩⟩ ?_
      intro y hy z hz hyz
      obtain ⟨-, hy', hr⟩ := mem_filter.1 hy
      refine mem_filter.2 ⟨hz, hz, hr.trans (SimpleGraph.Adj.reachable ?_)⟩
      exact hyz
    have all : ∀ y : (s : Set V), (G.induce (s : Set V)).Reachable ⟨x, hx⟩ y := by
      rintro ⟨y, hy⟩
      have : y ∈ s := hy
      rw [← key] at this
      exact (mem_filter.1 this).2.2
    exact ⟨fun a b => (all a).symm.trans (all b)⟩

lemma nonsep_iff (G : SimpleGraph V) (B : Finset V) : Nonseparable G B ↔ NS G B := by
  unfold Nonseparable NS
  refine and_congr_right fun h => ?_
  rw [conn_iff G B (card_pos.1 (by omega))]
  refine and_congr_right fun _ => forall₂_congr fun x hx => ?_
  rw [conn_iff G (B.erase x) (card_pos.1 (by rw [card_erase_of_mem hx]; omega))]

/-- draconian sequences of an induced subgraph -/
lemma card_drac (G : SimpleGraph V) (S : Set V) [iS : Fintype S] (s : Finset V) (hS : ∀ x, x ∈ S ↔ x ∈ s)
    (hs : s.Nonempty) :
    Nat.card {a : S → ℕ // Draconian (G.induce S) a} = (Dr G s).card := by
  have hs1 : 1 ≤ s.card := card_pos.2 hs
  have hcS : Fintype.card S = s.card := Fintype.card_of_subtype s fun x => (hS x).symm
  have hsum : ∀ (f : V → ℤ) (I : Finset S), ∑ x ∈ I.map (Function.Embedding.subtype _), f x =
      ∑ x ∈ I, f x := fun f I => by rw [sum_map]; rfl
  have hN : ∀ I : Finset S, (closedNbhd (G.induce S) I).card =
      (Nb G s (I.map (Function.Embedding.subtype _))).card := by
    intro I
    rw [← card_map (Function.Embedding.subtype (· ∈ S))]
    congr 1
    ext y
    simp only [closedNbhd, Nb, mem_map, mem_filter, mem_univ, true_and,
      Function.Embedding.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right]
    constructor
    · rintro ⟨hy, x, hx, hxI, h⟩
      refine ⟨(hS y).1 hy, x, ⟨hx, hxI⟩, h.imp (fun h => congrArg Subtype.val h) id⟩
    · rintro ⟨hy, x, ⟨hx, hxI⟩, h⟩
      refine ⟨(hS y).2 hy, x, hx, hxI, h.imp (fun h => Subtype.ext h) id⟩
  let ext : (S → ℕ) → V → ℤ := fun a x => if h : x ∈ S then (a ⟨x, h⟩ : ℤ) else 0
  have hext : ∀ (a : S → ℕ) (x : S), ext a x = a x := fun a x => by
    simp only [ext, dif_pos x.2]
  -- the conditions agree
  have huniv : (univ : Finset S).map (Function.Embedding.subtype _) = s := by
    ext y; simp [hS]
  have hsub : ∀ I : Finset S, I.map (Function.Embedding.subtype _) ⊆ s := fun I y hy => by
    obtain ⟨z, -, rfl⟩ := mem_map.1 hy
    exact (hS _).1 z.2
  have hsurj : ∀ I : Finset V, I ⊆ s → ∃ J : Finset S, J.map (Function.Embedding.subtype _) = I := by
    intro I hI
    refine ⟨univ.filter fun x => (x : V) ∈ I, ?_⟩
    ext y
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype,
      Subtype.exists, exists_and_left, exists_prop, exists_eq_right_right]
    exact ⟨fun h => h.1, fun h => ⟨h, (hS y).2 (hI h)⟩⟩
  have hmem : ∀ a : S → ℕ, Draconian (G.induce S) a ↔ ext a ∈ Dr G s := by
    intro a
    rw [mem_Dr G s hs1]
    unfold Draconian
    have e1 : ∑ x ∈ s, ext a x = ((∑ x, a x : ℕ) : ℤ) := by
      conv_lhs => rw [← huniv]
      rw [hsum, Nat.cast_sum]
      exact sum_congr rfl fun x _ => hext a x
    have e2 : ∀ I : Finset S, ∑ x ∈ I.map (Function.Embedding.subtype _), ext a x =
        ((∑ x ∈ I, a x : ℕ) : ℤ) := by
      intro I
      rw [hsum, Nat.cast_sum]
      exact sum_congr rfl fun x _ => hext a x
    rw [e1, hcS]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun x hx => dif_neg fun h => hx ((hS x).1 h), by omega, fun I hI hne => ?_⟩
      obtain ⟨J, rfl⟩ := hsurj I hI
      have := h2 J (map_nonempty.1 hne)
      rw [hN] at this
      rw [e2]; omega
    · rintro ⟨-, h1, h2⟩
      refine ⟨by omega, fun I hne => ?_⟩
      have := h2 _ (hsub I) (map_nonempty.2 hne)
      rw [e2] at this
      rw [hN]; omega
  have hinj : Function.Injective ext := by
    intro a b h
    funext x
    have := congrFun h x
    rw [hext, hext] at this
    exact_mod_cast this
  have hnn : ∀ b ∈ Dr G s, ∃ a : S → ℕ, ext a = b := by
    intro b hb
    have h1 := ((mem_Dr G s hs1 b).1 hb).1
    refine ⟨fun x => (b x).toNat, ?_⟩
    funext x
    by_cases h : x ∈ S
    · simp only [ext, dif_pos h]
      unfold Dr at hb
      have h2 := Fintype.mem_piFinset.1 (mem_filter.1 hb).1 x
      rw [if_pos ((hS x).1 h), mem_Icc] at h2
      exact Int.toNat_of_nonneg h2.1
    · simp only [ext, dif_neg h]
      exact (h1 x fun h' => h ((hS x).2 h')).symm
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.ofBijective (fun a => ⟨ext a.1, (hmem a.1).1 a.2⟩) ⟨?_, ?_⟩)
  · intro a b h
    exact Subtype.ext (hinj (congrArg Subtype.val h))
  · rintro ⟨b, hb⟩
    obtain ⟨a, rfl⟩ := hnn b hb
    exact ⟨⟨a, (hmem a).2 hb⟩, rfl⟩

noncomputable def cs (G : SimpleGraph V) (c : G.ConnectedComponent) : Finset V :=
  univ.filter fun x => x ∈ c.supp

lemma mem_cs {G : SimpleGraph V} {c : G.ConnectedComponent} {x : V} :
    x ∈ cs G c ↔ G.connectedComponentMk x = c := by simp [cs]

lemma cs_conn (G : SimpleGraph V) (c : G.ConnectedComponent) : Conn G (cs G c) := by
  intro A hA ⟨x, hx⟩ hcl
  refine subset_antisymm hA fun y hy => ?_
  have h1 := mem_cs.1 (hA hx)
  have h2 := mem_cs.1 hy
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.1 (h1.trans h2.symm)
  have : ∀ (a b : V), G.Walk a b → a ∈ A → b ∈ A := by
    intro a b p
    induction p with
    | nil => exact id
    | cons hadj _ ih =>
      refine fun ha => ih (hcl _ ha _ (mem_cs.2 ?_) hadj)
      rw [← mem_cs.1 (hA ha)]
      exact SimpleGraph.ConnectedComponent.eq.2 hadj.symm.reachable
  exact this _ _ p hx

/-- a nonseparable set lies in one component -/
lemma ns_in (G : SimpleGraph V) (B : Finset V) (hB : NS G B) : ∃ c, B ⊆ cs G c := by
  obtain ⟨x, hx⟩ : B.Nonempty := card_pos.1 (by have := hB.1; omega)
  refine ⟨G.connectedComponentMk x, ?_⟩
  have := hB.2.1 (B.filter fun y => G.connectedComponentMk y = G.connectedComponentMk x)
    (filter_subset _ _) ⟨x, by simp [hx]⟩ (by
      intro y hy z hz h
      refine mem_filter.2 ⟨hz, ?_⟩
      rw [← (mem_filter.1 hy).2]
      exact SimpleGraph.ConnectedComponent.eq.2 h.symm.reachable)
  intro y hy
  rw [← this] at hy
  exact mem_cs.2 (mem_filter.1 hy).2

lemma blocks_eq (G : SimpleGraph V) :
    univ.filter (IsBlock G) = univ.biUnion fun c => blk G (cs G c) := by
  ext B
  simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_blk, IsBlock, nonsep_iff]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨c, hc⟩ := ns_in G B h1
    exact ⟨c, hc, h1, fun C _ => h2 C⟩
  · rintro ⟨c, hc, h1, h2⟩
    refine ⟨h1, fun C hC hBC => h2 C ?_ hC hBC⟩
    obtain ⟨d, hd⟩ := ns_in G C hC
    obtain ⟨x, hx⟩ : B.Nonempty := card_pos.1 (by have := h1.1; omega)
    have e : d = c := (mem_cs.1 (hd (hBC hx))).symm.trans (mem_cs.1 (hc hx))
    exact e ▸ hd

lemma blocks_disj (G : SimpleGraph V) :
    ((univ : Finset G.ConnectedComponent) : Set G.ConnectedComponent).PairwiseDisjoint
      fun c => blk G (cs G c) := by
  intro c _ d _ hcd
  refine disjoint_left.2 fun B h1 h2 => hcd ?_
  obtain ⟨h3, h4, -⟩ := mem_blk.1 h1
  obtain ⟨x, hx⟩ : B.Nonempty := card_pos.1 (by have := h4.1; omega)
  exact (mem_cs.1 (h3 hx)).symm.trans (mem_cs.1 ((mem_blk.1 h2).1 hx))

lemma drac_comp (G : SimpleGraph V) (c : G.ConnectedComponent) [iS : Fintype c.supp] :
    Nat.card {a : c.supp → ℕ // Draconian (G.induce c.supp) a} = (Dr G (cs G c)).card := by
  obtain ⟨x, hx⟩ := c.exists_rep
  exact card_drac G c.supp (cs G c) (fun x => by simp [cs]) ⟨x, mem_cs.2 hx⟩

lemma dc_eq (G : SimpleGraph V) [Fintype G.ConnectedComponent] :
    draconianCount G = ∏ c : G.ConnectedComponent, (Dr G (cs G c)).card := by
  unfold draconianCount
  exact @Fintype.prod_equiv _ _ _ (_) (_) _ (Equiv.refl _) _ _ fun c => @drac_comp V _ _ G c (_)

lemma count_eq (G : SimpleGraph V) (hnc : NC G univ) :
    draconianCount G = ∏ B ∈ univ.filter (IsBlock G), (Dr G B).card := by
  rw [blocks_eq, prod_biUnion (blocks_disj G), dc_eq]
  refine Finset.prod_congr rfl fun c _ => ?_
  obtain ⟨x, hx⟩ := c.exists_rep
  have : 0 < (cs G c).card := card_pos.2 ⟨x, mem_cs.2 hx⟩
  exact blk_prod ((cs G c).card - 1) _ G (by omega) (hnc.mono (subset_univ _)) (cs_conn G c)

lemma drac_univ (G : SimpleGraph V) (h : Nonempty V) :
    Nat.card {a : V → ℕ // Draconian G a} = (Dr G univ).card := by
  rw [← card_drac G Set.univ univ (fun x => by simp) univ_nonempty]
  let e : (Set.univ : Set V) ≃ V := Equiv.Set.univ V
  have hN : ∀ I : Finset (Set.univ : Set V),
      (closedNbhd (G.induce Set.univ) I).card = (closedNbhd G (I.map e.toEmbedding)).card := by
    intro I
    rw [← card_map e.toEmbedding]
    congr 1
    ext y
    simp only [closedNbhd, mem_map_equiv, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, h⟩
      exact ⟨x.1, hx, h.imp (fun h => congrArg Subtype.val h) id⟩
    · rintro ⟨x, hx, h⟩
      exact ⟨e.symm x, hx, h.imp (fun h => Subtype.ext h) id⟩
  refine Nat.card_congr (Equiv.subtypeEquiv (e.arrowCongr (Equiv.refl ℕ)).symm fun a => ?_)
  unfold Draconian
  have e1 : ∀ I : Finset (Set.univ : Set V),
      ∑ x ∈ I, (e.arrowCongr (Equiv.refl ℕ)).symm a x = ∑ x ∈ I.map e.toEmbedding, a x := by
    intro I; rw [sum_map]; rfl
  have e2 : (univ : Finset (Set.univ : Set V)).map e.toEmbedding = univ := by simp
  rw [e1, Fintype.card_congr e]
  erw [e2]
  refine and_congr_right fun _ => ⟨fun h I hI => ?_, fun h I hI => ?_⟩
  · rw [e1, hN]; exact h _ (map_nonempty.2 hI)
  · have := h (I.map e.symm.toEmbedding) (map_nonempty.2 hI)
    rw [e1, hN, map_map] at this
    have e3 : I.map (e.symm.toEmbedding.trans e.toEmbedding) = I := by
      ext y; simp
    rwa [e3] at this

end bridge

theorem final (N : ℕ) (G : SimpleGraph (Fin N)) (hG : Outerplane G) :
    (draconianCount G = ∏ B ∈ univ.filter (IsBlock G),
      2 ^ (1 + ∑ F ∈ univ.filter (fun F => IsFace G F ∧ F ⊆ B), (F.card - 3)) *
        ∏ F ∈ univ.filter (fun F => IsFace G F ∧ F ⊆ B), F.card) ∧
    (G.Connected → draconianCount G = Nat.card {a : Fin N → ℕ // Draconian G a}) ∧
    (Nonseparable G univ → Nat.card {a : Fin N → ℕ // Draconian G a} =
      2 ^ (1 + ∑ F ∈ univ.filter (IsFace G), (F.card - 3)) *
        ∏ F ∈ univ.filter (IsFace G), F.card) := by
  have hnc : NC G univ := fun a _ b _ c _ d _ h1 h2 h3 => hG a b c d h1 h2 h3
  have hf : ∀ B, univ.filter (fun F => IsFace G F ∧ F ⊆ B) = faces G B := by
    intro B; ext F
    rw [mem_faces, mem_filter]
    exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨mem_univ _, h.2, h.1⟩⟩
  have hfu : univ.filter (IsFace G) = faces G univ := by
    ext F
    rw [mem_faces, mem_filter]
    exact ⟨fun h => ⟨subset_univ _, h.2⟩, fun h => ⟨mem_univ _, h.2⟩⟩
  refine ⟨?_, fun hc => ?_, fun hns => ?_⟩
  · rw [count_eq G hnc]
    refine prod_congr rfl fun B hB => ?_
    rw [hf, ns_count G B (hnc.mono (subset_univ _)) ((nonsep_iff G B).1 (mem_filter.1 hB).2.1)]
  · have hne := hc.nonempty
    rw [drac_univ G hne, dc_eq]
    haveI := hc.preconnected.subsingleton_connectedComponent
    obtain ⟨x⟩ := hne
    rw [Fintype.prod_eq_single (G.connectedComponentMk x) (fun c hc => absurd (Subsingleton.elim _ _) hc)]
    congr 2
    ext y
    rw [mem_cs]
    exact ⟨fun _ => mem_univ _, fun _ => Subsingleton.elim _ _⟩
  · have h1 := (nonsep_iff G univ).1 hns
    obtain ⟨x, -⟩ : (univ : Finset (Fin N)).Nonempty := card_pos.1 (by have := h1.1; omega)
    rw [drac_univ G ⟨x⟩, hfu, ns_count G univ hnc h1]

end OMA.P_arxiv_2007_11051_c2

open OMA.S_arxiv_2007_11051_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2007_11051_c2.main := by
  exact OMA.P_arxiv_2007_11051_c2.final
