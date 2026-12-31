import OMAStatements.S_mo_41837_c2
import Mathlib

namespace BidGame

open OMA.S_mo_41837_c2

/-! ### Unfolding the inductive predicate -/

lemma openOwn (P : Player) (p : ℕ) (r : List ℕ) (mo sc : Player → ℕ) :
    CanForceWin P ⟨p :: r, mo, sc, P, none⟩ ↔
      ∃ c ≤ mo P, CanForceWin P ⟨p :: r, mo, sc, P.other, some c⟩ := by
  constructor
  · intro h
    cases h with
    | gameOver _ h1 _ => simp at h1
    | ownMove _ y _ hm hy => cases hm with
      | openAuction _ _ _ _ _ b hb => exact ⟨b, hb, hy⟩
    | otherMove _ h1 _ _ => cases P <;> simp [Player.other] at h1
  · rintro ⟨c, hc, h⟩
    exact .ownMove _ _ rfl (.openAuction _ _ _ _ _ c hc) h

lemma oo (P : Player) : P.other.other = P := by cases P <;> rfl

lemma ne_other (P : Player) : P ≠ P.other := by cases P <;> simp [Player.other]

lemma openOther (P : Player) (p : ℕ) (r : List ℕ) (mo sc : Player → ℕ) :
    CanForceWin P ⟨p :: r, mo, sc, P.other, none⟩ ↔
      ∀ c ≤ mo P.other, CanForceWin P ⟨p :: r, mo, sc, P, some c⟩ := by
  constructor
  · intro h c hc
    cases h with
    | gameOver _ h1 _ => simp at h1
    | ownMove _ y h1 _ _ => exact absurd h1.symm (ne_other P)
    | otherMove _ _ _ h1 =>
      have := h1 _ (.openAuction _ _ _ _ _ c hc)
      rwa [oo] at this
  · intro h
    refine .otherMove _ rfl (by simp) ?_
    intro y hy
    cases hy with
    | openAuction _ _ _ _ _ b hb => rw [oo]; exact h b hb

lemma lead (P : Player) (p : ℕ) (r : List ℕ) (mo sc : Player → ℕ) (c : ℕ) :
    CanForceWin P ⟨p :: r, mo, sc, P.other, some c⟩ ↔
      CanForceWin P (afterSale P p c r mo sc) ∧
      ∀ c', c < c' → c' ≤ mo P.other → CanForceWin P ⟨p :: r, mo, sc, P, some c'⟩ := by
  constructor
  · intro h
    cases h with
    | gameOver _ h1 _ => simp at h1
    | ownMove _ y h1 _ _ => exact absurd h1.symm (ne_other P)
    | otherMove _ _ _ h1 =>
      constructor
      · have := h1 _ (.pass _ _ _ _ _ _)
        rwa [oo] at this
      · intro c' h2 h3
        have := h1 _ (.raise _ _ _ _ _ _ c' h2 h3)
        rwa [oo] at this
  · rintro ⟨h, h'⟩
    refine .otherMove _ rfl (by simp) ?_
    intro y hy
    cases hy with
    | raise _ _ _ _ _ _ b h1 h2 => rw [oo]; exact h' b h1 h2
    | pass => rw [oo]; exact h

lemma trail (P : Player) (p : ℕ) (r : List ℕ) (mo sc : Player → ℕ) (c : ℕ) :
    CanForceWin P ⟨p :: r, mo, sc, P, some c⟩ ↔
      CanForceWin P (afterSale P.other p c r mo sc) ∨
      ∃ c', c < c' ∧ c' ≤ mo P ∧ CanForceWin P ⟨p :: r, mo, sc, P.other, some c'⟩ := by
  constructor
  · intro h
    cases h with
    | gameOver _ h1 _ => simp at h1
    | ownMove _ y _ hm hy => cases hm with
      | raise _ _ _ _ _ _ b h1 h2 => exact Or.inr ⟨b, h1, h2, hy⟩
      | pass => exact Or.inl hy
    | otherMove _ h1 _ _ => exact absurd h1 (ne_other P)
  · rintro (h | ⟨c', h1, h2, h⟩)
    · exact .ownMove _ _ rfl (.pass _ _ _ _ _ _) h
    · exact .ownMove _ _ rfl (.raise _ _ _ _ _ _ c' h1 h2) h

lemma nil_iff (P : Player) (mo sc : Player → ℕ) (t : Player) :
    CanForceWin P ⟨[], mo, sc, t, none⟩ ↔ sc P.other < sc P := by
  constructor
  · intro h
    cases h with
    | gameOver _ _ h => exact h
    | ownMove _ y _ hm _ => cases hm
    | otherMove _ _ h1 _ => simp at h1
  · intro h
    exact .gameOver _ rfl h

/-! ### One auction at a time -/

/-- if `c` is a bid of `P` from which `P` wins, there is a price that is good against all raises -/
lemma lead_max (P : Player) (p : ℕ) (r : List ℕ) (mo sc : Player → ℕ)
    (h : ∃ c ≤ mo P, CanForceWin P ⟨p :: r, mo, sc, P.other, some c⟩) :
    ∃ c ≤ mo P, CanForceWin P ⟨p :: r, mo, sc, P.other, some c⟩ ∧
      CanForceWin P (afterSale P p c r mo sc) ∧
      (∀ c', c < c' → c' ≤ mo P → ¬ CanForceWin P ⟨p :: r, mo, sc, P.other, some c'⟩) ∧
      ∀ c', c < c' → c' ≤ mo P.other → CanForceWin P (afterSale P.other p c' r mo sc) := by
  classical
  obtain ⟨c0, h0, h0'⟩ := h
  let Q : ℕ → Prop := fun c => CanForceWin P ⟨p :: r, mo, sc, P.other, some c⟩
  have hg := Nat.findGreatest_spec (P := Q) h0 h0'
  have hle := Nat.findGreatest_le (P := Q) (mo P)
  have hmax : ∀ c', Nat.findGreatest Q (mo P) < c' → c' ≤ mo P → ¬ Q c' :=
    fun c' h1 h2 => Nat.findGreatest_is_greatest h1 h2
  refine ⟨_, hle, hg, ((lead ..).1 hg).1, hmax, ?_⟩
  intro c' h1 h2
  rcases (trail ..).1 (((lead ..).1 hg).2 c' h1 h2) with h3 | ⟨c'', h3, h4, h5⟩
  · exact h3
  · exact absurd h5 (hmax _ (h1.trans h3) h4)

/-- `P` to open: `P` wins iff there is a price that is good for `P`, while every higher price is
bad for the opponent. -/
lemma own_iff (P : Player) (p : ℕ) (r : List ℕ) (mo sc : Player → ℕ) :
    CanForceWin P ⟨p :: r, mo, sc, P, none⟩ ↔
      ∃ c ≤ mo P, CanForceWin P (afterSale P p c r mo sc) ∧
        ∀ c', c < c' → c' ≤ mo P.other → CanForceWin P (afterSale P.other p c' r mo sc) := by
  rw [openOwn]
  constructor
  · intro h
    obtain ⟨c, h1, _, h2, _, h3⟩ := lead_max P p r mo sc h
    exact ⟨c, h1, h2, h3⟩
  · rintro ⟨c, h1, h2, h3⟩
    exact ⟨c, h1, (lead ..).2 ⟨h2, fun c' h4 h5 => (trail ..).2 (Or.inl (h3 c' h4 h5))⟩⟩

lemma trail_of (P : Player) (p : ℕ) (r : List ℕ) (mo sc : Player → ℕ)
    (h : ∀ c ≤ mo P.other, CanForceWin P (afterSale P.other p c r mo sc) ∨
      ∃ c', c < c' ∧ c' ≤ mo P ∧ CanForceWin P (afterSale P p c' r mo sc)) :
    ∀ k c, mo P.other - c ≤ k → c ≤ mo P.other → CanForceWin P ⟨p :: r, mo, sc, P, some c⟩ := by
  intro k
  induction k with
  | zero =>
    intro c h1 h2
    rcases h c h2 with h3 | ⟨c', h3, h4, h5⟩
    · exact (trail ..).2 (Or.inl h3)
    · exact (trail ..).2 (Or.inr ⟨c', h3, h4, (lead ..).2 ⟨h5, fun c'' h6 h7 => by omega⟩⟩)
  | succ k ih =>
    intro c h1 h2
    rcases h c h2 with h3 | ⟨c', h3, h4, h5⟩
    · exact (trail ..).2 (Or.inl h3)
    · exact (trail ..).2 (Or.inr ⟨c', h3, h4,
        (lead ..).2 ⟨h5, fun c'' h6 h7 => ih c'' (by omega) h7⟩⟩)

/-- the opponent of `P` to open -/
lemma other_iff (P : Player) (p : ℕ) (r : List ℕ) (mo sc : Player → ℕ) :
    CanForceWin P ⟨p :: r, mo, sc, P.other, none⟩ ↔
      ∀ c ≤ mo P.other, CanForceWin P (afterSale P.other p c r mo sc) ∨
        ∃ c', c < c' ∧ c' ≤ mo P ∧ CanForceWin P (afterSale P p c' r mo sc) := by
  rw [openOther]
  constructor
  · intro h c hc
    rcases (trail ..).1 (h c hc) with h1 | ⟨c', h1, h2, h3⟩
    · exact Or.inl h1
    · exact Or.inr ⟨c', h1, h2, ((lead ..).1 h3).1⟩
  · intro h c hc
    exact trail_of P p r mo sc h _ c le_rfl hc

/-! ### The numerical recursion -/

/-- `W l a b d o`: a player with money `a` against `b` and lead `d` wins; `o` says whether this
player opens. -/
def W : List ℕ → ℕ → ℕ → ℤ → Bool → Prop
  | [], _, _, d, _ => 0 < d
  | p :: r, a, b, d, true => ∃ c ≤ a, W r (a - c) b (d + p) true ∧
      ∀ c', c < c' → c' ≤ b → W r a (b - c') (d - p) false
  | p :: r, a, b, d, false => ∀ c ≤ b, W r a (b - c) (d - p) false ∨
      ∃ c', c < c' ∧ c' ≤ a ∧ W r (a - c') b (d + p) true

lemma bridge (P : Player) : ∀ (l : List ℕ) (mo sc : Player → ℕ),
    (CanForceWin P ⟨l, mo, sc, P, none⟩ ↔
      W l (mo P) (mo P.other) ((sc P : ℤ) - sc P.other) true) ∧
    (CanForceWin P ⟨l, mo, sc, P.other, none⟩ ↔
      W l (mo P) (mo P.other) ((sc P : ℤ) - sc P.other) false) := by
  intro l
  induction l with
  | nil => intro mo sc; simp only [nil_iff, W]; omega
  | cons p r ih =>
    intro mo sc
    have hne := ne_other P
    have e1 : ∀ c, CanForceWin P (afterSale P p c r mo sc) ↔
        W r (mo P - c) (mo P.other) ((sc P : ℤ) - sc P.other + p) true := by
      intro c
      rw [afterSale, (ih _ _).1]
      simp only [Function.update_self, Function.update_of_ne hne.symm]
      push_cast
      rw [show ((sc P : ℤ) + p - sc P.other) = (sc P : ℤ) - sc P.other + p by ring]
    have e2 : ∀ c, CanForceWin P (afterSale P.other p c r mo sc) ↔
        W r (mo P) (mo P.other - c) ((sc P : ℤ) - sc P.other - p) false := by
      intro c
      rw [afterSale, (ih _ _).2]
      simp only [Function.update_self, Function.update_of_ne hne]
      push_cast
      rw [show ((sc P : ℤ) - (sc P.other + p)) = (sc P : ℤ) - sc P.other - p by ring]
    constructor
    · rw [own_iff]; simp only [e1, e2, W]
    · rw [other_iff]; simp only [e1, e2, W]

/-- more lead is better -/
lemma W_mono_d : ∀ (l : List ℕ) (a b : ℕ) (d d' : ℤ) (o : Bool), d ≤ d' → W l a b d o →
    W l a b d' o := by
  intro l
  induction l with
  | nil => intro a b d d' o h h1; simp only [W] at *; omega
  | cons p r ih =>
    intro a b d d' o h h1
    cases o
    · intro c hc
      rcases h1 c hc with h2 | ⟨c', h2, h3, h4⟩
      · exact Or.inl (ih _ _ _ _ _ (by omega) h2)
      · exact Or.inr ⟨c', h2, h3, ih _ _ _ _ _ (by omega) h4⟩
    · obtain ⟨c, h2, h3, h4⟩ := h1
      exact ⟨c, h2, ih _ _ _ _ _ (by omega) h3, fun c' h5 h6 => ih _ _ _ _ _ (by omega) (h4 c' h5 h6)⟩

/-- without ties exactly one player wins -/
lemma W_det : ∀ (l : List ℕ) (a b : ℕ) (d : ℤ), Odd (d + (l.sum : ℕ)) →
    (W l a b d true ↔ ¬ W l b a (-d) false) := by
  intro l
  induction l with
  | nil =>
    intro a b d h
    obtain ⟨k, hk⟩ := h
    simp only [List.sum_nil, Nat.cast_zero, add_zero] at hk
    simp only [W]; omega
  | cons p r ih =>
    intro a b d h
    have o1 : Odd (d + p + (r.sum : ℕ)) := by
      convert h using 1; simp; ring
    have o2 : Odd (-(d - p) + (r.sum : ℕ)) := by
      have : -(d - p) + (r.sum : ℕ) = (d + ((p :: r).sum : ℕ)) - 2 * d := by simp; ring
      rw [this]; exact h.sub_even (even_two_mul d)
    simp only [W]
    push Not
    refine exists_congr fun c => and_congr_right fun hc => ?_
    refine and_congr ?_ ?_
    · rw [ih _ _ _ o1, show -(d + (p : ℤ)) = -d - p by ring]
    · refine forall_congr' fun c' => forall_congr' fun _ => forall_congr' fun _ => ?_
      rw [show -d + (p : ℤ) = -(d - p) by ring, ih _ _ _ o2, neg_neg, not_not]

/-- strategy stealing: with equal money and no deficit the opener wins -/
lemma W_steal : ∀ (l : List ℕ) (m : ℕ) (d : ℤ), 0 ≤ d → Odd (d + (l.sum : ℕ)) →
    W l m m d true := by
  classical
  intro l
  induction l with
  | nil =>
    intro m d h0 h
    obtain ⟨k, hk⟩ := h
    simp only [List.sum_nil, Nat.cast_zero, add_zero] at hk
    simp only [W]; omega
  | cons p r ih =>
    intro m d h0 h
    have o1 : Odd (d + p + (r.sum : ℕ)) := by
      convert h using 1; simp; ring
    have o2 : Odd (-(d - p) + (r.sum : ℕ)) := by
      have : -(d - p) + (r.sum : ℕ) = (d + ((p :: r).sum : ℕ)) - 2 * d := by simp; ring
      rw [this]; exact h.sub_even (even_two_mul d)
    let Q : ℕ → Prop := fun c => W r (m - c) m (d + p) true
    have hQ : Q 0 := ih m (d + p) (by omega) o1
    refine ⟨Nat.findGreatest Q m, Nat.findGreatest_le _,
      Nat.findGreatest_spec (P := Q) (Nat.zero_le _) hQ, ?_⟩
    intro c' h1 h2
    have h3 : ¬ Q c' := Nat.findGreatest_is_greatest h1 h2
    by_contra h4
    apply h3
    have h5 : W r (m - c') m (-(d - p)) true := by
      rw [W_det _ _ _ _ o2, neg_neg]; exact h4
    exact W_mono_d _ _ _ _ _ _ (by omega) h5

/-! ### The winning opening bid -/

lemma sale_one (p c m : ℕ) (r : List ℕ) :
    CanForceWin .one (afterSale .one p c r (fun _ => m) (fun _ => 0)) ↔
      W r (m - c) m p true := by
  rw [afterSale, (bridge .one _ _ _).1]
  simp [Player.other]

lemma sale_two (p c m : ℕ) (r : List ℕ) :
    CanForceWin .one (afterSale .two p c r (fun _ => m) (fun _ => 0)) ↔
      W r m (m - c) (-p) false := by
  rw [afterSale]
  have := (bridge .one r (Function.update (fun _ => m) .two (m - c))
    (Function.update (fun _ => 0) .two (0 + p))).2
  simpa [Player.other] using this

/-- general analysis: the winning opening bid is the largest price at which buying wins -/
lemma winning_iff (p : ℕ) (r : List ℕ) (m b : ℕ) (h : Odd (((p :: r).sum : ℕ) : ℤ)) :
    WinningOpeningBid (p :: r) m b ↔ IsGreatest {c | c ≤ m ∧ W r (m - c) m p true} b := by
  classical
  have o1 : Odd ((p : ℤ) + (r.sum : ℕ)) := by
    convert h using 1; simp
  have hT : ∀ c, W r m (m - c) (-p) false ↔ ¬ W r (m - c) m p true := by
    intro c; rw [W_det _ _ _ _ o1, not_not]
  have hw := W_steal (p :: r) m 0 le_rfl (by simpa using h)
  have key := lead_max .one p r (fun _ => m) (fun _ => 0) ((openOwn ..).1
    ((bridge .one (p :: r) (fun _ => m) (fun _ => 0)).1.2 (by simpa using hw)))
  obtain ⟨g, hg, hg1, hg2, hg3, hg4⟩ := key
  simp only [Player.other, sale_one, sale_two] at hg1 hg2 hg3 hg4 hg
  have great : IsGreatest {c | c ≤ m ∧ W r (m - c) m p true} g := by
    refine ⟨⟨hg, hg2⟩, ?_⟩
    rintro c ⟨h1, h2⟩
    by_contra h3
    exact (hT c).1 (hg4 c (by omega) h1) h2
  constructor
  · rintro ⟨h1, h2⟩
    have hbg : b = g := by
      rcases lt_trichotomy b g with h3 | h3 | h3
      · exfalso
        have h4 := ((lead .one p r (fun _ => m) (fun _ => 0) b).1 h2).2 g h3 hg
        rcases (trail ..).1 h4 with h5 | ⟨c', h5, h6, h7⟩
        · have h5' := (sale_two p g m r).1 h5
          exact (hT g).1 h5' hg2
        · exact hg3 c' h5 h6 h7
      · exact h3
      · exact absurd h2 (hg3 b h3 h1)
    rw [hbg]; exact great
  · intro h1
    rw [h1.unique great]
    exact ⟨hg, hg1⟩

/-! ### Computing with thresholds -/

/-- more money, less money of the opponent and more lead are better -/
lemma W_mono : ∀ (l : List ℕ) (a a' b b' : ℕ) (d : ℤ) (o : Bool), a ≤ a' → b' ≤ b →
    W l a b d o → W l a' b' d o := by
  intro l
  induction l with
  | nil => intro a a' b b' d o _ _ h1; simpa only [W] using h1
  | cons p r ih =>
    intro a a' b b' d o ha hb h1
    cases o
    · intro c hc
      rcases h1 c (hc.trans hb) with h2 | ⟨c', h2, h3, h4⟩
      · exact Or.inl (ih _ _ _ _ _ _ ha (by omega) h2)
      · exact Or.inr ⟨c', h2, h3.trans ha, ih _ _ _ _ _ _ (by omega) hb h4⟩
    · obtain ⟨c, h2, h3, h4⟩ := h1
      exact ⟨c, h2.trans ha, ih _ _ _ _ _ _ (by omega) hb h3,
        fun c' h5 h6 => ih _ _ _ _ _ _ ha (by omega) (h4 c' h5 (h6.trans hb))⟩

/-- the least number `a` in `[s, s + n)` with `q a`, or `s + n` -/
def lst (q : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, s => s
  | n + 1, s => if q s then s else lst q n (s + 1)

lemma lst_bounds (q : ℕ → Bool) : ∀ (n s : ℕ), s ≤ lst q n s ∧ lst q n s ≤ s + n := by
  intro n
  induction n with
  | zero => intro s; exact ⟨le_rfl, le_rfl⟩
  | succ n ih =>
    intro s; unfold lst
    split_ifs
    · omega
    · have := ih (s + 1); omega

/-- a row of numbers below `64`, packed into one number -/
def enc (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => enc f n + f n * 64 ^ n

/-- entry number `b` of a row -/
def get (x b : ℕ) : ℕ := x / 64 ^ b % 64

lemma enc_lt (f : ℕ → ℕ) (n : ℕ) (hf : ∀ b < n, f b < 64) : enc f n < 64 ^ n := by
  induction n with
  | zero => simp [enc]
  | succ n ih =>
    have h1 := ih fun b hb => hf b (by omega)
    have h2 : (f n + 1) * 64 ^ n ≤ 64 * 64 ^ n := Nat.mul_le_mul_right _ (hf n (by omega))
    rw [enc, pow_succ]; linarith

lemma get_enc (f : ℕ → ℕ) (n : ℕ) (hf : ∀ b < n, f b < 64) (b : ℕ) (hb : b < n) :
    get (enc f n) b = f b := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hp : 0 < 64 ^ n := by positivity
    have h1 := enc_lt f n fun b hb => hf b (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hb with h | h
    · have h2 := ih (fun b hb => hf b (by omega)) h
      rw [← h2, enc, get, get]
      obtain ⟨t, rfl⟩ : ∃ t, n = b + 1 + t := ⟨n - (b + 1), by omega⟩
      have : enc f (b + 1 + t) + f (b + 1 + t) * 64 ^ (b + 1 + t) =
          enc f (b + 1 + t) + 64 ^ b * (64 * (f (b + 1 + t) * 64 ^ t)) := by ring
      rw [this, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
    · subst h
      rw [enc, get, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt h1, zero_add,
        Nat.mod_eq_of_lt (hf b (by omega))]

/-- threshold of the opener, from the entry `x` (item won) and the row `Y` (item lost) -/
def ownT (M x Y b : ℕ) : ℕ :=
  min (lst (fun a => Nat.ble b (a - x) || Nat.ble (get Y (b - (a - x + 1))) a) b x) (M + 1)

/-- the largest of the numbers `min (get Y (b - c')) (c' + 1 + x)` for `c' ≤ c` -/
def mx (x Y b : ℕ) : ℕ → ℕ
  | 0 => min (get Y b) (1 + x)
  | c + 1 => max (mx x Y b c) (min (get Y (b - (c + 1))) (c + 2 + x))

/-- threshold of the player who does not open -/
def othT (M x Y b : ℕ) : ℕ := min (mx x Y b b) (M + 1)

lemma mx_le (x Y b a : ℕ) : ∀ c, mx x Y b c ≤ a ↔
    ∀ c' ≤ c, get Y (b - c') ≤ a ∨ c' + 1 + x ≤ a := by
  intro c
  induction c with
  | zero =>
    simp only [mx, min_le_iff, Nat.le_zero, forall_eq, Nat.sub_zero, zero_add]
  | succ c ih =>
    rw [mx, max_le_iff, ih, min_le_iff]
    constructor
    · rintro ⟨h1, h2⟩ c' hc
      rcases Nat.lt_or_ge c c' with h | h
      · obtain rfl : c' = c + 1 := by omega
        exact h2
      · exact h1 c' h
    · intro h
      exact ⟨fun c' hc => h c' (by omega), h (c + 1) le_rfl⟩

/-- one step of the table: `X` is the pair of rows after winning the item, `Y` after losing it -/
def step (M : ℕ) (X Y : ℕ × ℕ) : ℕ × ℕ :=
  (enc (fun b => ownT M (get X.1 b) Y.2 b) (M + 1), enc (fun b => othT M (get X.1 b) Y.2 b) (M + 1))

/-- the least money needed to win when `k` more points are needed, by the money of the opponent -/
def tb (M : ℕ) : List ℕ → ℕ → ℕ × ℕ
  | [], k => if k = 0 then (0, 0) else (enc (fun _ => M + 1) (M + 1), enc (fun _ => M + 1) (M + 1))
  | p :: r, k => if k = 0 then (0, 0) else step M (tb M r (k - p)) (tb M r k)

/-- the pair of rows `T` describes the positions with items `l` and lead `d` -/
def Good (M : ℕ) (T : ℕ × ℕ) (l : List ℕ) (d : ℤ) : Prop :=
  ∀ a ≤ M, ∀ b ≤ M, (W l a b d true ↔ get T.1 b ≤ a) ∧ (W l a b d false ↔ get T.2 b ≤ a)

lemma step_good (M p : ℕ) (hM : M < 63) (r : List ℕ) (d : ℤ) (X Y : ℕ × ℕ)
    (hX : Good M X r (d + p)) (hY : Good M Y r (d - p)) : Good M (step M X Y) (p :: r) d := by
  intro a ha b hb
  constructor
  · rw [step, get_enc _ _ (fun b _ => by unfold ownT; omega) _ (by omega), ownT]
    have key : ∀ a ≤ M, (W (p :: r) a b d true ↔ get X.1 b ≤ a ∧
        (b ≤ a - get X.1 b ∨ get Y.2 (b - (a - get X.1 b + 1)) ≤ a)) := by
      intro a ha
      constructor
      · rintro ⟨c, h1, h2, h3⟩
        have h4 := ((hX (a - c) (by omega) b hb).1).1 h2
        refine ⟨by omega, ?_⟩
        by_cases h5 : b ≤ a - get X.1 b
        · exact Or.inl h5
        · exact Or.inr (((hY a ha _ (by omega)).2).1 (h3 _ (by omega) (by omega)))
      · rintro ⟨h1, h2⟩
        refine ⟨a - get X.1 b, by omega, ((hX _ (by omega) b hb).1).2 (by omega), ?_⟩
        intro c' h3 h4
        rcases h2 with h2 | h2
        · omega
        · exact W_mono _ _ _ _ _ _ _ le_rfl (by omega) (((hY a ha _ (by omega)).2).2 h2)
    rw [key a ha, min_le_iff]
    set q : ℕ → Bool := fun a =>
      Nat.ble b (a - get X.1 b) || Nat.ble (get Y.2 (b - (a - get X.1 b + 1))) a with hq
    have hq' : ∀ a, q a = true ↔ (b ≤ a - get X.1 b ∨ get Y.2 (b - (a - get X.1 b + 1)) ≤ a) := by
      intro a; simp only [hq, Bool.or_eq_true, Nat.ble_eq]
    rw [← hq']
    have hbd := lst_bounds q b (get X.1 b)
    by_cases h1 : get X.1 b ≤ a
    · by_cases h2 : a < get X.1 b + b
      · have cut : ∀ (n s : ℕ), s ≤ a → a < s + n →
            (∀ x y, s ≤ x → x ≤ y → y ≤ a → q x = true → q y = true) →
            (lst q n s ≤ a ↔ q a = true) := by
          intro n
          induction n with
          | zero => intro s h3 h4 _; omega
          | succ n ih =>
            intro s h3 h4 h5
            unfold lst
            split_ifs with h
            · exact ⟨fun _ => h5 s a le_rfl h3 le_rfl h, fun _ => h3⟩
            · rcases Nat.eq_or_lt_of_le h3 with h6 | h6
              · subst h6
                have := (lst_bounds q n (s + 1)).1
                exact ⟨fun h7 => by omega, fun h7 => absurd h7 h⟩
              · exact ih (s + 1) h6 (by omega) fun x y h7 h8 h9 => h5 x y (by omega) h8 h9
        have := cut b (get X.1 b) h1 h2 (by
          intro x y h3 h4 h5 h6
          have h7 := (key x (by omega)).2 ⟨h3, (hq' x).1 h6⟩
          exact (hq' y).2 ((key y (by omega)).1 (W_mono _ _ _ _ _ _ _ h4 le_rfl h7)).2)
        rw [← this]
        constructor
        · rintro ⟨_, h3⟩; exact Or.inl h3
        · rintro (h3 | h3)
          · exact ⟨h1, h3⟩
          · omega
      · exact ⟨fun _ => Or.inl (by omega), fun _ => ⟨h1, (hq' a).2 (Or.inl (by omega))⟩⟩
    · constructor
      · rintro ⟨h3, _⟩; exact absurd h3 h1
      · rintro (h3 | h3) <;> omega
  · rw [step, get_enc _ _ (fun b _ => by unfold othT; omega) _ (by omega), othT, min_le_iff, mx_le]
    constructor
    · intro h
      refine Or.inl fun c hc => ?_
      rcases h c hc with h1 | ⟨c', h1, h2, h3⟩
      · exact Or.inl (((hY a ha _ (by omega)).2).1 h1)
      · have := ((hX (a - c') (by omega) b hb).1).1 h3
        exact Or.inr (by omega)
    · rintro (h | h) c hc
      · rcases h c hc with h1 | h1
        · exact Or.inl (((hY a ha _ (by omega)).2).2 h1)
        · exact Or.inr ⟨c + 1, by omega, by omega, ((hX _ (by omega) b hb).1).2 (by omega)⟩
      · omega

/-- a lead larger than everything that remains is a win -/
lemma W_sure : ∀ (l : List ℕ) (a b : ℕ) (d : ℤ) (o : Bool), (l.sum : ℕ) < d → W l a b d o := by
  intro l
  induction l with
  | nil => intro a b d o h; simpa [W] using h
  | cons p r ih =>
    intro a b d o h
    simp only [List.sum_cons, Nat.cast_add] at h
    cases o
    · exact fun c _ => Or.inl (ih _ _ _ _ (by omega))
    · exact ⟨0, Nat.zero_le _, ih _ _ _ _ (by omega), fun c' _ _ => ih _ _ _ _ (by omega)⟩

lemma tb_good (M : ℕ) (hM : M < 63) : ∀ (l : List ℕ) (k : ℕ) (d : ℤ),
    k = ((((l.sum : ℕ) : ℤ) - d) / 2 + 1).toNat → Good M (tb M l k) l d := by
  intro l
  induction l with
  | nil =>
    intro k d hk a ha b hb
    simp only [List.sum_nil, Nat.cast_zero] at hk
    simp only [W, tb]
    split_ifs with h
    · simp [get]; omega
    · simp only [get_enc _ _ (fun _ _ => by omega : ∀ b < M + 1, M + 1 < 64) _ (by omega : b < M + 1)]
      omega
  | cons p r ih =>
    intro k d hk
    rw [tb]
    split_ifs with h
    · intro a _ b _
      have := W_sure (p :: r) a b d
      simp only [get, Nat.zero_div, Nat.zero_mod, Nat.zero_le, iff_true]
      exact ⟨this _ (by omega), this _ (by omega)⟩
    · simp only [List.sum_cons, Nat.cast_add] at hk
      exact step_good _ _ hM _ _ _ _ (ih _ _ (by omega)) (ih _ _ (by omega))

/-- the points needed after player one has bought `p`, with `r` remaining -/
def need (p : ℕ) (r : List ℕ) : ℕ := (((r.sum : ℕ) : ℤ) - p) / 2 + 1 |>.toNat

/-- the computed winning bid -/
def best (m p : ℕ) (r : List ℕ) : ℕ := m - (get (tb m r (need p r)).1 m)

lemma winning_exists (m p : ℕ) (r : List ℕ) (h : Odd (((p :: r).sum : ℕ) : ℤ)) :
    ∃ b, WinningOpeningBid (p :: r) m b := by
  have hw := W_steal (p :: r) m 0 le_rfl (by simpa using h)
  exact (openOwn ..).1 ((bridge .one (p :: r) (fun _ => m) (fun _ => 0)).1.2 (by simpa using hw))

lemma winning_best (m p : ℕ) (r : List ℕ) (hm : m < 63) (h : Odd (((p :: r).sum : ℕ) : ℤ)) (b : ℕ) :
    WinningOpeningBid (p :: r) m b ↔ b = best m p r := by
  have hg := tb_good m hm r (need p r) p rfl
  have hbest : ∀ b, WinningOpeningBid (p :: r) m b → b = best m p r := by
    intro b hb
    rw [winning_iff _ _ _ _ h] at hb
    obtain ⟨⟨h1, h2⟩, h3⟩ := hb
    have h4 := ((hg (m - b) (by omega) m le_rfl).1).1 h2
    unfold best
    have h5 := h3 (show (m - get (tb m r (need p r)).1 m) ∈ _ from
      ⟨by omega, ((hg _ (by omega) m le_rfl).1).2 (by omega)⟩)
    omega
  obtain ⟨b', hb'⟩ := winning_exists m p r h
  exact ⟨hbest b, fun h1 => by rw [h1, ← hbest b' hb']; exact hb'⟩

lemma not_winning (m p b : ℕ) (r : List ℕ) (hm : m < 63)
    (h : ¬ get (tb m (p :: r) ((((p :: r).sum : ℕ) : ℤ) / 2 + 1).toNat).1 m ≤ m) :
    ¬ WinningOpeningBid (p :: r) m b := by
  intro hb
  apply h
  have hw := (bridge .one (p :: r) (fun _ => m) (fun _ => 0)).1.1 ((openOwn ..).2 ⟨b, hb.1, hb.2⟩)
  exact ((tb_good m hm (p :: r) _ 0 (by simp) m le_rfl m le_rfl).1).1 (by simpa using hw)

lemma t5 : best 8 4 [3, 1, 2, 5] = 2 := by decide +kernel

lemma t10 : best 28 10 [1, 2, 3, 4, 5, 6, 7, 8, 9] = 8 := by decide +kernel

/-- the check for one order of `1, ..., 5` -/
def ok5 : List ℕ → Bool
  | [] => true
  | p :: r => if p = 4 ∧ r.head? = some 3 then decide (best 8 p r = 2)
      else decide (best 8 p r = p ∨ best 8 p r = p - 1)

lemma all5 : ∀ l ∈ (List.range' 1 5).permutations', ok5 l = true := by decide +kernel

/-- no winning opening bid -/
def none' (m : ℕ) : List ℕ → Bool
  | [] => true
  | p :: r => decide (¬ get (tb m (p :: r) ((((p :: r).sum : ℕ) : ℤ) / 2 + 1).toNat).1 m ≤ m)

lemma all3 : ∀ l ∈ (List.range' 1 3).permutations', none' 4 l = true := by decide +kernel

lemma all4 : ∀ l ∈ (List.range' 1 4).permutations', none' 6 l = true := by decide +kernel

/-- the claim for one order -/
def okS (m : ℕ) : List ℕ → Bool
  | [] => true
  | p :: r => decide (best m p r = p ∨ best m p r = p - 1)

lemma all1 : ∀ l ∈ (List.range' 1 1).permutations', okS 1 l = true := by decide +kernel

lemma all2 : ∀ l ∈ (List.range' 1 2).permutations', okS 2 l = true := by decide +kernel

/-! ### Assembling -/

lemma sum_order {n : ℕ} {l : List ℕ} (h : IsOrder n l) : l.sum = ∑ i ∈ Finset.Icc 1 n, i := by
  rw [h.sum_eq]
  have : Finset.Icc 1 n = (List.range' 1 n).toFinset := by
    ext x; simp [List.mem_range']; constructor
    · rintro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨i, h1, h2⟩; omega
  rw [this, List.sum_toFinset _ (List.nodup_range')]
  simp

lemma budget {n m k : ℕ} (h : IsSpecialBudget n m) (h1 : ∑ i ∈ Finset.Icc 1 n, i < 2 * k)
    (h2 : 2 * (k - 1) ≤ ∑ i ∈ Finset.Icc 1 n, i) : m = k := by
  have h3 := h.2 h1
  have h4 : _ < 2 * m := h.1
  omega

lemma budget' {n k : ℕ} (h1 : ∑ i ∈ Finset.Icc 1 n, i < 2 * k)
    (h2 : 2 * (k - 1) ≤ ∑ i ∈ Finset.Icc 1 n, i) : IsSpecialBudget n k := by
  refine ⟨h1, fun j hj => ?_⟩
  have h4 : _ < 2 * j := hj
  omega

lemma odd_of {n p : ℕ} {r : List ℕ} (h : IsOrder n (p :: r)) (ho : Odd (∑ i ∈ Finset.Icc 1 n, i)) :
    Odd (((p :: r).sum : ℕ) : ℤ) := by
  rw [sum_order h]; exact_mod_cast ho

end BidGame

open OMA.S_mo_41837_c2 BidGame

theorem OMA.solution : type_of% @OMA.S_mo_41837_c2.main := by
  have b5 : IsSpecialBudget 5 8 := budget' (by decide) (by decide)
  have o5 : Odd (∑ i ∈ Finset.Icc 1 5, i) := by decide
  have p5 : IsOrder 5 [4, 3, 1, 2, 5] := by unfold IsOrder; decide
  have w5 : WinningOpeningBid [4, 3, 1, 2, 5] 8 2 :=
    (winning_best _ _ _ (by decide) (by decide) _).2 t5.symm
  refine ⟨?_, ⟨p5, b5, o5, w5⟩, ?_, ?_, ?_, ⟨budget' (by decide) (by decide), by decide, ?_⟩, ?_, ?_, ?_⟩
  · intro n p r m h ho
    have h1 := odd_of h ho
    obtain ⟨b, hb⟩ := winning_exists m p r h1
    refine ⟨⟨b, hb, fun b' hb' =>
      ((winning_iff _ _ _ _ h1).1 hb').unique ((winning_iff _ _ _ _ h1).1 hb)⟩, fun b => ?_⟩
    rw [winning_iff _ _ _ _ h1]
    simp only [sale_one]
  · intro h
    have := h 5 4 _ 8 2 p5 b5 o5 w5
    omega
  · intro n p r m b hn h hm hb
    have hs := h
    unfold IsOrder at hs
    rw [← List.mem_permutations'] at hs
    interval_cases n
    · simp at hs
    · obtain rfl : m = 1 := budget hm (by decide) (by decide)
      have h1 := all1 _ hs
      rw [(winning_best _ _ _ (by decide) (odd_of h (by decide)) _).1 hb]
      simpa [okS] using h1
    · obtain rfl : m = 2 := budget hm (by decide) (by decide)
      have h1 := all2 _ hs
      rw [(winning_best _ _ _ (by decide) (odd_of h (by decide)) _).1 hb]
      simpa [okS] using h1
    · obtain rfl : m = 4 := budget hm (by decide) (by decide)
      exact absurd hb (not_winning _ _ _ _ (by decide) (of_decide_eq_true (all3 _ hs)))
    · obtain rfl : m = 6 := budget hm (by decide) (by decide)
      exact absurd hb (not_winning _ _ _ _ (by decide) (of_decide_eq_true (all4 _ hs)))
  · intro p r b h hb
    have hs := h
    unfold IsOrder at hs
    rw [← List.mem_permutations'] at hs
    have h1 := all5 _ hs
    rw [(winning_best _ _ _ (by decide) (odd_of h o5) _).1 hb]
    simp only [ok5] at h1
    split_ifs at h1 with h2
    · have h3 := of_decide_eq_true h1
      refine ⟨⟨fun _ => h2, fun _ => ?_⟩, fun _ => h3⟩
      rw [h3, h2.1]; decide
    · have h3 := of_decide_eq_true h1
      exact ⟨⟨fun h4 => absurd h3 h4, fun h4 => absurd h4 h2⟩, fun h4 => absurd h4 h2⟩
  · exact (winning_best _ _ _ (by decide) (by decide) _).2 t10.symm
  · exact (winning_best _ _ _ (by decide) (by decide) _).2 (by decide +kernel)
  · rw [winning_best _ _ _ (by decide) (by decide)]; decide +kernel
  · exact (winning_best _ _ _ (by decide) (by decide) _).2 (by decide +kernel)
