import OMAReductions.R_mo_338528_R3
import Mathlib

-- Credit: @Qwert-ly
-- Greedy recursion and blocking-pair argument from @PythonProgrammer77.

namespace SecantSieve
open Finset OMA.S_mo_338528

private def Line (i j n m : ℕ) : Prop :=
  ((u j : ℤ) - u i) * ((n : ℤ) - j) = ((m : ℤ) - u j) * ((j : ℤ) - i)

private lemma blocked {n m : ℕ} (hm : m < u n) :
    ∃ i j, i < j ∧ j < n ∧ Line i j n m := by
  by_contra! h
  apply hm.not_ge
  rw [u.eq_def n]
  apply Nat.sInf_le
  intro j hj i hi
  exact h i j hi hj

private lemma uniqueHeight {i j n m b : ℕ} (hij : i < j)
    (h : Line i j n m) (g : Line i j n b) : m = b := by
  unfold Line at h g
  have := mul_right_cancel₀ (show (j : ℤ) - i ≠ 0 by omega) (h.symm.trans g)
  omega

private lemma residues {i j n m p : ℕ} (hp : p.Prime) (h : Line i j n m) :
    (j ≡ i [MOD p] → ¬ n ≡ i [MOD p] → u j ≡ u i [MOD p]) ∧
    (n ≡ i [MOD p] → ¬ j ≡ i [MOD p] → m ≡ u i [MOD p]) := by
  have : Fact p.Prime := ⟨hp⟩
  unfold Line at h
  have e := congrArg (fun z : ℤ => (z : ZMod p)) h
  push_cast at e
  simp only [← ZMod.natCast_eq_natCast_iff]
  constructor
  · intro hj hn
    rw [hj, sub_self, mul_zero] at e
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr hn))
  · intro hn hj
    rw [hn] at e
    have z : ((m : ZMod p) - u i) * ((j : ZMod p) - i) = 0 := by
      linear_combination -e
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr hj))

private noncomputable def freq (p : ℕ) : ℝ := 1 / (p : ℝ)

private lemma primeBlocks (b t : ℕ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ b ≤ p) ∧ (t : ℝ) / 2 ≤ ∑ p ∈ P, freq p := by
  induction t with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ t ih =>
    obtain ⟨P,hP,h⟩ := ih
    let k := b + P.sup id + 1
    let Q := (4 ^ (k.primesBelow.card + 1)).succ.primesBelow \ k.primesBelow
    have hQ (p) (hp : p ∈ Q) : Nat.Prime p ∧ k ≤ p := by
      obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
      have pp := Nat.prime_of_mem_primesBelow hp
      exact ⟨pp, le_of_not_gt fun lt => hn (Nat.mem_primesBelow.mpr ⟨lt,pp⟩)⟩
    have hd : Disjoint P Q := by
      refine disjoint_left.mpr fun p hp hq => ?_
      have hs : p ≤ P.sup id := le_sup (f := id) hp
      have := (hQ p hq).2
      unfold k at this
      omega
    refine ⟨P ∪ Q, ?_, ?_⟩
    · intro p hp
      rcases mem_union.mp hp with hp | hp
      · exact hP p hp
      · obtain ⟨pp,hk⟩ := hQ p hp
        exact ⟨pp, by unfold k at hk; omega⟩
    · have hq : 1 / 2 ≤ ∑ p ∈ Q, freq p := one_half_le_sum_primes_ge_one_div k
      rw [sum_union hd, Nat.cast_succ]
      linarith

private noncomputable def hit (p i j : ℕ) : ℝ :=
  if j ≡ i [MOD p] then 1 else 0

private lemma hit_nn (p i j : ℕ) : 0 ≤ hit p i j := by
  unfold hit
  split <;> norm_num

private lemma hitSum {R p : ℕ} (hp : 0 < p) (hd : p ∣ R) (i : ℕ) :
    ∑ j ∈ range R, hit p i j = R * freq p := by
  unfold hit freq
  rw [sum_boole, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card R hp,
    Nat.mod_eq_zero_of_dvd hd, if_neg (Nat.not_lt_zero _), add_zero,
    Nat.cast_div hd (by positivity : (p : ℝ) ≠ 0)]
  ring

private lemma hitPair {R p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (dp : p ∣ R) (dq : q ∣ R) (i : ℕ) :
    ∑ j ∈ range R, hit p i j * hit q i j = R * freq p * freq q := by
  have hc := (Nat.coprime_primes hp hq).mpr hne
  calc
    _ = ∑ j ∈ range R, hit (p*q) i j := by
      refine sum_congr rfl fun j _ => ?_
      unfold hit
      by_cases a : j ≡ i [MOD p] <;> by_cases b : j ≡ i [MOD q] <;>
        simp [← Nat.modEq_and_modEq_iff_modEq_mul hc, a, b]
    _ = _ := by
      rw [hitSum (mul_pos hp.pos hq.pos) (hc.mul_dvd_of_dvd_of_dvd dp dq)]
      unfold freq
      push_cast
      have ap := hp.pos
      have aq := hq.pos
      field_simp

private abbrev Triple := ℕ × ℕ × ℕ
private def cube (R : ℕ) := range R ×ˢ (range R ×ˢ range R)

-- For each p and first index i we may test either of the other two indices.
private noncomputable def test (B : ℕ → ℕ → Prop) (p : ℕ) (x : Triple) : ℝ := by
  classical
  exact if B p x.1 then hit p x.1 x.2.1 else hit p x.1 x.2.2

private lemma testSum (B : ℕ → ℕ → Prop) {R p : ℕ} (hp : p.Prime) (dp : p ∣ R) :
    ∑ x ∈ cube R, test B p x = (R : ℝ)^3 * freq p := by
  classical
  unfold cube
  rw [sum_product]
  calc
    _ = ∑ _i ∈ range R, (R : ℝ)^2 * freq p := by
      refine sum_congr rfl fun i _ => ?_
      rw [sum_product]
      by_cases h : B p i
      · simp only [test, h, if_true, sum_const, card_range, nsmul_eq_mul,
          ← mul_sum, hitSum hp.pos dp]
        ring
      · simp only [test, h, if_false, hitSum hp.pos dp, sum_const, card_range, nsmul_eq_mul]
        ring
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

private lemma testPair (B : ℕ → ℕ → Prop) {R p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (dp : p ∣ R) (dq : q ∣ R) :
    ∑ x ∈ cube R, test B p x * test B q x = (R : ℝ)^3 * freq p * freq q := by
  classical
  unfold cube
  rw [sum_product]
  calc
    _ = ∑ _i ∈ range R, (R : ℝ)^2 * freq p * freq q := by
      refine sum_congr rfl fun i _ => ?_
      rw [sum_product]
      by_cases a : B p i <;> by_cases b : B q i <;>
        simp only [test, a, b, if_true, if_false]
      · simp only [sum_const, card_range, nsmul_eq_mul]
        rw [← mul_sum, hitPair hp hq hne dp dq]
        ring
      · simp only [← mul_sum, hitSum hq.pos dq, ← sum_mul, hitSum hp.pos dp]
        ring
      · simp only [← sum_mul, hitSum hp.pos dp, ← mul_sum, hitSum hq.pos dq]
        ring
      · simp only [hitPair hp hq hne dp dq, sum_const, card_range, nsmul_eq_mul]
        ring
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

private lemma transfer {α β : Type} [DecidableEq β] {S : Finset α} {T : Finset β}
    {g : α → β} (maps : ∀ x ∈ S, g x ∈ T) (inj : Set.InjOn g (↑S : Set α))
    (f : β → ℝ) (pos : ∀ y, 0 ≤ f y) :
    ∑ x ∈ S, f (g x) ≤ ∑ y ∈ T, f y := by
  rw [← sum_image (f := f) inj]
  exact sum_le_sum_of_subset_of_nonneg
    (image_subset_iff.mpr maps) (fun y _ _ => pos y)

private abbrev Point := ℕ × ℕ
private def box (R : ℕ) := range R ×ˢ range (R^2)
private noncomputable def vol (R : ℕ) : ℝ := (R : ℝ)^3

private lemma vol_nn (R : ℕ) : 0 ≤ vol R := by unfold vol; positivity

private lemma cubeSize (R : ℕ) : ((cube R).card : ℝ) = vol R := by
  simp only [cube, vol, card_product, card_range, Nat.cast_mul]
  ring

private lemma boxSize (R : ℕ) : ((box R).card : ℝ) = vol R := by
  simp only [box, vol, card_product, card_range, Nat.cast_mul, Nat.cast_pow]
  ring

-- The same second moment works for input triples and output points.
private structure Trials {α : Type} (T : Finset α) (P : Finset ℕ)
    (F : ℕ → α → ℝ) : Prop where
  binary : ∀ p x, F p x * F p x = F p x
  mean : ∀ p ∈ P, ∑ x ∈ T, F p x = (T.card : ℝ) * freq p
  pair : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
    ∑ x ∈ T, F p x * F q x = (T.card : ℝ) * freq p * freq q

private lemma deviation {α β : Type} [DecidableEq α] {T : Finset α} {S : Finset β}
    {P : Finset ℕ} {F : ℕ → α → ℝ} (tr : Trials T P F) {g : β → α}
    (maps : ∀ x ∈ S, g x ∈ T) (inj : Set.InjOn g (↑S : Set β))
    {δ H M : ℝ} (hδ : 0 < δ) (hH : H = ∑ p ∈ P, freq p)
    (big : 1 ≤ δ^2 * H) (sz : (T.card : ℝ) = M) :
    |(∑ p ∈ P, ∑ y ∈ S, F p (g y)) - H * S.card| ≤ δ * M * H := by
  have corr (p) (hp : p ∈ P) (q) (hq : q ∈ P) :
      ∑ x ∈ T, (F p x - freq p) * (F q x - freq q) ≤
        if p = q then (T.card : ℝ) * freq p else 0 := by
    simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum,
      sum_const, nsmul_eq_mul, tr.mean p hp, tr.mean q hq]
    by_cases h : p = q
    · subst q
      simp only [tr.binary, tr.mean p hp, if_true]
      linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) T.card) (sq_nonneg (freq p))]
    · rw [if_neg h, tr.pair p hp q hq h]
      exact le_of_eq (by ring)
  let w (x : α) := (∑ p ∈ P, F p x) - H
  have variance : ∑ x ∈ T, (w x)^2 ≤ M * H := by
    calc
      _ = ∑ p ∈ P, ∑ q ∈ P, ∑ x ∈ T, (F p x - freq p) * (F q x - freq q) := by
        simp only [w, hH, ← sum_sub_distrib, sq, sum_mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun p _ => ?_
        rw [sum_comm]
      _ ≤ ∑ p ∈ P, ∑ q ∈ P, if p = q then (T.card : ℝ) * freq p else 0 :=
        sum_le_sum fun p a => sum_le_sum fun q b => corr p a q b
      _ = _ := by
        rw [hH, ← sz, mul_sum]
        exact sum_congr rfl fun p a => by simp [a]
  have v := (transfer maps inj (fun x => (w x)^2) (fun _ => sq_nonneg _)).trans variance
  have card : (S.card : ℝ) ≤ M := by
    rw [← sz]
    have le : S.card ≤ T.card := card_le_card_of_injOn g (fun x hx => maps x hx) inj
    exact_mod_cast le
  have pos : 0 < H := by
    by_contra! h
    linarith only [big, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg δ) h]
  have m := (Nat.cast_nonneg (α := ℝ) S.card).trans card
  have eq : (∑ p ∈ P, ∑ y ∈ S, F p (g y)) - H * S.card = ∑ y ∈ S, w (g y) := by
    simp only [w, sum_sub_distrib, sum_const, nsmul_eq_mul]
    rw [sum_comm, mul_comm H]
  rw [eq]
  have b : (∑ y ∈ S, w (g y))^2 ≤ (δ * M * H)^2 := by
    calc
      _ ≤ (S.card : ℝ) * ∑ y ∈ S, (w (g y))^2 :=
        sq_sum_le_card_mul_sum_sq (f := fun y => w (g y))
      _ ≤ M * (M * H) := mul_le_mul card v (sum_nonneg fun _ _ => sq_nonneg _) m
      _ = M^2 * H := by ring
      _ ≤ (δ^2 * H) * (M^2 * H) := by
        simpa using mul_le_mul_of_nonneg_right big (by positivity : (0:ℝ) ≤ M^2 * H)
      _ = (δ * M * H)^2 := by ring
  have z : 0 ≤ δ * M * H := by positivity
  exact abs_le_of_sq_le_sq b z

private structure Block (P : Finset ℕ) (R : ℕ) (δ H : ℝ) : Prop where
  prime : ∀ p ∈ P, Nat.Prime p
  dvd : ∀ p ∈ P, p ∣ R
  small : ∀ p ∈ P, freq p ≤ δ
  total : H = ∑ p ∈ P, freq p
  large : 1 ≤ H
  big : 1 ≤ δ^2 * H
  pos : 0 < δ

private lemma inputTrials {P R δ H} (b : Block P R δ H) (B : ℕ → ℕ → Prop) :
    Trials (cube R) P (test B) := by
  constructor
  · intro p x
    classical
    unfold test hit
    split_ifs <;> norm_num
  · intro p hp
    rw [cubeSize]
    exact testSum B (b.prime p hp) (b.dvd p hp)
  · intro p hp q hq h
    rw [cubeSize]
    exact testPair B (b.prime p hp) (b.prime q hq) h (b.dvd p hp) (b.dvd q hq)

private lemma twoHits {R p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (dp : p ∣ R) (dq : q ∣ R) (i j : ℕ) :
    ∑ m ∈ range R, hit p i m * hit q j m = R * freq p * freq q := by
  obtain ⟨a,ha,hb⟩ := Nat.chineseRemainder ((Nat.coprime_primes hp hq).mpr hne) i j
  rw [← hitPair hp hq hne dp dq a]
  refine sum_congr rfl fun m _ => ?_
  have s : m ≡ i [MOD p] ↔ m ≡ a [MOD p] :=
    ⟨fun e => e.trans ha.symm, fun e => e.trans ha⟩
  have t : m ≡ j [MOD q] ↔ m ≡ a [MOD q] :=
    ⟨fun e => e.trans hb.symm, fun e => e.trans hb⟩
  simp only [hit, s, t]

private abbrev Guess := ℕ → ℕ → ℕ
private noncomputable def output (f : Guess) (p : ℕ) (y : Point) :=
  hit p (f p (y.1 % p)) y.2

private lemma outputTrials {P R δ H} (b : Block P R δ H) (f : Guess) :
    Trials (box R) P (output f) := by
  have d (p) (hp : p ∈ P) : p ∣ R^2 := by
    rw [sq]
    exact dvd_mul_of_dvd_left (b.dvd p hp) _
  constructor
  · intro p x
    unfold output hit
    split <;> norm_num
  · intro p hp
    rw [boxSize]
    unfold box output vol
    rw [sum_product]
    simp only [hitSum (b.prime p hp).pos (d p hp), sum_const, card_range,
      nsmul_eq_mul, Nat.cast_pow]
    ring
  · intro p hp q hq h
    rw [boxSize]
    unfold box output vol
    rw [sum_product]
    simp only [twoHits (b.prime p hp) (b.prime q hq) h (d p hp) (d q hq),
      sum_const, card_range, nsmul_eq_mul, Nat.cast_pow]
    ring

private noncomputable def key (p i : ℕ) : Point := (i % p, u i % p)
private noncomputable def cell (A : Finset ℕ) (p : ℕ) (z : Point) :=
  A.filter fun i => key p i = z

private def wrong (f : Guess) (p i : ℕ) := u i % p ≠ f p (i % p)
private noncomputable def bonus (f : Guess) (p : ℕ) (z : Point) : ℝ :=
  if z.2 = f p z.1 then 1 else 2
private noncomputable def reward (f : Guess) (p i j : ℕ) : ℝ :=
  if key p i = key p j then bonus f p (key p j) else 0

private lemma popular (A : Finset ℕ) :
    ∃ f : Guess, ∀ p : ℕ, 0 < p → ∀ j : ℕ,
      ∑ i ∈ A, reward f p i j ≤ ∑ i ∈ A, hit p j i := by
  have ex (p a : ℕ) : ∃ b : ℕ, ∀ c < p,
      (cell A p (a,c)).card ≤ (cell A p (a,b)).card := by
    by_cases h : 0 < p
    · obtain ⟨b,_,hb⟩ := exists_max_image (range p)
        (fun c => (cell A p (a,c)).card) ⟨0, mem_range.mpr h⟩
      exact ⟨b,fun c hc => hb c (mem_range.mpr hc)⟩
    · exact ⟨0,fun c hc => by omega⟩
  choose f hf using ex
  refine ⟨f,fun p hp j => ?_⟩
  let z := key p j
  let w : Point := (j % p, f p (j % p))
  let D := A.filter fun i => i ≡ j [MOD p]
  have sub : cell A p z ∪ cell A p w ⊆ D := by
    intro i hi
    rcases mem_union.mp hi with h | h
    · obtain ⟨hi,e⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hi,congrArg Prod.fst e⟩
    · obtain ⟨hi,e⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hi,congrArg Prod.fst e⟩
  have s : ∑ i ∈ A, reward f p i j = ((cell A p z).card : ℝ) * bonus f p z := by
    unfold reward
    rw [← sum_filter, sum_const, nsmul_eq_mul]; rfl
  rw [s]
  unfold hit
  rw [sum_boole]
  change _ ≤ (D.card : ℝ)
  unfold bonus
  split
  · rw [mul_one]
    have h : (cell A p z).card ≤ D.card := card_le_card (Subset.trans subset_union_left sub)
    exact_mod_cast h
  · rename_i ne
    have dis : Disjoint (cell A p z) (cell A p w) := by
      refine disjoint_left.mpr fun i a b => ne ?_
      exact congrArg Prod.snd ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
    have e := card_le_card sub
    rw [card_union_of_disjoint dis] at e
    have le : (cell A p z).card ≤ (cell A p w).card :=
      hf p (j%p) (u j%p) (Nat.mod_lt _ hp)
    have h : (cell A p z).card * 2 ≤ D.card := by omega
    exact_mod_cast h

private def flipEnds (x : Triple) : Triple := (x.2.1,x.1,x.2.2)
private noncomputable def overlap (p : ℕ) (x : Triple) :=
  hit p x.1 x.2.1 * hit p x.1 x.2.2

-- Two copies of the index test and one test at each endpoint.
private lemma charge (f : Guess) {p i j n m : ℕ} (hp : p.Prime) (h : Line i j n m) :
    2 * hit p i j + test (wrong f) p (i,j,n) + test (wrong f) p (j,i,n) ≤
      output f p (n,m) + 4 * overlap p (i,j,n) + 2 * reward f p i j := by
  classical
  have pos : 0 ≤ output f p (n,m) := hit_nn p (f p (n%p)) m
  by_cases a : j ≡ i [MOD p]
  · by_cases b : n ≡ i [MOD p]
    · have c := b.trans a.symm
      have r : 0 ≤ reward f p i j := by unfold reward bonus; split_ifs <;> norm_num
      simp only [test, overlap, hit, a, b, c, a.symm, if_true, ite_self]
      linarith
    · have e := (residues hp h).1 a b
      have c : ¬ n ≡ j [MOD p] := fun x => b (x.trans a)
      have z : key p i = key p j := Prod.ext a.symm e.symm
      have aw : wrong f p i ↔ wrong f p j := by
        unfold wrong
        rw [show j % p = i % p from a, show u j % p = u i % p from e]
      by_cases w : wrong f p j
      · have w' : u j % p ≠ f p (j%p) := w
        have r : reward f p i j = 2 := by rw [reward, if_pos z]; simp [bonus,key,w']
        simp only [test, overlap, hit, a, b, c, a.symm, aw, w, if_true, if_false, r]
        linarith
      · have w' : u j % p = f p (j%p) := not_ne_iff.mp w
        have r : reward f p i j = 1 := by rw [reward, if_pos z]; simp [bonus,key,w']
        simp only [test, overlap, hit, a, b, c, aw, w, if_true, if_false, r]
        linarith
  · have a' : ¬ i ≡ j [MOD p] := fun e => a e.symm
    have ne : key p i ≠ key p j := fun e => a' (congrArg Prod.fst e)
    have aux (k : ℕ) (b : n ≡ k [MOD p]) (e : m ≡ u k [MOD p])
        (w : ¬ wrong f p k) : output f p (n,m) = 1 := by
      have wk : u k % p = f p (k%p) := not_ne_iff.mp w
      unfold output hit
      apply if_pos
      change m % p = f p (n%p) % p
      rw [show n % p = k % p from b, ← wk, Nat.mod_mod]
      exact e
    by_cases b : n ≡ i [MOD p]
    · have c : ¬ n ≡ j [MOD p] := fun x => a (x.symm.trans b)
      by_cases w : wrong f p i
      · simp only [test, overlap, hit, a, a', b, c, w, reward, ne, if_true, if_false, ite_self]
        linarith
      · have o := aux i b ((residues hp h).2 b a) w
        simp only [test, overlap, hit, a, a', b, c, w, reward, ne, if_true, if_false, ite_self, o]
        norm_num
    · by_cases c : n ≡ j [MOD p]
      · have e : m ≡ u j [MOD p] := by
          have rev : Line j i n m := by
            unfold Line at h ⊢
            linear_combination -h
          exact (residues hp rev).2 c a'
        by_cases w : wrong f p j
        · simp only [test, overlap, hit, a, a', b, c, w, reward, ne, if_true, if_false, ite_self]
          linarith
        · have o := aux j c e w
          simp only [test, overlap, hit, a, a', b, c, w, reward, ne, if_true, if_false, ite_self, o]
          norm_num
      · simp only [test, overlap, hit, a, a', b, c, reward, ne, if_false, ite_self]
        linarith

private lemma overlapSum {P R δ H} (b : Block P R δ H)
    {S : Finset Point} {g : Point → Triple} (maps : ∀ y ∈ S, g y ∈ cube R)
    (inj : Set.InjOn g (↑S : Set Point)) :
    ∑ p ∈ P, ∑ y ∈ S, overlap p (g y) ≤ δ * vol R * H := by
  rw [b.total, mul_sum]
  refine sum_le_sum fun p hp => ?_
  have a := (b.prime p hp).pos
  have d := b.dvd p hp
  calc
    _ ≤ ∑ x ∈ cube R, overlap p x :=
      transfer maps inj (overlap p) (fun x => mul_nonneg (hit_nn ..) (hit_nn ..))
    _ = vol R * freq p ^ 2 := by
      unfold cube vol overlap
      rw [sum_product]
      simp only [sum_product, ← mul_sum, hitSum a d, ← sum_mul, sum_const, card_range,
        nsmul_eq_mul]
      ring
    _ ≤ _ := by
      have pos : 0 ≤ freq p := by unfold freq; positivity
      linarith only [mul_le_mul_of_nonneg_right (b.small p hp) (mul_nonneg (vol_nn R) pos)]

private def rect (A B : Finset ℕ) (R : ℕ) := A ×ˢ (B ×ˢ range R)

private structure Selection (R : ℕ) (S : Finset Point) (g : Point → Triple) : Prop where
  sub : S ⊆ box R
  inj : Set.InjOn g (↑S : Set Point)
  last : ∀ y ∈ S, (g y).2.2 = y.1
  lines : ∀ y ∈ S, Line (g y).1 (g y).2.1 y.1 y.2

private def Estimate (K : ℕ) (R : ℕ) (t ε : ℝ) : Prop :=
  ∀ (A B : Finset ℕ), A ⊆ range R → B ⊆ range R →
  ∀ (S : Finset Point) (g : Point → Triple), Selection R S g →
    (∀ y ∈ S, g y ∈ rect A B R) →
    (K : ℝ) * S.card ≤ t * (rect A B R).card + ε * vol R

private lemma rectSub {A B : Finset ℕ} {R : ℕ} (a : A ⊆ range R) (b : B ⊆ range R) :
    rect A B R ⊆ cube R := by
  intro x hx
  simp only [rect, cube, mem_product] at hx ⊢
  exact ⟨a hx.1, b hx.2.1, hx.2.2⟩

private lemma splitReward {α : Type} (S : Finset α) (i j : α → ℕ) (f : Guess)
    {p : ℕ} (hp : 0 < p) :
    ∑ x ∈ S, reward f p (i x) (j x) =
      ∑ z ∈ range p ×ˢ range p, bonus f p z *
        ((S.filter fun x => key p (i x) = z ∧ key p (j x) = z).card : ℝ) := by
  classical
  have eq (z : Point) : bonus f p z *
      ((S.filter fun x => key p (i x) = z ∧ key p (j x) = z).card : ℝ) =
      ∑ x ∈ S, if key p (i x) = z ∧ key p (j x) = z then bonus f p z else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  simp_rw [eq]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have hz : key p (j x) ∈ range p ×ˢ range p :=
    mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp), mem_range.mpr (Nat.mod_lt _ hp)⟩
  rw [sum_eq_single_of_mem (key p (j x)) hz]
  · simp [reward]
  · intro z _ ne
    simp [Ne.symm ne]

private lemma weighted {K R : ℕ} {t ε : ℝ} (ih : Estimate K R t ε)
    (ep : 0 < ε) {A B : Finset ℕ} (a : A ⊆ range R) (b : B ⊆ range R)
    {S g} (sel : Selection R S g) (maps : ∀ y ∈ S, g y ∈ rect A B R)
    (f : Guess) {p : ℕ} (hp : 0 < p) :
    (K : ℝ) * ∑ y ∈ S, reward f p (g y).1 (g y).2.1 ≤
      t * ∑ x ∈ rect A B R, reward f p x.1 x.2.1 +
      2 * (p : ℝ)^2 * ε * vol R := by
  let D := range p ×ˢ range p
  have err : 2 * (p : ℝ)^2 * ε * vol R = ∑ _z ∈ D, 2 * ε * vol R := by
    simp only [D, sum_const, card_product, card_range, nsmul_eq_mul, Nat.cast_mul]
    ring
  rw [err, splitReward S (fun y => (g y).1) (fun y => (g y).2.1) f hp,
    splitReward (rect A B R) Prod.fst (fun x => x.2.1) f hp, mul_sum]
  conv_rhs => rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  let T := S.filter fun y => key p (g y).1 = z ∧ key p (g y).2.1 = z
  have sub : T ⊆ S := filter_subset _ _
  have sel' : Selection R T g :=
    ⟨Subset.trans sub sel.sub, fun _ h _ k => sel.inj (sub h) (sub k),
      fun y h => sel.last y (sub h), fun y h => sel.lines y (sub h)⟩
  have maps' (y) (hy : y ∈ T) : g y ∈ rect (cell A p z) (cell B p z) R := by
    obtain ⟨s,i,j⟩ := mem_filter.mp hy
    have h := maps y s
    simp only [rect, cell, mem_product, mem_filter] at h ⊢
    exact ⟨⟨h.1,i⟩, ⟨h.2.1,j⟩, h.2.2⟩
  have e : ((rect A B R).filter fun x => key p x.1 = z ∧ key p x.2.1 = z) =
      rect (cell A p z) (cell B p z) R := by
    ext x
    simp only [rect, cell, mem_product, mem_filter]
    tauto
  have h := ih (cell A p z) (cell B p z) (Subset.trans (filter_subset _ _) a)
    (Subset.trans (filter_subset _ _) b) T g sel' maps'
  rw [e]
  have hn : 0 ≤ bonus f p z := by unfold bonus; split <;> norm_num
  have hl : bonus f p z ≤ 2 := by unfold bonus; split <;> norm_num
  unfold T at h
  linarith only [mul_le_mul_of_nonneg_left h hn,
    mul_le_mul_of_nonneg_right hl (mul_nonneg ep.le (vol_nn R))]

private noncomputable def budget (P : Finset ℕ) := ∑ p ∈ P, 2 * (p : ℝ)^2

private lemma weightedBlock {K R : ℕ} {t ε δ H : ℝ} {P : Finset ℕ}
    (bl : Block P R δ H) (ih : Estimate K R t ε)
    (ht : 0 ≤ t) (ep : 0 < ε) {A B : Finset ℕ} (a : A ⊆ range R) (b : B ⊆ range R)
    {S g} (sel : Selection R S g) (maps : ∀ y ∈ S, g y ∈ rect A B R)
    (f : Guess) (pop : ∀ p : ℕ, 0 < p → ∀ j : ℕ,
      ∑ i ∈ A, reward f p i j ≤ ∑ i ∈ A, hit p j i) :
    (K : ℝ) * ∑ p ∈ P, ∑ y ∈ S, reward f p (g y).1 (g y).2.1 ≤
      t * (H * (rect A B R).card + δ * vol R * H) + budget P * ε * vol R := by
  let yes : ℕ → ℕ → Prop := fun _ _ => True
  have cmp (p) (hp : p ∈ P) :
      ∑ x ∈ rect A B R, reward f p x.1 x.2.1 ≤
      ∑ x ∈ rect A B R, test yes p x := by
    unfold rect
    conv_lhs => rw [sum_product_right]
    conv_rhs => rw [sum_product_right]
    refine sum_le_sum fun z _ => ?_
    have e (i j : ℕ) : hit p i j = hit p j i := by
      have s : j ≡ i [MOD p] ↔ i ≡ j [MOD p] := ⟨fun x => x.symm, fun x => x.symm⟩
      simp only [hit,s]
    simp only [test, yes, if_true]
    exact (pop p (bl.prime p hp).pos z.1).trans_eq
      (sum_congr rfl fun i _ => e z.1 i)
  have dev := deviation (inputTrials bl yes) (S := rect A B R) (g := id)
    (fun _ hx => rectSub a b hx) (fun _ _ _ _ e => e) bl.pos bl.total bl.big (cubeSize R)
  have ub : ∑ p ∈ P, ∑ x ∈ rect A B R, test yes p x ≤
      H * (rect A B R).card + δ * vol R * H := by
    exact (sub_le_iff_le_add'.mp (abs_le.mp dev).2)
  calc
    _ ≤ ∑ p ∈ P, (t * ∑ x ∈ rect A B R, test yes p x +
        2 * (p : ℝ)^2 * ε * vol R) := by
      rw [mul_sum]
      exact sum_le_sum fun p hp => (weighted ih ep a b sel maps f (bl.prime p hp).pos).trans
        (add_le_add (mul_le_mul_of_nonneg_left (cmp p hp) ht) le_rfl)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      unfold budget
      rw [sum_mul, sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left ub ht) le_rfl

private lemma demand {P R δ H} (bl : Block P R δ H) {S g}
    (sel : Selection R S g) (maps : ∀ y ∈ S, g y ∈ cube R) (f : Guess) :
    3 * H * S.card ≤ 2 * (∑ p ∈ P, ∑ y ∈ S, reward f p (g y).1 (g y).2.1) +
      9 * (δ * vol R * H) := by
  let yes : ℕ → ℕ → Prop := fun _ _ => True
  let g' (y : Point) := flipEnds (g y)
  have maps' (y) (hy : y ∈ S) : g' y ∈ cube R := by
    have h := maps y hy
    simp only [g', flipEnds, cube, mem_product] at h ⊢
    exact ⟨h.2.1,h.1,h.2.2⟩
  have inj' : Set.InjOn g' (↑S : Set Point) := by
    intro y hy z hz e
    exact sel.inj hy hz (congrArg flipEnds e)
  have e : 2 * (∑ p ∈ P, ∑ y ∈ S, test yes p (g y)) +
      (∑ p ∈ P, ∑ y ∈ S, test (wrong f) p (g y)) +
      (∑ p ∈ P, ∑ y ∈ S, test (wrong f) p (g' y)) ≤
      (∑ p ∈ P, ∑ y ∈ S, output f p y) +
      4 * (∑ p ∈ P, ∑ y ∈ S, overlap p (g y)) +
      2 * (∑ p ∈ P, ∑ y ∈ S, reward f p (g y).1 (g y).2.1) := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p hp => sum_le_sum fun y hy => ?_
    have h := charge f (bl.prime p hp) (sel.lines y hy)
    have eq : g y = ((g y).1,(g y).2.1,y.1) :=
      Prod.ext rfl (Prod.ext rfl (sel.last y hy))
    have t : test yes p (g y) = hit p (g y).1 (g y).2.1 := by simp [test, yes]
    rw [t]
    unfold g' flipEnds
    rw [eq]
    exact h
  have l₁ := (abs_le.mp (deviation (inputTrials bl yes) maps sel.inj
    bl.pos bl.total bl.big (cubeSize R))).1
  have l₂ := (abs_le.mp (deviation (inputTrials bl (wrong f)) maps sel.inj
    bl.pos bl.total bl.big (cubeSize R))).1
  have l₃ := (abs_le.mp (deviation (inputTrials bl (wrong f)) maps' inj'
    bl.pos bl.total bl.big (cubeSize R))).1
  have u₁ := (abs_le.mp (deviation (outputTrials bl f) (g := id) (S := S)
    (fun _ hy => sel.sub hy) (fun _ _ _ _ a => a)
    bl.pos bl.total bl.big (boxSize R))).2
  change (∑ p ∈ P, ∑ y ∈ S, output f p y) - H * S.card ≤ δ * vol R * H at u₁
  linarith only [l₁,l₂,l₃,u₁,e,overlapSum bl maps sel.inj]

private lemma improve {P R δ H} (bl : Block P R δ H)
    {K : ℕ} {t ε η : ℝ} (ih : Estimate K R (t+3) η) (ht : 0 ≤ t) (ep : 0 < ε)
    (et : 0 < η) (cost : (9*(K : ℝ) + 2*(t+3))*δ ≤ ε) (err : budget P * η ≤ ε) :
    Estimate K R (t+2) ε := by
  intro A B a b S g sel maps
  obtain ⟨f,pop⟩ := popular A
  have w := weightedBlock bl ih (by positivity) et a b sel maps f pop
  have d := demand bl sel (fun y hy => rectSub a b (maps y hy)) f
  have hH : 0 < H := lt_of_lt_of_le zero_lt_one bl.large
  have v := vol_nn R
  have e := mul_le_mul_of_nonneg_right err v
  have e' := mul_le_mul_of_nonneg_left bl.large (show 0 ≤ ε * vol R by positivity)
  have c := mul_le_mul_of_nonneg_right cost (show 0 ≤ vol R * H by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < 3 * H by positivity)
  linarith only [mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α := ℝ) K), w, e, e', c,
    show 0 ≤ t * H * (rect A B R).card by positivity]

private lemma makeBlock (δ : ℝ) (hd : 0 < δ) :
    ∃ (P : Finset ℕ) (H : ℝ) (M : ℕ), 0 < M ∧ ∀ R : ℕ, M ∣ R → Block P R δ H := by
  obtain ⟨b,hb⟩ := exists_nat_gt (1 / δ)
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (1 / δ^2))
  obtain ⟨P,hP,h⟩ := primeBlocks b (2*n)
  let H := ∑ p ∈ P, freq p
  have big : max 1 (1 / δ^2) ≤ H := by
    apply hn.le.trans
    unfold H
    push_cast at h
    linarith
  refine ⟨P,H,∏ p ∈ P, p,prod_pos (fun p hp => (hP p hp).1.pos),fun R d => ?_⟩
  refine ⟨fun p hp => (hP p hp).1,
    fun p hp => dvd_trans (dvd_prod_of_mem (fun q => q) hp) d, ?_, rfl,
    (le_max_left _ _).trans big, ?_, hd⟩
  · intro p hp
    have pos := (hP p hp).1.pos
    have le : 1 / δ ≤ (p : ℝ) := hb.le.trans (by exact_mod_cast (hP p hp).2)
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < p)).mpr (by
      rw [mul_comm]; exact (div_le_iff₀ hd).mp le)
  · rw [mul_comm]
    exact (div_le_iff₀ (sq_pos_of_pos hd)).mp ((le_max_right _ _).trans big)

-- Each step lowers the leading coefficient by one. The previous step is
-- applied separately on the finitely many matching residue rectangles.
private lemma iterateEstimate (K n : ℕ) : ∀ t ε : ℝ, 0 ≤ t → 0 < ε →
    (K : ℝ) ≤ t + n + 2 → ∃ M : ℕ, 0 < M ∧ ∀ R : ℕ, M ∣ R → Estimate K R (t+2) ε := by
  induction n with
  | zero =>
    intro t ε ht ep h
    simp only [Nat.cast_zero, add_zero] at h
    refine ⟨1, by decide, fun R _ A B _ _ S g sel maps => ?_⟩
    have s : S.card ≤ (rect A B R).card := card_le_card_of_injOn g (fun y hy => maps y hy) sel.inj
    exact le_add_of_le_of_nonneg (mul_le_mul h (by exact_mod_cast s)
      (Nat.cast_nonneg _) (by positivity)) (mul_nonneg ep.le (vol_nn R))
  | succ n ih =>
    intro t ε ht ep h
    let δ := ε / (9*(K : ℝ) + 2*(t+3))
    have hd : 0 < δ := by unfold δ; positivity
    obtain ⟨P,H,M,hm,bl⟩ := makeBlock δ hd
    have bp : 0 ≤ budget P := sum_nonneg fun p _ => by positivity
    let η := ε / (budget P + 1)
    have et : 0 < η := by unfold η; positivity
    obtain ⟨N,hn,e⟩ := ih (t+1) η (by positivity) et (by rw [Nat.cast_succ] at h; linarith)
    refine ⟨M*N, mul_pos hm hn, fun R d => ?_⟩
    have prev := e R (dvd_trans (dvd_mul_left _ _) d)
    rw [show t+1+2 = t+3 by ring] at prev
    refine improve (bl R (dvd_trans (dvd_mul_right _ _) d)) prev ht ep et ?_ ?_
    · unfold δ
      exact le_of_eq (mul_div_cancel₀ ε (by positivity))
    · calc
        _ ≤ (budget P + 1) * η := mul_le_mul_of_nonneg_right (by linarith) et.le
        _ = ε := by unfold η; rw [mul_div_cancel₀ _ (by positivity)]

private lemma sparse {R K : ℕ} (est : Estimate K R (0+2) 1)
    {S : Finset Point} (sub : S ⊆ box R) (low : ∀ y ∈ S, y.2 < u y.1) :
    K * S.card ≤ 7 * R^3 := by
  choose! i j hij hjn he using fun y hy => blocked (low y hy)
  let g (y : Point) : Triple := (i y, j y, y.1)
  have maps (y) (hy : y ∈ S) : g y ∈ cube R := by
    have hn := mem_range.mp (mem_product.mp (sub hy)).1
    have a := hij y hy
    have b := hjn y hy
    simp only [g, cube, mem_product, mem_range]
    exact ⟨by omega, by omega, hn⟩
  have inj : Set.InjOn g (↑S : Set Point) := by
    intro y hy z hz eq
    change (i y, j y, y.1) = (i z, j z, z.1) at eq
    obtain ⟨ei,ejn⟩ := Prod.mk.inj eq
    obtain ⟨ej,en⟩ := Prod.mk.inj ejn
    have l := he y hy
    rw [ei,ej,en] at l
    exact Prod.ext en (uniqueHeight (hij z hz) l (he z hz))
  have sel : Selection R S g := ⟨sub,inj,fun _ _ => rfl,he⟩
  have h := est (range R) (range R) (Subset.refl _) (Subset.refl _) S g sel maps
  change (K : ℝ) * S.card ≤ ((0:ℝ)+2) * (cube R).card + 1 * vol R at h
  rw [cubeSize] at h
  have result : (K : ℝ) * S.card ≤ 7 * vol R := by linarith only [h,vol_nn R]
  unfold vol at result
  exact_mod_cast result

private noncomputable def tall (R d : ℕ) := (range R).filter fun j => d^2 ≤ u j

private lemma fewTall {R K L d : ℕ} (hk : 0 < K) (est : Estimate K R (0+2) 1)
    (rEq : R = L*d) (kEq : K = 7*L^3) (hd : 0 < d) (hle : d ≤ R) :
    (tall R d).card ≤ d := by
  let S := tall R d ×ˢ range (d^2)
  have sub : S ⊆ box R := by
    intro y hy
    obtain ⟨a,b⟩ := mem_product.mp hy
    exact mem_product.mpr ⟨(mem_filter.mp a).1,
      mem_range.mpr ((mem_range.mp b).trans_le (Nat.pow_le_pow_left hle 2))⟩
  have low (y) (hy : y ∈ S) : y.2 < u y.1 := by
    obtain ⟨a,b⟩ := mem_product.mp hy
    exact (mem_range.mp b).trans_le (mem_filter.mp a).2
  have h := sparse est sub low
  rw [show S = tall R d ×ˢ range (d^2) from rfl, card_product, card_range] at h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < K*d^2 by positivity)
  calc
    _ = K * ((tall R d).card * d^2) := by ring
    _ ≤ 7 * R^3 := h
    _ = K*d^2*d := by rw [rEq, kEq]; ring

private lemma longLine {R d i j n m : ℕ} (hi : i < j) (hj : j < n) (hn : n < R)
    (h : Line i j n m) (hm : R*d ≤ m) (hg : d ≤ j-i) : d^2 ≤ u j := by
  by_contra! hu
  have a : (R : ℤ) * d ≤ m := by exact_mod_cast hm
  have b : (u j : ℤ) < (d : ℤ)^2 := by exact_mod_cast hu
  have c : (d : ℤ) ≤ (j : ℤ) - i := by omega
  unfold Line at h
  have e : (m : ℤ) * ((j : ℤ) - i) =
      (u j : ℤ) * ((n : ℤ) - i) - (u i : ℤ) * ((n : ℤ) - j) := by
    linear_combination -h
  have lt : (R : ℤ) * d * d < (R : ℤ) * d * d := by
    calc
      _ ≤ (m : ℤ) * ((j : ℤ) - i) :=
        mul_le_mul a c (by positivity) (by positivity)
      _ ≤ (u j : ℤ) * ((n : ℤ) - i) := by
        rw [e]
        exact sub_le_self _ (mul_nonneg (by positivity) (by omega))
      _ ≤ (u j : ℤ) * R := mul_le_mul_of_nonneg_left (by omega) (by positivity)
      _ < (d : ℤ)^2 * R := mul_lt_mul_of_pos_right b (by omega)
      _ = _ := by ring
  exact lt.false

private lemma uniform {R d n : ℕ} (hn : n < R) (small : (tall R d).card ≤ d) :
    u n ≤ 3 * R * d := by
  let S := Ico (R*d) (u n)
  let T := (range R ×ˢ range d) ∪ (tall R d ×ˢ range R)
  have blocks (m) (hm : m ∈ S) := blocked (mem_Ico.mp hm).2
  choose! i j hi hj he using blocks
  let f (m : ℕ) := (j m, j m - i m)
  have maps : Set.MapsTo f (↑S : Set ℕ) (↑T : Set Point) := by
    intro m hm
    have a := hi m hm
    have b := hj m hm
    have jr := mem_range.mpr (b.trans hn)
    change (j m, j m - i m) ∈ (range R ×ˢ range d) ∪ (tall R d ×ˢ range R)
    apply mem_union.mpr
    by_cases h : j m - i m < d
    · exact Or.inl (mem_product.mpr ⟨jr, mem_range.mpr h⟩)
    · have ht := longLine a b hn (he m hm) (mem_Ico.mp hm).1 (le_of_not_gt h)
      exact Or.inr (mem_product.mpr ⟨mem_filter.mpr ⟨jr,ht⟩, mem_range.mpr (by
        change j m - i m < R
        omega)⟩)
  have inj : Set.InjOn f (↑S : Set ℕ) := by
    intro m hm k hk eq
    change (j m, j m - i m) = (j k, j k - i k) at eq
    obtain ⟨ej,eg⟩ := Prod.mk.inj eq
    have a := hi m hm
    have b := hi k hk
    have ei : i m = i k := by omega
    have l := he m hm
    rw [ei,ej] at l
    exact uniqueHeight b l (he k hk)
  have bound : S.card ≤ R*d + d*R := by
    refine (card_le_card_of_injOn f maps inj).trans ((card_union_le _ _).trans ?_)
    simp only [card_product, card_range]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right R small) _
  unfold S at bound
  rw [Nat.card_Ico, Nat.mul_comm d R] at bound
  rw [mul_assoc]
  omega

private lemma rounded (M r : ℕ) (hM : 0 < M) (hr : M ≤ r) :
    ∃ R, M ∣ R ∧ r ≤ R ∧ R ≤ 2*r := by
  have a := Nat.div_add_mod r M
  have b := Nat.mod_lt r hM
  refine ⟨M*(r/M+1), dvd_mul_right _ _, ?_, ?_⟩ <;> rw [mul_add, mul_one] <;> omega

private lemma prefixEstimate {C v r R d : ℕ} (hr : 0 < r) (hv : v < r) (h : r ≤ R)
    (hR : R ≤ 2*r) (e : R = (16*(C+1))*d)
    (small : (tall R d).card ≤ d) :
    ∃ b : ℕ, v < b ∧ C*b < r^2 ∧ ∀ i < r, u i < b := by
  have hd : 0 < d := by
    by_contra! hz
    rw [show d = 0 by omega, mul_zero] at e
    omega
  have pos : 0 < R := hr.trans_le h
  refine ⟨4*R*d, ?_, ?_, ?_⟩
  · have a := Nat.mul_le_mul_left R (show 1 ≤ d from hd)
    linarith only [hv,h,a,pos]
  · have a := Nat.pow_le_pow_left hR 2
    have b : 16 * (C+1) * R * d = R^2 := by
      calc
        _ = R * (16 * (C+1) * d) := by ring
        _ = _ := by rw [← e, sq]
    linarith only [a, b, show 0 < R*d by positivity]
  · intro i hi
    exact (uniform (hi.trans_le h) small).trans_lt (by
      linarith only [show 0 < R*d by positivity])

end SecantSieve

open SecantSieve Finset

theorem OMA.solution : OMA.R_mo_338528_R3.H1 := by
  intro C v
  let L := 16*(C+1)
  let K := 7*L^3
  have hl : 0 < L := by unfold L; positivity
  have hk : 0 < K := by unfold K; positivity
  obtain ⟨N,hn,est⟩ := iterateEstimate K K 0 1 (by norm_num) (by norm_num) (by linarith)
  let M := L * N
  have hm : 0 < M := mul_pos hl hn
  refine ⟨M + v + 1, fun r hr => ?_⟩
  obtain ⟨R,divM,leR,hR⟩ := rounded M r hm (by omega)
  have bound := est R (dvd_trans (dvd_mul_left N L) divM)
  have dl : L ∣ R := dvd_trans (dvd_mul_right _ _) divM
  obtain ⟨d,eq⟩ := dl
  have pos : 0 < R := by omega
  have hd : 0 < d := by
    by_contra! hz
    rw [show d = 0 by omega, mul_zero] at eq
    omega
  have hle : d ≤ R := by
    rw [eq]
    simpa only [one_mul] using Nat.mul_le_mul_right d (show 1 ≤ L from hl)
  have small := fewTall hk bound eq rfl hd hle
  exact prefixEstimate (C := C) (v := v) (by omega) (by omega) leR hR eq small
