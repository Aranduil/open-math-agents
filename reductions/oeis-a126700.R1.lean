import OMAStatements.S_oeis_a126700

-- Reduction oeis-a126700.R1 of A126700: Twin simili-primes of order 2.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a126700_R1

open OMA.S_oeis_a126700
open scoped Classical

-- Survivors alternate between skips and selections. A candidate with
-- skips at both q and z gives the required pair. To force a double skip,
-- use disagreements in two local parity counts. Each disagreement
-- touches an endpoint with equal labels, and each endpoint is used at
-- most twice. If double skips stop, these equal labels cost two selections.
-- The two upper bounds allow at most 1/8 of the candidates to have
-- two selections in the limit, while the changes force at least 1/6.

-- At each q, 2q is the even endpoint, z is the inner odd number and w the
-- other endpoint. Screen only by selected divisors up to q/2.
-- The first estimate asks for unbounded supply before either skip test.
def H1 : Prop :=
  ∀ a : ℕ → ℕ, FollowsSieve a → ∀ K : ℕ, ∃ N : ℕ,
    let z := fun q : ℕ => if q % 3 = 1 then 2*q-1 else 2*q+1
    let w := fun q : ℕ => if q % 3 = 1 then 2*q-3 else 2*q+3
    let C := (Finset.range N).filter fun q =>
      6 ≤ q ∧ (q % 3 = 1 ∨ q % 3 = 2) ∧
      ∀ i, 2 * a i ≤ q → ¬ a i ∣ 2*q ∧ ¬ a i ∣ z q ∧ ¬ a i ∣ w q
    K < C.card

-- Upper bounds on the two individual selection frequencies, allowing
-- a bounded initial excess. Neither estimate involves joint selection.
def H2 : Prop :=
  ∀ a : ℕ → ℕ, FollowsSieve a → ∃ K : ℕ, ∀ N : ℕ,
    let z := fun q : ℕ => if q % 3 = 1 then 2*q-1 else 2*q+1
    let w := fun q : ℕ => if q % 3 = 1 then 2*q-3 else 2*q+3
    let C := (Finset.range N).filter fun q =>
      6 ≤ q ∧ (q % 3 = 1 ∨ q % 3 = 2) ∧
      ∀ i, 2 * a i ≤ q → ¬ a i ∣ 2*q ∧ ¬ a i ∣ z q ∧ ¬ a i ∣ w q
    16 * (C.filter fun q => ∃ i, a i = q).card ≤ 9 * C.card + K

def H3 : Prop :=
  ∀ a : ℕ → ℕ, FollowsSieve a → ∃ K : ℕ, ∀ N : ℕ,
    let z := fun q : ℕ => if q % 3 = 1 then 2*q-1 else 2*q+1
    let w := fun q : ℕ => if q % 3 = 1 then 2*q-3 else 2*q+3
    let C := (Finset.range N).filter fun q =>
      6 ≤ q ∧ (q % 3 = 1 ∨ q % 3 = 2) ∧
      ∀ i, 2 * a i ≤ q → ¬ a i ∣ 2*q ∧ ¬ a i ∣ z q ∧ ¬ a i ∣ w q
    16 * (C.filter fun q => ∃ i, a i = z q).card ≤ 9 * C.card + K

-- Compare only the gaps between consecutive candidates at each
-- scale. Neither starting phase appears in this estimate.
def H4 : Prop :=
  ∀ a : ℕ → ℕ, FollowsSieve a → ∃ K : ℕ, ∀ N : ℕ,
    let z := fun q : ℕ => if q % 3 = 1 then 2*q-1 else 2*q+1
    let w := fun q : ℕ => if q % 3 = 1 then 2*q-3 else 2*q+3
    let C := (Finset.range N).filter fun q =>
      6 ≤ q ∧ (q % 3 = 1 ∨ q % 3 = 2) ∧
      ∀ i, 2 * a i ≤ q → ¬ a i ∣ 2*q ∧ ¬ a i ∣ z q ∧ ¬ a i ∣ w q
    let parity := fun x y : ℕ =>
      ((Finset.Ioc x y).filter (fun m => ∀ i, a i < m → ¬ a i ∣ m)).card % 2
    let T := C.filter fun q => ∃ r ∈ C, q < r ∧
      (∀ t ∈ C, q < t → r ≤ t) ∧ parity q r ≠ parity (z q) (z r)
    C.card ≤ 3 * T.card + K

-- A prime beyond a finite prefix allows one more step of the recursion.
lemma sieve_extend (b : ℕ → ℕ) (hb : ∀ i, 2 ≤ b i) (n L : ℕ) :
    ∃ y, L < y ∧ Eligible b n y := by
  let R := Finset.range (n + 1)
  let B := L + ∑ i ∈ R, b i
  have hi (i : ℕ) (h : i ≤ n) : b i ≤ B := by
    exact le_trans (Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _)
      (show i ∈ R from Finset.mem_range.mpr (by omega))) (Nat.le_add_left _ _)
  obtain ⟨p, hp, hpr⟩ := Nat.exists_infinite_primes (B + 1)
  have hL : L ≤ B := Nat.le_add_right _ _
  refine ⟨p, by omega, by have := hi n le_rfl; omega, ?_⟩
  intro i h hd
  rcases (Nat.dvd_prime hpr).mp hd with e | e
  · have := hb i
    omega
  · have := hi i h
    omega

lemma sieve_exists : ∃ a, FollowsSieve a := by
  classical
  let S := {b : ℕ → ℕ // ∀ i, 2 ≤ b i}
  have step (n : ℕ) (b : S) : ∃ c : S, (∀ i ≤ n, c.val i = b.val i) ∧
      ∃ s, IsLeast {m | Eligible b.val n m} s ∧
        IsLeast {m | s < m ∧ Eligible b.val n m} (c.val (n+1)) := by
    have h : {m | Eligible b.val n m}.Nonempty := by
      obtain ⟨p, _, hp⟩ := sieve_extend b.val b.property n 0
      exact ⟨p, hp⟩
    let s := sInf {m | Eligible b.val n m}
    have hs : IsLeast {m | Eligible b.val n m} s :=
      ⟨Nat.sInf_mem h, fun _ hy => Nat.sInf_le hy⟩
    have h' : {m | s < m ∧ Eligible b.val n m}.Nonempty :=
      sieve_extend b.val b.property n s
    let t := sInf {m | s < m ∧ Eligible b.val n m}
    have ht : IsLeast {m | s < m ∧ Eligible b.val n m} t :=
      ⟨Nat.sInf_mem h', fun _ hy => Nat.sInf_le hy⟩
    have ht2 : 2 ≤ t := (b.property n).trans (le_of_lt ht.1.2.1)
    refine ⟨⟨fun i => if i = n+1 then t else b.val i, ?_⟩, ?_, s, ?_, ?_⟩
    · intro i
      dsimp
      split
      · exact ht2
      · exact b.property i
    · intro i hi
      exact if_neg (by omega)
    · exact hs
    · simp only [if_true]
      exact ht
  choose f hf using step
  let b : ℕ → S := Nat.rec (motive := fun _ => S) ⟨fun _ => 3, fun _ => (by decide : 2 ≤ (3 : ℕ))⟩ f
  let a := fun i => (b i).val i
  have stable (i n : ℕ) (h : i ≤ n) : (b n).val i = a i := by
    induction n, h using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact ((hf n (b n)).1 i hn).trans ih
  refine ⟨a, rfl, ?_⟩
  intro n
  have e : Eligible (b n).val n = Eligible a n := by
    funext m
    unfold Eligible
    rw [stable n n le_rfl]
    exact congrArg (fun p => a n < m ∧ p) (by
      apply propext
      exact forall_congr' fun i => forall_congr' fun h => by rw [stable i n h])
  obtain ⟨s, hs, ht⟩ := (hf n (b n)).2
  rw [e] at hs ht
  exact ⟨s, hs, ht⟩

lemma sieve_gap {a : ℕ → ℕ} (h : FollowsSieve a) (i : ℕ) : a i + 2 ≤ a (i+1) := by
  obtain ⟨s, hs, ht⟩ := h.2 i
  exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.succ_le_of_lt hs.1.1) ht.1.1)

lemma sieve_mono {a : ℕ → ℕ} (h : FollowsSieve a) : StrictMono a := by
  exact strictMono_nat_of_lt_succ fun i => by have := sieve_gap h i; omega

-- Consecutive survivors have opposite selection status.
lemma skip_next {a : ℕ → ℕ} (h : FollowsSieve a) {x y : ℕ}
    (hx : 3 < x) (hxy : x < y)
    (sx : ∀ i, a i < x → ¬ a i ∣ x)
    (sy : ∀ i, a i < y → ¬ a i ∣ y)
    (between : ∀ z, x < z → z < y → ∃ i, a i < z ∧ a i ∣ z)
    (skip : ¬ ∃ i, a i = x) : ∃ i, a i = y := by
  have hm := sieve_mono h
  have ex : ∃ j, x < a j := ⟨x+1, lt_of_lt_of_le (Nat.lt_succ_self _) (hm.id_le _)⟩
  obtain ⟨j, hj, hjmin⟩ : ∃ j, x < a j ∧ ∀ k < j, ¬ x < a k :=
    ⟨Nat.find ex, Nat.find_spec ex, fun _ => Nat.find_min ex⟩
  cases j with
  | zero => have := h.1; omega
  | succ n =>
    have hn : a n < x := lt_of_le_of_ne (le_of_not_gt (hjmin n (by omega)))
      (fun e => skip ⟨n, e⟩)
    obtain ⟨s, hs, ht⟩ := h.2 n
    have he : Eligible a n x := ⟨hn, fun i hi => sx i ((hm.monotone hi).trans_lt hn)⟩
    have es : s = x := by
      apply le_antisymm (hs.2 he)
      exact le_of_not_gt fun e => (not_le_of_gt hj) (ht.2 ⟨e, he⟩)
    have hle : a (n+1) ≤ y := ht.2 ⟨es ▸ hxy, hn.trans hxy,
      fun i hi => sy i ((hm.monotone hi).trans_lt (hn.trans hxy))⟩
    refine ⟨n+1, le_antisymm hle (le_of_not_gt fun hlt => ?_)⟩
    obtain ⟨i, hi, hd⟩ := between _ hj hlt
    exact ht.1.2.2 i (Nat.le_of_lt_succ (hm.lt_iff_lt.mp hi)) hd

lemma selected_skip {a : ℕ → ℕ} (h : FollowsSieve a) {x y : ℕ}
    (hxy : x < y)
    (between : ∀ z, x < z → z < y → ∃ i, a i < z ∧ a i ∣ z)
    (sel : ∃ i, a i = x) : ¬ ∃ j, a j = y := by
  obtain ⟨i, rfl⟩ := sel
  rintro ⟨j, rfl⟩
  have hm := sieve_mono h
  have hij : i + 1 ≤ j := hm.lt_iff_lt.mp hxy
  obtain ⟨s, hs, ht⟩ := h.2 i
  have hj := ht.1.1.trans_le (hm.monotone hij)
  obtain ⟨k, hk, hd⟩ := between s hs.1.1 hj
  exact hs.1.2 k (Nat.le_of_lt_succ (hm.lt_iff_lt.mp (hk.trans ht.1.1))) hd

-- Count survivors in the interval open at the left, closed at the right.
lemma rank_sign {a : ℕ → ℕ} (h : FollowsSieve a) {x y : ℕ}
    (hx : 3 < x) (hxy : x ≤ y)
    (sx : ∀ i, a i < x → ¬ a i ∣ x)
    (sy : ∀ i, a i < y → ¬ a i ∣ y) :
    ((Finset.Ioc x y).filter (fun m => ∀ i, a i < m → ¬ a i ∣ m)).card % 2 = 0 ↔
      ((∃ i, a i = x) ↔ ∃ i, a i = y) := by
  let S := fun m => ∀ i, a i < m → ¬ a i ∣ m
  change ((Finset.Ioc x y).filter S).card % 2 = 0 ↔ _
  suffices gen : ∀ n x : ℕ, y - x = n → 3 < x → x ≤ y → S x →
      (((Finset.Ioc x y).filter S).card % 2 = 0 ↔
        ((∃ i, a i = x) ↔ ∃ i, a i = y)) from gen _ x rfl hx hxy sx
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u hnu hu huy su
    rcases huy.eq_or_lt with rfl | hlt
    · simp
    have ex : ∃ z, u < z ∧ S z := ⟨y, hlt, sy⟩
    let v := Nat.find ex
    have hv : u < v ∧ S v := Nat.find_spec ex
    have hvy : v ≤ y := Nat.find_min' ex ⟨hlt, sy⟩
    have minv (z : ℕ) (hz : u < z) (hz' : S z) : v ≤ z :=
      Nat.find_min' ex ⟨hz, hz'⟩
    have emp : ∀ z, u < z → z < v → ∃ i, a i < z ∧ a i ∣ z := by
      intro z hz hzv
      have hn : ¬ S z := fun sz => (minv z hz sz).not_gt hzv
      dsimp [S] at hn
      push Not at hn
      exact hn
    have sw : (∃ i, a i = v) ↔ ¬ ∃ i, a i = u :=
      ⟨fun hv' hu' => selected_skip h hv.1 emp hu' hv', skip_next h hu hv.1 su hv.2 emp⟩
    have er : ((Finset.Ioc u y).filter S).erase v = (Finset.Ioc v y).filter S := by
      ext z
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨hne, ⟨hz, hzy⟩, sz⟩
        exact ⟨⟨lt_of_le_of_ne (minv z hz sz) (Ne.symm hne), hzy⟩, sz⟩
      · rintro ⟨⟨hz, hzy⟩, sz⟩
        exact ⟨hz.ne', ⟨hv.1.trans hz, hzy⟩, sz⟩
    have card := Finset.card_erase_add_one
      (show v ∈ (Finset.Ioc u y).filter S from
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hv.1, hvy⟩, hv.2⟩)
    rw [er] at card
    have huv := hv.1
    have it := ih (y-v) (by omega) v rfl (by omega) hvy hv.2
    rw [sw] at it
    by_cases eu : ∃ i, a i = u <;> by_cases ey : ∃ i, a i = y <;>
      simp only [eu, ey, not_true_eq_false, not_false_eq_true, iff_true,
        iff_false] at it ⊢ <;> omega

-- Every proper divisor not caught by the cutoff must have cofactor two.
lemma large_divisor {q m d : ℕ} (hq : 6 ≤ q) (hm : m ≤ 2*q + 3)
    (shape : m ≤ 2*q ∨ m % 2 = 1) (h3 : ¬ 3 ∣ m) (small : 2*d ≤ q → ¬ d ∣ m)
    (lt : d < m) (dvd : d ∣ m) : m = 2*d := by
  have hd : q < 2*d := lt_of_not_ge fun le => small le dvd
  obtain ⟨k, hk⟩ := dvd
  have h5 : k < 5 := by
    by_contra! hk5
    have := Nat.mul_le_mul_left d hk5
    omega
  interval_cases k
  · simp at hk; omega
  · simp at hk; omega
  · omega
  · exact (h3 ⟨d, by omega⟩).elim
  · omega

lemma candidate_survive {a : ℕ → ℕ} {q z : ℕ} (hq : 6 ≤ q)
    (hz : z ≤ 2*q + 3) (hz2 : z % 2 = 1) (hz3 : ¬ 3 ∣ z)
    (small : ∀ i, 2 * a i ≤ q → ¬ a i ∣ 2*q ∧ ¬ a i ∣ z) :
    (∀ i, a i < q → ¬ a i ∣ q) ∧ (∀ i, a i < z → ¬ a i ∣ z) := by
  constructor
  · intro i hi hd
    have h2 : 2 * a i ≤ q := by
      obtain ⟨k, hk⟩ := hd
      have hk2 : 2 ≤ k := by
        by_contra! h
        interval_cases k <;> simp at hk <;> omega
      have := Nat.mul_le_mul_left (a i) hk2
      omega
    exact (small i h2).1 (dvd_mul_of_dvd_right hd 2)
  · intro i hi hd
    have := large_divisor hq hz (Or.inr hz2) hz3 (fun le => (small i le).2) hi hd
    omega

-- The inner odd number lies next to the even endpoint. Between the two
-- odd numbers there is only a multiple of three.
lemma candidate_pair {a : ℕ → ℕ} (h : FollowsSieve a) {q z w : ℕ} (hq : 6 ≤ q)
    (hmod : q % 3 = 1 ∨ q % 3 = 2)
    (hz : z = if q % 3 = 1 then 2*q-1 else 2*q+1)
    (hw : w = if q % 3 = 1 then 2*q-3 else 2*q+3)
    (small : ∀ i, 2 * a i ≤ q → ¬ a i ∣ 2*q ∧ ¬ a i ∣ z ∧ ¬ a i ∣ w)
    (sq : ¬ ∃ i, a i = q) (sz : ¬ ∃ i, a i = z) :
    ∃ p, q < p ∧ (∃ i, a i = p) ∧ ∃ i, a i = p+3 := by
  have odd : z % 2 = 1 ∧ w % 2 = 1 ∧ ¬ 3 ∣ z ∧ ¬ 3 ∣ w ∧ ¬ 3 ∣ 2*q := by
    split at hz <;> split at hw <;> omega
  have s0 : ∀ i, a i < 2*q → ¬ a i ∣ 2*q := by
    intro i hi hd
    have he := large_divisor hq (by omega : 2*q ≤ 2*q+3) (Or.inl le_rfl) odd.2.2.2.2
      (fun le => (small i le).1) hi hd
    exact sq ⟨i, by omega⟩
  have s1 := (candidate_survive (a := a) hq (by split at hz <;> omega : z ≤ 2*q+3)
    odd.1 odd.2.2.1 (fun i hi => ⟨(small i hi).1, (small i hi).2.1⟩)).2
  have s3 := (candidate_survive (a := a) hq (by split at hw <;> omega : w ≤ 2*q+3)
    odd.2.1 odd.2.2.2.1 (fun i hi => ⟨(small i hi).1, (small i hi).2.2⟩)).2
  by_cases hc : q % 3 = 1
  · rw [if_pos hc] at hz hw
    have prev : ∃ i, a i = w := by
      by_contra hn
      apply sz
      apply skip_next h (by omega) (by omega) s3 s1 _ hn
      intro t ht ht'
      refine ⟨0, ?_, ?_⟩ <;> rw [h.1] <;> omega
    have nxt : ∃ i, a i = 2*q :=
      skip_next h (by omega) (by omega) s1 s0 (by intros; omega) sz
    exact ⟨w, by omega, prev, by rw [show w+3 = 2*q by omega]; exact nxt⟩
  · rw [if_neg hc] at hz hw
    have prev : ∃ i, a i = 2*q := by
      by_contra hn
      exact sz (skip_next h (by omega) (by omega) s0 s1 (by intros; omega) hn)
    have nxt : ∃ i, a i = w := by
      apply skip_next h (by omega) (by omega) s1 s3 _ sz
      intro t ht ht'
      refine ⟨0, ?_, ?_⟩ <;> rw [h.1] <;> omega
    exact ⟨2*q, by omega, prev, by rw [← hw]; exact nxt⟩

-- A change on successive members has an endpoint where the two labels agree.
-- Each agreeing endpoint can account for at most two changes.
lemma switch_bound (C E T : Finset ℕ)
    (witness : ∀ q ∈ T, q ∈ C ∧ ∃ r ∈ C, q < r ∧
      (∀ t ∈ C, q < t → r ≤ t) ∧ (q ∈ E ∨ r ∈ E)) : T.card ≤ 2 * E.card := by
  have aux (q : ℕ) (hq : q ∈ T \ E) : ∃ r ∈ E, q < r ∧
      ∀ t ∈ C, q < t → r ≤ t := by
    obtain ⟨ht, he⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨_, r, _, hqr, hr, hh⟩ := witness q ht
    exact ⟨r, hh.resolve_left he, hqr, hr⟩
  choose! f hf using aux
  have inj : (T \ E).card ≤ E.card := by
    apply Finset.card_le_card_of_injOn f
    · exact fun q hq => (hf q hq).1
    intro q hq r hr he
    have cq := (witness q (Finset.mem_sdiff.mp hq).1).1
    have cr := (witness r (Finset.mem_sdiff.mp hr).1).1
    rcases lt_trichotomy q r with h | h | h
    · have := (hf q hq).2.2 r cr h
      have := (hf r hr).2.1
      omega
    · exact h
    · have := (hf r hr).2.2 q cq h
      have := (hf q hq).2.1
      omega
  have cover : T ⊆ (T \ E) ∪ E := by
    intro q hq
    by_cases he : q ∈ E
    · exact Finset.mem_union_right _ he
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hq, he⟩)
  have := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  omega

lemma collision_bound (C A B E : Finset ℕ) (L : ℕ)
    (incl : E ⊆ (A ∩ B) ∪ Finset.range L)
    (cov : C ⊆ (A ∪ B) ∪ Finset.range L) :
    C.card + E.card ≤ A.card + B.card + 2*L := by
  have hi := (Finset.card_le_card incl).trans (Finset.card_union_le _ _)
  have hc := (Finset.card_le_card cov).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at hi hc
  have := Finset.card_union_add_card_inter A B
  omega

lemma combine_bounds {c a b e t K₁ K₂ K₃ L : ℕ}
    (hA : 16*a ≤ 9*c + K₁) (hB : 16*b ≤ 9*c + K₂) (hT : c ≤ 3*t + K₃)
    (hc : c + e ≤ a + b + 2*L) (ht : t ≤ 2*e) :
    c ≤ 2*(K₁+K₂) + 4*K₃ + 48*L := by
  omega

lemma switch_logic {P Q R S : Prop} {i j : ℕ}
    (h₁ : i % 2 = 0 ↔ (P ↔ Q)) (h₂ : j % 2 = 0 ↔ (R ↔ S))
    (hd : i % 2 ≠ j % 2) : (P ↔ R) ∨ (Q ↔ S) := by
  by_contra hn
  have e : (P ↔ Q) ↔ (R ↔ S) := by
    clear h₁ h₂ hd
    tauto
  have := h₁.trans (e.trans h₂.symm)
  omega

lemma switch_agrees {a : ℕ → ℕ} (h : FollowsSieve a) {q r u v : ℕ}
    (hq : 3 < q) (hu : 3 < u) (hqr : q ≤ r) (huv : u ≤ v)
    (sq : ∀ i, a i < q → ¬ a i ∣ q) (sr : ∀ i, a i < r → ¬ a i ∣ r)
    (su : ∀ i, a i < u → ¬ a i ∣ u) (sv : ∀ i, a i < v → ¬ a i ∣ v)
    (flip : ((Finset.Ioc q r).filter (fun m => ∀ i, a i < m → ¬ a i ∣ m)).card % 2 ≠
      ((Finset.Ioc u v).filter (fun m => ∀ i, a i < m → ¬ a i ∣ m)).card % 2) :
    ((∃ i, a i = q) ↔ ∃ i, a i = u) ∨ ((∃ i, a i = r) ↔ ∃ i, a i = v) := by
  exact switch_logic (rank_sign h hq hqr sq sr) (rank_sign h hu huv su sv) flip

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a126700.main := by
  intro h1 h2 h3 h4
  obtain ⟨a, ha⟩ := sieve_exists
  refine ⟨a, ha, ?_⟩
  intro hfin
  obtain ⟨L, hL⟩ := hfin.bddAbove
  obtain ⟨K₁, hA⟩ := h2 a ha
  obtain ⟨K₂, hB⟩ := h3 a ha
  obtain ⟨K₃, hT⟩ := h4 a ha
  obtain ⟨N, hC⟩ := h1 a ha (2*(K₁+K₂) + 4*K₃ + 48*L)
  let z := fun q : ℕ => if q % 3 = 1 then 2*q-1 else 2*q+1
  let w := fun q : ℕ => if q % 3 = 1 then 2*q-3 else 2*q+3
  let C := (Finset.range N).filter fun q =>
    6 ≤ q ∧ (q % 3 = 1 ∨ q % 3 = 2) ∧
    ∀ i, 2 * a i ≤ q → ¬ a i ∣ 2*q ∧ ¬ a i ∣ z q ∧ ¬ a i ∣ w q
  let parity := fun x y : ℕ =>
    ((Finset.Ioc x y).filter (fun m => ∀ i, a i < m → ¬ a i ∣ m)).card % 2
  let T := C.filter fun q => ∃ r ∈ C, q < r ∧
    (∀ t ∈ C, q < t → r ≤ t) ∧ parity q r ≠ parity (z q) (z r)
  let A := C.filter fun q => ∃ i, a i = q
  let B := C.filter fun q => ∃ i, a i = z q
  let E := C.filter fun q => (∃ i, a i = q) ↔ ∃ i, a i = z q
  have spec (q : ℕ) (hc : q ∈ C) :
      6 ≤ q ∧ (q % 3 = 1 ∨ q % 3 = 2) ∧
      ∀ i, 2 * a i ≤ q → ¬ a i ∣ 2*q ∧ ¬ a i ∣ z q ∧ ¬ a i ∣ w q :=
    (Finset.mem_filter.mp hc).2
  -- Above L a double skip would produce a larger pair.
  have either_sel (q : ℕ) (hc : q ∈ C) (hl : L ≤ q) :
      (∃ i, a i = q) ∨ ∃ i, a i = z q := by
    by_contra! hne
    obtain ⟨hq, hmod, sm⟩ := spec q hc
    obtain ⟨p, hp, hs⟩ := candidate_pair ha hq hmod (z := z q) (w := w q) rfl rfl sm
      (by simpa using hne.1) (by simpa using hne.2)
    exact (hl.trans_lt hp).not_ge (hL (show p ∈ {p : ℕ | (∃ i, a i = p) ∧
      ∃ j, a j = p+3} from hs))
  have inc : E ⊆ (A ∩ B) ∪ Finset.range L := by
    intro q he
    obtain ⟨hc, iff⟩ := Finset.mem_filter.mp he
    rcases lt_or_ge q L with hl|hl
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr hl)
    have u := (either_sel q hc hl).elim id iff.mpr
    exact Finset.mem_union_left _ (Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨hc, u⟩, Finset.mem_filter.mpr ⟨hc, iff.mp u⟩⟩)
  have cov : C ⊆ (A ∪ B) ∪ Finset.range L := by
    intro q hc
    rcases lt_or_ge q L with hl|hl
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr hl)
    apply Finset.mem_union_left
    rcases either_sel q hc hl with hu|hv
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hc, hu⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hc, hv⟩)
  have surv (q : ℕ) (hc : q ∈ C) :
      (∀ i, a i < q → ¬ a i ∣ q) ∧ (∀ i, a i < z q → ¬ a i ∣ z q) := by
    obtain ⟨hq, hmod, sm⟩ := spec q hc
    apply candidate_survive hq
    · unfold z; split <;> omega
    · unfold z; split <;> omega
    · unfold z; split <;> omega
    · exact fun i hi => ⟨(sm i hi).1, (sm i hi).2.1⟩
  have ht : T.card ≤ 2 * E.card := by
    apply switch_bound C
    intro q hq
    obtain ⟨hc, r, hr, hqr, least, flip⟩ := Finset.mem_filter.mp hq
    refine ⟨hc, r, hr, hqr, least, ?_⟩
    have h6 := (spec q hc).1
    have hqz : 3 < z q := by unfold z; split <;> omega
    have hzr : z q ≤ z r := by unfold z; split <;> split <;> omega
    rcases switch_agrees ha (by omega) hqz hqr.le hzr
        (surv q hc).1 (surv r hr).1 (surv q hc).2 (surv r hr).2 flip with h|h
    · exact Or.inl (Finset.mem_filter.mpr ⟨hc, h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hr, h⟩)
  exact (not_le_of_gt hC) (combine_bounds (hA N) (hB N) (hT N)
    (collision_bound C A B E L inc cov) ht)

end OMA.R_oeis_a126700_R1
