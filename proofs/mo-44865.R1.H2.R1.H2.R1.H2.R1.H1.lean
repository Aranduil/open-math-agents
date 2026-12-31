import OMAReductions.R_mo_44865_R1_H2_R1_H2_R1_H2_R1

/-!
# When can one use the first divisor-count record instead of the last?

We count in blocks of 320 integers by cutting each divisor hyperbola
at 319. The other cutoff is then constant on the entire block.
The paired-count lemma adapts my proof for A263267.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/406630
-- Credit: @Wrosoly and @vavo
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a263267.R1.H2.R1.H4.R1.H2.R1.H1.lean
-/

namespace FirstPeak
open OMA.S_mo_44865

private def count (m : ℕ) : ℕ → ℕ :=
  Nat.rec 0 (fun k total => total + if m % (k+1) = 0 then 1 else 0)

private lemma count_le (m r : ℕ) : count m r ≤ r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    change count m r + (if m % (r+1) = 0 then 1 else 0) ≤ r+1
    split <;> omega

private lemma counted {m : ℕ} (hm : 0 < m) (r : ℕ) :
    (m.divisors.filter (fun d => d ≤ r)).card = count m r := by
  induction r with
  | zero =>
    have e : m.divisors.filter (fun d => d ≤ 0) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro d hd
      obtain ⟨hd,h⟩ := Finset.mem_filter.mp hd
      exact (Nat.not_le_of_lt (Nat.pos_of_mem_divisors hd)) h
    rw [e]
    rfl
  | succ r ih =>
    change _ = count m r + (if m % (r+1) = 0 then 1 else 0)
    by_cases h : m % (r+1) = 0
    · have mem : r+1 ∈ m.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.dvd_iff_mod_eq_zero.mpr h, hm.ne'⟩
      have e : m.divisors.filter (fun d => d ≤ r+1) =
          insert (r+1) (m.divisors.filter (fun d => d ≤ r)) := by
        ext d
        simp only [Finset.mem_filter,Finset.mem_insert]
        by_cases hd : d = r+1
        · subst d; simp [mem]
        · simp [hd,show d ≤ r+1 ↔ d ≤ r by omega]
      rw [e,Finset.card_insert_of_notMem (by simp),ih,if_pos h]
    · have e : m.divisors.filter (fun d => d ≤ r+1) =
          m.divisors.filter (fun d => d ≤ r) := by
        ext d
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hd,le⟩
          have ne : d ≠ r+1 := by
            rintro rfl
            exact h (Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_of_mem_divisors hd))
          exact ⟨hd, by omega⟩
        · rintro ⟨hd,le⟩
          exact ⟨hd, by omega⟩
      rw [e,ih,if_neg h,Nat.add_zero]

private lemma paired {m : ℕ} (hm : 0 < m) (r : ℕ) :
    m.divisors.card = count m r + count m (m/(r+1)) := by
  rw [← counted hm, ← counted hm]
  rw [← Finset.card_filter_add_card_filter_not (s := m.divisors) (fun d => d ≤ r)]
  apply congrArg (_ + ·)
  apply Finset.card_bij' (fun d _ => m/d) (fun d _ => m/d)
  · intro d hd
    obtain ⟨hd,gt⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd),hm.ne'⟩,
      Nat.div_le_div_left (by omega) (by omega)⟩
  · intro d hd
    obtain ⟨hd,le⟩ := Finset.mem_filter.mp hd
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd),hm.ne'⟩,?_⟩
    have lt : r+1 ≤ m/d := by
      rw [Nat.le_div_iff_mul_le (Nat.pos_of_mem_divisors hd),Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le (by omega)).mp le
    omega
  · intro d hd
    exact Nat.div_div_self (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1) hm.ne'
  · intro d hd
    exact Nat.div_div_self (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1) hm.ne'


private def B : ℕ := 1024
private def readAt (x i : ℕ) : ℕ := (x / B^i) % B

private def offset (s e : ℕ) := (e - s % e) % e
private def cover (e : ℕ) := e * (320/e+1)

-- In position i this progression marks the test e ∣ s+i.
private def line (s e : ℕ) := ((B^(cover e)-1)/(B^e-1))*B^(offset s e)
private def tally (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => tally s k + line s (k+1)

private def packet (b : ℕ) := tally (320*b) 319 + tally (320*b) b

private lemma read_add (x y i : ℕ)
    (h : ∀ j ≤ i, readAt x j + readAt y j < B) :
    readAt (x+y) i = readAt x i + readAt y i := by
  have eq : ∀ k ≤ i, (x+y)/B^k = x/B^k + y/B^k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro le
      have hk := h k (by omega)
      unfold readAt at hk
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        ← Nat.div_div_eq_div_mul, ih (by omega), Nat.add_div (by decide : 0 < B),
        if_neg (not_le.mpr hk), add_zero]
  unfold readAt
  rw [eq i le_rfl, Nat.add_mod_of_add_mod_lt (h i le_rfl)]

private lemma discard (x y i e : ℕ) (h : i < e) :
    readAt (x+y*B^e) i = readAt x i := by
  unfold readAt
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, ← pow_succ]
  have dvd : B^(i+1) ∣ y*B^e := dvd_mul_of_dvd_right (Nat.pow_dvd_pow B h) _
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd dvd, add_zero, Nat.mod_mod]

private lemma bit (t i : ℕ) : readAt (B^t) i = if i = t then 1 else 0 := by
  rcases lt_trichotomy i t with h | h | h
  · have w := discard 0 1 i t h
    simpa [ne_of_lt h, readAt] using w
  · subst t
    rw [readAt, Nat.div_self (Nat.pow_pos (by decide : 0 < B)), if_pos rfl]
    rfl
  · rw [readAt, Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < B) h),
      Nat.zero_mod, if_neg (ne_of_gt h)]

private lemma line_rel (s e : ℕ) :
    line s e + B^(offset s e + cover e) = B^(offset s e) + line s e * B^e := by
  have h := Nat.pow_sub_one_dvd_pow_sub_one B (show e ∣ cover e from dvd_mul_right _ _)
  let w := (B^(cover e)-1)/(B^e-1)
  have f : (B^e - 1) * w = B^(cover e) - 1 := Nat.mul_div_cancel' h
  have bp : 0 < B := by decide
  have g : w + B^(cover e) = 1 + B^e*w := by
    rw [Nat.sub_mul, one_mul] at f
    have := Nat.le_mul_of_pos_left w (Nat.pow_pos (n := e) bp)
    have : 0 < B^(cover e) := Nat.pow_pos bp
    omega
  change w * B^offset s e + _ = _ + w * B^offset s e * B^e
  rw [pow_add]
  calc
    _ = (w + B^(cover e))*B^offset s e := by ring
    _ = _ := by rw [g]; ring

private lemma offset_eq (s e i : ℕ) (he : 0 < e) (hi : i < e) :
    i = offset s e ↔ (s+i)%e = 0 := by
  unfold offset
  rw [Nat.add_mod, Nat.mod_eq_of_lt hi]
  have hm := Nat.mod_lt s he
  by_cases h : s % e = 0
  · simp [h, Nat.mod_eq_of_lt hi]
  rw [Nat.mod_eq_of_lt (show e - s % e < e by omega)]
  by_cases h' : s % e + i < e
  · rw [Nat.mod_eq_of_lt h']
    omega
  rw [Nat.mod_eq_sub_mod (by omega : e ≤ s % e + i),
    Nat.mod_eq_of_lt (show s % e + i - e < e by omega)]
  omega

private lemma line_bit (s e : ℕ) (he : 0 < e) (i : ℕ) (hi : i < 320) :
    readAt (line s e) i = if (s+i)%e = 0 then 1 else 0 := by
  have t : offset s e < e := Nat.mod_lt _ he
  have c : 320 < cover e := by
    rw [cover, Nat.mul_comm, ← Nat.div_lt_iff_lt_mul he]
    omega
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have eq := congrArg (fun w => readAt w i) (line_rel s e)
    have red : readAt (line s e + B^(offset s e + cover e)) i = readAt (line s e) i := by
      simpa only [one_mul] using discard (line s e) 1 i (offset s e + cover e) (by omega)
    change readAt _ i = readAt _ i at eq
    rw [red] at eq
    rw [eq]
    by_cases lt : i < e
    · simp only [discard _ _ _ _ lt, bit, offset_eq _ _ _ he lt]
    · have e' : i = e + (i-e) := by omega
      have shift : readAt (B^offset s e + line s e * B^e) i =
          readAt (line s e) (i-e) := by
        unfold readAt
        conv => lhs; rw [e', pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _
          (Nat.pow_pos (by decide : 0 < B)), Nat.div_eq_of_lt
          (Nat.pow_lt_pow_right (by decide : 1 < B) t), zero_add]
      rw [shift, ih (i-e) (by omega) (by omega), Nat.mod_eq_sub_mod (by omega : e ≤ s+i),
        Nat.add_sub_assoc (by omega)]

private lemma tally_ok (s k : ℕ) (hk : k ≤ 511) (i : ℕ) (hi : i < 320) :
    readAt (tally s k) i = count (s+i) k := by
  induction k generalizing i with
  | zero => simp [readAt, tally, count]
  | succ k ih =>
    rw [tally, read_add, ih (by omega) _ hi, line_bit _ _ (by omega) _ hi]
    · rfl
    · intro j hj
      rw [ih (by omega) j (by omega), line_bit _ _ (by omega) j (by omega), B]
      have := count_le (s+j) k
      split <;> omega

private lemma unpack (b : ℕ) (hb : b ≤ 511) (i : ℕ) (hi : i < 320) (hp : 0 < 320*b+i) :
    readAt (packet b) i = d (320*b+i) := by
  unfold d
  have q : (320*b+i)/(319+1) = b := by omega
  rw [packet, read_add, tally_ok _ _ (by decide) i hi, tally_ok _ _ hb i hi, paired hp 319, q]
  intro j hj
  rw [tally_ok _ _ (by decide) j (by omega), tally_ok _ _ hb j (by omega), B]
  have := count_le (320*b+j) 319
  have := count_le (320*b+j) b
  omega

-- Each block takes an incoming record (first index and count), checks
-- every strict deficit and verifies the outgoing record for the next block.
private def check : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, a, u, A, U => Nat.beq a A && Nat.beq u U
  | k+1, n, w, a, u, A, U =>
    let v := w%B
    if u < v ∧ n ≠ 0 then check k (n+1) (w/B) n v A U
    else (Nat.beq n 0 || Nat.beq v u || Nat.ble (n^v+1) (a^u)) &&
      check k (n+1) (w/B) a u A U

private def stateAt (b : ℕ) : ℕ × ℕ :=
  if b < 1 then (0, 0) else
  if b < 2 then (240, 20) else
  if b < 3 then (360, 24) else
  if b < 4 then (840, 32) else
  if b < 6 then (1260, 36) else
  if b < 8 then (1680, 40) else
  if b < 16 then (2520, 48) else
  if b < 24 then (5040, 60) else
  if b < 32 then (7560, 64) else
  if b < 48 then (10080, 72) else
  if b < 64 then (15120, 80) else
  if b < 79 then (20160, 84) else
  if b < 87 then (25200, 90) else
  if b < 142 then (27720, 96) else
  if b < 158 then (45360, 100) else
  if b < 174 then (50400, 108) else
  if b < 260 then (55440, 120) else
  (83160, 128)

private def block (b : ℕ) : Bool :=
  check 320 (320*b) (packet b) (stateAt b).1 (stateAt b).2
    (stateAt (b+1)).1 (stateAt (b+1)).2


private structure Good (k a u : ℕ) : Prop where
  top : (u = 0 ∧ a = 0) ∨ (0 < a ∧ a < k ∧ d a = u)
  bound : ∀ j, 0 < j → j < k → d j ≤ u ∧ (d j = u → a ≤ j)
  win : ∀ i n, 0 < i → i < n → n < k →
    (∀ j, 0 < j → j < n → d j ≤ d i) → d n < d i → n^d n < i^d i

private theorem advance {n a u : ℕ} (g : Good n a u) (hp : 0 < n) (lt : u < d n) :
    Good (n+1) n (d n) := by
  refine ⟨Or.inr ⟨hp, by omega, rfl⟩, ?_, ?_⟩
  · intro j hj le
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ le) with h | h
    · subst j
      exact ⟨le_rfl, fun _ => le_rfl⟩
    have := (g.bound j hj h).1
    omega
  · intro i m hi hm le peak defic
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ le) with h | h
    · subst m
      have := (g.bound i hi hm).1
      omega
    exact g.win i m hi hm h peak defic

private theorem keep {n a u : ℕ} (g : Good n a u)
    (checkN : 0 < n → d n ≤ u ∧ (d n < u → n^d n < a^u)) :
    Good (n+1) a u := by
  refine ⟨?_, ?_, ?_⟩
  · rcases g.top with h | ⟨p,lt,e⟩
    · exact Or.inl h
    exact Or.inr ⟨p, by omega, e⟩
  · intro j hj le
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ le) with h | h
    · subst j
      exact ⟨(checkN hj).1, fun _ => by rcases g.top with h | h <;> omega⟩
    exact g.bound j hj h
  · intro i m hi hm le peak defic
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ le) with h | h
    · subst m
      obtain ⟨up, early⟩ := g.bound i hi hm
      have eq : d i = u := by
        rcases g.top with h | ⟨pa,lt,e⟩
        · omega
        have := peak a pa lt
        omega
      rw [eq] at defic ⊢
      exact lt_of_lt_of_le ((checkN (by omega)).2 defic)
        (Nat.pow_le_pow_left (early eq) u)
    exact g.win i m hi hm h peak defic

private theorem check_sound {k n w a u A U : ℕ}
    (g : Good n a u)
    (read : ∀ i, i < k → 0 < n+i → readAt w i = d (n+i))
    (ok : check k n w a u A U = true) : Good (n+k) A U := by
  induction k generalizing n w a u with
  | zero =>
    rw [check, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact g
  | succ k ih =>
    have rest : ∀ i, i < k → 0 < n+1+i → readAt (w/B) i = d (n+1+i) := by
      intro i hi hp
      have eq : n + 1 + i = n + (i+1) := by omega
      rw [eq] at hp ⊢
      have h := read (i+1) (by omega) hp
      simpa only [readAt, pow_succ', Nat.div_div_eq_div_mul] using h
    have cur : 0 < n → w%B = d n := by
      intro h
      simpa [readAt] using read 0 (by omega) (by omega)
    rw [check] at ok
    rw [show n + (k+1) = n+1+k by omega]
    by_cases h : u < w%B ∧ n ≠ 0
    · rw [if_pos h] at ok
      refine ih ?_ rest ok
      rw [cur (by omega)]
      exact advance g (by omega) (by rw [← cur (by omega)]; exact h.1)
    · rw [if_neg h, Bool.and_eq_true] at ok
      refine ih (keep g ?_) rest ok.2
      intro hn
      have eq := cur hn
      refine ⟨by omega, ?_⟩
      intro hlt
      have cond := ok.1
      rw [Bool.or_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq, Nat.ble_eq, eq] at cond
      omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem checked (b : ℕ) (hb : b < 315) : block b = true := by
  have part : ∀ t : ℕ, t < 7 → ∀ j : Fin 45, block (45*t + j.val) = true := by
    intro t ht
    interval_cases t <;> decide +kernel
  have h := part (b / 45) (by omega) ⟨b % 45, by omega⟩
  change block (45*(b/45)+b%45) = true at h
  rw [Nat.div_add_mod] at h
  exact h

private lemma verified : Good 100800 83160 128 := by
  have h : ∀ b : ℕ, b ≤ 315 → Good (320*b) (stateAt b).1 (stateAt b).2 := by
    intro b
    induction b with
    | zero =>
      intro _
      exact ⟨Or.inl ⟨rfl,rfl⟩, fun _ _ h => by omega, fun _ _ _ _ h => by omega⟩
    | succ b ih =>
      intro hb
      rw [Nat.mul_succ]
      exact check_sound (ih (by omega)) (unpack b (by omega)) (checked b hb)
  exact h 315 le_rfl

private lemma atPeak : d 83160 = 128 := by
  rcases verified.top with h | h
  · omega
  exact h.2.2

/-- Any maximizer works here, even when the deficit is only one. -/
theorem firstRecord (a n : ℕ) (small : a < 83160) (ha : 0 < a) (han : a < n)
    (peak : ∀ j, 0 < j → j < n → d j ≤ d a) (gap : d n < d a) :
    n^d n < a^d a := by
  have hn : n < 100800 := by
    by_contra! h
    have ha' := verified.bound a ha (by omega)
    have big := peak 83160 (by decide) (by omega)
    rw [atPeak] at big
    have := ha'.2 (Nat.le_antisymm ha'.1 big)
    omega
  exact verified.win a n ha han hn peak gap

set_option maxRecDepth 8192 in
private lemma atNext : d 100800 = 126 := by
  change d (320*315+0) = 126
  rw [← unpack 315 (by decide) 0 (by decide) (by decide)]
  decide +kernel

/- Sharpness for the stronger formulation. The first maximizer fails
at this n, and 98280 is a later maximizer. -/
set_option maxRecDepth 8192 in
theorem boundary :
    (∀ j, 0 < j → j < 100800 → d j ≤ d 83160) ∧
    d 100800 + 2 = d 83160 ∧
    83160^d 83160 < 100800^d 100800 ∧ d 98280 = d 83160 := by
  rw [atPeak, atNext]
  refine ⟨fun j hj h => (verified.bound j hj h).1, rfl, ?_, ?_⟩
  · decide +kernel
  · change d (320*307+40) = 128
    rw [← unpack 307 (by decide) 40 (by decide) (by decide)]
    decide +kernel

set_option maxRecDepth 8192 in
private lemma nextHigh : d 110880 = 144 := by
  change d (320*346+160) = 144
  rw [← unpack 346 (by decide) 160 (by decide) (by decide)]
  decide +kernel

/-- Retaining the latest maximizer passes the obstruction. -/
theorem lastRecord (a n : ℕ) (small : a < 100800) (ha : 0 < a) (han : a < n)
    (peak : ∀ j, 0 < j → j < n → d j ≤ d a)
    (last : ∀ j, 0 < j → j < n → d j = d a → j ≤ a)
    (gap : d n + 2 ≤ d a) : n^d n < a^d a := by
  by_cases h : n < 100800
  · exact verified.win a n ha han h peak (by omega)
  have upper := (verified.bound a ha small).1
  have e : d a = 128 := by
    have p := peak 83160 (by decide) (by omega)
    rw [atPeak] at p
    omega
  have hn : n ≤ 110880 := by
    by_contra! lt
    have p := peak 110880 (by decide) lt
    rw [nextHigh] at p
    omega
  have lb : 98280 ≤ a := last 98280 (by decide) (by omega) (by
    rw [boundary.2.2.2, atPeak, e])
  rw [e]
  calc
    _ ≤ 110880^d n := Nat.pow_le_pow_left hn _
    _ ≤ 110880^126 := Nat.pow_le_pow_right (by decide) (by omega)
    _ < 98280^128 := by decide +kernel
    _ ≤ _ := Nat.pow_le_pow_left lb _

end FirstPeak

theorem OMA.solution : OMA.R_mo_44865_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a n _ small ha han peak last gap
  exact FirstPeak.lastRecord a n (by omega) ha han peak last gap
