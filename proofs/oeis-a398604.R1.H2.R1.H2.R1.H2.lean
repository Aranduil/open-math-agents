import OMAReductions.R_oeis_a398604_R1_H2_R1_H2_R1

-- Credit: @Aranduil
-- Source: https://oeis.org/A398604
-- Source: https://oeis.org/A093365/a093365.cpp.txt
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/418222
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a398604.R1.H2.R1.H2.R1.lean

/-!
Classify length 38 one-hit windows through an axis square divisible by 23² or 31².
If f is this prime, the f²-congruence fixes the hit index j, in an interval of
width 8 or 24. For each t, use one bit per (q,j) and intersect periodic masks.
For a surviving q we certify the two distances from the square to the nearest
impossible terms, bounding the entire possible j-interval at once.

Credit: @Aranduil
Source: https://github.com/lefttosolve2/open-math-agents/pull/418222
The bit-mask proof is adapted from my proof for lengths 22–37. The one-hit window
is due to @i-qedaudit, the inert-prime sieve to notes of @wzwzwz9394 and the
length 38 reduction to @sunidhiashtekar and @thatoneguy006. The original source is
Hugo Pfoertner's A398604 conjecture and the related A093365 data and code.
-/

namespace SquareWindow

structure Peak (t q j : ℕ) : Prop where
  qt : 1 ≤ q
  qm : q ≤ 76973
  jlt : j < 38
  cop : t.Coprime (17556*q)
  low : 37*(17556*q) ≤ t*t+j*(17556*q)
  high : t*t+j*(17556*q) ≤ 50000000000
  nq23 : ¬23 ∣ q
  nq31 : ¬31 ∣ q
  h23 : ∃ a : ℕ, 15 ≤ a ∧ a < 23 ∧ a*(17556*q) ≡ t*t + j*(17556*q) [MOD 529]
  h31 : ∃ b : ℕ, 7 ≤ b ∧ b < 31 ∧ b*(17556*q) ≡ t*t + j*(17556*q) [MOD 961]
  filters : ∀ r : ℕ, r.Prime → r%4 = 3 → 43 ≤ r → r < 1223 → ∀ i < 38,
    r ∣ t*t + j*(17556*q) - i*(17556*q) → r*r ∣ t*t + j*(17556*q) - i*(17556*q)

theorem index_eq {t p q i j : ℕ} (ht : p ∣ t) (h : p.Coprime (17556*q))
    (hi : i < p^2) (hj : j < p^2)
    (e : i*(17556*q) ≡ t*t + j*(17556*q) [MOD p^2]) : i = j := by
  have z : t*t ≡ 0 [MOD p^2] := by
    exact (Nat.mod_eq_zero_of_dvd (show p^2 ∣ t*t by rw [← pow_two]; exact pow_dvd_pow_of_dvd ht 2)).trans
      (Nat.zero_mod _).symm
  have m := e.trans (z.add_right (j*(17556*q)))
  rw [zero_add] at m
  exact (Nat.ModEq.cancel_right_of_coprime (h.pow_left 2) m).eq_of_lt_of_lt hi hj

theorem range23 {t q j : ℕ} (h : Peak t q j) (hf : 23 ∣ t) : 15 ≤ j ∧ j < 23 := by
  have c := (show Nat.Prime 23 by decide).coprime_iff_not_dvd.mpr h.nq23
  obtain ⟨i,hl,hr,e⟩ := h.h23
  have hj := h.jlt
  have eq := index_eq hf ((show Nat.Coprime 23 17556 by decide).mul_right c)
    (i := i) (j := j) (by omega) (by omega) e
  omega

theorem range31 {t q j : ℕ} (h : Peak t q j) (hf : 31 ∣ t) : 7 ≤ j ∧ j < 31 := by
  have c := (show Nat.Prime 31 by decide).coprime_iff_not_dvd.mpr h.nq31
  obtain ⟨i,hl,hr,e⟩ := h.h31
  have hj := h.jlt
  have eq := index_eq hf ((show Nat.Coprime 31 17556 by decide).mul_right c)
    (i := i) (j := j) (by omega) (by omega) e
  omega

theorem window {t q j p : ℕ} (hp : p.Prime) (hm : p%4 = 3)
    (hs : p = 23 ∨ p = 31 ∨ 43 ≤ p) (hu : p < 1223)
    (hd : ¬ p ∣ 17556*q) (r : Peak t q j) :
    ∃ i < p, 38 ≤ p+i ∧
      (if i < 38 then t*t+j*(17556*q) ≡ i*(17556*q) [MOD p*p]
        else t*t+j*(17556*q) ≡ i*(17556*q) [MOD p]) := by
  rcases hs with rfl | rfl | hs
  · obtain ⟨i,hl,hr,e⟩ := r.h23
    exact ⟨i,hr,by omega, by rw [if_pos (by omega)]; exact e.symm⟩
  · obtain ⟨i,hl,hr,e⟩ := r.h31
    exact ⟨i,hr,by omega, by rw [if_pos (by omega)]; exact e.symm⟩
  let : Fact p.Prime := ⟨hp⟩
  let d := 17556*q
  let L := t*t+j*d
  have hd' : ¬ p ∣ d := hd
  have hz : (d : ZMod p) ≠ 0 := by simpa [ZMod.natCast_eq_zero_iff]
  let i := ((L : ZMod p) / d).val
  have hi : i < p := ZMod.val_lt _
  have modp : L ≡ i*d [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, show (i : ZMod p) = (L : ZMod p)/d from
      ZMod.natCast_zmod_val _]
    field_simp
  refine ⟨i,hi,by omega,?_⟩
  by_cases h : i < 38
  · have bound : i*d ≤ L := (Nat.mul_le_mul_right d (show i ≤ 37 by omega)).trans r.low
    have d1 := (Nat.modEq_iff_dvd' bound).mp modp.symm
    have d2 := r.filters p hp hm hs hu i h d1
    rw [if_pos h]
    exact ((Nat.modEq_iff_dvd' bound).mpr d2).symm
  · rw [if_neg h]
    exact modp

def spanBits (lo hi : ℕ) := ((1 <<< (hi-lo)) - 1 : ℕ) <<< lo

theorem spanBits_ok {lo hi j : ℕ} (hl : lo ≤ j) (hh : j < hi) :
    (spanBits lo hi).testBit j = true := by
  rw [spanBits, Nat.testBit_shiftLeft, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  simp [hl, show j-lo < hi-lo by omega]

/-- Repeat the block of length w, 2^h times. -/
def tiles (w b : ℕ) : ℕ → ℕ
  | 0 => b
  | h+1 => let r := tiles w b h; Nat.lor r (Nat.shiftLeft r (Nat.mul w (Nat.shiftLeft 1 h)))

theorem tile_bit {w b h i j : ℕ} (hx : b.testBit i = true) (hj : j < 2^h) :
    (tiles w b h).testBit (w*j+i) = true := by
  induction h generalizing j with
  | zero =>
    have : j = 0 := by simp at hj; omega
    simpa [tiles,this]
  | succ h ih =>
    rw [pow_succ] at hj
    change (tiles w b h ||| (tiles w b h <<< (w*(1<<<h)))).testBit _ = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    by_cases h' : j < 2^h
    · exact Or.inl (ih h')
    right
    rw [Nat.testBit_shiftLeft, Nat.shiftLeft_eq, one_mul]
    have eq : w*j+i = w*2^h + (w*(j-2^h)+i) := by
      rw [← add_assoc, ← mul_add, Nat.add_sub_of_le (by omega)]
    rw [eq]
    simp [ih (show j-2^h < 2^h by omega)]

theorem tile_hit {n q m b h j : ℕ} (hm : 0 < m) (hq : q < m*2^h)
    (hit : b.testBit (n*(q%m)+j) = true) :
    (tiles (n*m) b h).testBit (n*q+j) = true := by
  have ht : q/m < 2^h := (Nat.div_lt_iff_lt_mul hm).mpr (by rwa [mul_comm])
  have e := tile_bit (w := n*m) hit ht
  rwa [mul_assoc, ← add_assoc, ← mul_add, Nat.div_add_mod] at e

abbrev Rows := List (ℕ × ℕ)

def scatter (n m x : ℕ) (rs : Rows) : ℕ :=
  rs.foldl (fun b r => Nat.lor b (Nat.shiftLeft r.2 (Nat.mul n (Nat.mod (Nat.mul x r.1) m)))) 0

abbrev validRows (n ℓ p m lo : ℕ) (rs : Rows) : Prop :=
  rs.length = 2*p ∧ ∀ a : Fin (2*p), 0 < a.val → a.val ≠ p →
    let z := rs.getD a.val (0,0)
    ((17556 * (a.val+m-p)) * z.1) % m = 1 ∧ z.2 = spanBits (lo-a.val-ℓ) (min n (2*p-a.val-ℓ))

theorem scatter_has {n m x j : ℕ} {rs : Rows} {z : ℕ × ℕ}
    (mem : z ∈ rs) (hit : z.2.testBit j = true) :
    (scatter n m x rs).testBit (n*(x*z.1%m)+j) = true := by
  let add := fun (b : ℕ) (r : ℕ × ℕ) => b ||| (r.2 <<< (n*(x*r.1%m)))
  obtain ⟨front,back,rfl⟩ := List.append_of_mem mem
  change ((front ++ z :: back).foldl add 0).testBit _ = true
  rw [List.foldl_append, List.foldl_cons]
  have key (b : ℕ) (h : b.testBit (n*(x*z.1%m)+j) = true) :
      (back.foldl add b).testBit (n*(x*z.1%m)+j) = true := by
    clear mem front
    induction back generalizing b with
    | nil => exact h
    | cons a t ih => exact ih _ (by simp [add,Nat.testBit_or,h])
  apply key
  simp [add,Nat.testBit_or,Nat.testBit_shiftLeft,hit]

theorem hits_scatter {p m n i j x q lo ℓ : ℕ} {rs : Rows}
    (v : validRows n ℓ p m lo rs) (_hp : 0 < p) (hmp : p ≤ m)
    (hi : i < p) (hj : j < p+i) (hle : ℓ ≤ j) (hjn : j-ℓ < n) (hne : j ≠ i) (hl : lo ≤ p+i)
    (hc : x + j*(17556*q) ≡ i*(17556*q) [MOD m]) :
    (scatter n m x rs).testBit (n*(q%m)+(j-ℓ)) = true := by
  let a := p+i-j
  let z := rs.getD a (0,0)
  have ha : a < 2*p := by dsimp [a]; omega
  obtain ⟨inv,slot⟩ : (17556*(a+m-p)*z.1)%m = 1 ∧ z.2 = spanBits (lo-a-ℓ) (min n (2*p-a-ℓ)) :=
    v.2 ⟨a,ha⟩ (by dsimp [a]; omega) (by change a ≠ p; dsimp [a]; omega)
  have hmem : z ∈ rs := by
    have le : a < rs.length := v.1.symm ▸ ha
    rw [show z = rs[a] from List.getD_eq_getElem rs _ le]
    exact List.getElem_mem _
  have hx : z.2.testBit (j-ℓ) = true := by
    rw [slot]
    apply spanBits_ok <;> dsimp [a] <;> omega
  have inv' : ((17556 : ZMod m)*(a+(m:ZMod m)-p))*z.1 = 1 := by
    have cast : (((17556*(a+m-p)*z.1:ℕ) : ZMod m)) = 1 := by
      rw [← ZMod.natCast_mod, inv, Nat.cast_one]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_add] at cast
    norm_num at cast ⊢
    exact cast
  have ae : (a : ZMod m) + j = p + (i : ZMod m) := by
    rw [← Nat.cast_add, ← Nat.cast_add, show a+j=p+i by dsimp [a]; omega]
  have eq : x*z.1 ≡ q [MOD m] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul]
    rw [← ZMod.natCast_eq_natCast_iff] at hc
    push_cast at hc
    have ex : (x : ZMod m) = (17556*(a+(m:ZMod m)-p))*q := by
      rw [ZMod.natCast_self, add_zero, show (a : ZMod m) - p = i - (j : ZMod m) by
        linear_combination ae]
      linear_combination hc
    rw [ex,mul_right_comm,inv',one_mul]
  change x*z.1%m = q%m at eq
  rw [← eq]
  exact scatter_has hmem hx

structure Sieve where
  p : ℕ
  height : ℕ
  depth : ℕ
  primeRows : Rows
  squareRows : Rows

abbrev Sieve.Valid (s : Sieve) (n ℓ : ℕ) : Prop :=
  s.p.Prime ∧ s.p % 4 = 3 ∧ ¬ s.p ∣ 17556 ∧
  (s.p = 23 ∨ s.p = 31 ∨ 43 ≤ s.p) ∧ s.p < 1223 ∧
  76973 < s.p*2^s.height ∧ 76973 < s.p*s.p*2^s.depth ∧
  (s.p ≤ 38 ∨ validRows n ℓ s.p s.p (38+s.p) s.primeRows) ∧
  validRows n ℓ s.p (s.p*s.p) 38 s.squareRows

def Sieve.bits (s : Sieve) (n x : ℕ) : ℕ :=
  let p := s.p
  if x % p = 0 then spanBits 0 (n*76974) else
  let noHit := if p ≤ 38 then 0 else
    tiles (n*p) (spanBits 0 n ||| scatter n p x s.primeRows) s.height
  let hit := tiles (n*(p*p)) (scatter n (p*p) x s.squareRows) s.depth
  noHit ||| hit

theorem upper {q n k : ℕ} (hq : q ≤ 76973) (hk : k < n) : n*q+k < n*76974 := by
  rw [show 76974 = 76973+1 by rfl, mul_add, mul_one]
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ hq) hk

theorem marked {n ℓ t q j : ℕ} (r : Peak t q j) (hl : ℓ ≤ j) (hj : j-ℓ < n)
    (s : Sieve) (hs : s.Valid n ℓ) :
    (s.bits n (t*t)).testBit (n*q+(j-ℓ)) = true := by
  obtain ⟨hp,hm,hk,hs,hu,wd,wd',v,v'⟩ := hs
  have p := hp.pos
  have hq := r.qm
  have ji := r.jlt
  dsimp only [Sieve.bits]
  by_cases z : t*t % s.p = 0
  · rw [if_pos z]
    exact spanBits_ok (Nat.zero_le _) (upper hq hj)
  rw [if_neg z,Nat.testBit_or,Bool.or_eq_true]
  by_cases hd : s.p ∣ 17556*q
  · have hq' := (hp.dvd_mul.mp hd).resolve_left hk
    have hn : ¬s.p ≤ 38 := by
      rcases hs with h | h | h
      · rw [h] at hq'; exact (r.nq23 hq').elim
      · rw [h] at hq'; exact (r.nq31 hq').elim
      omega
    left
    rw [if_neg hn]
    apply tile_hit p (hq.trans_lt wd)
    simp [Nat.testBit_or, Nat.mod_eq_zero_of_dvd hq', spanBits_ok (Nat.zero_le _) hj]
  obtain ⟨i,hi,lo,w⟩ := window hp hm hs hu hd r
  by_cases h : i < 38
  · rw [if_pos h] at w
    have e : j ≠ i := by
      rintro rfl
      have eq := Nat.ModEq.of_dvd (dvd_mul_right s.p s.p) w
      exact z (Nat.mod_eq_zero_of_dvd (by simpa using eq))
    right
    apply tile_hit (Nat.mul_pos p p) (hq.trans_lt wd')
    exact hits_scatter v' p (Nat.le_mul_of_pos_right _ p) hi (by omega) hl hj e lo w
  · rw [if_neg h] at w
    left
    rw [if_neg (by omega)]
    apply tile_hit p (hq.trans_lt wd)
    rw [Nat.testBit_or,Bool.or_eq_true]
    right
    exact hits_scatter (v.resolve_left (by omega)) p le_rfl hi (by omega) hl hj (by omega)
      (by omega) w

end SquareWindow

namespace SquareWindow

abbrev Allowed (t q lo hi : ℕ) :=
  (t = 99107 ∧ q = 29973 ∧ 21 ≤ lo ∧ hi ≤ 22) ∨
  (t = 124589 ∧ q = 10804 ∧ 19 ≤ lo ∧ hi ≤ 19) ∨
  (t = 161851 ∧ q = 33183 ∧ 15 ≤ lo ∧ hi ≤ 15) ∨
  (t = 170407 ∧ q = 1091 ∧ 16 ≤ lo ∧ hi ≤ 16) ∨
  (t = 174809 ∧ q = 20422 ∧ 10 ≤ lo ∧ hi ≤ 11)

theorem inner {t q lo hi j : ℕ} (h : Allowed t q lo hi) (l : lo ≤ j) (u : j ≤ hi) :
    Allowed t q j j := by
  rcases h with ⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩
  · exact .inl ⟨a,b,c.trans l,u.trans d⟩
  · exact .inr (.inl ⟨a,b,c.trans l,u.trans d⟩)
  · exact .inr (.inr (.inl ⟨a,b,c.trans l,u.trans d⟩))
  · exact .inr (.inr (.inr (.inl ⟨a,b,c.trans l,u.trans d⟩)))
  · exact .inr (.inr (.inr (.inr ⟨a,b,c.trans l,u.trans d⟩)))

/-- For primes in the filter, testing against the primorial through 31 suffices. -/
abbrev obstruct (m r : ℕ) : Prop :=
  r%4 = 3 ∧ 43 ≤ r ∧ r < 1223 ∧ Nat.gcd r 200560490130 = 1 ∧ r ∣ m ∧ ¬r*r ∣ m

theorem smallPrime {r : ℕ} (hl : 43 ≤ r) (hu : r < 1223)
    (hc : Nat.gcd r 200560490130 = 1) : r.Prime := by
  by_contra hn
  have sq := Nat.minFac_sq_le_self (by omega : 0 < r) hn
  have bound : r.minFac < 35 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have tab : ∀ p : Fin 35, p.val.Prime → p.val ∣ 200560490130 := by decide +kernel
  have hp := Nat.minFac_prime (by omega : r ≠ 1)
  have dvd := Nat.dvd_gcd (Nat.minFac_dvd r) (tab ⟨_,bound⟩ hp)
  rw [hc,Nat.dvd_one] at dvd
  exact hp.ne_one dvd

theorem clear {t q j : ℕ} (h : Peak t q j) {p i : ℕ} (hi : i < 38)
    (ho : obstruct (t*t+j*(17556*q)-i*(17556*q)) p) : False := by
  obtain ⟨hm,hl,hu,hc,d,nd⟩ := ho
  exact nd (h.filters p (smallPrime hl hu hc) hm hl hu i hi d)

/-- Distances a and b to obstructions give the whole possible index interval. -/
abbrev tailCheck (t q a b p r : ℕ) : Prop :=
  (a+b ≤ 38 ∨ Allowed t q (max (38-b) (if 23 ∣ t then 15 else 0)) (a-1)) ∧
  (a = 38 ∨ 50000000000 < t*t + a*(17556*q) ∨ obstruct (t*t + a*(17556*q)) p) ∧
  (b = 38 ∨ t*t < b*(17556*q) ∨ obstruct (t*t - b*(17556*q)) r)

theorem tail_restrict {t q j a b p r : ℕ} (h : Peak t q j)
    (u : tailCheck t q a b p r) : Allowed t q j j := by
  obtain ⟨hab,hp,hr⟩ := u
  have hj := h.jlt
  have ha : j < a := by
    by_contra! e
    have eq : t*t + j*(17556*q) = t*t + a*(17556*q) + (j-a)*(17556*q) := by
      rw [add_assoc, ← add_mul, Nat.add_sub_of_le e]
    apply clear h (p := p) (i := j-a) (by omega)
    rw [eq,Nat.add_sub_cancel]
    have := h.high
    exact (hp.resolve_left (by omega)).resolve_left (by omega)
  have hb : 38 ≤ b+j := by
    by_contra! e
    have bound := (Nat.mul_le_mul_right (17556*q) (show b+j ≤ 37 by omega)).trans h.low
    rw [add_mul] at bound
    have eq : t*t + j*(17556*q) - (b+j)*(17556*q) = t*t - b*(17556*q) := by
      rw [add_mul]
      omega
    apply clear h (p := r) e
    rw [eq]
    exact (hr.resolve_left (by omega)).resolve_left (by omega)
  apply inner (hab.resolve_left (by omega)) _ (by omega)
  apply max_le (by omega)
  split
  · exact (range23 h ‹_›).1
  omega

def unionBits {α : Type} (f : α → ℕ) (l : List α) : ℕ :=
  l.foldr (fun a b => f a ||| b) 0

theorem unionBits_iff {α : Type} {f : α → ℕ} {l : List α} {i : ℕ} :
    (unionBits f l).testBit i = true ↔ ∃ z ∈ l, (f z).testBit i = true := by
  induction l with
  | nil => simp [unionBits]
  | cons a t ih =>
    change (f a ||| unionBits f t).testBit _ = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,ih]
    simp

/-- Each row contains t followed by the few candidate q and their two witnesses. -/
abbrev Tail := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Entry := ℕ × List Tail

def Tail.ok (t : ℕ) (r : Tail) :=
  decide (¬ t.Coprime (17556*r.1) ∨ tailCheck t r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2)

def Tail.block (n : ℕ) (r : Tail) := (spanBits 0 n) <<< (n*r.1)

theorem block_iff {n q j : ℕ} (hj : j < n) (r : Tail)
    (hit : (Tail.block n r).testBit (n*q+j) = true) : r.1 = q := by
  rw [Tail.block, Nat.testBit_shiftLeft, spanBits, Nat.testBit_shiftLeft] at hit
  simp [Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one] at hit
  apply le_antisymm
  · by_contra! h
    have e := Nat.mul_le_mul_left n (show q+1 ≤ r.1 from h)
    rw [Nat.mul_add, mul_one] at e
    omega
  · by_contra! h
    have e := Nat.mul_le_mul_left n (show r.1+1 ≤ q from h)
    rw [Nat.mul_add, mul_one] at e
    omega

def nonzeroQ (n p : ℕ) := tiles (n*p) (spanBits n (n*p)) 12

theorem nonzeroQ_bit {n p q j : ℕ} (hj : j < n) (hq : q ≤ 76973) (hp : 23 ≤ p)
    (hd : ¬ p ∣ q) : (nonzeroQ n p).testBit (n*q+j) = true := by
  have pos : 0 < p := by omega
  apply tile_hit pos (by omega)
  apply spanBits_ok
  · have nz : 0 < q%p := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hd)
    exact (Nat.le_mul_of_pos_right _ nz).trans (Nat.le_add_right _ _)
  · have := Nat.mul_le_mul_left n (show q%p+1 ≤ p from Nat.mod_lt q pos)
    rw [mul_add,mul_one] at this
    omega

def screen (n x : ℕ) (s : List Sieve) :=
  s.foldl (fun b p => b &&& p.bits n x)
    (spanBits n (n*76974) &&& nonzeroQ n 23 &&& nonzeroQ n 31)

def checkEntry (n f : ℕ) (s : List Sieve) (entry : Entry) : Bool :=
  let b := screen n (entry.1*entry.1) s
  (entry.1 == f*(entry.1/f)) &&
    (b &&& unionBits (Tail.block n) entry.2 == b) && entry.2.all (Tail.ok entry.1)

theorem screen_bit {n ℓ t q j : ℕ} (h : Peak t q j) (hl : ℓ ≤ j) (hj : j-ℓ < n)
    (s : List Sieve) (v : ∀ p ∈ s, p.Valid n ℓ) :
    (screen n (t*t) s).testBit (n*q+(j-ℓ)) = true := by
  have aux (b : ℕ) (hit : b.testBit (n*q+(j-ℓ)) = true) :
      (s.foldl (fun b p => b &&& p.bits n (t*t)) b).testBit (n*q+(j-ℓ)) = true := by
    induction s generalizing b with
    | nil => exact hit
    | cons a l ih =>
      apply ih (fun p hp => v p (List.mem_cons_of_mem _ hp))
      rw [Nat.testBit_and, hit, marked h hl hj a (v a (by simp))]
      rfl
  apply aux
  simp only [Nat.testBit_and,Bool.and_eq_true]
  exact ⟨⟨spanBits_ok ((Nat.le_mul_of_pos_right _ h.qt).trans (Nat.le_add_right _ _)) (upper h.qm hj),
    nonzeroQ_bit hj h.qm le_rfl h.nq23⟩,nonzeroQ_bit hj h.qm (by decide) h.nq31⟩

theorem checkEntry_ok {n ℓ f t q j : ℕ} (h : Peak t q j) (hl : ℓ ≤ j) (hj : j-ℓ < n)
    (s : List Sieve) (v : ∀ p ∈ s, p.Valid n ℓ) (ls : List Tail)
    (ok : checkEntry n f s (t,ls) = true) : Allowed t q j j := by
  have ht := screen_bit h hl hj s v
  simp only [checkEntry,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  have z := congrArg (fun x : ℕ => x.testBit (n*q+(j-ℓ))) ok.1.2
  simp only [Nat.testBit_and,ht,Bool.true_and] at z
  obtain ⟨r,hr,hz⟩ := unionBits_iff.mp z
  have e := block_iff hj r hz
  have y := ok.2 r hr
  simp only [Tail.ok, decide_eq_true_eq,e] at y
  exact tail_restrict h (y.resolve_left (not_not.mpr h.cop))

end SquareWindow

namespace SquareWindow

theorem tile_dvd {p k i : ℕ} (hit : (tiles p 1 k).testBit i = true) : p ∣ i := by
  induction k generalizing i with
  | zero =>
    by_cases h : i = 0
    · simp [h]
    have hi : 1 < 2^i := one_lt_pow₀ (by decide) h
    rw [tiles, Nat.testBit_lt_two_pow hi] at hit
    contradiction
  | succ k ih =>
    change (tiles p 1 k ||| (tiles p 1 k <<< (p*(1<<<k)))).testBit _ = true at hit
    rw [Nat.testBit_or, Bool.or_eq_true] at hit
    rcases hit with e | e
    · exact ih e
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at e
    rw [← Nat.sub_add_cancel e.1]
    exact dvd_add (ih e.2) (dvd_mul_right _ _)

abbrev Ban := ℕ × ℕ
abbrev primeCheck (p : ℕ) :=
  (p ≤ 41 ∧ p.Prime) ∨ (43 ≤ p ∧ p < 1223 ∧ Nat.gcd p 200560490130 = 1) ∨ p = 7129 ∨ p = 7789

theorem primeCheck_prime {p : ℕ} (h : primeCheck p) : p.Prime := by
  rcases h with ⟨_,hp⟩|⟨hl,hu,hc⟩|rfl|rfl
  · exact hp
  · exact smallPrime hl hu hc
  · norm_num
  · norm_num

abbrev Ban.Valid (r : Ban) := primeCheck r.1 ∧ (r.1 ≤ 19 ∨ r.1%4 ≠ 3)
def Ban.bits (r : Ban) := tiles r.1 1 r.2

abbrev Cleared (n f : ℕ) (s : List Sieve) (rows : List Entry) :=
  rows.all (checkEntry n f s) = true

def covers (lim f : ℕ) (bad : List Ban) (rows : List Entry) : Prop :=
  let all := spanBits 1 (lim+1)
  let marked := unionBits Ban.bits bad ||| unionBits (fun r : Entry => (1 : ℕ) <<< (r.1/f)) rows
  all &&& marked = all

/-- Cover u where t=f*u. The divisibility check recovers the exact t in each row. -/
theorem certified {n ℓ f lim t q j : ℕ} (ht : 1 ≤ t) (ht' : t ≤ 223606)
    (fac : ∀ p : ℕ, p.Prime → p ∣ t → p%4 = 3 ∧ 19 < p)
    (h : Peak t q j) (hf : f ∣ t) (hl : ℓ ≤ j) (hj : j-ℓ < n)
    (hm : 223606 < f*(lim+1))
    (bad : List Ban) (vb : ∀ z ∈ bad, Ban.Valid z)
    (s : List Sieve) (v : ∀ z ∈ s, z.Valid n ℓ)
    (rows : List Entry) (c : covers lim f bad rows)
    (ok : Cleared n f s rows) : Allowed t q j j := by
  obtain ⟨u,rfl⟩ := hf
  have up : 0 < u := Nat.pos_of_mul_pos_left ht
  have ub : u ≤ lim := by
    by_contra! e
    have := Nat.mul_le_mul_left f (show lim+1 ≤ u by omega)
    omega
  unfold covers at c
  have hx := congrArg (fun x : ℕ => x.testBit u) c
  have hit : (spanBits 1 (lim+1)).testBit u = true := spanBits_ok up (by omega)
  simp only [Nat.testBit_and,hit,Bool.true_and,Nat.testBit_or,Bool.or_eq_true] at hx
  rcases hx with hbad | good
  · obtain ⟨z,hz,hbit⟩ := unionBits_iff.mp hbad
    obtain ⟨hp,he⟩ := vb z hz
    obtain ⟨hd,hs⟩ := fac z.1 (primeCheck_prime hp) (dvd_mul_of_dvd_right (tile_dvd hbit) f)
    exact (he.elim (fun h => (Nat.not_lt_of_ge h hs)) (fun h => h hd)).elim
  obtain ⟨⟨a,ls⟩,mem,e⟩ := unionBits_iff.mp good
  have ate : a/f=u := by simpa [Nat.shiftLeft_eq,Nat.testBit_two_pow] using e
  have ez := List.all_eq_true.mp ok _ mem
  have eq : a = f*u := by
    simp only [checkEntry,Bool.and_eq_true,beq_iff_eq,ate] at ez
    exact ez.1.1
  subst a
  exact checkEntry_ok h hl hj s v ls ez

structure Checked (P : Prop) : Type where
  proof : P

end SquareWindow

namespace SquareWindow.F23

noncomputable def bad : List Ban := [
  (2,13), (3,12), (5,11), (7,11), (11,10),
  (13,10), (17,10), (19,9), (29,9), (37,9),
  (41,8), (53,8), (61,8), (73,8), (89,7),
  (97,7), (101,7), (109,7), (113,7), (137,7),
  (149,7), (157,6), (173,6), (181,6), (193,6),
  (197,6), (229,6), (233,6), (241,6), (257,6),
  (269,6), (277,6), (281,6), (293,6), (313,5),
  (317,5), (337,5), (349,5), (353,5), (373,5),
  (389,5), (397,5), (401,5), (409,5), (421,5),
  (433,5), (449,5), (457,5), (461,5), (509,5),
  (521,5), (541,5), (557,5), (569,5), (577,5),
  (593,5), (601,5), (613,4), (617,4), (641,4),
  (653,4), (661,4), (673,4), (677,4), (701,4),
  (709,4), (733,4), (757,4), (761,4), (769,4),
  (773,4), (797,4), (809,4), (821,4), (829,4),
  (853,4), (857,4), (877,4), (881,4), (929,4),
  (937,4), (941,4), (953,4), (977,4), (997,4),
  (1009,4), (1013,4), (1021,4), (1033,4), (1049,4),
  (1061,4), (1069,4), (1093,4), (1097,4), (1109,4),
  (1117,4), (1129,4), (1153,4), (1181,4), (1193,4),
  (1201,4), (1213,4), (1217,3), (7129,1), (7789,1)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem bad_ok : ∀ z ∈ bad, Ban.Valid z := by
  intro z hz
  have h : bad.all (fun x => decide (Ban.Valid x)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h z hz)
noncomputable def s31 : Sieve := ⟨31,12,7,
  [],
  [
  (0,0), (462,0), (14,0), (495,0), (193,0), (607,0),
  (170,0), (97,0), (143,0), (630,0), (660,0), (693,0),
  (426,0), (770,0), (250,0), (626,0), (924,128), (29,192),
  (253,224), (194,240), (299,248), (425,252), (579,254), (291,255),
  (58,255), (388,255), (850,255), (582,255), (776,255), (203,255),
  (406,255), (0,0), (555,255), (758,255), (185,255), (379,255),
  (111,255), (573,255), (903,255), (670,255), (382,127), (536,63),
  (662,31), (767,15), (708,7), (932,3), (37,1), (335,0),
  (711,0), (191,0), (535,0), (268,0), (301,0), (331,0),
  (818,0), (864,0), (791,0), (354,0), (768,0), (466,0),
  (947,0), (499,0)]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem ok31 : s31.Valid 8 15 := by decide +kernel

noncomputable def s43 : Sieve := ⟨43,11,6,
  [
  (0,0), (18,0), (9,0), (6,0), (26,0), (38,0),
  (3,0), (21,0), (13,0), (2,0), (19,0), (29,0),
  (23,0), (8,0), (32,0), (27,0), (28,0), (39,0),
  (1,0), (10,0), (31,0), (7,0), (36,0), (12,0),
  (33,0), (42,0), (4,0), (15,0), (16,0), (11,0),
  (35,0), (20,0), (14,0), (24,0), (41,0), (30,0),
  (22,0), (40,0), (5,0), (17,0), (37,0), (34,0),
  (25,0), (0,0), (18,0), (9,0), (6,0), (26,0),
  (38,0), (3,0), (21,0), (13,0), (2,0), (19,0),
  (29,0), (23,0), (8,0), (32,0), (27,0), (28,128),
  (39,192), (1,224), (10,240), (31,248), (7,124), (36,62),
  (12,31), (33,15), (42,7), (4,3), (15,1), (16,0),
  (11,0), (35,0), (20,0), (14,0), (24,0), (41,0),
  (30,0), (22,0), (40,0), (5,0), (17,0), (37,0),
  (34,0), (25,0)],
  [
  (0,0), (190,0), (826,0), (1124,0), (1058,0), (210,0),
  (1465,0), (838,0), (228,0), (561,0), (578,0), (1405,0),
  (496,0), (266,0), (849,0), (285,0), (501,128), (1587,192),
  (689,224), (1257,240), (1794,248), (867,252), (380,254), (399,255),
  (420,255), (1676,255), (1122,255), (961,255), (532,255), (570,255),
  (1325,255), (665,255), (1734,255), (798,255), (1503,255), (73,255),
  (1140,255), (1330,255), (1596,255), (146,255), (811,255), (292,255),
  (584,255), (0,0), (1265,255), (1557,255), (1038,255), (1703,255),
  (253,255), (519,255), (709,255), (1776,255), (346,255), (1051,255),
  (115,255), (1184,255), (524,255), (1279,255), (1317,255), (888,255),
  (727,255), (173,255), (1429,255), (1450,255), (1469,127), (982,63),
  (55,31), (592,15), (1160,7), (262,3), (1348,1), (1564,0),
  (1000,0), (1583,0), (1353,0), (444,0), (1271,0), (1288,0),
  (1621,0), (1011,0), (384,0), (1639,0), (791,0), (725,0),
  (1023,0), (1659,0)]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem ok43 : s43.Valid 8 15 := by decide +kernel

noncomputable def s47 : Sieve := ⟨47,11,6,
  [
  (0,0), (32,0), (16,0), (42,0), (8,0), (44,0),
  (21,0), (18,0), (4,0), (14,0), (22,0), (20,0),
  (34,0), (35,0), (9,0), (46,0), (2,0), (24,0),
  (7,0), (19,0), (11,0), (6,0), (10,0), (30,0),
  (17,0), (37,0), (41,0), (36,0), (28,0), (40,0),
  (23,0), (45,0), (1,0), (38,0), (12,0), (13,0),
  (27,0), (25,0), (33,0), (43,0), (29,0), (26,0),
  (3,0), (39,0), (5,0), (31,0), (15,0), (0,0),
  (32,0), (16,0), (42,0), (8,0), (44,0), (21,0),
  (18,0), (4,0), (14,0), (22,0), (20,0), (34,0),
  (35,0), (9,0), (46,0), (2,128), (24,192), (7,224),
  (19,240), (11,248), (6,252), (10,254), (30,255), (17,255),
  (37,127), (41,63), (36,31), (28,15), (40,7), (23,3),
  (45,1), (1,0), (38,0), (12,0), (13,0), (27,0),
  (25,0), (33,0), (43,0), (29,0), (26,0), (3,0),
  (39,0), (5,0), (31,0), (15,0)],
  [
  (0,0), (1066,0), (157,0), (512,0), (1089,0), (326,0),
  (1196,0), (1005,0), (521,0), (1988,0), (1385,0), (1853,0),
  (833,0), (1962,0), (1419,0), (704,0), (1083,128), (1340,192),
  (853,224), (489,240), (998,248), (1886,252), (1608,254), (1675,255),
  (2132,255), (1024,255), (652,255), (2010,255), (1767,255), (1497,255),
  (1715,255), (1408,255), (471,255), (978,255), (1563,255), (1141,255),
  (2048,255), (1811,255), (785,255), (607,255), (1956,255), (73,255),
  (1413,255), (1214,255), (146,255), (219,255), (438,255), (0,0),
  (1771,255), (1990,255), (2063,255), (995,255), (796,255), (2136,255),
  (253,255), (1602,255), (1424,255), (398,255), (161,255), (1068,255),
  (646,255), (1231,255), (1738,255), (801,255), (494,255), (712,255),
  (442,255), (199,255), (1557,255), (1185,255), (77,255), (534,255),
  (601,127), (323,63), (1211,31), (1720,15), (1356,7), (869,3),
  (1126,1), (1505,0), (790,0), (247,0), (1376,0), (356,0),
  (824,0), (221,0), (1688,0), (1204,0), (1013,0), (1883,0),
  (1120,0), (1697,0), (2052,0), (1143,0)]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem ok47 : s47.Valid 8 15 := by decide +kernel

noncomputable def s59 : Sieve := ⟨59,11,5,
  [
  (0,0), (34,0), (17,0), (31,0), (38,0), (54,0),
  (45,0), (47,0), (19,0), (30,0), (27,0), (46,0),
  (52,0), (48,0), (53,0), (18,0), (39,0), (2,0),
  (15,0), (8,0), (43,0), (55,0), (23,0), (22,0),
  (26,0), (58,0), (24,0), (10,0), (56,0), (50,0),
  (9,0), (3,0), (49,0), (35,0), (1,0), (33,0),
  (37,0), (36,0), (4,0), (16,0), (51,0), (44,0),
  (57,0), (20,0), (41,0), (6,0), (11,0), (7,0),
  (13,0), (32,0), (29,0), (40,0), (12,0), (14,0),
  (5,0), (21,0), (28,0), (42,0), (25,0), (0,0),
  (34,0), (17,0), (31,0), (38,0), (54,0), (45,0),
  (47,0), (19,0), (30,0), (27,0), (46,0), (52,0),
  (48,0), (53,0), (18,0), (39,128), (2,192), (15,224),
  (8,240), (43,248), (55,252), (23,254), (22,255), (26,255),
  (58,255), (24,255), (10,255), (56,255), (50,255), (9,255),
  (3,255), (49,255), (35,255), (1,255), (33,255), (37,255),
  (36,127), (4,63), (16,31), (51,15), (44,7), (57,3),
  (20,1), (41,0), (6,0), (11,0), (7,0), (13,0),
  (32,0), (29,0), (40,0), (12,0), (14,0), (5,0),
  (21,0), (28,0), (42,0), (25,0)],
  [
  (0,0), (1568,0), (2023,0), (1624,0), (451,0), (1942,0),
  (2110,0), (2820,0), (2261,0), (148,0), (1856,0), (3055,0),
  (3120,0), (1523,0), (938,0), (1434,0), (334,128), (1005,192),
  (605,224), (185,240), (279,248), (1294,252), (200,254), (2913,255),
  (1206,255), (1651,255), (1912,255), (2842,255), (351,255), (1407,255),
  (3136,255), (3248,255), (403,255), (2159,255), (296,255), (2629,255),
  (3046,255), (2868,255), (2010,255), (370,255), (2588,255), (2345,255),
  (3302,255), (2203,255), (2814,255), (3015,255), (837,255), (1777,255),
  (2255,255), (740,255), (1209,255), (925,255), (2549,255), (73,255),
  (1480,255), (1850,255), (146,255), (219,255), (438,255), (0,0),
  (3043,255), (3262,255), (3335,255), (1631,255), (2001,255), (3408,255),
  (932,255), (2556,255), (2272,255), (2741,255), (1226,255), (1704,255),
  (2644,255), (466,255), (667,255), (1278,255), (179,255), (1136,255),
  (893,255), (3111,255), (1471,255), (613,255), (435,255), (852,255),
  (3185,255), (1322,255), (3078,255), (233,255), (345,255), (2074,255),
  (3130,255), (639,255), (1569,255), (1830,255), (2275,255), (568,255),
  (3281,127), (2187,63), (3202,31), (3296,15), (2876,7), (2476,3),
  (3147,1), (2047,0), (2543,0), (1958,0), (361,0), (426,0),
  (1625,0), (3333,0), (1220,0), (661,0), (1371,0), (1539,0),
  (3030,0), (1857,0), (1458,0), (1913,0)]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem ok59 : s59.Valid 8 15 := by decide +kernel

noncomputable def s67 : Sieve := ⟨67,11,5,
  [
  (0,0), (34,0), (17,0), (56,0), (42,0), (47,0),
  (28,0), (24,0), (21,0), (41,0), (57,0), (64,0),
  (14,0), (49,0), (12,0), (38,0), (44,0), (2,0),
  (54,0), (30,0), (62,0), (8,0), (32,0), (51,0),
  (7,0), (63,0), (58,0), (36,0), (6,0), (52,0),
  (19,0), (40,0), (22,0), (66,0), (1,0), (45,0),
  (27,0), (48,0), (15,0), (61,0), (31,0), (9,0),
  (4,0), (60,0), (16,0), (35,0), (59,0), (5,0),
  (37,0), (13,0), (65,0), (23,0), (29,0), (55,0),
  (18,0), (53,0), (3,0), (10,0), (26,0), (46,0),
  (43,0), (39,0), (20,0), (25,0), (11,0), (50,0),
  (33,0), (0,0), (34,0), (17,0), (56,0), (42,0),
  (47,0), (28,0), (24,0), (21,0), (41,0), (57,0),
  (64,0), (14,0), (49,0), (12,0), (38,0), (44,128),
  (2,192), (54,224), (30,240), (62,248), (8,252), (32,254),
  (51,255), (7,255), (63,255), (58,255), (36,255), (6,255),
  (52,255), (19,255), (40,255), (22,255), (66,255), (1,255),
  (45,255), (27,255), (48,255), (15,255), (61,255), (31,255),
  (9,255), (4,255), (60,255), (16,255), (35,127), (59,63),
  (5,31), (37,15), (13,7), (65,3), (23,1), (29,0),
  (55,0), (18,0), (53,0), (3,0), (10,0), (26,0),
  (46,0), (43,0), (39,0), (20,0), (25,0), (11,0),
  (50,0), (33,0)],
  [
  (0,0), (2379,0), (620,0), (4277,0), (1851,0), (650,0),
  (2574,0), (2168,0), (2433,0), (1314,0), (392,0), (399,0),
  (1957,0), (4404,0), (4233,0), (775,0), (4399,128), (806,192),
  (456,224), (2710,240), (1335,248), (3023,252), (4387,254), (1324,255),
  (1146,255), (532,255), (326,255), (3252,255), (4026,255), (588,255),
  (3637,255), (2117,255), (2434,255), (4354,255), (269,255), (4065,255),
  (1300,255), (4336,255), (2628,255), (798,255), (4319,255), (1550,255),
  (1612,255), (931,255), (1557,255), (2648,255), (1064,255), (2015,255),
  (1176,255), (4234,255), (4219,255), (3641,255), (4183,255), (1596,255),
  (3100,255), (1862,255), (807,255), (4030,255), (3979,255), (2793,255),
  (3192,255), (3724,255), (3571,255), (1097,255), (2959,255), (2194,255),
  (4388,255), (0,0), (101,255), (2295,255), (1530,255), (3392,255),
  (918,255), (765,255), (1297,255), (1696,255), (510,255), (459,255),
  (3682,255), (2627,255), (1389,255), (2893,255), (306,255), (848,255),
  (270,255), (255,255), (3313,255), (2474,255), (3425,255), (1841,255),
  (2932,255), (3558,255), (2877,255), (2939,255), (170,255), (3691,255),
  (1861,255), (153,255), (3189,255), (424,255), (4220,255), (135,255),
  (2055,255), (2372,255), (852,255), (3901,255), (463,255), (1237,255),
  (4163,255), (3957,255), (3343,255), (3165,255), (102,127), (1466,63),
  (3154,31), (1779,15), (4033,7), (3683,3), (90,1), (3714,0),
  (256,0), (85,0), (2532,0), (4090,0), (4097,0), (3175,0),
  (2056,0), (2321,0), (1915,0), (3839,0), (2638,0), (212,0),
  (3869,0), (2110,0)]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem ok67 : s67.Valid 8 15 := by decide +kernel

noncomputable def s71 : Sieve := ⟨71,11,4,
  [
  (0,0), (15,0), (43,0), (5,0), (57,0), (3,0),
  (38,0), (63,0), (64,0), (49,0), (37,0), (53,0),
  (19,0), (23,0), (67,0), (1,0), (32,0), (51,0),
  (60,0), (12,0), (54,0), (21,0), (62,0), (13,0),
  (45,0), (29,0), (47,0), (40,0), (69,0), (25,0),
  (36,0), (44,0), (16,0), (65,0), (61,0), (41,0),
  (30,0), (10,0), (6,0), (55,0), (27,0), (35,0),
  (46,0), (2,0), (31,0), (24,0), (42,0), (26,0),
  (58,0), (9,0), (50,0), (17,0), (59,0), (11,0),
  (20,0), (39,0), (70,0), (4,0), (48,0), (52,0),
  (18,0), (34,0), (22,0), (7,0), (8,0), (33,0),
  (68,0), (14,0), (66,0), (28,0), (56,0), (0,0),
  (15,0), (43,0), (5,0), (57,0), (3,0), (38,0),
  (63,0), (64,0), (49,0), (37,0), (53,0), (19,0),
  (23,0), (67,0), (1,0), (32,128), (51,192), (60,224),
  (12,240), (54,248), (21,252), (62,254), (13,255), (45,255),
  (29,255), (47,255), (40,255), (69,255), (25,255), (36,255),
  (44,255), (16,255), (65,255), (61,255), (41,255), (30,255),
  (10,255), (6,255), (55,255), (27,255), (35,255), (46,255),
  (2,255), (31,255), (24,255), (42,255), (26,255), (58,255),
  (9,127), (50,63), (17,31), (59,15), (11,7), (20,3),
  (39,1), (70,0), (4,0), (48,0), (52,0), (18,0),
  (34,0), (22,0), (7,0), (8,0), (33,0), (68,0),
  (14,0), (66,0), (28,0), (56,0)],
  [
  (0,0), (3139,0), (43,0), (2490,0), (270,0), (3482,0),
  (4156,0), (4536,0), (4608,0), (617,0), (5007,0), (2822,0),
  (4066,0), (2224,0), (848,0), (143,0), (2162,128), (335,192),
  (912,224), (154,240), (3320,248), (1370,252), (3044,254), (1007,255),
  (2530,255), (2585,255), (402,255), (182,255), (69,255), (1871,255),
  (3515,255), (4233,255), (3566,255), (1272,255), (3895,255), (3023,255),
  (1237,255), (4980,255), (1923,255), (4031,255), (1234,255), (603,255),
  (4448,255), (286,255), (670,255), (308,255), (2740,255), (2014,255),
  (129,255), (364,255), (3742,255), (3425,255), (2544,255), (1005,255),
  (4919,255), (3021,255), (1206,255), (572,255), (616,255), (4028,255),
  (728,255), (1809,255), (2010,255), (1001,255), (1144,255), (3015,255),
  (3618,255), (2002,255), (989,255), (4004,255), (2967,255), (0,0),
  (2074,255), (1037,255), (4052,255), (3039,255), (1423,255), (2026,255),
  (3897,255), (4040,255), (3031,255), (3232,255), (4313,255), (1013,255),
  (4425,255), (4469,255), (3835,255), (2020,255), (122,255), (4036,255),
  (2497,255), (1616,255), (1299,255), (4677,255), (4912,255), (3027,255),
  (2301,255), (4733,255), (4371,255), (4755,255), (593,255), (4438,255),
  (3807,255), (1010,255), (3118,255), (61,255), (3804,255), (2018,255),
  (1146,255), (3769,255), (1475,255), (808,255), (1526,255), (3170,255),
  (4972,255), (4859,255), (4639,255), (2456,255), (2511,255), (4034,255),
  (1997,127), (3671,63), (1721,31), (4887,15), (4129,7), (4706,3),
  (2879,1), (4898,0), (4193,0), (2817,0), (975,0), (2219,0),
  (34,0), (4424,0), (433,0), (505,0), (885,0), (1559,0),
  (4771,0), (2551,0), (4998,0), (1902,0)]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem ok71 : s71.Valid 8 15 := by decide +kernel

noncomputable def s79 : Sieve := ⟨79,10,4,
  [
  (0,0), (22,0), (11,0), (60,0), (45,0), (36,0),
  (30,0), (37,0), (62,0), (20,0), (18,0), (2,0),
  (15,0), (26,0), (58,0), (12,0), (31,0), (71,0),
  (10,0), (76,0), (9,0), (65,0), (1,0), (25,0),
  (47,0), (23,0), (13,0), (33,0), (29,0), (28,0),
  (6,0), (16,0), (55,0), (27,0), (75,0), (39,0),
  (5,0), (7,0), (38,0), (35,0), (44,0), (41,0),
  (72,0), (74,0), (40,0), (4,0), (52,0), (24,0),
  (63,0), (73,0), (51,0), (50,0), (46,0), (66,0),
  (56,0), (32,0), (54,0), (78,0), (14,0), (70,0),
  (3,0), (69,0), (8,0), (48,0), (67,0), (21,0),
  (53,0), (64,0), (77,0), (61,0), (59,0), (17,0),
  (42,0), (49,0), (43,0), (34,0), (19,0), (68,0),
  (57,0), (0,0), (22,0), (11,0), (60,0), (45,0),
  (36,0), (30,0), (37,0), (62,0), (20,0), (18,0),
  (2,0), (15,0), (26,0), (58,0), (12,0), (31,128),
  (71,192), (10,224), (76,240), (9,248), (65,252), (1,254),
  (25,255), (47,255), (23,255), (13,255), (33,255), (29,255),
  (28,255), (6,255), (16,255), (55,255), (27,255), (75,255),
  (39,255), (5,255), (7,255), (38,255), (35,255), (44,255),
  (41,255), (72,255), (74,255), (40,255), (4,255), (52,255),
  (24,255), (63,255), (73,255), (51,255), (50,255), (46,255),
  (66,255), (56,255), (32,255), (54,255), (78,127), (14,63),
  (70,31), (3,15), (69,7), (8,3), (48,1), (67,0),
  (21,0), (53,0), (64,0), (77,0), (61,0), (59,0),
  (17,0), (42,0), (49,0), (43,0), (34,0), (19,0),
  (68,0), (57,0)],
  [
  (0,0), (4920,0), (5146,0), (4721,0), (124,0), (6198,0),
  (5086,0), (5330,0), (1010,0), (1916,0), (4205,0), (871,0),
  (884,0), (1843,0), (5904,0), (4436,0), (742,128), (150,192),
  (2301,224), (155,240), (2379,248), (1882,252), (2134,254), (2395,255),
  (4708,255), (2946,255), (882,255), (1139,255), (5322,255), (186,255),
  (954,255), (1754,255), (5111,255), (3187,255), (2287,255), (5885,255),
  (6167,255), (1113,255), (3119,255), (3353,255), (3599,255), (3201,255),
  (6155,255), (4419,255), (3832,255), (1742,255), (3686,255), (2631,255),
  (300,255), (310,255), (3764,255), (4790,255), (5892,255), (2278,255),
  (372,255), (3508,255), (133,255), (5529,255), (2226,255), (465,255),
  (161,255), (2597,255), (3484,255), (5262,255), (620,255), (3339,255),
  (4556,255), (775,255), (4817,255), (930,255), (5194,255), (4283,255),
  (437,255), (1550,255), (1860,255), (2325,255), (3100,255), (4650,255),
  (3059,255), (0,0), (3182,255), (1591,255), (3141,255), (3916,255),
  (4381,255), (4691,255), (5804,255), (1958,255), (1047,255), (5311,255),
  (1424,255), (5466,255), (1685,255), (2902,255), (5621,255), (979,255),
  (2757,255), (3644,255), (6080,255), (5776,255), (4015,255), (712,255),
  (6108,255), (2733,255), (5869,255), (3963,255), (349,255), (1451,255),
  (2477,255), (5931,255), (5941,255), (3610,255), (2555,255), (4499,255),
  (2409,255), (1822,255), (86,255), (3040,255), (2642,255), (2888,255),
  (3122,255), (5128,255), (74,255), (356,255), (3954,255), (3054,255),
  (1130,255), (4487,255), (5287,255), (6055,255), (919,255), (5102,255),
  (5359,255), (3295,255), (1533,255), (3846,255), (4107,127), (4359,63),
  (3862,31), (6086,15), (3940,7), (6091,3), (5499,1), (1805,0),
  (337,0), (4398,0), (5357,0), (5370,0), (2036,0), (4325,0),
  (5231,0), (911,0), (1155,0), (43,0), (6117,0), (1520,0),
  (1095,0), (1321,0)]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem ok79 : s79.Valid 8 15 := by decide +kernel

noncomputable def s83 : Sieve := ⟨83,10,4,
  [
  (0,0), (56,0), (28,0), (74,0), (14,0), (61,0),
  (37,0), (8,0), (7,0), (80,0), (72,0), (73,0),
  (60,0), (49,0), (4,0), (48,0), (45,0), (57,0),
  (40,0), (51,0), (36,0), (58,0), (78,0), (71,0),
  (30,0), (62,0), (66,0), (82,0), (2,0), (42,0),
  (24,0), (50,0), (64,0), (52,0), (70,0), (68,0),
  (20,0), (6,0), (67,0), (44,0), (18,0), (54,0),
  (29,0), (65,0), (39,0), (16,0), (77,0), (63,0),
  (15,0), (13,0), (31,0), (19,0), (33,0), (59,0),
  (41,0), (81,0), (1,0), (17,0), (21,0), (53,0),
  (12,0), (5,0), (25,0), (47,0), (32,0), (43,0),
  (26,0), (38,0), (35,0), (79,0), (34,0), (23,0),
  (10,0), (11,0), (3,0), (76,0), (75,0), (46,0),
  (22,0), (69,0), (9,0), (55,0), (27,0), (0,0),
  (56,0), (28,0), (74,0), (14,0), (61,0), (37,0),
  (8,0), (7,0), (80,0), (72,0), (73,0), (60,0),
  (49,0), (4,0), (48,0), (45,128), (57,192), (40,224),
  (51,240), (36,248), (58,252), (78,254), (71,255), (30,255),
  (62,255), (66,255), (82,255), (2,255), (42,255), (24,255),
  (50,255), (64,255), (52,255), (70,255), (68,255), (20,255),
  (6,255), (67,255), (44,255), (18,255), (54,255), (29,255),
  (65,255), (39,255), (16,255), (77,255), (63,255), (15,255),
  (13,255), (31,255), (19,255), (33,255), (59,255), (41,255),
  (81,255), (1,255), (17,255), (21,255), (53,255), (12,255),
  (5,127), (25,63), (47,31), (32,15), (43,7), (26,3),
  (38,1), (35,0), (79,0), (34,0), (23,0), (10,0),
  (11,0), (3,0), (76,0), (75,0), (46,0), (22,0),
  (69,0), (9,0), (55,0), (27,0)],
  [
  (0,0), (6032,0), (1854,0), (4805,0), (4081,0), (4045,0),
  (4187,0), (3245,0), (2829,0), (1657,0), (736,0), (3808,0),
  (5123,0), (2539,0), (3075,0), (4032,0), (4195,128), (6033,192),
  (4854,224), (4284,240), (4352,248), (6200,252), (2236,254), (1814,255),
  (4180,255), (1639,255), (6623,255), (4896,255), (4484,255), (2781,255),
  (6083,255), (2623,255), (5376,255), (799,255), (2643,255), (5712,255),
  (850,255), (1168,255), (4715,255), (5605,255), (3172,255), (6528,255),
  (5175,255), (2721,255), (1201,255), (6490,255), (3314,255), (727,255),
  (5078,255), (1175,255), (5177,255), (1679,255), (5511,255), (3628,255),
  (3278,255), (2903,255), (5562,255), (5246,255), (1598,255), (4535,255),
  (2336,255), (4321,255), (6167,255), (5442,255), (6091,255), (1454,255),
  (2350,255), (3358,255), (367,255), (5806,255), (3603,255), (2181,255),
  (1753,255), (3995,255), (2908,255), (6716,255), (4723,255), (4362,255),
  (1101,255), (6543,255), (1835,255), (6197,255), (5505,255), (0,0),
  (1384,255), (692,255), (5054,255), (346,255), (5788,255), (2527,255),
  (2166,255), (173,255), (3981,255), (2894,255), (5136,255), (4708,255),
  (3286,255), (1083,255), (6522,255), (3531,255), (4539,255), (5435,255),
  (798,255), (1447,255), (722,255), (2568,255), (4553,255), (2354,255),
  (5291,255), (1643,255), (1327,255), (3986,255), (3611,255), (3261,255),
  (1378,255), (5210,255), (1712,255), (5714,255), (1811,255), (6162,255),
  (3575,255), (399,255), (5688,255), (4168,255), (1714,255), (361,255),
  (3717,255), (1284,255), (2174,255), (5721,255), (6039,255), (1177,255),
  (4246,255), (6090,255), (1513,255), (4266,255), (806,255), (4108,255),
  (2405,255), (1993,255), (266,255), (5250,255), (2709,255), (5075,255),
  (4653,127), (689,63), (2537,31), (2605,15), (2035,7), (856,3),
  (2694,1), (2857,0), (3814,0), (4350,0), (1766,0), (3081,0),
  (6153,0), (5232,0), (4060,0), (3644,0), (2702,0), (2844,0),
  (2808,0), (2084,0), (5035,0), (857,0)]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem ok83 : s83.Valid 8 15 := by decide +kernel

noncomputable def s103 : Sieve := ⟨103,10,3,
  [
  (0,0), (56,0), (28,0), (53,0), (14,0), (73,0),
  (78,0), (8,0), (7,0), (52,0), (88,0), (80,0),
  (39,0), (36,0), (4,0), (93,0), (55,0), (76,0),
  (26,0), (68,0), (44,0), (37,0), (40,0), (92,0),
  (71,0), (97,0), (18,0), (86,0), (2,0), (41,0),
  (98,0), (45,0), (79,0), (61,0), (38,0), (84,0),
  (13,0), (21,0), (34,0), (12,0), (22,0), (29,0),
  (70,0), (54,0), (20,0), (31,0), (46,0), (102,0),
  (87,0), (60,0), (100,0), (94,0), (9,0), (3,0),
  (43,0), (16,0), (1,0), (57,0), (72,0), (83,0),
  (49,0), (33,0), (74,0), (81,0), (91,0), (69,0),
  (82,0), (90,0), (19,0), (65,0), (42,0), (24,0),
  (58,0), (5,0), (62,0), (101,0), (17,0), (85,0),
  (6,0), (32,0), (11,0), (63,0), (66,0), (59,0),
  (35,0), (77,0), (27,0), (48,0), (10,0), (99,0),
  (67,0), (64,0), (23,0), (15,0), (51,0), (96,0),
  (95,0), (25,0), (30,0), (89,0), (50,0), (75,0),
  (47,0), (0,0), (56,0), (28,0), (53,0), (14,0),
  (73,0), (78,0), (8,0), (7,0), (52,0), (88,0),
  (80,0), (39,0), (36,0), (4,0), (93,0), (55,128),
  (76,192), (26,224), (68,240), (44,248), (37,252), (40,254),
  (92,255), (71,255), (97,255), (18,255), (86,255), (2,255),
  (41,255), (98,255), (45,255), (79,255), (61,255), (38,255),
  (84,255), (13,255), (21,255), (34,255), (12,255), (22,255),
  (29,255), (70,255), (54,255), (20,255), (31,255), (46,255),
  (102,255), (87,255), (60,255), (100,255), (94,255), (9,255),
  (3,255), (43,255), (16,255), (1,255), (57,255), (72,255),
  (83,255), (49,255), (33,255), (74,255), (81,255), (91,255),
  (69,255), (82,255), (90,255), (19,255), (65,255), (42,255),
  (24,255), (58,255), (5,255), (62,255), (101,255), (17,255),
  (85,255), (6,255), (32,255), (11,255), (63,127), (66,63),
  (59,31), (35,15), (77,7), (27,3), (48,1), (10,0),
  (99,0), (67,0), (64,0), (23,0), (15,0), (51,0),
  (96,0), (95,0), (25,0), (30,0), (89,0), (50,0),
  (75,0), (47,0)],
  [
  (0,0), (365,0), (4045,0), (3555,0), (1662,0), (2545,0),
  (5743,0), (2377,0), (2067,0), (9425,0), (1427,0), (8938,0),
  (5189,0), (3950,0), (4948,0), (4522,0), (6647,128), (3887,192),
  (438,224), (1201,240), (10035,248), (10028,252), (9104,254), (7096,255),
  (4500,255), (7822,255), (5168,255), (5236,255), (4740,255), (9105,255),
  (510,255), (10242,255), (6053,255), (3563,255), (8381,255), (5852,255),
  (5781,255), (2493,255), (3021,255), (8870,255), (8674,255), (7445,255),
  (1306,255), (5925,255), (8363,255), (4666,255), (3445,255), (7106,255),
  (9357,255), (3047,255), (3705,255), (1124,255), (730,255), (7110,255),
  (5090,255), (4754,255), (8241,255), (7267,255), (7900,255), (9044,255),
  (7774,255), (2402,255), (9447,255), (3583,255), (5035,255), (10472,255),
  (7601,255), (9875,255), (7126,255), (1095,255), (4986,255), (7131,255),
  (4281,255), (1241,255), (9332,255), (3603,255), (6094,255), (2248,255),
  (3611,255), (9508,255), (3925,255), (7479,255), (4804,255), (7166,255),
  (10335,255), (9141,255), (2190,255), (3653,255), (2482,255), (7206,255),
  (4496,255), (8407,255), (4349,255), (3723,255), (7673,255), (7306,255),
  (3803,255), (6205,255), (7446,255), (4003,255), (1801,255), (8006,255),
  (5403,255), (0,0), (5206,255), (2603,255), (8808,255), (6606,255),
  (3163,255), (4404,255), (6806,255), (3303,255), (2936,255), (6886,255),
  (6260,255), (2202,255), (6113,255), (3403,255), (8127,255), (6956,255),
  (8419,255), (1468,255), (274,255), (3443,255), (5805,255), (3130,255),
  (6684,255), (1101,255), (6998,255), (8361,255), (4515,255), (7006,255),
  (1277,255), (9368,255), (6328,255), (3478,255), (5623,255), (9514,255),
  (3483,255), (734,255), (3008,255), (137,255), (5574,255), (7026,255),
  (1162,255), (8207,255), (2835,255), (1565,255), (2709,255), (3342,255),
  (2368,255), (5855,255), (5519,255), (3499,255), (9879,255), (9485,255),
  (6904,255), (7562,255), (1252,255), (3503,255), (7164,255), (5943,255),
  (2246,255), (4684,255), (9303,255), (3164,255), (1935,255), (1739,255),
  (7588,255), (8116,255), (4828,255), (4757,255), (2228,255), (7046,255),
  (4556,255), (367,255), (10099,255), (1504,255), (5869,255), (5373,255),
  (5441,255), (2787,255), (6109,255), (3513,255), (1505,127), (581,63),
  (574,31), (9408,15), (10171,7), (6722,3), (3962,1), (6087,0),
  (5661,0), (6659,0), (5420,0), (1671,0), (9182,0), (1184,0),
  (8542,0), (8232,0), (4866,0), (8064,0), (8947,0), (7054,0),
  (6564,0), (10244,0)]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem ok103 : s103.Valid 8 15 := by decide +kernel

noncomputable def checks : List Sieve := [s31, s43, s47, s59, s67, s71, s79, s83, s103]
theorem check_valid : ∀ z ∈ checks, z.Valid 8 15 := by
  simp only [checks, List.mem_cons, List.not_mem_nil, or_false]
  intro z h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok31
  · exact ok43
  · exact ok47
  · exact ok59
  · exact ok67
  · exact ok71
  · exact ok79
  · exact ok83
  · exact ok103

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part0 : List Entry := [
  (23, [(18102,18,1,71,0), (20382,4,1,163,0)]),
  (529, [(15116,6,1,271,0), (16060,15,1,887,0), (23577,3,1,307,0), (35045,4,1,331,0), (53409,2,1,131,0), (57211,8,1,107,0)]),
  (713, [
   [(369,10,1,107,0), (1167,1,1,379,0), (1580,3,1,163,0), (2586,7,1,139,0), (2786,13,1,107,0), (3268,1,1,919,0), (3525,6,1,199,0), (3673,1,1,167,0), (3895,9,1,271,0), (5694,4,1,251,0), (5734,20,1,199,0), (5923,7,1,107,0), (6499,7,1,587,0), (6621,2,1,827,0), (7507,17,1,523,0), (7863,1,1,107,0), (8969,4,1,199,0), (9213,3,1,283,0), (10369,3,1,179,0), (10449,1,1,631,0), (10477,1,1,251,0), (10546,6,1,223,0), (10560,7,1,619,0), (11530,9,1,887,0), (11549,1,1,131,0)],
   [(12686,8,1,107,0), (12932,2,1,191,0), (14411,1,1,743,0), (14430,11,1,359,0), (14557,2,1,151,0), (15973,10,1,599,0), (17397,6,1,463,0), (18157,14,1,251,0), (18275,5,1,823,0), (20070,6,1,271,0), (21544,9,1,311,0), (22084,2,1,131,0), (22646,5,1,743,0), (22810,6,1,439,0), (23085,2,1,503,0), (23200,2,1,431,0), (23837,8,1,499,0), (28128,1,1,827,0), (28615,1,1,367,0), (29454,2,1,1187,0), (30596,2,1,139,0), (31623,2,1,227,0), (33558,2,1,211,0), (34170,4,1,271,0), (36707,9,1,547,0)],
   [(36866,5,1,199,0), (36943,1,1,211,0), (37012,4,1,947,0), (37538,4,1,139,0), (37829,1,1,163,0), (38804,1,1,179,0), (39661,3,1,863,0), (40402,4,1,331,0), (42318,3,1,107,0), (42676,5,1,163,0), (43114,9,1,263,0), (43140,4,1,347,0), (43147,2,1,107,0), (43897,2,1,211,0), (44086,6,1,127,0), (44181,4,1,347,0), (44585,2,1,367,0), (44697,1,1,683,0), (45293,2,1,631,0), (45784,2,1,191,0), (46154,5,1,787,0), (46458,1,1,139,0), (47712,6,1,271,0), (47745,2,1,823,0), (48214,1,1,199,0)],
   [(48381,2,1,151,0), (48450,6,1,227,0), (48605,1,1,271,0), (48873,14,1,907,0), (50009,9,1,211,0), (50376,7,1,839,0), (50691,2,1,227,0), (51718,1,1,467,0), (51969,17,1,163,0), (52029,3,1,911,0), (52084,6,1,139,0), (53056,6,1,863,0), (53197,4,1,587,0), (53374,3,1,127,0), (53793,6,1,571,0), (54561,18,1,107,0), (54888,7,1,251,0), (55144,8,1,263,0), (56448,18,1,383,0), (56566,1,1,211,0), (56689,9,1,631,0), (56975,2,1,163,0), (57416,4,1,131,0), (58223,7,1,619,0), (58251,16,1,359,0)],
   [(58281,5,1,223,0), (58930,6,1,107,0), (59019,1,1,163,0), (59191,7,1,827,0), (59254,12,1,127,0), (59282,3,1,163,0), (59957,9,1,503,0), (62136,8,1,739,0), (62504,15,1,1151,0), (63233,4,1,491,0), (63443,2,1,787,0), (63591,11,1,631,0), (64678,16,1,83,0), (65980,2,1,223,0), (67578,16,1,283,0), (67968,1,1,167,0), (68071,1,1,239,0), (68901,2,1,499,0), (69420,11,1,131,0), (70492,1,1,211,0), (71744,6,1,547,0), (71911,1,1,271,0), (72466,7,1,211,0), (72616,5,1,311,0), (72628,7,1,359,0)],
   [(73444,2,1,971,0), (73455,3,1,107,0), (73596,7,1,1039,0), (73837,7,1,199,0), (74872,1,1,223,0), (75106,12,1,499,0), (75342,2,1,1051,0), (76288,1,1,191,0), (76852,2,1,107,0)]].flatten),
  (989, [(305,1,1,139,0), (1335,10,1,467,0), (6353,14,1,479,0), (11146,3,1,631,0), (12149,5,1,107,0), (19837,12,1,107,0), (24212,3,1,163,0), (25879,6,1,599,0), (28652,1,1,439,0), (38182,3,1,167,0), (38956,7,1,359,0), (45472,6,1,151,0), (51277,4,1,263,0), (51467,7,1,859,0), (52339,2,1,787,0), (55293,3,1,1103,0), (59155,4,1,631,0), (59969,8,1,199,0), (60116,2,1,127,0), (67844,5,1,751,0), (67845,3,1,191,0), (70540,17,1,139,0)]),
  (1081, [(13400,1,1,107,0), (15056,3,1,691,0), (19184,4,1,523,0), (19829,15,1,311,0), (22427,8,1,127,0), (26817,2,1,223,0), (28722,7,1,163,0), (31804,1,1,107,0), (32037,3,1,107,0), (32782,4,1,523,0), (37425,8,1,263,0), (46209,1,1,419,0), (47413,6,1,823,0), (50609,3,1,443,0), (54696,1,1,487,0), (57768,14,1,283,0), (60624,2,1,139,0), (61152,4,1,239,0), (72955,2,1,331,0), (74349,1,1,863,0), (74994,10,1,311,0)]),
  (1357, [(8861,18,1,419,0), (10404,3,1,1151,0), (15813,17,1,131,0), (32691,7,1,283,0), (43026,1,1,163,0), (48487,1,1,107,0), (50264,1,1,283,0), (59565,5,1,179,0)]),
  (1541, [(1562,1,1,479,0), (6608,5,1,127,0), (17163,6,1,439,0), (17315,4,1,191,0), (33754,11,1,647,0), (35449,8,1,251,0), (51786,3,1,163,0)]),
  (1633, [(19609,1,1,167,0), (28029,4,1,523,0), (41483,10,1,1171,0), (47272,2,1,487,0), (49278,2,1,107,0)]),
  (1817, [(1711,6,1,179,0), (3268,4,1,479,0), (17509,1,1,691,0), (38055,3,1,863,0), (46878,18,1,43,0), (72122,2,1,283,0)]),
  (1909, [(49235,6,1,683,0), (58148,1,1,179,0), (71739,2,1,331,0)]),
  (2369, [(1822,4,1,107,0), (25286,9,1,683,0), (28755,8,1,443,0), (42209,4,1,683,0), (50783,15,1,107,0), (67570,6,1,223,0)]),
  (2461, [(17254,7,1,587,0), (46084,9,1,127,0), (47312,14,1,827,0), (66532,4,1,463,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part0_ok : Checked (Cleared 8 23 checks part0) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part12 : List Entry := [
  (2921, [(6145,8,1,251,0), (12348,2,1,107,0), (26423,6,1,163,0), (35178,3,1,139,0), (44200,2,1,863,0), (74003,1,1,491,0)]),
  (3013, [(11567,8,1,523,0), (20161,5,1,499,0), (51922,1,1,1123,0), (62832,4,1,211,0)]),
  (3197, [(26091,1,1,151,0), (34115,3,1,263,0)]),
  (3473, [(24198,2,1,1151,0), (33786,2,1,167,0)]),
  (3749, [(17390,7,1,311,0), (29125,5,1,107,0), (41334,6,1,443,0), (45580,1,1,107,0)]),
  (3841, [(942,4,1,1123,0), (3235,1,1,107,0), (14937,4,1,467,0), (55930,1,1,751,0), (73388,2,1,311,0)]),
  (4117, [(61957,1,1,619,0), (70335,1,1,107,0), (75815,11,1,439,0)]),
  (4393, [(5637,8,1,107,0), (6623,1,1,1039,0), (10779,1,1,1039,0), (24768,1,1,127,0), (63634,6,1,139,0)]),
  (4577, [(41334,7,1,587,0), (69607,5,1,131,0)]),
  (4853, [(1641,12,1,263,0), (31298,1,1,487,0), (33413,3,1,107,0), (66256,5,1,443,0)]),
  (5129, [(9563,13,1,383,0), (72219,1,1,743,0)]),
  (5221, [(10369,6,1,787,0), (40291,3,1,383,0), (50985,14,1,107,0), (55341,7,1,163,0), (58419,4,1,167,0), (62361,3,1,167,0), (71140,5,1,1087,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part12_ok : Checked (Cleared 8 23 checks part12) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part24 : List Entry := [
  (5497, [(29211,23,1,43,0), (59549,2,1,139,0), (70404,9,1,127,0)]),
  (5773, [(18761,1,1,239,0), (32025,2,1,151,0), (43998,11,1,127,0), (53479,9,1,127,0), (76421,2,1,383,0)]),
  (6049, [(5117,8,1,107,0), (7415,1,1,503,0), (71426,3,1,271,0), (74128,2,1,811,0)]),
  (6233, [(38729,4,1,383,0), (43005,6,1,151,0), (49132,13,1,683,0), (59626,10,1,107,0), (67811,7,1,239,0)]),
  (6509, [(8319,12,1,139,0), (22820,5,1,167,0), (69459,6,1,643,0)]),
  (7061, [(9081,1,1,179,0), (18356,7,1,131,0), (48934,3,1,1123,0), (74213,3,1,239,0)]),
  (7153, [(10244,7,1,359,0), (59909,1,1,823,0)]),
  (7613, [(51002,5,1,131,0), (54915,5,1,419,0), (69878,1,1,127,0)]),
  (7981, [(20760,1,1,419,0), (28733,4,1,439,0), (47857,16,1,127,0), (56884,5,1,379,0)]),
  (8257, [(54643,2,1,199,0), (57534,5,1,547,0)]),
  (8441, [(8836,3,1,139,0), (11861,3,1,347,0), (17285,2,1,139,0), (24799,1,1,919,0), (44019,2,1,523,0), (62228,10,1,191,0)]),
  (8717, [(3333,2,2,263,0), (64571,3,1,991,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part24_ok : Checked (Cleared 8 23 checks part24) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part36 : List Entry := [
  (8809, [(35749,14,1,263,0)]),
  (9637, [(12669,10,1,131,0), (14591,11,1,347,0), (30759,8,1,463,0), (42496,2,1,107,0), (56215,3,1,151,0)]),
  (9913, [(18764,5,1,199,0), (31762,10,1,419,0), (38098,2,1,227,0), (62162,4,1,107,0)]),
  (10097, [(1880,2,2,487,311), (35641,1,1,251,0), (37451,3,1,1163,0)]),
  (10189, [(2276,6,2,331,1123), (25711,2,1,211,0), (26402,15,1,523,0), (56227,7,1,191,0), (67034,7,1,167,0)]),
  (10649, [(1195,2,5,107,227), (34986,2,1,359,0), (70529,3,1,191,0), (76316,1,1,211,0)]),
  (10741, [(8460,1,1,1163,0), (19677,3,1,151,0), (53690,1,1,787,0), (58703,1,1,163,0), (62717,1,1,127,0)]),
  (11017, [(2623,5,3,571,0), (32071,1,1,179,0), (36730,6,1,439,0)]),
  (11201, [(869,8,7,179,107), (23565,1,1,331,0), (44247,4,1,751,0), (55889,7,1,251,0), (57844,9,1,491,0), (67897,4,1,787,0)]),
  (11293, [(5519,9,2,419,0), (15886,11,1,859,0), (34001,1,1,139,0), (55064,1,1,263,0)]),
  (11477, [(29342,3,1,1103,0), (41898,6,1,307,0), (50246,5,1,151,0), (69511,5,1,127,0)]),
  (11569, [(10132,4,1,599,0), (22714,6,1,151,0), (34717,1,1,127,0), (52015,4,1,683,0), (55916,1,1,199,0), (62765,2,1,107,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part36_ok : Checked (Cleared 8 23 checks part36) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part48 : List Entry := [
  (12029, [(54085,1,1,443,0), (61281,10,1,151,0), (63349,4,1,163,0)]),
  (12167, [(70903,2,1,271,0)]),
  (12581, [(18845,8,1,347,0), (68456,5,1,139,0), (74630,2,1,167,0)]),
  (12949, [(88,3,10,151,839), (15332,15,1,631,0), (31311,5,1,227,0), (45866,1,1,151,0)]),
  (13133, [(26273,2,1,107,0), (27806,1,1,239,0), (40173,16,1,523,0), (42203,4,1,419,0), (54506,9,1,443,0)]),
  (13501, [(4204,4,3,211,0), (26667,10,1,191,0), (60869,6,1,127,0), (73757,3,1,107,0)]),
  (13777, [(2537,1,5,107,0), (4632,1,1,659,107), (6035,6,2,347,0), (15041,3,1,107,0), (35088,2,1,163,0), (45026,1,1,151,0), (55392,12,1,251,0), (66655,2,1,547,0)]),
  (13961, [(17604,12,1,167,0), (24271,2,1,331,0), (57005,9,1,211,0)]),
  (14237, [(2090,14,2,107,523), (4925,7,3,967,0), (14303,9,1,263,0), (35389,7,1,383,0), (43485,2,1,1151,0), (59792,8,1,811,0), (62586,3,1,131,0), (75568,6,1,107,0)]),
  (14513, [(1164,6,9,191,127), (5157,13,3,607,0), (5915,9,3,907,0)]),
  (14789, [(6086,2,3,107,0), (11603,3,2,883,0), (24229,1,1,347,0), (34916,5,1,263,0), (48250,17,1,167,0)]),
  (14881, [(5252,4,2,227,811), (19544,6,1,107,0), (22184,3,1,163,0), (22983,9,1,1031,0), (35110,2,1,167,0), (53600,3,1,331,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part48_ok : Checked (Cleared 8 23 checks part48) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part60 : List Entry := [
  (15157, [(9973,3,1,431,227), (35429,2,1,607,0), (63080,8,1,983,0)]),
  (15709, [(9960,4,2,127,0), (30749,2,1,463,0), (34602,4,1,107,0), (72072,6,1,379,0)]),
  (15893, [(2350,1,4,503,283), (25112,2,1,383,0), (56636,1,1,191,0), (63496,6,1,163,0), (63757,3,1,107,0)]),
  (16399, [
   [(1620,18,6,139,131), (1749,3,1,163,223), (1761,1,1,127,863), (1964,12,2,239,911), (2019,1,1,359,1091), (2664,2,3,463,331), (2771,1,6,859,0), (2795,5,2,379,139), (2924,6,6,619,0), (3685,1,5,151,0), (4663,2,4,199,0), (5356,5,3,127,0), (7119,12,1,739,139), (7377,3,3,431,0), (7978,2,2,131,0), (8817,11,1,227,179), (8818,2,2,127,0), (8995,10,2,227,0), (9204,3,1,251,139), (9560,9,2,883,0), (9962,1,2,367,0), (10177,7,1,811,127), (10463,1,2,163,0), (10597,4,2,431,0), (11691,1,1,1123,367)],
   [(11762,3,2,751,0), (14137,3,2,163,0), (14364,5,2,347,0), (14394,3,2,967,0), (14901,5,2,571,0), (15585,1,1,307,0), (15972,1,1,467,0), (16039,4,1,1163,0), (16311,2,1,127,0), (16375,8,1,271,0), (16499,9,1,359,0), (18083,2,1,1091,0), (19035,12,1,227,0), (19374,6,1,479,0), (19627,6,1,827,0), (19916,1,1,523,0), (19973,3,1,179,0), (19975,2,1,563,0), (20022,8,1,211,0), (21084,7,1,139,0), (21395,5,1,227,0), (22035,5,1,331,0), (22981,3,1,167,0), (23220,1,1,947,0), (24109,4,1,139,0)],
   [(24448,3,1,179,0), (24744,3,1,491,0), (26469,2,1,179,0), (26809,8,1,523,0), (27109,2,1,251,0), (27477,1,1,1031,0), (28366,5,1,983,0), (28480,2,1,139,0), (28517,6,1,107,0), (29300,15,1,599,0), (29432,11,1,239,0), (29498,4,1,151,0), (30011,2,1,223,0), (30033,10,1,239,0), (32571,2,1,151,0), (32618,4,1,383,0), (34122,2,1,443,0), (34312,1,1,307,0), (34443,9,1,251,0), (34602,9,1,487,0), (35618,5,1,151,0), (36247,7,1,127,0), (36321,8,1,467,0), (37365,1,1,179,0), (37939,5,1,719,0)],
   [(38078,1,1,431,0), (38800,1,1,863,0), (39509,10,1,883,0), (39884,8,1,523,0), (40741,4,1,167,0), (40959,4,1,907,0), (41041,1,1,479,0), (42030,20,1,43,0), (42282,1,1,683,0), (42335,5,1,359,0), (42507,1,1,227,0), (43215,1,1,307,0), (43702,8,1,199,0), (44400,5,1,911,0), (45045,4,1,587,0), (45108,4,1,211,0), (45900,2,1,163,0), (45904,2,1,503,0), (47257,6,1,443,0), (49642,6,1,331,0), (50631,3,1,307,0), (51117,1,1,379,0), (51903,5,1,463,0), (52001,10,1,167,0), (52188,6,1,503,0)],
   [(53570,6,1,127,0), (53946,1,1,131,0), (54475,9,1,283,0), (54596,6,1,239,0), (55047,5,1,239,0), (55601,8,1,107,0), (56263,11,1,443,0), (57446,2,1,751,0), (57763,5,1,307,0), (57812,6,1,571,0), (58026,1,1,191,0), (58265,5,1,419,0), (58703,4,1,443,0), (59747,5,1,167,0), (59876,6,1,859,0), (59970,14,1,127,0), (60413,3,1,283,0), (61298,14,1,383,0), (61439,5,1,151,0), (61664,1,1,911,0), (61748,1,1,107,0), (62737,7,1,463,0), (62804,2,1,683,0), (63425,5,1,131,0), (63579,3,1,127,0)],
   [(64815,5,1,163,0), (66280,1,1,359,0), (67529,3,1,211,0), (67594,8,1,271,0), (68254,2,1,127,0), (69296,5,1,1063,0), (71309,10,1,179,0), (71544,3,1,151,0), (72570,15,1,307,0), (72952,2,1,1039,0), (72957,3,1,179,0), (73001,6,1,127,0), (73788,1,1,383,0), (74017,6,1,127,0), (74091,8,1,491,0), (75078,2,1,367,0), (75668,6,1,127,0), (75989,1,1,163,0), (76093,1,1,719,0)]].flatten),
  (16537, [(51967,15,1,139,0), (55918,1,1,1103,0), (71214,2,1,479,0)]),
  (16721, [(3090,3,6,439,0), (10062,9,2,199,0), (40192,15,1,107,0), (61711,6,1,359,0), (69701,1,1,131,0)]),
  (16997, [(4661,2,4,359,0), (18939,1,1,647,0), (60415,2,1,211,0), (66199,3,1,883,0)]),
  (17089, [(37671,5,1,127,0)]),
  (17273, [(15817,1,2,839,0), (20814,7,1,191,0), (33769,2,1,307,0), (43222,1,1,727,0), (45033,23,1,139,0), (63121,10,1,151,0)]),
  (18101, [(36405,2,1,227,0), (63279,13,1,883,0)]),
  (18653, [(18361,1,2,547,0), (24935,2,1,883,0), (29063,2,1,151,0), (39921,6,1,1051,0), (43324,3,1,491,0), (47584,1,1,1187,0), (63528,5,1,179,0), (64489,1,1,367,0), (64907,6,1,251,0), (67474,11,1,499,0), (75817,3,1,419,0), (75970,4,1,479,0)]),
  (18929, [(19393,3,2,683,0), (35348,4,1,383,0), (50145,5,1,367,0), (59532,12,1,211,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part60_ok : Checked (Cleared 8 23 checks part60) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part72 : List Entry := [
  (19021, [(14900,1,2,307,0), (19641,3,2,383,0), (49853,9,1,151,0), (50190,1,1,523,0), (56339,6,1,167,0)]),
  (19297, [(64113,1,1,443,0), (64543,3,1,499,0), (65192,1,1,239,0)]),
  (19757, [(54224,1,1,311,0), (54619,5,1,1031,0), (70289,1,1,139,0), (74987,1,1,107,0)]),
  (19849, [(31958,2,1,379,0), (33654,3,1,839,0), (64500,1,1,127,0), (69612,6,1,463,0), (69701,8,1,907,0)]),
  (20309, []),
  (20401, [(662,1,4,383,263), (11327,2,1,127,263), (64268,1,1,379,0)]),
  (20861, [(13830,6,2,863,0), (14018,1,2,911,0), (57519,11,1,419,0), (61699,4,1,431,0), (68582,8,1,643,0)]),
  (20953, [(22078,2,2,227,0), (71567,1,1,131,0)]),
  (21137, [(26728,1,1,199,0), (37539,1,1,499,0), (59522,4,1,571,0), (66417,1,1,487,0)]),
  (21781, [(1892,1,10,1087,307), (22043,7,2,223,0), (26274,3,2,179,0), (31725,5,1,619,0), (49966,2,1,163,0), (72976,7,1,419,0)]),
  (22103, [
   [(208,1,6,167,443), (786,2,4,163,967), (946,2,3,563,311), (993,6,8,491,179), (1079,3,1,151,139), (1322,2,10,263,479), (1536,9,6,503,223), (2544,1,11,251,0), (2888,2,3,503,107), (3311,2,5,691,263), (3533,7,6,191,379), (3734,2,2,859,359), (3839,1,8,739,0), (4343,1,7,163,0), (4855,8,2,127,211), (4941,6,6,179,0), (5027,9,6,563,0), (6007,3,2,359,151), (6278,22,2,103,227), (7002,4,4,347,0), (7916,10,4,163,0), (8633,19,4,43,0), (8911,4,4,691,0), (9244,2,4,151,0), (11266,1,1,823,271)],
   [(12643,6,3,431,0), (12775,14,3,151,0), (14243,12,2,967,0), (14288,4,2,359,0), (15269,9,2,191,0), (15566,4,2,1063,0), (16476,9,2,919,0), (17016,1,2,107,0), (17075,1,2,167,0), (18056,5,1,503,127), (18486,2,1,271,1091), (18720,13,2,167,0), (19050,1,2,1031,0), (19135,3,2,743,0), (19413,1,1,167,151), (19566,4,1,547,139), (20306,4,2,683,0), (20425,1,1,127,907), (21082,1,2,107,0), (21808,7,2,547,0), (22182,6,2,263,0), (22305,9,1,151,251), (22904,4,2,359,0), (23210,5,1,463,191), (23780,2,2,131,0)],
   [(23829,2,2,283,0), (24348,5,2,887,0), (24414,2,2,347,0), (24896,2,2,211,0), (25145,4,1,827,131), (25359,1,2,199,0), (25401,2,2,151,0), (25844,10,1,367,167), (25889,5,2,283,0), (27133,1,2,223,0), (27395,1,2,107,0), (28946,2,1,643,0), (30133,1,1,239,0), (30999,1,1,491,0), (31617,3,1,131,0), (32544,2,1,179,0), (32974,5,1,167,0), (33411,4,1,463,0), (33490,6,1,503,0), (34442,16,1,47,0), (35103,6,1,139,0), (35270,7,1,283,0), (35436,13,1,359,0), (35705,6,1,223,0), (35737,3,1,251,0)],
   [(35761,2,1,743,0), (36292,10,1,283,0), (36927,1,1,571,0), (37453,1,1,107,0), (38097,3,1,139,0), (38352,1,1,751,0), (38399,14,1,263,0), (39306,7,1,307,0), (42537,4,1,307,0), (42617,7,1,107,0), (42785,19,1,311,0), (43590,8,1,127,0), (43913,5,1,179,0), (43945,1,1,719,0), (44947,9,1,139,0), (45028,3,1,1151,0), (45323,5,1,619,0), (45451,5,1,487,0), (46315,6,1,199,0), (47429,1,1,131,0), (47558,14,1,179,0), (47611,7,1,163,0), (47952,6,1,1039,0), (48167,6,1,271,0), (48848,2,1,307,0)],
   [(49438,1,1,199,0), (49838,4,1,643,0), (50008,1,1,479,0), (50384,5,1,131,0), (50578,11,1,607,0), (51897,2,1,883,0), (51908,6,1,383,0), (52109,1,1,223,0), (52749,4,1,211,0), (53277,8,1,211,0), (55740,15,1,379,0), (55856,1,1,367,0), (57240,6,1,151,0), (57890,1,1,107,0), (58178,4,1,883,0), (58576,1,1,223,0), (59293,2,1,331,0), (59470,2,1,1163,0), (59555,12,1,1123,0), (60040,6,1,443,0), (60551,2,1,139,0), (60630,6,1,659,0), (60709,10,1,191,0), (61232,1,1,419,0), (64070,3,1,631,0)],
   [(64155,3,1,1123,0), (64464,2,1,863,0), (65332,3,1,631,0), (67854,2,1,379,0), (70520,1,1,379,0), (71822,19,1,751,0), (72233,10,1,283,0), (72677,8,1,151,0), (72803,1,1,163,0), (72924,4,1,251,0), (73373,3,1,227,0), (75326,4,1,211,0), (76120,5,1,271,0), (76138,2,1,491,0), (76604,4,1,131,0)]].flatten),
  (22241, [(1303,17,1,43,199), (3882,6,2,419,127), (10288,3,3,863,0), (24670,11,2,1019,0), (32391,2,1,383,0), (73602,1,1,443,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part72_ok : Checked (Cleared 8 23 checks part72) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part84 : List Entry := [
  (22333, [(2610,5,2,991,631), (56375,1,1,199,0), (63425,1,1,571,0)]),
  (22609, [(5097,6,6,239,0), (13209,8,3,163,0), (19529,14,2,239,0), (23356,1,2,227,0), (33927,2,1,307,0)]),
  (22747, [(4865,5,7,191,0), (11556,2,3,239,0), (12445,1,3,151,0), (14455,20,3,83,0), (15875,2,2,163,0), (17178,2,2,199,0), (24524,16,2,1019,0), (25827,2,2,691,0), (26668,2,2,311,0), (39863,1,1,127,0), (41283,4,1,991,0), (41307,8,1,571,0), (46148,6,1,107,0), (51053,3,1,199,0), (51878,7,1,479,0), (58861,2,1,359,0), (65324,4,1,683,0), (70177,4,1,359,0), (73156,6,1,307,0)]),
  (22793, [(14448,4,1,127,199), (28724,1,2,631,0), (44935,9,1,283,0), (59118,8,1,1087,0), (63161,2,1,727,0)]),
  (23437, [(8520,6,4,751,0), (60038,12,1,211,0), (65750,1,1,151,0)]),
  (23713, [(668,1,4,127,1051), (17759,9,2,1019,0), (69403,5,1,251,0)]),
  (23897, [(8047,2,2,179,211), (15533,3,3,223,0), (30283,13,2,907,0), (32228,17,2,127,0), (32605,4,1,331,0), (42686,7,1,191,0)]),
  (24173, [(1293,3,4,191,311), (10405,3,4,311,0), (32508,8,2,127,0), (39733,15,1,163,0), (48976,9,1,263,0)]),
  (24449, [(10105,3,1,727,811), (15240,10,2,1051,223), (16745,5,3,199,0), (22074,2,2,311,0), (39430,8,1,331,0), (74155,1,1,1019,0)]),
  (24863, [(3279,7,3,283,139), (19484,11,2,379,0), (21340,13,2,307,0), (28686,7,2,419,0), (29960,10,2,271,0), (51077,1,1,191,0), (56190,9,1,199,0), (60367,4,1,331,0), (69984,9,1,307,0), (74023,17,1,83,0)]),
  (25001, [(453,1,2,311,331), (23119,6,1,227,139), (42705,9,1,379,0), (46382,9,1,1019,0)]),
  (25093, [(20973,1,2,563,0), (26929,3,2,751,0), (45176,18,1,43,0), (48178,25,1,223,0), (50651,2,1,227,0), (72801,2,1,367,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part84_ok : Checked (Cleared 8 23 checks part84) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part96 : List Entry := [
  (25369, [(10800,4,4,131,0), (23313,2,1,163,967), (43977,1,1,439,0), (57018,3,1,967,0), (68124,8,1,107,0)]),
  (25829, [(7826,14,1,151,211), (22270,3,2,227,0), (47227,5,1,683,0)]),
  (26473, [(9822,9,5,127,0), (38168,4,2,227,0), (62164,16,1,79,0), (68920,2,1,383,0), (74209,3,1,211,0)]),
  (26749, [(94,2,8,283,151), (11203,6,2,131,619)]),
  (26933, [(4744,23,9,59,0), (51425,7,1,107,0), (70622,1,1,127,0)]),
  (27301, [(1222,4,4,211,379), (2005,13,4,863,131), (43129,10,1,227,0), (59408,3,1,599,0), (76093,3,1,163,0)]),
  (28129, [(15689,3,3,239,0), (20548,11,3,439,0), (29871,4,1,239,107), (36635,10,2,107,0), (41777,1,2,151,0), (57740,4,1,131,0), (69419,16,1,419,0), (72669,5,1,167,0)]),
  (28267, [(6248,2,3,263,919), (26426,2,2,571,0), (58136,7,1,983,0), (73227,5,1,359,0)]),
  (28313, [(7050,5,7,107,0), (21268,4,1,499,139), (45097,2,2,719,0), (52126,9,1,863,0), (69282,2,1,419,0), (73246,8,1,479,0), (73927,5,1,467,0)]),
  (28451, [(22419,1,3,179,0), (34949,1,1,179,191), (37229,5,2,239,0), (62852,1,1,127,0), (69884,6,1,467,0), (72799,1,1,307,0)]),
  (28727, []),
  (28957, [(13444,2,4,139,0), (70133,3,1,227,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part96_ok : Checked (Cleared 8 23 checks part96) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part108 : List Entry := [
  (29371, []),
  (29417, [(17939,6,2,107,271), (41369,2,2,211,0), (60756,6,1,191,0), (61704,7,1,131,0)]),
  (29509, [(2269,16,3,59,167), (20904,11,1,503,163)]),
  (29647, [(17888,12,3,419,0), (27017,5,2,571,0)]),
  (29693, [(176,3,19,719,127), (22716,3,3,647,0), (24429,1,3,439,0), (58973,13,1,499,0), (60947,1,1,467,0), (63602,9,1,523,0)]),
  (29831, [(7697,1,4,107,211), (43818,4,1,547,571)]),
  (29923, [(25405,2,3,331,0), (43541,3,2,107,0)]),
  (29969, [(8024,16,7,127,0), (29911,7,2,463,0), (34428,2,1,263,839), (65590,17,1,59,0), (69528,14,1,419,0), (73014,1,1,823,0)]),
  (30061, [(17822,6,3,1103,0), (52331,3,1,379,0), (57049,10,1,643,0), (72756,7,1,199,0)]),
  (30337, [(20210,4,1,179,127), (20414,5,1,607,691), (20778,2,3,367,0), (23174,8,3,199,0), (36848,6,2,239,0), (38638,3,2,823,0), (40560,14,2,479,0), (44177,13,2,419,0), (52127,2,2,107,0), (69608,4,1,227,0), (76516,2,1,167,0)]),
  (30383, [(33970,3,2,419,0)]),
  (30521, [(34061,1,2,499,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part108_ok : Checked (Cleared 8 23 checks part108) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part120 : List Entry := [
  (30659, [
   [(6,2,2,383,167), (298,3,6,379,691), (319,2,1,127,607), (370,10,8,107,131), (407,5,2,127,271), (441,9,2,983,647), (511,1,1,127,179), (752,5,13,887,127), (909,1,7,967,503), (921,1,16,179,67), (1057,13,10,311,271), (1128,5,7,239,199), (1144,3,3,127,211), (1321,8,3,271,571), (1392,17,9,71,571), (1439,5,9,691,127), (1506,2,2,139,547), (1737,5,3,307,467), (1904,6,3,359,127), (1954,10,1,467,191), (1990,5,4,151,571), (2088,16,6,47,571), (2144,3,2,199,479), (2203,10,11,151,967), (2337,6,4,619,587)],
   [(2565,8,2,151,307), (3133,4,6,431,907), (3160,3,2,491,827), (3230,16,5,379,1091), (3288,13,1,223,307), (3389,7,3,139,191), (3437,6,3,211,431), (3465,6,3,179,211), (3556,6,4,223,139), (3635,4,2,439,283), (3792,3,5,239,523), (3801,9,5,263,971), (4142,3,2,491,107), (4160,4,1,127,863), (4330,1,2,167,263), (4366,1,4,787,967), (4559,3,4,131,643), (4684,1,12,239,0), (4695,5,3,179,139), (4698,3,1,163,211), (4705,11,3,479,179), (4749,5,2,199,139), (4763,6,3,127,1123), (4799,6,8,487,163), (4841,6,12,167,0)],
   [(4976,5,1,991,251), (5110,2,1,307,199), (5164,2,9,523,211), (5223,7,5,167,647), (5345,3,5,131,1103), (5676,0,0,0,0), (5689,3,5,587,127), (5857,8,1,571,167), (5982,1,1,227,419), (6108,2,2,1091,467), (6220,3,1,223,127), (6405,2,1,239,619), (6457,2,7,179,107), (6661,1,9,883,0), (6896,2,2,367,1051), (7204,12,8,271,0), (7283,2,1,383,131), (7355,18,4,47,523), (7449,10,8,179,0), (7496,1,5,127,191), (7585,6,1,131,163), (7685,1,3,151,211), (7753,10,3,107,139), (7867,4,6,311,523), (8024,1,7,199,0)],
   [(8290,2,4,1091,947), (8997,5,5,271,107), (9288,0,0,0,0), (9374,0,0,0,0), (9747,1,6,131,0), (9799,1,6,107,0), (9946,1,1,431,383), (9948,1,2,811,227), (10024,11,3,163,167), (10123,3,1,283,547), (10358,8,1,263,191), (10530,10,6,499,0), (10546,8,6,331,0), (10685,3,6,107,0), (10812,7,4,199,691), (10823,4,4,719,179), (10951,12,1,179,131), (11018,3,4,167,239), (11027,8,1,131,139), (11061,10,3,487,211), (11116,11,5,131,0), (11217,1,1,331,547), (11238,6,2,359,127), (11275,13,5,607,0), (11298,3,4,199,283)],
   [(11564,1,5,311,0), (11575,2,5,967,0), (11658,9,5,107,0), (11911,0,0,0,0), (12001,8,5,887,0), (12008,2,4,571,331), (12048,11,5,107,0), (12233,14,5,107,0), (12482,4,5,883,0), (12602,2,2,883,271), (12778,9,1,251,107), (12837,3,3,179,443), (13126,7,2,307,227), (13350,2,3,419,431), (13418,14,2,163,1063), (13518,7,4,563,0), (13542,3,4,739,0), (13576,1,2,139,379), (13791,4,4,383,0), (13899,1,4,191,0), (13954,9,2,163,211), (14022,1,2,619,347), (14129,4,4,839,0), (14478,2,4,659,0), (14499,2,1,1039,547)],
   [(14542,6,1,127,383), (14547,3,3,239,787), (14557,1,4,643,0), (14893,1,2,367,199), (15011,10,4,199,0), (15056,20,2,47,107), (15179,0,0,0,0), (15651,4,4,191,0), (15792,6,4,139,0), (15797,2,2,211,487), (15839,1,4,151,0), (15868,6,4,1171,0), (15904,1,4,131,0), (15946,5,4,239,0), (15974,2,4,107,0), (16032,1,3,1123,1063), (16074,2,1,131,383), (16387,14,1,307,163), (16544,11,2,163,251), (16644,1,4,419,0), (16672,9,4,131,0), (16691,12,2,599,263), (16756,11,4,107,0), (16799,7,4,383,0), (16849,2,2,443,467)],
   [(17231,7,2,227,631), (17251,3,4,431,0), (17272,4,1,227,107), (17341,2,4,251,0), (17353,3,1,379,467), (17594,3,2,547,191), (17602,7,1,467,263), (17685,7,1,227,1019), (17735,1,4,571,0), (17790,3,3,131,263), (17883,5,3,199,0), (17941,5,3,179,0), (17983,16,3,751,0), (18028,3,1,179,251), (18090,1,3,211,0), (18316,1,3,859,0), (18408,10,3,191,0), (18495,1,3,163,0), (18498,1,3,607,0), (18531,2,3,167,0), (18559,3,3,839,0), (18610,3,3,239,0), (18708,1,3,151,0), (18827,7,3,827,0), (19077,2,3,107,0)],
   [(19080,4,3,431,0), (19100,3,1,131,563), (19237,8,3,307,0), (19395,11,1,467,1063), (19505,2,3,107,0), (19581,9,3,263,0), (19583,13,3,743,0), (19709,8,2,199,227), (19771,5,3,283,0), (19850,5,3,307,0), (19899,6,3,131,0), (20065,6,3,227,0), (20183,3,3,163,0), (20273,3,3,631,0), (20653,11,2,359,311), (20678,2,2,347,307), (20703,2,1,223,151), (20740,8,3,139,0), (20855,0,0,0,0), (21087,6,3,151,0), (21446,3,1,1163,499), (21448,9,3,571,0), (21696,18,3,127,0), (21920,3,3,107,0), (21925,2,3,491,0)],
   [(22061,1,3,131,0), (22090,3,3,571,0), (22150,1,1,547,1123), (22327,4,3,719,0), (22507,6,2,607,151), (22515,9,1,223,107), (22526,3,3,503,0), (22858,2,2,163,751), (22895,6,3,643,0), (23053,5,3,739,0), (23310,7,3,383,0), (23328,1,3,727,0), (23411,2,2,367,811), (23502,1,3,131,0), (23576,1,3,211,0), (23712,2,2,271,1051), (23733,3,2,191,647), (23802,4,1,1171,487), (23813,6,3,127,0), (23931,7,2,107,139), (24134,17,3,59,0), (24254,2,1,271,127), (24333,13,1,151,599), (24391,1,1,251,271), (24547,6,3,167,0)],
   [(24575,6,1,127,131), (24659,2,3,211,0), (24706,2,1,499,131), (24728,1,1,179,167), (24785,1,3,599,0), (24991,9,3,347,0), (25009,3,2,179,331), (25240,6,3,307,0), (25396,9,1,463,167), (25398,3,3,223,0), (25404,4,1,223,107), (25409,15,1,523,439), (25432,1,3,547,0), (25454,8,3,823,0), (25508,14,3,331,0), (25562,3,3,163,0), (25680,5,3,127,0), (25696,8,3,659,0), (25803,6,3,211,0), (25917,8,3,683,0), (25924,11,3,1151,0), (25985,6,1,739,823), (26186,5,1,1151,331), (26349,8,3,431,0), (26398,12,1,1087,167)],
   [(26416,10,3,359,0), (26485,8,3,131,0), (26524,8,3,271,0), (26526,1,3,547,0), (26550,3,1,503,443), (26819,2,1,619,163), (26830,8,1,191,271), (26897,2,2,199,0), (27197,1,2,1051,0), (27258,5,2,467,0), (27356,2,2,379,0), (27529,5,2,571,0), (27641,1,2,271,0), (27677,1,2,919,0), (27696,4,2,947,0), (27730,15,2,383,0), (27819,13,2,199,0), (27884,4,2,691,0), (27978,5,2,283,0), (27989,1,2,107,0), (28065,2,2,107,0), (28158,8,2,227,0), (28202,6,2,739,0), (28218,1,2,131,0), (28325,10,2,571,0)],
   [(28556,12,2,167,0), (28835,21,2,103,0), (28905,13,2,227,0), (29022,10,2,311,0), (29252,6,2,991,0), (29874,6,2,503,0), (30005,15,1,599,107), (30234,6,2,211,0), (30295,3,2,211,0), (30302,3,2,251,0), (30321,3,2,239,0), (30331,4,2,487,0), (30357,4,2,491,0), (30474,14,2,523,0), (30479,1,2,223,0), (30765,8,1,223,139), (30772,6,2,131,0), (30826,1,2,991,0), (30850,9,2,251,0), (30881,3,2,331,0), (30991,1,2,127,0), (31069,1,1,719,223), (31167,3,1,139,347), (31242,4,2,179,0), (31362,1,2,131,0)],
   [(31412,2,2,383,0), (31532,2,1,131,307), (31649,5,1,127,131), (31778,10,2,191,0), (31817,1,2,223,0), (31860,1,2,227,0), (32148,1,2,131,0), (32396,6,2,167,0), (32417,10,2,223,0), (32475,2,1,163,331), (32509,1,1,367,127), (32548,2,2,811,0), (32647,1,2,239,0), (32712,1,2,311,0), (32714,6,2,151,0), (32819,10,2,919,0), (32830,2,2,191,0), (32835,3,1,139,227), (32902,1,1,151,347), (33106,17,2,179,0), (33247,2,2,331,0), (33422,3,1,179,499), (33564,4,2,167,0), (33587,2,2,467,0), (33712,0,0,0,0)],
   [(33779,2,1,163,127), (33958,9,2,227,0), (34028,8,1,263,503), (34344,1,2,367,0), (34433,5,2,167,0), (34597,3,2,883,0), (34639,3,2,911,0), (34686,2,2,499,0), (35279,2,2,1039,0), (35498,2,1,127,619), (35538,1,2,139,0), (35602,5,2,167,0), (35711,1,2,331,0), (35877,5,2,263,0), (35984,6,2,251,0), (36054,1,2,223,0), (36083,1,2,199,0), (36143,1,1,751,191), (36161,9,2,107,0), (36459,2,1,191,1039), (36644,1,1,647,223), (36665,3,2,307,0), (36705,5,2,251,0), (36713,2,2,163,0), (36922,7,2,547,0)],
   [(37118,3,2,1063,0), (37150,3,2,347,0), (37255,8,2,163,0), (37258,1,2,179,0), (37294,3,2,191,0), (37488,3,2,271,0), (37571,3,2,131,0), (37688,1,2,311,0), (37737,15,2,739,0), (37949,2,2,227,0), (38021,3,2,491,0), (38070,2,2,167,0), (38086,6,2,199,0), (38158,4,2,463,0), (38252,5,2,347,0), (38263,8,2,479,0), (38397,4,2,359,0), (38522,4,1,643,379), (38553,12,2,263,0), (38589,4,1,107,167), (38665,4,2,251,0), (38699,19,2,79,0), (38710,12,2,239,0), (38788,2,2,739,0), (39247,6,1,251,131)],
   [(39251,7,2,139,0), (39443,4,2,211,0), (39731,2,2,139,0), (39746,1,2,131,0), (39825,2,2,503,0), (39850,6,2,107,0), (39937,11,2,971,0), (40038,16,1,443,379), (40208,2,1,487,547), (40261,7,2,347,0), (40326,14,1,223,227), (40328,2,2,443,0), (40577,3,2,167,0), (40621,2,2,379,0), (40725,9,2,127,0), (40931,12,2,131,0), (40989,1,2,163,0), (41253,2,2,359,0), (41284,3,2,659,0), (41575,4,2,1103,0), (41615,14,2,131,0), (41660,1,2,151,0), (41828,4,1,439,463), (41836,1,2,263,0), (42020,5,2,211,0)],
   [(42034,12,1,491,127), (42132,6,1,383,863), (42157,19,2,331,0), (42259,1,2,1063,0), (42280,2,2,811,0), (42338,3,2,751,0), (42396,9,1,251,547), (42446,1,1,239,191), (42464,3,2,107,0), (42475,3,2,683,0), (42551,3,2,179,0), (42898,5,2,107,0), (43235,4,2,179,0), (43430,0,0,0,0), (43488,6,2,107,0), (43575,1,2,167,0), (43645,0,0,0,0), (43745,5,2,739,0), (43806,6,1,491,151), (44008,2,1,107,179), (44225,14,1,163,131), (44245,12,2,179,0), (44339,12,2,263,0), (44373,13,1,359,1103), (44502,8,2,227,0)],
   [(44515,2,2,127,0), (44550,9,1,743,239), (44809,8,2,251,0), (44815,3,2,383,0), (44930,2,2,683,0), (44973,1,2,251,0), (44992,1,2,263,0), (44997,6,2,1103,0), (45071,7,2,359,0), (45091,7,2,487,0), (45292,2,2,107,0), (45306,7,1,607,107), (45496,2,2,647,0), (45512,6,1,419,491), (45574,8,2,283,0), (45682,12,2,467,0), (45823,23,2,487,0), (46272,4,2,379,0), (46546,3,2,719,0), (46595,6,2,223,0), (46731,5,2,163,0), (47136,5,1,199,227), (47193,2,2,479,0), (47253,10,2,467,0), (47282,1,2,179,0)],
   [(47342,6,2,887,0), (47464,6,2,827,0), (47629,8,2,311,0), (47873,1,2,223,0), (47913,3,2,311,0), (47924,3,2,839,0), (47987,18,2,107,0), (47992,4,2,131,0), (48228,7,2,443,0), (48347,5,2,151,0), (48357,6,2,599,0), (48416,9,2,839,0), (48522,2,2,179,0), (48533,1,2,107,0), (48545,3,2,163,0), (48768,1,2,743,0), (48965,1,1,839,367), (49117,13,2,1151,0), (49525,3,2,647,0), (49572,2,2,107,0), (49706,5,2,151,0), (49731,1,2,823,0), (49767,6,2,131,0), (49773,26,2,59,0), (49883,18,2,139,0)],
   [(50143,3,2,479,0), (50183,5,2,227,0), (50303,6,2,983,0), (50666,13,2,587,0), (50901,5,2,283,0), (51040,22,2,59,0), (51118,4,1,467,211), (51177,2,2,107,0), (51183,3,2,139,0), (51384,1,2,139,0), (51389,3,2,1103,0), (51424,1,2,167,0), (51471,0,0,0,0), (51481,10,1,139,239), (51976,3,2,811,0), (52023,2,2,227,0), (52199,10,1,179,587), (52241,2,2,139,0), (52399,1,2,163,0), (52575,3,1,179,127), (52694,1,2,211,0), (52711,6,2,751,0), (52718,0,0,0,0), (52781,5,2,211,0), (52810,2,2,631,0)],
   [(52857,4,2,383,0), (52893,1,2,307,0), (52967,2,2,859,0), (53128,2,1,379,607), (53280,2,2,523,0), (53292,1,2,283,0), (53300,19,2,47,0), (53379,5,2,311,0), (53517,4,2,307,0), (53528,12,2,239,0), (53533,17,2,151,0), (53833,15,1,179,0), (53893,11,1,311,0), (53962,6,1,263,0), (54037,8,1,739,0), (54044,8,1,163,0), (54209,9,1,727,0), (54392,2,1,383,0), (54580,5,1,283,0), (54619,8,1,827,0), (54690,5,1,131,0), (54724,10,1,131,0), (54825,0,0,0,0), (55021,2,1,139,0), (55042,1,1,307,0)],
   [(55278,5,1,467,0), (55395,6,1,359,0), (55436,6,1,127,0), (55437,1,1,211,0), (55578,6,1,971,0), (55771,0,0,0,0), (55948,5,1,911,0), (56196,17,1,547,0), (56199,1,1,1031,0), (56286,4,1,983,0), (56312,5,1,227,0), (56601,1,1,167,0), (56843,11,1,179,0), (56888,5,1,491,0), (56999,2,1,251,0), (57076,1,1,683,0), (57092,3,1,211,0), (57112,6,1,167,0), (57146,5,1,383,0), (57317,7,1,163,0), (57360,1,1,1163,0), (57501,2,1,251,0), (57541,3,1,307,0), (57609,2,1,167,0), (57786,2,1,211,0)],
   [(57794,8,1,131,0), (57873,16,1,103,0), (58027,6,1,547,0), (58092,4,1,179,0), (58228,1,1,383,0), (58253,16,1,47,0), (58262,3,1,199,0), (58376,3,1,359,0), (58439,7,1,211,0), (58533,8,1,307,0), (58674,6,1,467,0), (58911,2,1,131,0), (59113,10,1,107,0), (59220,10,1,107,0), (59283,6,1,167,0), (59359,10,1,179,0), (59449,2,1,307,0), (59479,3,1,239,0), (59484,2,1,271,0), (59703,4,1,179,0), (59782,1,1,251,0), (59811,5,1,443,0), (59849,9,1,919,0), (59909,9,1,307,0), (60180,2,1,239,0)],
   [(60236,2,1,347,0), (60509,1,1,263,0), (60554,11,1,163,0), (60675,4,1,127,0), (60677,2,1,307,0), (60954,6,1,283,0), (60972,5,1,839,0), (61022,7,1,431,0), (61171,3,1,647,0), (61254,2,1,751,0), (61275,0,0,0,0), (61424,11,1,1051,0), (61453,4,1,151,0), (61521,11,1,719,0), (61658,14,1,131,0), (61691,4,1,127,0), (61897,8,1,127,0), (61975,5,1,179,0), (62056,5,1,251,0), (62134,3,1,347,0), (62139,1,1,179,0), (62181,2,1,223,0), (62340,8,1,179,0), (62369,6,1,283,0), (62450,4,1,107,0)],
   [(62481,3,1,347,0), (62497,1,1,179,0), (62516,12,1,127,0), (62563,3,1,163,0), (62653,4,1,211,0), (62986,1,1,191,0), (63184,1,1,331,0), (63220,17,1,47,0), (63233,3,1,271,0), (63491,5,1,167,0), (63531,3,1,223,0), (63546,8,1,223,0), (63625,5,1,139,0), (63754,3,1,223,0), (63831,3,1,607,0), (63900,5,1,151,0), (63902,3,1,131,0), (63936,3,1,251,0), (63985,5,1,239,0), (64027,0,0,0,0), (64149,9,1,227,0), (64236,4,1,131,0), (64435,6,1,223,0), (64690,1,1,107,0), (64695,11,1,131,0)],
   [(64829,1,1,419,0), (64836,7,1,251,0), (64923,5,1,127,0), (65129,6,1,599,0), (65306,1,1,467,0), (65372,9,1,107,0), (65397,3,1,367,0), (65400,11,1,311,0), (65411,4,1,863,0), (65847,6,1,647,0), (65923,13,1,127,0), (65928,1,1,163,0), (65947,5,1,647,0), (65990,4,1,223,0), (66223,9,1,223,0), (66252,7,1,359,0), (66398,10,1,167,0), (66405,5,1,139,0), (66427,2,1,311,0), (66478,0,0,0,0), (66558,1,1,263,0), (66617,5,1,163,0), (66670,10,1,251,0), (66705,1,1,883,0), (66811,3,1,1039,0)],
   [(66886,8,1,719,0), (66970,6,1,191,0), (67286,4,1,859,0), (67375,2,1,127,0), (67732,2,1,263,0), (67819,2,1,131,0), (67956,5,1,223,0), (68387,1,1,151,0), (68463,3,1,491,0), (68573,5,1,163,0), (68622,14,1,107,0), (68643,2,1,139,0), (68730,1,1,211,0), (68779,6,1,823,0), (68801,4,1,167,0), (68814,4,1,571,0), (68868,13,1,463,0), (68879,1,1,607,0), (68955,4,1,503,0), (69105,6,1,151,0), (69132,2,1,167,0), (69171,9,1,823,0), (69400,11,1,107,0), (69558,4,1,139,0), (69576,1,1,367,0)],
   [(69703,0,0,0,0), (69707,2,1,743,0), (69876,1,1,131,0), (69931,1,1,239,0), (70010,1,1,139,0), (70048,1,1,151,0), (70062,6,1,307,0), (70064,4,1,199,0), (70236,8,1,223,0), (70294,5,1,211,0), (70412,2,1,863,0), (70588,9,1,443,0), (71062,2,1,523,0), (71142,5,1,619,0), (71182,18,1,947,0), (71246,5,1,683,0), (71315,4,1,643,0), (71375,3,1,127,0), (71810,0,0,0,0), (72127,2,1,359,0), (72132,1,1,167,0), (72145,1,1,367,0), (72221,1,1,1091,0), (72349,10,1,503,0), (72421,3,1,487,0)],
   [(72545,1,1,1103,0), (72713,0,0,0,0), (72832,1,1,587,0), (72884,6,1,719,0), (72957,2,1,307,0), (73081,13,1,971,0), (73116,11,1,211,0), (73239,14,1,163,0), (73242,13,1,487,0), (73443,4,1,727,0), (73550,3,1,211,0), (73608,2,1,499,0), (73915,1,1,163,0), (73960,0,0,0,0), (74038,7,1,503,0), (74132,0,0,0,0), (74189,5,1,139,0), (74197,6,1,107,0), (74266,9,1,359,0), (74464,2,1,463,0), (74591,1,1,251,0), (74630,12,1,811,0), (74678,7,1,151,0), (75032,14,1,163,0), (75260,5,1,887,0)],
   [(75694,7,1,443,0), (75939,11,1,359,0), (76077,6,1,431,0), (76294,6,1,199,0), (76398,2,1,151,0), (76680,3,1,1051,0), (76793,5,1,503,0), (76908,4,1,587,0)]].flatten),
  (31211, [(4046,1,3,139,131), (11915,6,1,179,127), (17500,2,3,107,307), (37135,4,2,1187,0), (48252,1,2,151,0), (60971,5,1,167,0), (62364,12,1,443,0), (62809,6,1,211,0), (74705,4,1,179,0)]),
  (31303, [(9155,5,1,883,443), (10893,11,2,163,127), (12385,3,2,907,167), (48352,18,2,823,0), (53563,4,2,563,0), (55900,8,1,503,0)]),
  (31441, [(5525,1,11,283,0), (64748,1,1,151,0)]),
  (31579, [(27864,9,1,379,911), (54787,2,2,683,0)]),
  (31763, []),
  (32177, [(20643,16,3,47,0), (34827,4,1,827,139), (46397,1,2,283,0), (66276,5,1,167,0)]),
  (32407, [(45183,1,2,107,0)]),
  (32729, [(16849,4,3,167,443), (44202,13,2,191,0), (51893,1,2,367,0), (52853,3,1,983,431)]),
  (32821, [(19272,11,4,131,0), (71399,4,1,179,0)]),
  (32867, []),
  (32959, [(21837,4,2,131,227), (22202,3,3,127,0), (31447,4,2,127,0), (41440,2,2,211,0), (57926,1,2,107,0), (73314,5,1,139,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part120_ok : Checked (Cleared 8 23 checks part120) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part132 : List Entry := [
  (33097, [(13674,4,5,127,0), (37259,9,2,691,0)]),
  (33281, [(665,5,3,179,919), (17583,2,4,251,0), (37331,4,2,463,0), (55176,1,1,647,211), (58336,1,1,131,631), (62613,14,2,127,0), (73147,3,1,271,0), (75520,2,1,191,0)]),
  (33373, [(55241,12,2,1091,0), (62127,12,2,263,0), (62233,2,1,107,139), (67786,4,1,479,0)]),
  (33419, [(12664,13,1,127,311), (35109,2,2,379,0), (52868,4,2,179,0)]),
  (33511, [
   [(387,12,4,151,107), (405,2,12,419,751), (670,1,12,131,151), (723,5,3,163,223), (802,14,4,443,151), (850,6,8,127,883), (887,12,1,211,479), (1019,2,3,191,151), (1086,10,2,883,599), (1217,11,3,211,743), (1272,1,3,239,139), (1578,7,7,179,379), (1591,5,1,431,191), (2088,1,2,311,223), (2180,4,6,967,227), (2218,4,3,151,163), (2266,1,1,1031,127), (2285,9,1,191,467), (2352,1,5,431,419), (2455,7,6,211,179), (2494,3,8,131,107), (2547,2,2,191,131), (2935,1,9,647,503), (3268,5,1,223,439), (3307,4,4,127,691)],
   [(3544,8,6,167,191), (3642,4,10,911,571), (3702,12,18,131,0), (3870,9,17,271,0), (4429,2,5,827,439), (4660,1,5,811,467), (4757,4,9,1039,1151), (4769,5,4,139,167), (5242,5,10,463,383), (5371,3,2,739,487), (5749,3,11,587,179), (5792,16,1,283,503), (6545,8,3,151,131), (6683,18,1,239,367), (6841,14,4,751,131), (6984,1,7,619,367), (6999,2,6,283,107), (7056,8,3,283,199), (7426,0,0,0,0), (7552,8,8,167,487), (7555,6,3,223,563), (7644,1,1,167,491), (8120,5,3,283,251), (8223,17,5,43,659), (8323,1,3,211,311)],
   [(8575,8,3,127,163), (8788,14,5,431,311), (8858,1,8,827,0), (9189,13,2,331,751), (9261,8,2,227,127), (9263,2,7,283,0), (9464,5,7,379,0), (9490,2,2,139,131), (9559,15,7,139,0), (9632,9,1,331,127), (9771,7,7,131,0), (10264,10,2,211,283), (10482,6,4,863,419), (10517,4,5,1187,151), (10737,9,3,239,131), (11305,10,6,127,0), (11328,6,6,179,0), (11336,9,6,911,0), (11456,15,3,523,263), (11597,2,6,863,0), (11844,0,0,0,0), (11979,8,1,379,727), (12058,1,4,971,199), (12237,15,5,443,751), (12341,16,6,139,0)],
   [(12446,1,6,263,0), (12451,3,4,719,167), (12543,1,4,191,179), (12838,1,5,863,0), (13004,1,5,107,0), (13029,1,4,643,919), (13266,2,5,643,0), (13383,11,5,127,0), (13502,1,2,367,263), (13747,6,5,499,0), (13885,2,4,107,787), (14085,5,2,491,163), (14100,0,0,0,0), (14123,15,5,607,0), (14220,7,1,947,563), (14258,10,2,167,227), (14429,0,0,0,0), (14524,11,5,467,0), (14538,8,5,359,0), (14595,6,1,631,983), (14687,1,5,131,0), (15163,1,3,179,431), (15265,4,5,347,0), (15349,6,1,139,503), (15398,5,5,107,0)],
   [(15579,14,3,251,607), (15769,6,5,251,0), (15863,1,5,379,0), (15910,8,3,107,163), (15940,9,3,131,523), (15963,3,5,523,0), (16115,1,4,499,0), (16365,2,4,151,0), (16401,14,4,1187,0), (16530,1,2,127,163), (16602,2,4,271,0), (16697,5,4,163,0), (16766,8,4,107,0), (17084,6,4,191,0), (17153,1,4,743,0), (17405,2,4,839,0), (17431,4,4,211,0), (17606,8,1,239,827), (17673,1,4,127,0), (17815,4,2,163,271), (17901,1,1,223,163), (18044,2,4,127,0), (18122,1,4,163,0), (18150,21,4,43,0), (18164,5,4,163,0)],
   [(18529,3,2,211,131), (18644,18,4,227,0), (18813,6,2,271,223), (18821,14,2,359,179), (19108,3,4,1151,0), (19125,3,4,419,0), (19283,6,2,251,139), (19362,5,4,307,0), (19374,1,4,359,0), (19479,4,2,139,227), (19942,3,4,467,0), (19968,4,4,823,0), (19977,3,4,683,0), (20034,1,2,887,107), (20495,4,4,479,0), (20710,6,4,271,0), (20794,2,4,1091,0), (21003,3,1,199,571), (21062,4,1,131,127), (21358,2,3,211,0), (21384,8,3,179,0), (21653,3,3,1051,0), (21702,4,3,223,0), (21715,2,3,283,0), (22121,10,3,443,0)],
   [(22188,4,3,191,0), (22192,2,3,167,0), (22341,10,2,863,139), (22430,13,1,919,487), (22505,1,3,907,0), (22562,5,3,631,0), (22594,1,3,139,0), (22823,1,3,307,0), (22833,1,1,947,467), (22849,1,3,163,0), (23181,15,2,139,443), (23462,2,1,151,439), (23517,6,2,131,983), (23637,5,3,107,0), (23668,2,3,139,0), (23669,9,3,131,0), (23846,3,3,239,0), (23898,4,3,719,0), (24096,12,2,983,947), (24205,0,0,0,0), (24535,4,3,743,0), (24540,1,1,139,239), (24721,3,3,139,0), (25667,7,3,311,0), (26205,3,3,131,0)],
   [(26240,4,2,227,107), (26246,7,1,1031,227), (26635,12,2,223,311), (26727,4,2,383,823), (26776,16,3,103,0), (26888,7,3,271,0), (27223,3,3,139,0), (28356,5,3,1163,0), (28548,1,3,1123,0), (28749,1,3,379,0), (28828,1,3,223,0), (28866,8,3,211,0), (28943,5,3,191,0), (28995,8,3,199,0), (29027,1,3,967,0), (29465,4,3,431,0), (29627,15,1,179,479), (29975,1,3,199,0), (30133,5,1,131,251), (30139,9,1,659,571), (30186,4,2,347,223), (30210,4,1,191,271), (30386,10,3,487,0), (30435,2,3,331,0), (30500,1,3,127,0)],
   [(30670,15,3,107,0), (30684,2,3,107,0), (31036,1,2,271,599), (31437,9,3,431,0), (31575,1,3,907,0), (31707,2,3,367,0), (31764,9,3,251,0), (32011,13,2,619,0), (32094,9,1,223,1123), (32146,8,2,131,0), (32340,1,2,307,0), (32382,8,2,487,0), (32392,7,1,563,251), (32449,1,2,971,0), (32489,3,2,983,0), (32508,5,2,163,0), (32512,2,2,491,0), (32576,6,1,607,691), (32647,1,1,307,751), (32650,20,1,523,647), (32813,2,2,739,0), (32848,7,2,151,0), (32971,5,2,151,0), (33372,1,2,383,0), (33556,8,2,179,0)],
   [(33567,8,2,827,0), (33725,5,2,491,0), (33751,2,2,571,0), (33817,4,2,443,0), (33851,5,2,1087,0), (34280,9,2,131,0), (34542,1,2,151,0), (34548,1,2,139,0), (34688,1,2,347,0), (34834,4,2,151,0), (34963,10,2,251,0), (35161,6,2,283,0), (35174,7,2,251,0), (35227,4,2,811,0), (35285,1,2,647,0), (35846,24,2,59,0), (35933,1,2,463,0), (36052,1,2,151,0), (36163,2,2,191,0), (36210,4,1,211,179), (36236,4,2,331,0), (36368,1,2,167,0), (36464,1,2,179,0), (36589,4,2,367,0), (36661,13,2,131,0)],
   [(36918,2,2,467,0), (36933,5,2,431,0), (37220,4,2,311,0), (37520,2,2,263,0), (37586,2,2,163,0), (37879,11,2,271,0), (37987,8,2,571,0), (38117,0,0,0,0), (38208,16,2,191,0), (38340,3,1,1103,271), (38442,6,2,127,0), (38472,1,2,503,0), (38739,4,2,379,0), (38848,2,2,547,0), (38940,3,2,883,0), (39152,4,1,167,211), (39186,2,2,683,0), (39232,9,2,463,0), (39449,1,1,751,1087), (39573,15,2,1039,0), (39664,1,2,967,0), (39943,7,2,251,0), (39986,3,2,503,0), (40144,3,1,107,439), (40364,3,1,443,191)],
   [(40588,7,2,443,0), (40854,9,2,587,0), (41190,10,2,107,0), (41298,3,1,431,619), (41324,3,2,127,0), (41735,7,2,131,0), (41809,3,2,179,0), (41864,6,1,211,151), (42091,2,2,283,0), (42150,2,2,163,0), (42411,19,2,439,0), (42417,8,2,883,0), (42502,5,2,503,0), (42801,10,2,127,0), (42824,8,2,443,0), (43133,5,2,139,0), (43440,3,2,751,0), (43727,2,2,619,0), (43817,7,2,107,0), (44093,3,1,1039,223), (44136,3,2,179,0), (44487,2,2,107,0), (44544,3,2,947,0), (44548,5,2,167,0), (44561,14,2,431,0)],
   [(44601,5,1,199,1091), (44604,3,2,839,0), (44647,5,1,631,911), (44968,2,2,127,0), (45091,8,2,239,0), (45227,6,2,199,0), (45375,7,2,739,0), (45408,4,2,1151,0), (45547,4,2,683,0), (45734,6,1,191,839), (46029,3,2,107,0), (46550,3,2,283,0), (46551,2,1,163,827), (46626,6,1,691,1163), (47085,5,2,251,0), (47118,7,2,283,0), (47138,7,2,127,0), (47174,5,2,179,0), (47296,1,2,271,0), (47519,7,2,127,0), (47558,2,1,251,107), (47668,3,2,223,0), (47812,5,2,439,0), (47884,4,1,127,223), (48179,1,2,251,0)],
   [(48270,2,2,127,0), (48271,1,2,691,0), (48522,16,2,191,0), (48573,10,2,107,0), (48590,2,1,419,383), (48666,2,1,691,683), (48797,17,2,71,0), (48828,5,1,911,283), (48832,5,2,139,0), (48946,5,1,491,227), (49051,18,1,211,419), (49167,3,2,859,0), (49446,6,2,239,0), (49833,1,2,419,0), (50185,1,1,127,463), (50323,1,2,643,0), (50363,3,2,251,0), (50512,3,2,283,0), (50572,0,0,0,0), (50670,2,2,263,0), (50707,1,2,227,0), (50736,7,2,251,0), (50980,4,2,211,0), (51002,4,2,179,0), (51114,4,2,1171,0)],
   [(51272,3,2,107,0), (51458,2,2,823,0), (51510,4,2,167,0), (51544,1,2,499,0), (52112,6,2,431,0), (52120,3,2,251,0), (52329,2,2,467,0), (52602,1,2,307,0), (52632,3,2,467,0), (52736,6,1,491,151), (52863,5,2,139,0), (53043,12,2,307,0), (53185,1,2,419,0), (53333,6,2,163,0), (53345,0,0,0,0), (53517,7,2,211,0), (53522,15,2,151,0), (53646,6,2,1031,0), (53760,3,2,307,0), (54081,9,2,743,0), (54147,1,2,139,0), (54290,2,2,199,0), (54657,4,2,379,0), (55142,1,1,223,271), (55187,2,2,107,0)],
   [(55202,4,2,139,0), (55222,17,1,43,443), (55440,3,2,139,0), (55497,18,1,811,907), (55695,0,0,0,0), (55718,1,2,1163,0), (55746,5,2,271,0), (55790,6,2,211,0), (55999,2,2,839,0), (56013,24,2,167,0), (56201,17,2,271,0), (56219,4,1,1091,139), (56400,0,0,0,0), (56631,5,2,227,0), (56742,1,2,167,0), (56760,7,1,251,107), (56773,3,1,1031,619), (57186,8,2,431,0), (57620,6,2,1019,0), (57663,4,1,127,379), (57853,11,2,683,0), (57876,4,2,971,0), (57882,1,2,683,0), (58375,4,2,563,0), (58584,6,2,179,0)],
   [(58611,2,2,107,0), (58705,2,2,211,0), (58708,6,1,727,491), (58819,1,2,947,0), (58824,3,2,131,0), (58891,0,0,0,0), (58906,16,2,139,0), (59155,1,2,151,0), (59178,6,2,379,0), (59227,1,2,131,0), (59244,1,2,431,0), (59258,11,2,811,0), (59297,1,2,823,0), (59528,1,2,499,0), (59614,8,1,907,331), (59684,5,2,587,0), (59922,9,2,647,0), (59966,2,2,367,0), (60001,5,2,131,0), (60114,1,1,491,131), (60471,6,1,419,647), (60483,11,2,967,0), (60557,4,2,571,0), (60703,12,2,139,0), (60734,7,1,139,311)],
   [(60892,17,2,79,0), (61121,7,2,311,0), (61232,11,2,1187,0), (61619,4,2,223,0), (61758,0,0,0,0), (61810,4,2,307,0), (61924,3,2,227,0), (62025,3,2,127,0), (62254,7,2,587,0), (62303,14,2,163,0), (62326,1,1,151,683), (62363,1,2,571,0), (62430,4,2,139,0), (62455,6,2,251,0), (62718,5,1,151,127), (62927,1,2,547,0), (63128,13,2,191,0), (63769,1,2,487,0), (64229,13,1,647,0), (64255,2,1,359,0), (64267,1,1,827,0), (64484,0,0,0,0), (64949,3,1,211,0), (65422,5,1,719,0), (65489,7,1,647,0)],
   [(65677,12,1,787,0), (65762,15,1,239,0), (65929,5,1,139,0), (65946,2,1,167,0), (66207,1,1,163,0), (66376,3,1,719,0), (66410,8,1,691,0), (67119,2,1,431,0), (67320,2,1,127,0), (67486,2,1,359,0), (67592,2,1,139,0), (67669,2,1,131,0), (67811,3,1,139,0), (67841,19,1,107,0), (67901,6,1,107,0), (68064,1,1,151,0), (68171,8,1,131,0), (68266,1,1,131,0), (68475,5,1,179,0), (68495,15,1,139,0), (68615,4,1,131,0), (68890,9,1,199,0), (68972,4,1,503,0), (69215,1,1,571,0), (69630,1,1,163,0)],
   [(69746,10,1,599,0), (69899,3,1,127,0), (70000,6,1,239,0), (70160,10,1,199,0), (70195,1,1,463,0), (70232,15,1,347,0), (70344,2,1,619,0), (70361,4,1,359,0), (70803,23,1,103,0), (71026,11,1,1091,0), (71095,1,1,263,0), (71178,2,1,151,0), (71204,8,1,1091,0), (71239,6,1,659,0), (71275,4,1,191,0), (71309,8,1,599,0), (71355,13,1,659,0), (71357,12,1,151,0), (71405,5,1,827,0), (71568,2,1,907,0), (72107,2,1,887,0), (72512,1,1,1087,0), (72668,19,1,887,0), (72769,4,1,223,0), (73109,5,1,1051,0)],
   [(73210,5,1,283,0), (73245,1,1,107,0), (73314,3,1,107,0), (73420,7,1,1163,0), (73597,17,1,151,0), (73884,0,0,0,0), (73901,1,1,599,0), (74113,2,1,919,0), (74171,1,1,563,0), (74443,7,1,127,0), (74458,2,1,331,0), (74592,5,1,191,0), (74718,3,1,163,0), (74893,8,1,379,0), (75022,9,1,307,0), (75569,4,1,439,0), (75766,2,1,983,0), (75925,9,1,163,0), (76263,10,1,139,0), (76264,6,1,787,0), (76473,17,1,67,0), (76579,7,1,179,0), (76716,10,1,167,0), (76768,17,1,151,0), (76782,1,1,167,0)],
   [(76798,0,0,0,0), (76828,5,1,631,0), (76917,5,1,859,0), (76934,9,1,1051,0), (76940,7,1,151,0), (76951,21,1,107,0)]].flatten),
  (33557, [(3468,1,1,107,727), (17016,2,1,599,1031)]),
  (33833, [(47606,10,2,367,0)]),
  (34063, [(3760,2,4,239,139), (14462,9,2,263,167), (28956,2,2,1151,659), (50640,6,2,347,0), (72911,11,1,367,0)]),
  (34109, [(3969,3,11,443,859), (20265,2,4,439,0), (55654,1,2,383,0)]),
  (34201, [(14677,16,4,971,199), (16961,7,4,107,0), (39838,2,2,211,0), (49040,5,2,347,0)]),
  (34247, [(18242,7,2,263,199), (18458,19,4,179,0), (19426,4,1,251,151), (67723,6,1,307,0)]),
  (34339, [(56749,1,2,503,0), (64437,14,2,131,0), (73111,4,1,131,0), (75660,3,1,311,0), (76178,4,1,443,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part132_ok : Checked (Cleared 8 23 checks part132) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part144 : List Entry := [
  (34477, [(10472,4,7,419,0), (57561,6,1,431,211), (65016,1,2,971,0)]),
  (34753, [(22463,1,3,107,607), (75121,5,1,179,0)]),
  (35029, []),
  (35213, [(14560,7,4,751,131), (21432,3,4,251,0)]),
  (35443, [(602,5,12,823,179), (20588,1,4,131,0), (31767,2,3,383,0), (34691,2,3,283,0), (51176,2,1,467,283), (75757,4,1,151,0)]),
  (35489, [(46078,2,2,223,0), (51117,5,2,607,0), (70596,2,2,907,0)]),
  (35627, [(8584,3,5,367,151), (13902,10,5,503,167), (49907,10,2,751,0), (62452,1,2,367,0), (65576,3,2,739,0)]),
  (35719, [(13747,2,6,107,0), (16281,5,5,491,0), (18076,1,3,271,739), (54150,7,2,691,0)]),
  (35857, [(3018,2,2,727,619), (15273,7,5,251,0), (44635,13,1,487,131), (71036,4,2,223,0)]),
  (36041, [(57348,3,2,263,0), (67192,3,2,199,0)]),
  (36133, [(15278,16,5,283,0), (34443,4,1,379,107), (64779,1,2,331,0)]),
  (36317, [(29547,3,3,139,0), (32196,3,2,443,367), (48782,11,2,859,0), (60672,1,2,239,0), (63909,3,2,131,0), (67399,6,2,199,0), (76651,10,1,751,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part144_ok : Checked (Cleared 8 23 checks part144) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part156 : List Entry := [
  (36409, [(9432,4,6,163,359), (12066,1,7,683,0), (25075,6,4,179,0), (49278,19,2,131,0), (52524,1,2,443,0)]),
  (36731, [(31499,9,3,107,0), (34279,7,3,223,0), (64070,1,2,163,0)]),
  (36823, [(47880,4,1,463,1163), (49407,2,2,179,0), (55470,2,1,151,359), (71248,1,2,179,0)]),
  (36961, [(1849,7,3,607,439), (25638,5,4,227,0), (27660,6,3,107,0), (65421,12,1,179,223), (71423,5,2,127,0)]),
  (37007, [(16203,2,1,131,739), (31646,1,3,151,0), (63449,2,2,479,0)]),
  (37099, [(1247,4,17,211,151), (34024,1,3,263,0), (57271,12,1,599,163)]),
  (37237, [(1230,4,4,211,139), (1935,5,4,139,211), (12093,17,7,211,0), (60293,6,2,191,0)]),
  (37283, [(35814,1,3,211,0), (50337,1,2,887,0)]),
  (37421, [(15405,4,6,179,0)]),
  (37559, [(5754,2,2,127,719), (7670,2,6,331,719), (30879,6,3,787,0), (42411,2,2,151,0), (49047,4,2,227,0), (53562,10,2,239,0), (59952,5,2,107,0), (64133,1,1,359,163), (71854,11,1,239,167), (76631,2,2,167,0)]),
  (37651, [(10265,8,2,131,827), (46612,1,2,743,0), (48982,1,2,167,0), (60019,1,2,811,0)]),
  (38111, [(11861,4,5,151,139), (19615,1,2,431,151), (20352,2,5,1063,0), (20747,3,4,691,0), (53250,1,2,463,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part156_ok : Checked (Cleared 8 23 checks part156) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part168 : List Entry := [
  (38249, [(5159,4,17,487,0), (27606,1,3,659,139)]),
  (38341, [(22554,9,3,571,1187), (66014,7,2,271,0), (76954,4,1,523,743)]),
  (38387, [(6335,3,10,599,167), (65861,5,2,163,0)]),
  (38939, [(37584,2,3,331,0), (57878,17,2,479,0), (75569,2,2,419,0)]),
  (39031, [(12209,7,2,127,487), (12792,15,1,643,499), (21497,1,1,467,163), (25529,1,4,659,0), (42018,3,3,547,0), (58774,1,2,311,0), (69458,4,2,1087,0)]),
  (39077, [(1319,7,3,127,647), (25080,7,4,743,0), (43848,4,2,227,0), (55380,8,1,743,739), (65442,5,2,1171,0)]),
  (39307, [(50930,5,2,239,0), (64772,1,2,167,0)]),
  (39583, [(23516,4,4,227,0), (24080,1,4,131,0), (28983,5,4,151,0), (32696,7,1,691,139), (34486,3,3,271,0), (53157,11,2,199,0), (75809,2,2,139,0), (75908,1,1,151,479)]),
  (39629, [(16985,6,6,167,0), (66552,1,2,463,0)]),
  (39859, [(22332,1,1,1019,487), (48414,10,2,359,0), (74906,1,2,191,0)]),
  (40043, [(28066,4,4,151,0), (39943,2,1,347,359), (48173,3,1,107,139), (58297,5,2,167,0), (66482,6,2,307,0), (70477,2,2,151,0), (71681,3,1,631,223), (73414,4,2,167,0)]),
  (40181, [(35156,12,3,859,0), (43964,3,3,631,0), (71534,4,2,479,0), (72801,1,2,271,0), (73755,1,2,163,0), (76645,3,2,283,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part168_ok : Checked (Cleared 8 23 checks part168) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part180 : List Entry := [
  (40319, [(1376,3,3,383,271), (26755,3,3,563,131), (28426,16,4,139,0), (30067,8,4,1039,0), (46179,1,3,251,0), (52298,1,2,163,0), (52451,1,2,311,0), (60947,1,2,367,0), (68029,4,1,1091,887), (73238,5,1,151,107), (75413,6,2,347,0)]),
  (40457, [(10019,1,1,223,127), (11440,12,1,487,631), (71482,10,2,239,0)]),
  (40871, [(58566,7,1,919,239)]),
  (41009, [(17202,5,4,227,151), (30079,4,2,179,331), (32386,7,3,139,0), (42957,11,3,151,0), (43065,6,3,751,0)]),
  (41101, [(3311,5,9,151,163), (43778,2,3,787,0), (44911,1,3,659,0)]),
  (41147, [(1961,4,2,107,139), (6094,14,4,139,467), (17954,1,6,347,0), (18470,1,4,127,163), (20837,13,5,139,0)]),
  (41423, [(55830,2,1,139,179), (58805,5,1,827,751)]),
  (41653, [(27917,7,4,191,0), (39329,2,3,739,0)]),
  (41791, [(9446,10,2,359,283), (12426,3,4,251,463), (28897,5,4,547,0), (31038,8,4,307,0), (40116,2,3,239,0), (56617,2,2,223,0), (60413,8,2,727,0), (76165,1,2,887,0)]),
  (41929, [(17347,5,6,439,0), (38067,5,2,547,227)]),
  (42067, [
   [(65,17,6,191,131), (117,3,8,127,499), (165,1,3,607,859), (185,2,9,1019,347), (1245,6,6,131,431), (1591,24,1,103,151), (1666,7,2,131,127), (1742,3,1,283,151), (1809,3,3,1151,499), (3074,8,13,199,523), (3170,6,4,127,383), (3314,4,1,347,167), (3361,9,9,107,139), (3470,14,2,223,131), (3784,15,6,443,251), (3805,3,2,271,599), (3830,1,1,227,283), (3873,8,1,263,359), (4331,11,11,227,547), (4364,4,7,251,523), (4580,5,4,307,223), (5052,1,8,499,127), (5074,0,0,0,0), (5173,9,2,163,131), (5459,7,2,751,431)],
   [(5716,2,18,251,0), (5726,2,1,283,311), (5741,3,7,227,479), (5760,5,3,191,347), (6070,5,17,311,0), (6228,2,2,227,191), (6319,2,14,1051,251), (6410,3,1,887,571), (6441,5,5,227,167), (6678,5,1,491,131), (6794,6,2,479,239), (6883,2,7,811,919), (7052,7,9,487,163), (7351,1,7,107,271), (7847,0,0,0,0), (7904,1,1,587,127), (8340,2,2,151,251), (8980,2,6,239,487), (9000,7,4,487,503), (9847,14,5,523,571), (9849,12,5,191,307), (9893,6,9,331,199), (10227,4,3,991,383), (10342,11,3,127,211), (10666,3,1,499,647)],
   [(10763,20,7,179,127), (11038,6,5,1039,227), (11794,6,9,271,0), (11797,13,1,743,163), (12520,8,2,479,947), (13042,1,6,839,503), (13115,3,5,983,439), (13280,3,3,179,139), (13325,3,8,127,0), (13351,11,2,643,331), (13825,3,2,139,211), (14092,1,8,107,0), (14233,5,7,179,563), (14450,15,2,107,1091), (15000,6,7,131,0), (15315,4,6,283,631), (15695,9,7,151,0), (15952,13,7,131,0), (16168,2,7,607,0), (16223,6,6,107,1087), (16505,6,1,127,419), (16638,0,0,0,0), (16849,8,1,499,191), (16949,1,3,359,191), (17068,1,3,919,479)],
   [(17531,1,6,191,0), (17599,1,4,311,431), (17787,3,6,107,0), (17881,12,6,367,0), (17953,15,6,379,0), (18134,3,4,139,839), (18640,4,6,787,0), (19176,7,2,191,1019), (19179,2,1,787,167), (19931,8,6,239,0), (20400,1,1,167,431), (20513,3,5,487,0), (20922,10,3,251,167), (21027,2,1,131,479), (21627,5,5,359,0), (21806,1,5,199,0), (22252,8,5,107,0), (22271,1,5,839,0), (22459,3,1,199,887), (22983,4,5,139,0), (23027,4,4,179,863), (23263,3,5,887,0), (24093,8,1,167,947), (24187,1,3,283,151), (24302,2,5,131,0)],
   [(24338,2,3,163,151), (24419,5,5,131,0), (24884,2,5,643,0), (24983,1,5,179,0), (25220,1,4,107,0), (25711,7,4,271,0), (25926,11,1,439,107), (25965,8,4,263,0), (26725,3,2,131,947), (27046,3,3,223,107), (27455,3,4,151,0), (27894,5,4,139,0), (27952,3,1,107,503), (27989,1,4,491,0), (28318,3,1,191,151), (28436,4,4,199,0), (28641,4,3,211,491), (28745,8,4,199,0), (28746,3,4,379,0), (28926,1,4,127,0), (29147,2,4,139,0), (29346,4,4,239,0), (29415,3,1,419,139), (29725,8,4,307,0), (29769,4,1,1163,263)],
   [(29863,1,2,1039,151), (29885,8,1,1151,107), (30484,2,2,307,139), (30662,11,1,127,967), (30709,3,4,331,0), (30919,1,2,131,163), (31048,3,4,131,0), (31205,8,2,839,547), (32281,7,4,347,0), (32329,1,1,827,331), (32334,5,1,907,139), (33012,1,4,463,0), (33208,3,4,227,0), (33518,3,4,127,0), (33905,7,1,439,151), (34000,12,3,971,0), (34101,1,1,107,467), (34197,4,2,347,379), (34237,10,2,547,139), (34354,11,2,239,599), (34918,4,3,739,0), (35038,2,3,439,0), (35429,2,2,347,839), (35647,5,2,491,107), (35702,3,2,283,127)],
   [(35746,13,3,223,0), (35955,13,3,151,0), (36025,3,3,167,0), (36089,4,1,491,367), (36161,2,3,1123,0), (36472,19,1,139,151), (36590,5,3,283,0), (36636,4,3,547,0), (36772,2,1,1103,179), (36872,3,3,163,0), (37059,3,1,479,347), (37250,4,3,419,0), (37388,5,1,131,163), (37488,1,1,283,179), (37499,11,3,443,0), (37914,1,3,599,0), (38067,2,3,787,0), (38091,4,2,911,163), (38402,12,3,463,0), (38731,8,2,379,167), (38970,2,3,1151,0), (39075,12,3,139,0), (39195,12,3,107,0), (39472,5,3,179,0), (40119,2,3,463,0)],
   [(40183,4,2,419,311), (40303,1,2,947,727), (40470,3,2,467,439), (40537,2,3,107,0), (40820,5,3,167,0), (40861,9,3,283,0), (40916,9,3,131,0), (41311,1,2,983,271), (41316,4,2,151,263), (41550,13,2,691,487), (41621,1,3,239,0), (41990,7,3,379,0), (42041,2,1,359,631), (42224,5,1,1091,491), (42496,9,3,347,0), (42514,16,1,79,271), (42841,5,3,367,0), (43172,4,3,431,0), (43360,2,3,463,0), (43572,2,2,163,1123), (43686,4,1,239,211), (43924,2,3,563,0), (44333,9,1,683,307), (44397,1,1,263,163), (44631,5,2,619,211)],
   [(44720,2,2,311,619), (44892,3,3,683,0), (44914,8,3,227,0), (45644,3,3,251,0), (45922,2,3,547,0), (46031,16,3,167,0), (46083,16,3,67,0), (46410,11,3,127,0), (46440,2,3,523,0), (46462,10,2,167,463), (46533,2,3,347,0), (46538,3,3,199,0), (46668,3,2,971,107), (46741,6,2,347,211), (46857,5,3,127,0), (46883,1,3,163,0), (47073,9,3,131,0), (47235,5,1,443,167), (47773,1,3,331,0), (48074,1,1,179,131), (48104,1,3,331,0), (48812,2,3,383,0), (48927,3,2,239,131), (49066,3,3,347,0), (49108,3,3,419,0)],
   [(49237,1,1,191,199), (49285,9,3,547,0), (50151,1,3,107,0), (50264,11,1,191,991), (50475,4,2,127,0), (50532,2,2,331,0), (50612,1,2,379,0), (50666,24,1,211,151), (50762,7,2,503,0), (50998,6,2,107,0), (51086,3,2,811,0), (51253,1,2,563,0), (51277,9,2,1187,0), (51613,1,2,691,0), (51679,3,2,127,0), (51693,4,2,167,0), (52318,5,2,127,0), (52475,1,2,839,0), (52546,6,2,239,0), (52711,6,2,691,0), (52761,1,2,467,0), (53274,3,1,307,1151), (53363,4,2,167,0), (53667,6,2,151,0), (54235,3,2,131,0)],
   [(54324,1,2,107,0), (54382,7,2,107,0), (54503,1,1,491,163), (54517,2,2,443,0), (54632,8,2,263,0), (54875,2,2,107,0), (54904,14,2,107,0), (55319,5,1,367,443), (55768,2,2,547,0), (55984,14,2,131,0), (56241,3,2,643,0), (56256,6,2,127,0), (56299,4,2,223,0), (57061,5,2,263,0), (57081,13,2,467,0), (57159,3,1,191,151), (57264,2,2,151,0), (57504,1,2,919,0), (57577,9,2,1039,0), (57719,5,2,883,0), (58106,8,2,151,0), (58225,3,2,163,0), (58301,14,2,199,0), (58424,5,1,227,167), (58611,10,2,787,0)],
   [(58612,4,2,271,0), (58794,6,2,811,0), (58865,5,2,107,0), (58941,0,0,0,0), (59385,5,2,163,0), (59619,3,2,463,0), (59643,9,2,107,0), (60157,4,2,547,0), (60273,3,1,223,107), (60670,3,2,163,0), (60685,2,2,251,0), (60771,3,2,523,0), (60952,5,2,179,0), (61024,6,2,619,0), (61060,5,2,379,0), (61168,6,2,863,0), (61262,7,2,1051,0), (62019,4,2,887,0), (62090,2,2,139,0), (62380,8,2,223,0), (63332,7,2,139,0), (63819,6,1,191,439), (63833,6,2,139,0), (64063,6,2,983,0), (64178,14,2,431,0)],
   [(64199,2,2,251,0), (64288,16,1,47,307), (64477,7,2,359,0), (64599,2,1,163,191), (64632,11,2,971,0), (64900,0,0,0,0), (65097,11,2,487,0), (65102,4,2,971,0), (65244,1,2,139,0), (66220,4,2,227,0), (66223,4,2,127,0), (66552,0,0,0,0), (66834,4,2,1031,0), (67067,7,2,479,0), (67187,8,1,131,911), (67265,1,1,151,491), (67626,14,2,431,0), (67847,7,2,199,0), (67962,2,2,383,0), (68294,16,2,71,0), (68434,10,2,107,0), (68707,5,2,1163,0), (69701,1,1,643,503), (69983,1,2,151,0), (70002,2,2,971,0)],
   [(70336,4,2,719,0), (70900,6,1,107,151), (71165,1,2,179,0), (71422,3,1,331,1123), (71588,5,2,151,0), (71602,6,2,379,0), (71746,8,2,223,0), (72028,14,2,607,0), (72597,1,2,179,0), (72639,3,2,271,0), (72821,3,2,191,0), (73017,13,2,379,0), (73088,14,2,139,0), (73229,3,2,307,0), (73745,1,2,199,0), (73887,1,2,131,0), (74044,2,2,139,0), (74049,2,2,503,0), (74445,19,2,223,0), (74469,3,2,491,0), (74540,1,2,1039,0), (74915,1,2,331,0), (75080,6,2,859,0), (75453,5,1,271,131), (75626,1,2,379,0)],
   [(75710,1,1,719,607), (76304,2,2,439,0), (76490,2,2,1171,0), (76581,12,2,631,0), (76657,6,2,383,0)]].flatten),
  (42113, [(21744,5,5,283,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part180_ok : Checked (Cleared 8 23 checks part180) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part192 : List Entry := [
  (42481, [(11515,9,9,859,0), (13926,10,8,107,0), (30622,8,4,107,0), (47106,5,3,331,0)]),
  (42527, [(4222,1,1,199,311), (4411,17,3,71,211), (5928,3,5,211,971), (10004,3,5,127,811), (12296,2,4,811,139), (16164,13,4,619,887), (18911,6,3,503,719), (20980,4,5,179,0), (22481,3,5,107,0), (22755,8,5,107,0), (24187,22,2,139,227), (28671,1,1,151,179), (32871,16,4,227,0), (36707,1,3,131,0), (39023,7,3,271,0), (56321,17,1,47,659), (57463,2,2,991,0), (60161,3,2,359,0), (63820,4,2,691,0), (67108,6,2,211,0), (71533,15,2,211,0)]),
  (42803, [(35518,4,1,599,211), (50912,16,1,439,991), (53381,15,2,563,0)]),
  (42941, [(10859,11,5,727,251), (17929,3,6,347,0), (76110,5,2,163,0)]),
  (43033, [(5085,11,2,743,107), (45895,4,3,131,0), (47544,2,3,139,0)]),
  (43079, [(26729,2,1,283,311), (27021,8,4,211,0), (53392,1,2,191,0), (57872,4,2,107,0), (62872,3,2,607,0), (63985,2,2,211,0)]),
  (43171, [(4449,1,4,107,499), (17903,4,6,263,0), (22886,6,5,131,0)]),
  (43217, [(2670,1,3,1123,131), (6994,1,9,347,251), (16711,2,1,179,163), (17369,5,2,479,499), (23954,1,4,131,179), (43779,4,3,239,0)]),
  (43447, [(17602,3,7,311,0), (30600,3,4,439,0), (67422,3,1,631,151)]),
  (43723, [(13957,2,3,383,251), (24977,3,5,151,0), (42097,11,3,199,0), (68246,10,2,107,0)]),
  (43861, [(9663,5,5,487,347), (35905,14,1,151,907), (52159,5,3,131,0), (66657,5,2,271,0), (74584,5,2,127,0)]),
  (43907, [(5891,12,3,727,419), (17216,6,5,947,431), (19588,0,0,0,0), (31631,11,2,599,271), (55237,4,2,239,0), (63058,2,2,659,0), (76217,3,1,467,167)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part192_ok : Checked (Cleared 8 23 checks part192) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part204 : List Entry := [
  (43999, [(32562,2,2,719,331), (46753,4,3,191,0), (60639,7,2,683,0)]),
  (44413, [(20097,7,5,1187,131), (30463,1,2,971,139), (35461,4,2,1031,223), (44331,3,1,107,191), (47994,2,3,467,0), (53648,3,1,307,151)]),
  (44459, [(18924,1,1,131,151), (50118,13,3,647,0), (62139,1,1,263,251)]),
  (44827, [(13886,11,1,467,419), (58762,4,2,199,0)]),
  (44873, [(22988,10,4,199,223), (29079,2,4,127,0)]),
  (45379, [(8547,2,5,263,131)]),
  (45517, [(1611,13,10,223,107), (24079,1,5,1031,0), (30586,10,1,271,311), (71213,7,2,283,0)]),
  (45701, [(5568,6,1,587,823), (20591,2,4,463,367), (45231,4,1,179,631), (50691,2,1,859,383)]),
  (45839, [(33368,2,4,727,0), (50666,1,1,971,163), (69352,3,2,827,0), (70687,20,2,67,0), (75759,1,2,571,0)]),
  (45931, [(9357,3,6,227,139), (38895,5,2,139,163), (64517,5,2,1103,0), (65532,2,2,211,0)]),
  (45977, [(4538,8,5,311,191), (12137,8,1,251,347), (20411,18,3,43,911), (23662,8,6,211,0), (65962,9,2,883,0)]),
  (46069, [(51448,2,3,191,0), (75637,14,2,359,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part204_ok : Checked (Cleared 8 23 checks part204) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part216 : List Entry := [
  (46253, [(4228,5,3,467,347), (36904,12,3,1031,619)]),
  (46391, [(25096,4,1,467,1039), (31577,16,4,107,0), (32824,12,2,211,811)]),
  (46483, [
   [(147,11,1,727,647), (502,7,12,151,179), (5511,1,14,191,607), (6021,5,3,199,1087), (6320,5,5,151,211), (9757,12,8,863,131), (9983,2,1,607,251), (12238,2,2,139,191), (12297,4,3,163,191), (12542,14,2,107,419), (12787,2,4,107,151), (14457,6,6,131,191), (16631,1,2,359,191), (17494,1,2,227,107), (18112,2,1,271,859), (18514,8,7,199,0), (19373,2,5,751,191), (19808,5,1,571,431), (20448,2,7,547,0), (23829,0,0,0,0), (24839,5,2,263,223), (27575,3,2,167,431), (29085,2,5,991,0), (29203,13,2,211,131), (34137,8,4,227,0)],
   [(34400,0,0,0,0), (34890,12,4,139,0), (35459,3,4,563,0), (36773,8,4,211,0), (37981,1,2,191,199), (38033,2,4,263,0), (38244,1,1,151,179), (39450,6,4,179,0), (40558,9,4,199,0), (41421,9,2,107,163), (42186,5,3,131,0), (45861,13,2,127,607), (47340,5,3,179,0), (47756,5,2,947,347), (47854,8,3,251,0), (48423,13,2,571,127), (49513,1,2,499,1051), (49678,4,1,1063,223), (49825,9,3,211,0), (50227,18,3,67,0), (50268,1,2,211,179), (50526,24,3,83,0), (50560,3,3,331,0), (50737,6,3,139,0), (51306,3,2,191,107)],
   [(52090,6,3,607,0), (52149,7,3,179,0), (57911,6,3,523,0), (58248,4,3,191,0), (59209,8,3,167,0), (60627,4,3,283,0), (61798,22,2,59,0), (62006,0,0,0,0), (62381,4,2,727,0), (64014,0,0,0,0), (64760,3,2,199,0), (65615,22,2,83,0), (70408,9,1,199,1103), (70526,2,2,599,0), (74293,13,2,311,0), (76684,3,2,127,0), (76796,7,2,547,0), (76929,4,2,1019,0)]].flatten),
  (46621, [(6185,3,3,131,491), (24945,9,4,467,631), (31631,5,3,607,727), (43714,2,3,599,0), (47581,3,1,131,443), (50102,3,3,307,0), (70030,8,1,131,523), (76594,2,2,331,0)]),
  (46667, [(9751,4,12,311,863), (17157,9,8,107,0), (39747,5,3,1039,1063), (61081,1,1,331,523), (61946,9,3,131,0), (65771,2,2,167,0)]),
  (46897, [(6710,2,3,367,643), (29904,10,5,191,0)]),
  (47219, [(12521,4,1,383,151), (29162,5,2,251,199), (45966,2,1,1123,887), (71079,4,2,163,0)]),
  (47449, [(29154,11,5,839,0), (30277,2,3,127,743), (34205,3,1,607,443), (62001,8,1,919,127)]),
  (47587, [(12509,18,3,659,179), (24308,2,1,139,151)]),
  (47771, [
   [(141,8,6,131,127), (1716,1,14,1171,131), (1806,2,3,839,127), (2059,3,9,139,347), (2585,8,9,347,107), (2864,9,1,139,643), (3005,1,1,239,127), (3240,2,3,227,307), (3354,4,4,179,487), (3713,4,2,383,463), (4414,5,2,839,131), (4515,8,2,107,283), (4597,10,3,859,887), (4606,4,4,607,691), (4770,5,7,659,151), (4832,2,9,311,107), (4979,3,8,251,139), (5112,1,3,439,191), (5134,5,6,523,163), (5660,1,5,383,379), (5777,3,1,223,139), (5790,6,7,331,131), (6086,12,16,239,991), (6369,3,1,107,863), (6490,5,9,883,419)],
   [(6939,3,10,463,911), (7080,10,1,151,347), (7262,6,8,131,167), (7396,20,1,839,211), (7443,3,3,151,239), (7735,7,5,127,151), (7811,11,3,751,443), (9444,5,10,239,263), (9456,6,1,491,751), (9503,3,4,271,227), (10002,13,3,139,107), (10034,3,3,811,139), (10058,4,2,139,499), (10105,3,1,227,607), (10132,3,1,127,691), (10176,4,8,271,151), (10575,3,2,307,383), (10616,9,2,167,107), (10733,10,3,367,647), (10793,1,1,199,131), (10981,7,1,491,487), (11206,11,12,167,0), (11442,2,5,547,163), (11519,8,4,239,367), (11777,5,3,751,487)],
   [(12023,2,2,127,1171), (12099,5,1,127,151), (12647,1,1,659,263), (12767,11,1,251,599), (13431,1,10,251,0), (13677,8,1,919,251), (13849,8,1,179,107), (13935,7,2,191,163), (14365,12,2,467,1171), (14452,4,3,179,151), (14637,14,5,283,199), (14832,3,3,311,163), (14990,3,9,347,0), (15394,11,6,127,331), (15420,7,2,311,271), (15678,0,0,0,0), (15862,2,1,811,863), (15882,4,1,199,107), (16359,2,5,223,131), (16517,3,8,283,0), (16615,9,8,367,0), (17099,3,2,523,179), (17645,8,2,571,131), (17931,2,5,743,131), (18106,10,2,239,107)],
   [(18401,6,1,127,619), (18530,2,3,263,223), (18576,5,4,127,107), (18710,5,2,347,179), (18925,15,5,283,379), (18991,2,5,163,107), (19138,1,4,307,223), (19525,16,3,151,107), (19684,5,5,971,491), (19720,4,1,599,163), (20022,4,7,487,0), (20851,2,7,1019,0), (20938,6,4,251,239), (22063,7,5,211,739), (22173,2,1,443,907), (22247,11,6,647,0), (22591,8,3,151,359), (22618,9,6,967,0), (23191,1,4,659,919), (23409,12,2,443,131), (23614,1,6,787,0), (23652,8,6,307,0), (23697,13,6,131,0), (24095,11,4,307,683), (24120,0,0,0,0)],
   [(24131,1,1,359,379), (24162,2,4,587,1171), (24194,7,5,167,151), (24319,3,1,739,443), (24624,1,3,523,907), (24742,3,6,131,0), (24796,5,2,283,179), (24816,3,1,503,223), (25054,5,2,167,347), (25224,6,4,967,523), (26203,1,5,743,0), (26301,3,2,211,547), (26320,4,2,1087,587), (26618,4,5,463,0), (26746,18,1,83,151), (27193,14,5,419,0), (27566,13,5,367,0), (27707,3,1,823,163), (27923,4,5,131,0), (28021,1,2,191,263), (28032,13,3,199,191), (28137,5,3,179,211), (28191,3,4,139,487), (28247,8,1,127,347), (28297,5,5,563,0)],
   [(28697,2,5,463,0), (28858,2,5,587,0), (29243,2,3,607,619), (29536,3,5,263,0), (29740,1,5,191,0), (29966,5,3,379,983), (30158,1,5,163,0), (30440,1,5,659,0), (30621,7,5,491,0), (30762,3,3,227,127), (32050,7,1,431,179), (32210,7,2,167,431), (32309,1,5,139,0), (32427,5,2,139,127), (32486,3,4,419,107), (32852,1,2,263,151), (32943,12,1,223,311), (33437,2,4,151,0), (33708,8,4,127,0), (33813,8,4,1087,0), (34071,2,4,211,0), (34310,1,2,487,163), (34912,3,4,283,0), (34985,9,4,199,0), (36049,2,4,367,0)],
   [(36072,3,4,547,0), (36375,3,4,499,0), (36636,2,4,379,0), (36707,11,4,691,0), (37577,9,4,379,0), (37714,2,4,251,0), (37738,8,4,131,0), (37826,5,4,107,0), (38372,8,2,179,479), (38437,7,4,107,0), (38786,1,4,307,0), (38912,3,1,1031,379), (40033,3,3,443,127), (40115,5,3,307,631), (40420,5,1,127,307), (40537,3,4,191,0), (40984,1,4,227,0), (42112,1,4,107,0), (42398,14,1,191,167), (42703,3,1,167,163), (42813,0,0,0,0), (43129,8,2,883,139), (43157,1,4,239,0), (43243,10,2,659,167), (43370,4,3,151,0)],
   [(43607,1,3,167,0), (43714,3,2,479,131), (43949,8,1,139,887), (44204,1,2,179,607), (44371,9,1,283,883), (44404,9,3,983,0), (44717,17,3,107,0), (44849,6,2,479,379), (44952,1,3,491,0), (45178,3,2,131,839), (45210,3,3,107,0), (45319,2,1,859,151), (45382,1,3,127,0), (46057,5,3,1087,0), (46225,5,1,883,151), (46272,2,1,151,503), (46311,13,1,107,263), (46597,2,3,227,0), (46615,4,1,139,163), (46714,1,3,719,0), (46957,1,2,971,263), (47132,13,1,563,547), (47252,2,3,251,0), (47262,6,2,739,347), (47295,1,2,311,431)],
   [(47467,15,3,127,0), (47983,11,3,883,0), (48175,11,2,107,127), (48401,4,3,647,0), (48907,4,1,383,199), (49079,7,3,191,0), (49111,0,0,0,0), (49192,1,1,127,419), (49576,11,3,307,0), (50122,1,1,131,107), (50422,11,3,107,0), (50498,5,1,163,563), (50563,2,2,179,367), (50572,10,2,479,179), (50740,2,3,211,0), (50854,1,3,383,0), (51089,11,1,1103,643), (51294,1,3,907,0), (51380,3,3,631,0), (51798,6,1,307,379), (51818,2,3,227,0), (51897,4,3,139,0), (52456,2,1,331,179), (52671,2,1,823,443), (52678,3,3,607,0)],
   [(53036,6,3,1103,0), (53325,6,2,151,311), (53401,8,3,139,0), (53618,8,3,571,0), (53992,1,2,347,151), (54218,3,3,271,0), (54276,1,1,919,163), (54336,6,3,139,0), (54509,2,1,643,107), (54724,2,3,1171,0), (55122,6,1,571,139), (55272,3,3,331,0), (55668,6,1,107,479), (55786,2,3,251,0), (55939,1,3,139,0), (55960,1,3,739,0), (56474,3,3,211,0), (56588,5,3,211,0), (56671,1,3,191,0), (56720,11,3,227,0), (57037,2,3,199,0), (57410,2,2,599,919), (57519,7,1,127,643), (57924,1,3,1171,0), (58065,5,3,211,0)],
   [(58465,19,2,227,439), (58582,3,2,331,199), (58882,1,1,179,971), (58969,2,2,211,479), (59122,3,3,1171,0), (59357,16,3,43,0), (59699,2,3,239,0), (59712,1,3,599,0), (60270,4,3,163,0), (60368,1,3,127,0), (60539,2,3,107,0), (61315,6,3,307,0), (61829,3,3,139,0), (61966,19,3,43,0), (62138,9,3,631,0), (62604,6,3,251,0), (62783,1,2,191,467), (63420,2,2,487,379), (63473,5,3,347,0), (63741,2,1,907,151), (63817,4,3,131,0), (64117,7,1,107,227), (64374,9,3,263,0), (64386,2,3,503,0), (65621,8,2,587,0)],
   [(65851,6,1,1031,107), (66693,2,2,271,0), (67214,9,1,211,151), (67785,4,2,283,0), (68496,1,2,127,0), (68623,1,2,127,0), (68676,4,2,739,0), (68757,2,2,827,0), (69363,7,2,863,0), (69663,3,1,367,587), (69751,2,2,227,0), (70030,3,2,139,0), (70332,4,2,283,0), (71182,14,2,599,0), (71471,8,2,139,0), (71514,6,2,859,0), (72028,2,2,983,0), (72624,5,2,211,0), (72756,2,1,479,131), (72924,6,2,283,0), (73011,2,2,983,0), (73343,3,2,131,0), (73705,7,2,283,0), (73707,8,1,691,151), (73803,9,2,283,0)],
   [(73934,1,2,659,0), (74390,5,2,227,0), (74644,2,2,587,0), (74739,1,2,587,0), (75035,2,2,191,0), (75379,4,2,239,0), (75654,9,2,211,0), (75706,7,2,227,0), (75761,3,2,251,0), (76062,3,2,347,0), (76641,2,2,523,0), (76684,15,2,131,0)]].flatten),
  (47863, [(258,9,6,523,227), (63235,1,3,239,0)]),
  (47909, [(1820,17,2,139,367), (14517,9,6,127,563), (63955,2,3,331,0), (67251,12,1,383,263)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part216_ok : Checked (Cleared 8 23 checks part216) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part228 : List Entry := [
  (48001, [(6815,5,2,787,131), (18841,7,7,599,0), (21521,3,3,383,1051), (27432,4,4,743,139), (53428,8,3,239,0), (59046,1,3,991,0), (65505,3,3,431,0)]),
  (48047, [(20143,10,4,443,199), (26475,12,2,383,283), (64482,7,3,271,0), (71818,1,2,163,0)]),
  (48277, []),
  (48553, [(11797,6,1,443,487), (23263,4,6,107,0), (67560,18,2,43,0)]),
  (48599, [(23916,2,5,547,191), (58750,2,1,239,683)]),
  (48967, [(14073,8,2,379,359), (41241,3,4,347,0), (76798,7,2,139,0)]),
  (49013, [(64271,5,3,107,0)]),
  (49151, [(14193,9,3,271,127), (15311,8,2,827,107)]),
  (49243, [(2585,2,1,983,163), (24395,1,6,139,0), (40958,10,2,179,1151), (47644,6,2,647,199), (53325,9,3,599,0), (58842,4,2,223,419), (76648,1,2,199,0)]),
  (49289, [(22757,1,1,127,419), (26690,2,6,487,0), (71431,6,2,151,0)]),
  (49519, [(28509,3,4,727,131), (31392,3,1,191,239), (48051,13,3,239,0), (72212,5,1,727,127)]),
  (49703, [(44405,7,4,643,0), (46787,3,2,443,151), (68066,3,3,151,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part228_ok : Checked (Cleared 8 23 checks part228) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part240 : List Entry := [
  (50117, [(22652,1,1,1163,191), (23477,1,7,107,0), (37753,9,4,211,0), (38934,1,4,1163,0)]),
  (50623, [
   [(413,21,4,311,467), (574,2,5,163,167), (723,2,2,331,239), (881,7,1,283,199), (1570,8,6,647,1019), (1617,1,3,467,383), (2115,5,1,107,1031), (2133,2,5,271,347), (3120,12,6,191,131), (3147,3,7,263,139), (3590,1,3,223,139), (4087,13,3,151,227), (4343,1,4,691,223), (4794,8,10,431,1051), (4816,3,18,251,107), (4980,3,3,283,139), (5125,2,3,491,359), (5182,5,4,359,347), (5254,0,0,0,0), (5648,5,2,571,751), (5783,5,2,127,163), (5924,14,21,131,47), (5969,2,8,239,163), (6028,9,5,983,127), (6041,4,1,107,359)],
   [(6044,8,1,131,139), (6175,4,1,863,743), (6192,2,9,383,223), (6270,7,3,167,719), (6958,0,0,0,0), (7549,3,1,347,607), (7753,2,9,283,223), (7980,4,1,283,163), (8497,4,1,139,499), (8499,2,4,643,151), (8791,2,1,367,647), (9425,9,2,839,107), (9761,2,8,863,151), (9993,11,2,491,1103), (10124,4,2,191,211), (10348,23,9,79,127), (10406,5,2,659,787), (10597,2,2,619,251), (11378,8,9,227,167), (11466,1,5,947,431), (11505,3,6,751,367), (12032,4,3,503,227), (12661,1,4,167,967), (12819,6,12,331,0), (12921,20,2,251,151)],
   [(13098,14,2,619,911), (13148,3,4,131,239), (13311,7,3,127,463), (14300,3,1,227,491), (14345,7,5,163,199), (14458,3,11,131,0), (14599,2,4,271,727), (15179,9,6,127,151), (15198,4,3,127,307), (16156,3,10,547,0), (16579,3,4,107,379), (16873,3,9,191,0), (16942,1,9,503,0), (17697,12,7,131,307), (17774,1,3,163,251), (17878,3,2,163,107), (18604,11,8,967,0), (18939,2,8,167,0), (18949,12,8,827,0), (19315,4,8,647,0), (19401,1,8,131,0), (19503,12,7,887,739), (19985,3,1,547,199), (20200,1,2,227,503), (20245,1,4,631,191)],
   [(20339,12,2,479,107), (20463,1,1,503,179), (20759,6,8,151,0), (20831,3,3,151,419), (20941,12,1,127,907), (20984,1,7,223,0), (21001,6,1,139,283), (21019,7,2,367,131), (21182,4,3,251,463), (21565,10,4,211,107), (21736,15,4,1151,227), (22102,7,5,191,359), (22302,4,7,227,0), (23327,1,1,127,179), (24252,18,7,419,0), (24477,4,3,587,311), (24489,1,4,491,163), (24647,3,6,719,0), (24835,7,5,571,131), (25133,1,6,271,0), (25335,5,6,179,0), (25962,1,1,491,499), (26010,1,2,263,107), (26677,6,4,191,311), (26724,1,3,599,211)],
   [(26989,7,5,983,107), (27141,2,3,139,971), (27297,1,1,379,419), (27322,3,3,167,331), (27881,5,4,127,971), (28087,1,1,383,167), (28094,5,4,691,443), (28319,7,4,751,227), (28494,4,6,659,0), (28595,2,6,467,0), (28698,1,3,811,547), (28789,1,3,223,107), (28877,6,6,491,0), (28960,4,6,823,0), (29904,1,5,223,0), (30246,0,0,0,0), (30409,4,3,467,127), (30513,1,1,139,107), (31208,1,2,139,631), (31210,4,5,827,0), (31309,25,5,487,0), (31364,5,5,131,0), (31633,8,5,787,0), (32035,4,5,283,0), (32308,3,5,107,0)],
   [(32355,10,5,107,0), (32690,8,1,859,311), (32885,21,1,127,1171), (33333,9,2,863,131), (33368,3,2,227,271), (34028,4,4,163,271), (34046,9,5,167,0), (34159,7,5,167,0), (34449,5,1,811,151), (34795,2,1,151,523), (35325,7,4,1063,1031), (35510,12,2,467,359), (35520,8,3,1039,479), (35569,2,5,739,0), (35705,4,3,491,271), (35829,3,2,439,283), (36012,3,1,127,131), (36576,1,4,107,0), (36619,2,1,127,331), (36722,1,4,211,0), (37001,2,2,467,131), (37402,5,4,491,0), (37662,1,4,383,0), (37816,3,2,643,191), (38045,1,4,167,0)],
   [(38115,9,2,743,311), (38117,2,3,151,739), (38176,2,4,271,0), (38313,1,3,127,463), (38389,3,2,263,191), (38681,4,4,131,0), (38728,1,3,491,131), (39173,8,3,367,211), (39186,5,4,199,0), (39539,2,4,191,0), (39670,3,1,239,367), (40301,1,4,251,0), (40448,4,2,167,1171), (40872,6,1,431,643), (41172,2,4,659,0), (41417,11,4,491,0), (41473,1,4,983,0), (41573,6,3,139,191), (42030,16,4,439,0), (42243,2,4,1051,0), (42785,4,3,191,239), (42936,1,1,563,347), (43164,16,2,139,191), (43316,1,4,151,0), (44368,6,4,607,0)],
   [(44746,2,2,331,487), (45515,1,2,467,227), (46182,16,4,587,0), (46397,7,1,839,607), (46634,1,4,107,0), (47032,7,4,139,0), (47292,9,1,107,167), (47310,1,4,239,0), (47376,4,4,179,0), (47378,1,2,179,419), (48100,10,1,263,211), (48203,2,4,271,0), (48912,6,3,727,0), (49078,15,3,179,0), (49170,13,2,571,139), (49340,19,3,463,0), (49385,3,3,179,0), (49773,15,1,383,107), (49904,14,3,151,0), (51332,12,3,163,0), (51352,1,3,163,0), (51557,3,3,211,0), (51970,2,3,223,0), (52356,6,3,199,0), (52536,4,3,127,0)],
   [(52632,6,3,811,0), (52804,2,3,359,0), (52914,17,3,47,0), (52991,2,3,199,0), (52997,18,3,479,0), (53611,6,3,479,0), (53817,3,3,139,0), (54079,1,1,311,151), (54455,3,3,983,0), (54892,4,2,163,179), (55102,1,3,307,0), (55143,17,2,43,919), (55693,8,2,131,239), (55967,1,3,191,0), (56308,7,3,211,0), (56768,17,3,47,0), (56996,3,3,367,0), (57003,8,2,131,383), (57338,5,1,139,251), (57510,0,0,0,0), (57620,1,2,251,283), (58386,3,3,607,0), (58470,3,3,431,0), (58779,3,3,419,0), (58816,1,3,839,0)],
   [(60558,2,2,163,307), (60830,16,3,163,0), (60912,7,3,379,0), (60931,2,3,191,0), (61043,13,1,443,263), (61125,7,3,107,0), (61382,16,1,967,127), (61619,4,3,199,0), (62064,4,3,163,0), (62371,9,1,887,619), (62952,2,3,131,0), (63055,4,3,463,0), (63546,14,1,199,463), (63898,6,3,199,0), (64318,5,1,823,179), (64543,5,1,719,827), (64909,1,3,151,0), (64956,5,3,151,0), (65336,8,3,199,0), (65422,20,3,127,0), (65489,5,2,251,127), (65919,3,3,467,0), (66241,23,3,83,0), (66542,15,3,523,0), (66665,7,3,911,0)],
   [(66674,1,3,163,0), (66832,11,3,239,0), (66844,4,1,283,1171), (67145,1,3,223,0), (67276,15,3,163,0), (67400,5,2,179,167), (67682,6,3,1051,0), (68289,10,3,487,0), (68319,3,3,251,0), (68346,17,3,127,0), (68602,3,3,379,0), (68686,2,3,811,0), (69125,10,3,331,0), (69288,1,3,151,0), (69738,4,2,383,167), (69918,5,3,127,0), (70305,18,3,379,0), (70424,2,1,311,107), (70455,3,3,307,0), (70992,6,3,223,0), (71146,1,2,131,163), (71223,3,3,179,0), (71700,4,3,223,0), (71861,8,3,127,0), (71947,7,2,307,211)],
   [(72173,20,3,59,0), (72207,0,0,0,0), (72455,2,3,139,0), (72662,8,2,167,107), (72784,7,3,347,0), (73038,4,2,223,0), (73694,1,2,431,0), (73753,2,1,151,887), (73960,6,2,139,0), (74104,10,1,211,191), (74282,1,2,1039,0), (74317,1,2,239,0), (74364,2,1,503,311), (74626,3,1,331,971), (75225,13,1,659,127), (75930,2,2,139,0), (76102,6,2,211,0), (76177,11,2,1039,0), (76514,4,2,151,0), (76573,5,2,643,0), (76685,13,2,199,0), (76704,6,2,251,0), (76763,10,1,139,271)]].flatten),
  (50669, [(1945,11,1,307,443), (3913,1,4,107,947), (22572,1,7,907,0), (34373,7,3,587,643), (43022,5,3,727,359), (48642,7,2,443,179), (51917,8,3,163,0)]),
  (50761, [(9202,1,14,1039,359), (31950,7,4,227,127), (36314,11,3,107,167), (50696,10,1,283,863), (57897,3,3,151,0)]),
  (50807, [(5644,10,1,179,659), (7450,2,2,163,251), (7566,5,3,191,1031), (15024,13,7,863,107), (15498,1,4,599,1103), (16459,9,3,223,983), (25703,1,6,643,0), (26789,2,6,439,0), (33757,1,5,167,0), (36884,5,1,163,167), (44376,6,4,383,0), (46480,3,3,691,563), (49194,3,1,163,599), (56104,11,3,227,0), (58076,1,2,191,163), (64326,15,3,379,0), (65263,5,3,311,0), (65714,6,1,563,479), (66547,5,2,251,331), (71284,7,3,1031,0)]),
  (50899, [(33117,2,5,127,0), (50340,2,3,251,0), (56231,2,3,127,0), (56653,7,3,131,0), (73905,3,2,107,0)]),
  (51083, [(6032,3,11,1171,311), (28419,8,4,463,383), (37065,4,5,487,0), (73959,7,3,443,0)]),
  (51451, [(20210,3,2,179,239), (41396,4,2,163,907), (63455,6,3,431,0)]),
  (51497, [(16325,12,4,239,607), (16871,1,8,199,263), (37587,7,2,127,251), (39807,4,4,683,0), (39956,2,1,179,191), (62262,4,3,1087,0), (65312,7,1,211,439), (74949,2,3,163,0)]),
  (51589, [(252,3,1,1051,191), (18567,20,3,179,163), (20606,13,1,179,167), (54352,3,3,467,0), (54666,9,1,743,263), (55029,26,3,43,0), (56588,2,3,151,0)]),
  (51773, [(21629,3,4,163,467), (39819,3,2,283,191), (46003,1,4,743,0)]),
  (52141, [(5085,8,6,619,491), (13244,3,2,419,347), (37395,5,1,251,839), (46248,3,4,983,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part240_ok : Checked (Cleared 8 23 checks part240) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part252 : List Entry := [
  (52187, [(3345,3,3,911,631), (27099,5,3,1171,271), (31134,4,1,379,131), (44109,8,1,227,631), (56884,8,3,199,0), (58814,3,3,127,0), (60044,19,1,59,191), (68268,16,3,179,0), (74657,3,3,239,0)]),
  (52279, [(5822,4,18,491,79), (21191,7,1,283,191), (22613,1,2,131,239), (25292,5,7,503,0), (27967,2,2,167,443), (30046,6,6,607,0)]),
  (52463, [(19354,2,4,1039,1123), (22910,2,5,311,439), (45301,6,4,179,0), (48281,4,4,227,0)]),
  (52601, [(6775,16,2,139,499)]),
  (52739, [(20772,1,2,479,131), (51136,1,2,919,223), (53965,2,3,199,0), (63277,3,3,503,0), (75540,9,1,107,151)]),
  (52831, [(24781,5,7,523,0), (50083,4,3,431,239), (64655,2,3,223,0), (65459,1,3,307,0)]),
  (53107, [(25956,3,7,647,0), (64668,5,3,127,0), (67041,9,2,487,151), (76622,11,3,839,0)]),
  (53153, [(14602,3,10,211,131), (51191,1,4,211,0)]),
  (53659, [(27829,2,6,379,0), (52975,5,4,739,0), (60483,1,3,839,0), (62510,14,3,227,0), (70994,7,2,131,199)]),
  (53797, [(5664,1,5,499,107)]),
  (53843, [(16412,7,2,167,179), (41322,3,4,1063,0), (49965,3,4,139,0), (65189,3,1,811,439)]),
  (53981, [(10535,5,15,683,571), (23249,5,3,199,167), (75481,1,3,131,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part252_ok : Checked (Cleared 8 23 checks part252) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part264 : List Entry := [
  (54073, [(50415,6,4,167,0), (61579,1,1,479,503)]),
  (54211, [(5504,3,2,383,151), (15463,11,7,127,179), (55408,1,2,167,499), (65051,1,1,367,191)]),
  (54487, [(3962,3,1,379,223), (29104,5,2,191,307), (43215,4,4,251,0), (59555,16,2,67,751), (72762,1,2,127,599), (72901,8,3,151,0), (73272,12,2,347,311), (76934,4,3,307,0)]),
  (54533, [(45028,10,1,659,131), (75508,1,2,223,211)]),
  (54671, [(13100,6,13,911,0), (23317,1,4,227,251), (38457,1,5,491,0), (69900,4,2,227,107)]),
  (54763, [(774,2,19,359,419), (3141,5,6,179,331), (42198,12,1,383,211), (44830,5,4,107,0), (48214,4,4,211,0)]),
  (54809, [(2341,2,19,227,47), (36613,7,2,127,107), (63697,14,3,211,0)]),
  (54947, [(18218,5,3,751,163), (38944,2,3,179,239), (52443,11,2,107,211)]),
  (55039, []),
  (55177, [(38080,20,5,139,0), (54266,3,4,251,0), (59942,2,3,163,0), (75358,2,3,883,0)]),
  (55453, [(4678,9,6,947,719), (18402,4,7,131,971), (20324,1,1,967,239), (26273,6,3,967,127), (46409,6,2,563,271), (51767,5,4,739,0), (59183,1,3,443,0), (76033,11,3,883,0)]),
  (55591, [(47146,7,4,163,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part264_ok : Checked (Cleared 8 23 checks part264) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part276 : List Entry := [
  (55729, [(35130,1,2,919,379), (49438,6,2,787,127), (61397,7,3,139,0)]),
  (56051, [(7399,7,4,139,887), (13266,4,2,167,107), (75984,6,3,263,0)]),
  (56143, [(16684,16,11,107,0), (18609,13,10,331,0), (46762,4,2,223,151), (72525,1,3,107,0)]),
  (56281, [(25712,8,7,1063,883), (37287,4,3,967,191), (40298,4,5,127,0), (45859,2,4,163,0), (60159,1,3,199,0)]),
  (56327, [
   [(297,1,2,211,131), (767,5,4,151,167), (855,4,1,503,107), (926,2,3,271,487), (1152,1,1,227,571), (1352,1,3,211,239), (1353,7,3,563,367), (1772,12,4,367,211), (2342,8,9,499,107), (2359,3,3,523,251), (3017,6,6,283,643), (3204,2,4,127,859), (3275,6,7,1163,307), (3417,6,10,971,239), (3492,3,4,479,367), (3747,2,3,419,431), (3807,2,8,139,167), (3831,1,2,239,859), (4207,5,9,251,683), (4610,5,3,643,227), (5240,4,8,1171,491), (5397,7,3,367,607), (6284,1,1,167,751), (6384,1,3,907,107), (6403,2,1,487,179)],
   [(6901,14,2,311,107), (7228,4,3,947,151), (7246,6,4,139,683), (7718,5,2,163,127), (7860,9,1,283,223), (7966,6,10,263,227), (8389,1,14,307,131), (8507,2,2,107,463), (8521,2,1,227,859), (8940,3,5,491,523), (9150,4,2,431,751), (9784,2,5,139,479), (10238,1,2,751,151), (10372,3,2,227,659), (10598,3,2,239,1171), (11055,1,9,331,811), (11288,7,1,251,163), (11444,16,6,43,163), (11445,4,2,131,251), (11949,3,5,151,179), (12277,4,10,839,1019), (12651,2,4,251,227), (13481,5,1,239,107), (13536,2,3,107,547), (13982,1,2,199,523)],
   [(14194,2,13,683,0), (14468,9,3,139,383), (14555,4,4,271,431), (14702,2,1,239,367), (14745,5,11,211,251), (14772,1,2,227,163), (14985,4,2,251,659), (15330,6,5,263,127), (15758,10,5,163,311), (16082,5,10,479,107), (16144,7,12,151,0), (16207,4,11,127,331), (16356,2,6,491,607), (16693,1,1,107,499), (16755,1,10,211,151), (17376,3,10,127,359), (17954,15,1,467,263), (18082,4,1,1051,107), (18554,3,4,487,131), (18597,5,1,199,227), (19002,8,9,991,1091), (19350,3,5,311,1123), (19913,2,2,619,839), (19989,1,4,907,139), (20360,3,9,179,0)],
   [(20432,2,2,251,223), (20481,13,2,131,251), (20760,5,4,547,631), (20891,4,9,263,0), (21539,4,8,359,239), (21678,7,4,1103,199), (21772,3,1,419,167), (21994,5,3,131,127), (22053,10,7,127,223), (22654,11,6,251,191), (23182,1,2,139,863), (24041,4,8,179,0), (24143,9,1,1187,727), (24401,7,2,179,131), (24557,2,8,107,0), (24746,3,8,599,0), (25121,4,8,991,0), (25221,4,1,947,199), (25262,9,3,191,139), (25370,8,3,967,439), (25723,1,1,199,127), (25906,5,6,167,131), (26076,5,7,379,0), (26296,2,5,131,271), (26406,9,2,359,239)],
   [(26696,12,2,127,107), (27199,18,7,167,0), (27269,3,7,1123,0), (27283,4,1,359,167), (27387,3,2,823,211), (27542,1,3,151,211), (27941,10,3,151,163), (28036,3,7,191,0), (28059,9,5,431,179), (28144,1,1,179,307), (28333,4,2,467,1151), (28445,9,3,151,227), (29563,4,1,379,487), (29962,12,2,503,179), (30292,1,6,179,0), (30668,4,1,151,271), (30681,1,6,211,0), (30983,21,3,43,131), (31222,7,6,199,0), (31498,2,1,347,223), (31528,3,3,499,167), (32109,5,5,947,131), (33276,27,1,43,107), (33286,4,2,431,607), (33454,8,6,151,0)],
   [(33567,8,1,127,587), (33689,8,6,599,0), (34208,7,6,547,0), (34249,12,6,107,0), (34250,1,6,571,0), (34953,7,3,587,107), (35038,1,4,131,271), (35518,11,6,139,0), (35565,3,6,131,0), (35871,7,6,467,0), (36369,6,5,239,0), (36378,1,5,179,0), (36529,3,5,439,0), (36716,10,1,271,163), (36745,9,5,131,0), (36787,4,1,163,971), (36887,1,5,1123,0), (37247,1,5,307,0), (38234,2,5,191,0), (38532,3,5,419,0), (38696,1,2,499,263), (38892,8,2,907,619), (39024,5,5,131,0), (39166,2,5,227,0), (39754,1,5,131,0)],
   [(40115,3,5,167,0), (40669,2,2,127,967), (40757,3,1,331,347), (41558,1,2,227,1063), (42332,8,1,107,751), (42334,16,1,83,191), (42337,4,5,431,0), (42746,6,1,619,439), (43052,6,5,331,0), (43367,2,3,151,211), (43537,1,5,383,0), (43955,5,1,431,131), (44634,6,5,307,0), (44815,12,5,227,0), (45576,2,3,179,659), (46083,15,2,223,251), (46186,5,2,163,227), (46563,3,4,191,0), (46661,4,4,167,0), (46893,4,3,107,311), (47423,6,3,127,743), (47624,10,4,503,0), (47838,1,1,479,523), (47979,2,4,463,0), (48293,2,4,251,0)],
   [(48470,2,1,431,107), (48526,5,4,307,0), (48612,7,2,167,127), (48739,2,2,107,127), (48913,1,3,307,179), (49106,17,4,47,0), (49129,6,2,1031,167), (49149,3,1,107,383), (49247,4,2,107,127), (49430,2,1,883,163), (49454,0,0,0,0), (49880,6,4,107,0), (50374,1,1,587,131), (50502,4,3,167,131), (50525,7,1,199,151), (50869,4,1,271,127), (51123,3,1,223,127), (52110,1,4,107,0), (52114,5,4,419,0), (52292,4,3,367,907), (52397,1,1,743,307), (52632,4,4,487,0), (52851,0,0,0,0), (52912,1,4,251,0), (53760,1,4,283,0)],
   [(53922,4,1,151,503), (54262,12,1,163,619), (54528,3,2,439,599), (54888,1,3,691,239), (54933,7,1,631,127), (54975,10,4,179,0), (55612,3,4,631,0), (55648,6,4,211,0), (55943,2,3,607,283), (56038,6,4,163,0), (56063,12,4,431,0), (56846,1,1,163,379), (57448,1,1,227,131), (57491,3,4,211,0), (57941,1,4,191,0), (58304,1,4,631,0), (58458,3,4,107,0), (58930,2,4,199,0), (59205,3,1,659,211), (59282,2,1,599,131), (59290,1,3,179,499), (59690,10,2,431,727), (59844,1,2,463,1031), (59933,3,3,191,419), (60653,3,3,283,0)],
   [(60781,7,3,331,0), (60841,19,3,43,0), (60951,2,2,647,1171), (61183,5,1,199,643), (61254,6,3,163,0), (61382,4,3,643,0), (61490,3,2,751,499), (61583,1,3,827,0), (62158,2,3,379,0), (62430,3,1,439,179), (63436,2,3,659,0), (63662,3,1,167,151), (63990,0,0,0,0), (64163,3,3,167,0), (64179,4,3,907,0), (65165,3,2,167,1151), (65698,1,3,467,0), (66011,4,2,823,127), (66199,9,3,719,0), (66328,5,3,683,0), (66435,2,1,167,239), (66727,1,3,191,0), (68090,12,1,359,499), (68409,1,3,1039,0), (68671,7,3,359,0)],
   [(68737,5,3,107,0), (68822,16,3,151,0), (68865,4,3,883,0), (68925,1,1,431,491), (69809,4,1,263,139), (70090,1,3,691,0), (70139,2,3,107,0), (70228,2,3,571,0), (70477,2,1,163,283), (70814,5,1,443,571), (70884,12,3,239,0), (71142,5,3,191,0), (71360,2,3,131,0), (71873,13,3,227,0), (71896,3,1,151,523), (73014,3,3,167,0), (73053,7,3,283,0), (73109,1,3,1031,0), (73437,2,3,967,0), (73663,17,3,167,0), (74340,4,3,179,0), (74433,16,3,179,0), (75388,2,3,359,0), (75638,7,3,151,0), (76174,3,2,331,1171)]].flatten),
  (56557, [(15839,1,9,107,131), (22560,3,9,419,0), (53088,11,4,199,0)]),
  (56603, [(22030,2,3,1163,227), (39637,5,3,179,463), (47235,2,4,367,0)]),
  (56741, [(44445,1,2,167,107), (74358,3,2,919,131), (76780,6,2,863,523)]),
  (56879, [(6611,3,1,163,151), (21385,3,1,127,643), (46297,7,4,151,0)]),
  (56971, [(3371,6,9,251,151), (22509,5,5,139,463), (35002,1,1,179,167), (45646,3,5,107,0), (45967,1,1,823,1163), (62947,4,3,1091,0)]),
  (57569, [(14685,1,4,139,487), (21686,5,9,107,0), (25693,1,2,263,607), (40160,2,3,379,859), (40918,2,1,379,823), (53411,1,3,379,499)]),
  (57983, [(20322,3,2,607,167), (33462,3,3,787,1039), (38487,2,4,467,107), (50019,7,4,419,0), (67985,8,2,631,251)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part276_ok : Checked (Cleared 8 23 checks part276) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part288 : List Entry := [
  (58213, [(7505,4,4,179,191), (68835,2,3,199,0)]),
  (58351, [
   [(1661,7,4,823,251), (2062,1,1,563,139), (3405,20,2,919,199), (4032,2,7,227,271), (4631,4,1,151,223), (5242,2,4,131,379), (5708,12,4,563,431), (7386,3,5,163,823), (11672,3,9,919,127), (11882,10,2,239,503), (12668,8,1,491,251), (13280,1,11,727,383), (15188,3,6,251,491), (17822,8,1,107,587), (19954,1,2,107,311), (19981,7,1,463,151), (20123,1,5,971,151), (21316,2,7,503,251), (22278,8,6,331,1151), (25044,12,3,463,863), (26734,2,2,211,223), (28069,5,6,631,151), (30315,0,0,0,0), (32235,10,7,347,0), (34294,6,3,151,107)],
   [(34538,16,4,643,499), (35657,2,6,107,0), (36168,14,4,179,127), (37339,1,2,131,191), (38001,2,2,1051,151), (43979,3,5,271,0), (44394,3,3,1031,691), (47369,3,5,191,0), (48150,5,3,383,211), (50672,2,4,491,0), (54952,7,4,127,0), (59442,10,4,179,0), (59862,2,4,691,0), (60019,4,4,139,0), (63706,2,4,263,0), (65650,14,1,131,383), (66484,3,3,1163,0), (68912,0,0,0,0), (69629,21,3,47,0), (69873,5,3,151,0), (75482,10,2,727,839)]].flatten),
  (58397, [(611,8,13,659,167), (16426,4,4,167,743), (56158,6,4,307,0), (70328,4,2,163,131)]),
  (58489, [(30057,17,1,59,211), (55023,10,4,631,0)]),
  (58627, [(18002,9,11,887,0), (23257,8,2,983,331), (49905,1,1,191,431), (71197,7,3,151,0)]),
  (58673, [(15532,1,13,227,0), (19992,1,4,523,379), (29947,3,7,967,0), (37219,8,6,499,0), (44326,2,5,263,0), (66975,1,1,211,163)]),
  (58811, [(38808,9,1,431,131), (53074,1,4,379,0), (56127,12,4,167,0)]),
  (59179, [
   [(611,3,2,211,307), (830,0,0,0,0), (1298,2,5,467,127), (1644,4,13,751,619), (1710,4,3,107,211), (2094,5,14,199,383), (2584,11,7,283,1187), (2726,15,1,467,151), (2746,1,1,191,367), (2803,2,6,347,179), (3262,1,2,251,907), (3526,1,3,379,151), (3644,7,1,379,359), (3880,7,2,919,127), (3991,6,5,883,443), (4012,16,3,107,223), (4108,1,5,859,439), (4118,3,2,683,199), (4399,0,0,0,0), (4763,5,4,179,643), (4765,7,12,199,263), (4767,16,9,223,191), (5471,7,4,131,911), (5940,1,5,131,239), (5985,6,4,631,307)],
   [(6458,10,1,1063,823), (6721,1,5,311,347), (6994,1,2,347,271), (7644,6,7,139,107), (7648,3,2,151,139), (7877,8,7,179,659), (7942,3,7,311,367), (8084,12,1,827,211), (8952,3,3,251,787), (9196,16,17,359,719), (9258,1,10,127,139), (9751,1,4,439,443), (10228,4,13,251,419), (10274,1,4,127,107), (10621,2,5,271,307), (10715,5,3,1091,271), (10931,7,6,163,131), (11214,3,12,127,163), (11233,1,2,479,191), (11860,4,4,191,251), (11918,2,3,239,967), (12050,5,3,547,179), (12066,1,1,607,167), (13379,6,2,811,107), (13725,4,1,467,491)],
   [(15695,3,8,179,263), (16074,17,1,163,167), (16733,3,12,251,0), (18049,7,1,571,727), (18781,11,1,163,311), (19145,1,1,107,179), (19270,1,4,827,887), (19430,12,6,163,151), (19600,7,6,971,139), (20135,1,4,631,751), (20540,2,1,107,439), (20898,3,2,107,127), (21037,7,9,163,211), (21122,1,3,139,211), (21162,8,10,139,0), (21311,9,10,443,0), (21683,1,6,1123,587), (21807,6,1,367,347), (21877,2,10,163,0), (22446,1,3,131,367), (22456,13,9,1031,0), (22457,11,7,719,151), (22543,6,9,971,0), (23424,14,4,179,823), (23640,1,9,359,0)],
   [(24091,9,3,587,311), (24414,7,5,659,179), (24648,1,3,683,367), (24768,3,2,1091,151), (24888,5,2,223,227), (24930,3,1,127,347), (25020,13,4,827,211), (25636,4,7,307,383), (26066,6,3,883,167), (26153,1,5,359,347), (26392,6,5,107,163), (26875,2,8,947,0), (27100,12,4,359,1171), (27325,3,3,307,443), (27402,7,3,139,167), (27746,1,6,271,479), (27985,2,4,887,223), (28350,1,1,139,719), (28434,4,2,223,1051), (28651,16,4,139,167), (29068,2,1,191,379), (29356,6,5,127,151), (29488,4,7,787,0), (29640,2,7,311,0), (29958,2,1,331,1187)],
   [(30175,1,6,131,463), (30692,2,4,839,383), (30758,18,2,547,571), (31089,3,3,179,491), (31699,3,7,263,0), (31726,6,7,787,0), (32070,2,1,659,227), (33153,4,2,1063,307), (33276,5,6,743,0), (33398,8,1,1031,311), (33634,3,6,983,0), (33917,4,6,107,0), (33980,16,4,223,191), (34102,1,1,523,719), (34470,3,5,139,419), (34781,17,6,103,0), (35183,1,6,479,0), (35187,10,2,431,151), (35813,4,6,1151,0), (35935,19,4,743,571), (35954,3,1,463,127), (36540,4,5,151,131), (36550,10,1,739,151), (37066,6,6,191,0), (37251,6,6,139,0)],
   [(37392,1,5,227,839), (37619,1,5,227,631), (37960,1,6,127,0), (38098,12,6,751,0), (38417,3,2,431,107), (38885,9,2,271,607), (39396,8,6,211,0), (39788,8,1,139,167), (39855,1,6,523,0), (40211,3,1,571,307), (40261,2,3,227,167), (40493,3,1,751,971), (40860,1,1,139,563), (41059,3,5,127,0), (41080,1,1,107,151), (41569,3,2,167,587), (42863,4,5,571,0), (43159,4,5,167,0), (43740,3,2,167,1031), (43774,9,5,107,0), (43830,1,5,1171,0), (43974,1,5,787,0), (44085,2,2,1051,191), (44255,1,1,883,199), (44339,3,5,139,0)],
   [(45120,3,4,163,127), (45758,3,5,127,0), (45761,8,1,227,151), (45762,4,2,331,131), (45872,4,3,239,139), (45890,16,5,43,0), (46171,7,2,439,127), (46341,5,1,331,191), (46410,2,3,883,151), (46642,3,5,283,0), (47612,1,4,127,179), (47736,1,5,239,0), (47816,4,2,467,251), (48007,2,5,239,0), (48295,10,4,179,127), (48805,6,5,131,0), (49069,23,3,47,139), (49179,9,5,463,0), (49652,2,2,431,107), (50343,8,4,223,0), (50363,1,4,211,0), (50461,3,2,631,239), (50832,15,2,167,179), (51157,2,4,227,0), (51234,21,4,239,0)],
   [(52151,2,4,263,0), (52234,1,4,419,0), (52245,3,4,199,0), (52337,5,1,163,127), (52801,6,2,263,179), (53062,16,1,59,383), (53204,6,4,163,0), (53414,16,4,47,0), (53487,1,2,1051,367), (54081,4,2,619,163), (54358,4,4,151,0), (54774,2,4,643,0), (54965,3,3,691,107), (55461,12,3,107,127), (55715,2,3,151,127), (55857,4,4,491,0), (55977,2,1,359,379), (56190,2,1,191,223), (56510,10,4,383,0), (56558,6,4,479,0), (57461,2,3,127,239), (57547,14,2,439,823), (57857,3,1,499,131), (57997,3,4,163,0), (58044,5,4,571,0)],
   [(58255,10,3,151,127), (58469,9,1,283,523), (58945,6,2,307,467), (59095,11,4,191,0), (59460,2,2,571,163), (59848,12,4,107,0), (59856,2,3,163,311), (59899,1,4,359,0), (60321,5,4,607,0), (60630,19,3,67,227), (60770,3,1,751,239), (60961,14,4,139,0), (61178,18,4,127,0), (61477,14,2,251,167), (61695,6,2,439,743), (61877,1,4,131,0), (62135,1,3,227,139), (62205,10,3,1019,271), (62342,3,4,479,0), (62444,2,1,131,691), (62729,4,4,499,0), (63048,4,4,191,0), (63716,9,1,367,179), (63806,5,4,131,0), (64812,8,4,643,0)],
   [(65026,3,4,787,0), (65393,3,3,307,1123), (65454,2,2,239,919), (65581,5,4,563,0), (65784,3,4,167,0), (65866,5,3,163,443), (65867,10,4,643,0), (65903,2,2,823,347), (65911,2,1,631,827), (66054,6,4,283,0), (66253,4,3,283,191), (66489,6,4,151,0), (66902,1,3,227,0), (67050,5,3,307,0), (67209,5,3,283,0), (67805,1,3,127,0), (68078,8,1,307,463), (68834,3,3,107,0), (68920,1,3,811,0), (69177,5,3,131,0), (69304,3,2,367,431), (69435,1,3,107,0), (69716,3,3,1063,0), (69797,3,3,107,0), (69826,12,2,199,479)],
   [(69875,10,2,191,107), (70014,5,1,827,443), (70170,1,3,199,0), (70295,2,3,107,0), (70528,4,3,179,0), (71326,7,3,139,0), (71649,3,3,191,0), (72098,1,3,571,0), (72584,14,1,307,311), (72683,8,3,307,0), (72928,2,1,263,719), (73065,9,2,967,827), (73196,4,1,271,107), (73321,1,3,1039,0), (73366,1,3,659,0), (73825,3,3,127,0), (75369,4,3,131,0), (75465,4,3,311,0), (75473,1,3,331,0), (75498,4,1,151,199), (75643,1,3,151,0), (76282,5,3,139,0), (76421,5,3,139,0), (76491,3,3,223,0), (76686,9,3,443,0)],
   [(76893,1,3,367,0)]].flatten),
  (59317, [(559,2,4,1019,971), (1475,5,1,1039,199), (16739,2,7,491,311), (35624,1,6,271,0), (37147,9,6,179,0), (40228,5,2,131,887), (42798,1,5,251,0), (52788,1,4,823,0)]),
  (59593, [(47228,5,3,571,431), (64938,1,1,359,811)]),
  (59639, [(1049,5,5,491,199), (9445,4,1,139,239), (16638,3,13,211,0), (28962,4,3,419,587), (44866,16,2,43,619), (71334,9,3,839,0)]),
  (60007, [(14455,3,3,331,139), (26888,9,4,919,163), (32585,1,1,107,947)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part288_ok : Checked (Cleared 8 23 checks part288) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part300 : List Entry := [
  (60191, [(3736,5,4,107,167), (28793,10,8,367,0), (47348,4,5,163,0), (48855,1,5,151,0), (49504,7,5,107,0), (52382,16,2,179,1031), (54562,10,4,127,0), (60699,4,3,199,139), (70036,17,3,587,0)]),
  (60283, [(14485,4,5,151,739), (43525,4,1,283,991), (52628,2,4,131,0), (64107,6,2,523,1087), (67918,5,3,127,383)]),
  (60559, [(24524,1,1,239,151), (33010,12,4,359,179), (33487,3,2,271,727), (50625,6,1,151,167)]),
  (60881, [(17845,9,7,479,859), (25675,16,5,43,383), (65518,5,1,151,167), (68503,1,4,463,0)]),
  (61111, [(7181,1,10,911,1039), (13015,1,2,443,503), (49856,10,5,199,0), (72688,4,1,271,887)]),
  (61157, [(21150,3,3,439,607), (49974,6,2,487,491), (66317,1,3,211,643)]),
  (61249, [(19960,3,4,191,383), (36370,3,3,167,311)]),
  (61433, [(8415,5,2,223,367), (27940,3,8,599,0), (66392,2,4,463,0), (73855,4,3,359,0)]),
  (61571, [(25786,19,1,179,211), (42524,9,4,131,283), (57182,3,4,563,0), (74236,3,3,283,0)]),
  (61709, [(27456,1,8,127,0), (28223,13,8,131,0), (44345,14,2,479,907)]),
  (61801, [(19448,3,4,487,811)]),
  (61847, [(2739,3,3,227,659), (30518,3,4,151,443), (38206,4,1,179,727), (43787,3,5,379,0), (52248,4,4,839,131), (72412,4,4,139,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part300_ok : Checked (Cleared 8 23 checks part300) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part312 : List Entry := [
  (61939, [(15075,1,2,727,599), (35285,8,6,139,431), (61232,2,4,883,0)]),
  (62077, [(2580,4,1,283,643), (27553,7,8,587,0), (45073,1,1,487,523), (59797,1,4,1063,0), (61820,1,4,167,0)]),
  (62261, [(7482,2,2,331,179), (11266,3,4,947,379), (59733,3,4,239,0), (72750,2,4,239,0)]),
  (62353, [(2774,4,7,151,251), (3418,16,7,131,787), (4019,3,7,571,163), (25521,6,2,107,503), (42359,20,1,479,523), (49579,1,5,131,0), (63644,1,4,151,0)]),
  (62399, [(12197,4,13,419,107), (61578,13,4,1103,0)]),
  (62537, []),
  (62767, [(11995,14,5,107,211), (17547,3,1,251,1091), (32508,1,1,179,419), (73509,12,4,139,0)]),
  (62813, [(14491,7,3,359,1087), (16242,3,3,1063,463), (23768,16,10,311,0), (42731,1,1,167,163), (47974,18,5,43,0), (63343,2,4,107,0), (72037,3,4,191,0)]),
  (63043, [(4386,4,3,179,523), (19815,1,9,307,251), (34756,4,3,263,107), (38568,12,6,307,0), (55419,1,5,227,0)]),
  (63227, [(8168,6,3,1031,599), (15138,1,1,467,359), (24501,4,4,883,419), (37382,17,1,751,859), (45455,5,6,131,0), (69260,1,1,239,223)]),
  (63319, [(564,7,4,971,919), (23555,6,1,127,587), (26229,2,6,379,127), (51901,16,4,463,283)]),
  (63641, [(8335,1,2,751,191), (18749,3,3,571,107), (35915,12,5,563,347), (40048,3,1,719,223), (68721,7,4,131,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part312_ok : Checked (Cleared 8 23 checks part312) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part324 : List Entry := [
  (63779, [
   [(4999,6,5,107,191), (5164,8,3,347,479), (6426,2,4,431,643), (7873,3,11,823,491), (11653,6,1,911,167), (12302,4,5,563,127), (14887,1,10,619,163), (17419,4,5,167,179), (17684,3,5,1151,151), (19836,6,1,1123,167), (19984,2,6,547,227), (20540,3,8,863,503), (20783,6,1,311,211), (22294,1,1,251,227), (23255,10,1,163,239), (30561,2,4,139,151), (32202,6,4,271,251), (33829,2,1,107,131), (35256,10,1,271,331), (35678,3,1,107,719), (37109,3,1,787,619), (39327,6,1,587,1123), (42773,1,6,971,0), (44973,1,6,1171,0), (45361,12,6,491,0)],
   [(49590,6,4,283,751), (51127,15,5,263,0), (52085,7,1,463,383), (52661,2,2,107,383), (55352,8,5,139,0), (56773,2,5,131,0), (58424,5,4,167,0), (58922,2,3,211,1039), (59093,18,4,227,0), (59223,2,3,191,179), (60902,5,1,307,463), (63081,8,4,191,0), (63611,4,4,487,0), (64572,1,3,431,619), (69493,2,4,151,0), (73233,6,4,331,0), (76307,4,4,587,0)]].flatten),
  (63871, [(6598,3,10,131,887), (11710,2,7,151,107)]),
  (64147, [(7472,2,3,487,823), (12180,2,6,283,163), (20829,16,6,191,887), (21887,4,10,587,503), (25628,3,10,647,0), (62800,5,1,151,311)]),
  (64193, [(14042,16,2,43,239), (14163,15,2,463,347)]),
  (64331, [(6986,1,1,971,191), (71701,3,2,827,127), (76334,2,2,467,439)]),
  (64423, [(32429,1,8,563,0), (49762,11,2,863,359), (51423,11,2,1051,691), (59372,6,3,719,463), (61725,3,1,211,223), (63878,10,1,139,347), (72584,2,2,163,1171), (74860,2,4,227,0)]),
  (64469, [(12872,2,8,211,563), (42598,1,3,271,283), (42893,2,6,919,0), (45943,3,2,199,863), (61247,5,3,1031,131), (70929,8,2,463,479)]),
  (64837, [(52130,4,2,131,127), (52226,1,3,599,139), (55109,7,5,131,0)]),
  (65159, [(2375,1,1,1103,619), (8747,2,3,683,587), (23476,2,1,211,967), (29516,4,2,163,367), (68684,1,4,367,0)]),
  (65251, [(3324,2,7,239,331), (7768,9,1,167,491), (20051,7,6,523,127), (32804,7,8,151,0), (52985,16,2,59,251), (53669,12,3,107,223), (73918,10,4,199,0), (76782,2,1,251,419)]),
  (65389, [(14258,4,12,331,647), (30315,6,9,131,0)]),
  (65573, [(14132,3,3,631,643), (33082,3,8,443,0), (36008,3,2,167,787), (42488,17,1,239,283), (67836,5,4,131,0), (73914,5,4,739,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part324_ok : Checked (Cleared 8 23 checks part324) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part336 : List Entry := [
  (65711, [(17759,1,14,643,0), (65409,7,2,239,887)]),
  (65803, [(11287,1,4,719,1171), (74512,4,2,107,191)]),
  (66217, [(23140,5,11,223,0), (38145,7,7,139,0), (41171,2,6,787,431), (48973,3,6,139,0), (55814,14,2,311,151), (68791,3,2,271,127), (76721,1,3,199,151)]),
  (66263, [
   [(628,10,2,163,139), (765,3,1,107,599), (1941,1,3,139,311), (2726,2,4,787,151), (3216,0,0,0,0), (4767,12,1,859,107), (13062,1,1,331,199), (14101,3,7,163,499), (14219,3,4,419,107), (24594,2,1,131,751), (26575,3,1,239,383), (26837,2,10,239,0), (27940,3,2,167,947), (31468,20,4,47,359), (34250,5,1,479,1103), (38048,1,5,419,251), (38126,14,2,107,499), (38283,8,3,167,439), (39646,0,0,0,0), (41656,16,2,271,463), (42173,2,4,827,571), (42265,4,1,127,167), (43226,1,2,191,479), (43578,2,5,191,347), (46978,3,6,167,0)],
   [(49291,10,6,127,0), (52874,3,1,107,991), (53051,12,2,647,1163), (56071,4,3,619,1031), (56130,6,4,199,887), (56366,13,3,971,311), (56588,0,0,0,0), (61485,2,1,971,907), (61818,10,5,971,0), (63497,11,2,211,811), (65838,3,2,139,127), (66505,1,4,823,0), (68371,1,4,151,0), (69525,12,4,223,0), (73683,1,4,127,0), (74016,2,4,907,0), (74193,2,2,599,607), (74389,2,4,107,0)]].flatten),
  (66401, [(8205,1,3,487,167), (16375,1,6,163,179), (67346,3,4,271,0)]),
  (66631, [(26420,8,10,151,0), (41313,8,7,311,0)]),
  (66769, [(18460,6,1,199,131), (22416,13,8,151,131), (44794,2,2,727,1051), (55742,1,5,1151,0), (64916,2,4,131,0), (70477,22,2,127,167), (75293,6,1,971,163)]),
  (66907, [(32735,2,1,787,1063), (41628,7,4,223,739)]),
  (67091, [(31164,9,2,983,107), (60200,17,5,47,0)]),
  (67183, [(12091,9,14,919,359), (39489,11,4,463,1103), (63294,1,3,1051,167), (66397,2,4,347,0)]),
  (67321, [(7938,6,11,107,199), (31299,2,5,167,191), (31302,3,1,191,239), (76743,5,4,107,0)]),
  (67597, [(16978,3,3,359,587), (36592,5,4,659,139)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part336_ok : Checked (Cleared 8 23 checks part336) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part348 : List Entry := [
  (67919, [(11825,15,9,107,211), (28907,5,1,1063,523), (39901,3,7,487,0), (45706,1,3,211,131), (57510,7,1,271,179), (60121,4,5,251,0)]),
  (68011, [(8019,4,3,431,307), (23048,4,1,179,1163), (23662,5,7,643,523), (39273,1,3,283,167), (39999,2,3,647,439), (75855,9,4,151,0)]),
  (68149, [(27805,10,1,223,503), (42460,3,4,439,127)]),
  (68287, [(19006,8,4,439,1187), (36944,3,1,191,199), (37763,2,1,151,739), (48465,2,4,863,479)]),
  (68333, [(12455,2,2,211,139), (26875,4,10,1091,0), (76847,3,4,359,0)]),
  (68977, [(53345,5,4,139,167), (54352,3,4,311,211), (68878,4,4,191,0), (69728,1,4,571,0)]),
  (69023, [(5182,3,1,839,331), (10486,3,7,479,167), (43038,1,2,383,587)]),
  (69253, [(29197,2,6,439,211), (39655,1,4,139,1039), (64061,7,3,887,571), (68197,8,2,331,479)]),
  (69299, [(1410,4,5,859,727), (49293,7,3,107,503), (68210,1,5,587,0)]),
  (69437, [(2973,4,10,311,947), (45967,1,2,419,1171)]),
  (69529, [(9584,20,2,487,107), (12732,4,2,547,211), (15222,1,12,1091,107), (18020,1,2,239,263), (49250,4,2,367,131), (50779,1,2,887,107), (63215,20,2,43,823)]),
  (69851, [(16810,5,13,191,911), (33884,2,7,139,239)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part348_ok : Checked (Cleared 8 23 checks part348) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part360 : List Entry := [
  (69943, [(7500,1,2,631,599), (12399,1,5,127,491), (21869,1,1,587,1051), (42194,2,7,179,0), (42674,3,5,491,367), (58830,7,5,311,0), (68022,3,5,683,0), (74379,5,1,743,283)]),
  (70127, [(12110,12,4,463,211), (24064,4,1,1063,167), (29986,4,8,487,683), (34557,4,5,139,331), (53786,2,1,331,971), (62176,14,5,1151,0), (62400,2,5,523,0)]),
  (70219, [
   [(1109,1,8,131,227), (3179,3,2,271,131), (5899,4,3,107,167), (8121,8,1,167,439), (9477,4,9,163,563), (11803,2,1,911,587), (12953,1,3,139,199), (15339,2,3,263,431), (15809,7,5,127,523), (16204,1,2,167,223), (18548,2,8,439,191), (19905,7,9,307,139), (26612,1,4,199,139), (28288,1,5,179,227), (30087,10,2,367,227), (33364,3,5,431,163), (33598,1,2,683,223), (34300,2,5,463,139), (34463,1,7,127,131), (36385,7,5,587,139), (40091,14,8,839,0), (40890,1,4,503,163), (44707,4,7,1151,0), (49696,1,6,199,0), (53779,1,6,167,0)],
   [(55590,6,6,251,0), (56625,5,5,347,0), (59081,4,1,283,859), (60448,6,5,859,0), (61090,16,5,163,0), (63845,4,2,131,571), (65059,0,0,0,0), (66176,1,5,271,0), (66810,1,5,199,0), (70818,10,1,607,487), (72999,6,4,131,0), (73902,3,3,347,1019), (75377,6,1,383,163)]].flatten),
  (70403, [(47195,3,6,503,0), (73808,4,4,587,0)]),
  (70541, []),
  (70817, [(35315,1,6,163,683), (55814,1,6,139,0), (64817,1,5,307,0)]),
  (70909, [(2928,4,2,251,331), (14334,4,1,167,383), (24106,3,12,163,0), (54337,8,5,467,127), (71896,8,4,263,0)]),
  (71047, [(3470,2,3,547,167), (9132,4,10,467,379), (46367,13,2,107,367)]),
  (71507, [(15777,3,6,191,227), (34997,3,1,383,151), (40188,2,3,251,491), (65748,13,1,379,911), (73558,3,4,127,0), (75308,1,4,599,0)]),
  (71737, [(27119,4,2,107,439), (70842,3,5,179,0), (73790,5,3,359,179)]),
  (71783, [(23541,2,9,131,227), (40998,8,4,107,251), (58426,9,4,263,191), (61937,1,5,439,0)]),
  (72151, [(8622,11,4,283,127), (34572,1,6,107,227), (60650,12,1,179,127)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part360_ok : Checked (Cleared 8 23 checks part360) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part372 : List Entry := [
  (72427, [(156,1,3,307,719), (215,3,8,251,727), (924,5,3,227,167), (6883,3,3,439,907), (10220,2,3,1031,571), (13688,8,2,139,131), (14341,2,6,227,107), (15268,5,3,823,647), (16263,5,5,151,179), (23908,2,9,827,379), (28586,4,5,271,227), (31195,7,1,359,179), (31787,1,5,151,199), (38557,1,8,503,0), (42518,10,1,127,167), (42635,4,2,107,167), (42986,1,7,167,0), (45472,2,7,991,0), (52377,7,1,283,239), (53328,1,2,1063,863), (54669,11,3,151,379), (59426,10,1,107,719), (63167,6,5,311,0), (66094,3,5,211,0), (71040,3,1,1051,1091)]),
  (72749, [(15454,2,17,443,331), (15859,3,3,251,223), (35532,13,8,191,167), (38118,4,8,383,0), (58549,16,6,59,0)]),
  (72841, []),
  (72887, [(7272,4,6,211,463), (14722,6,1,107,199), (21429,2,2,251,811), (33942,10,2,787,139), (68568,2,3,263,107)]),
  (73163, [(21172,13,3,823,263), (51874,1,6,227,0), (63366,5,5,311,0)]),
  (73301, [(11018,2,13,131,263), (12560,1,1,151,311), (15957,2,8,167,739), (38999,2,1,239,283), (66005,3,5,331,0)]),
  (73393, [(3865,6,4,283,223), (13244,6,13,503,967), (16765,6,6,503,227)]),
  (73439, [
   [(1212,2,4,179,727), (1309,2,1,127,271), (1551,2,1,131,359), (2099,15,12,151,251), (2149,1,1,479,691), (2416,12,2,439,271), (2820,3,1,127,751), (3218,5,3,263,107), (3744,5,4,263,131), (3882,5,3,307,683), (4214,1,2,179,379), (4428,1,4,223,1019), (4613,1,2,919,107), (4684,1,11,107,167), (4731,9,4,367,271), (5959,2,2,163,503), (6507,3,9,227,719), (6765,6,1,659,107), (7883,1,10,1103,307), (8178,4,11,211,191), (8582,9,1,151,283), (9199,1,7,251,1163), (9491,11,8,419,479), (9504,3,1,223,607), (10062,11,1,607,307)],
   [(10145,5,12,719,211), (10527,1,2,607,439), (10715,5,2,983,311), (10844,7,1,199,127), (10914,1,4,311,331), (11140,5,2,619,107), (11317,6,1,367,499), (11364,3,3,499,179), (11622,4,12,1103,211), (11954,17,9,79,151), (11989,9,13,127,239), (12083,2,5,379,139), (12929,2,1,491,431), (13073,1,8,571,359), (13204,3,1,271,331), (13634,7,7,271,467), (14010,6,9,131,251), (14251,2,4,331,179), (15103,10,8,283,131), (15601,2,6,367,683), (15773,4,12,631,1063), (16214,4,1,151,271), (16322,1,8,283,271), (16472,4,3,107,643), (16827,8,6,283,691)],
   [(16907,4,8,647,311), (16971,1,10,163,347), (18029,6,6,467,359), (18293,6,10,107,211), (18472,5,7,263,191), (19304,6,3,907,547), (19891,2,3,131,463), (20035,1,12,263,139), (20254,4,5,379,1019), (20368,5,3,107,419), (21213,5,3,179,271), (21664,10,5,619,1039), (22277,1,6,419,131), (22447,10,1,163,271), (23443,2,6,283,263), (23778,4,1,227,107), (24195,4,13,823,0), (24252,16,3,839,179), (24582,5,1,1019,367), (24682,5,4,163,127), (25008,5,1,163,223), (25499,3,1,331,503), (25567,2,13,383,0), (25775,2,11,107,887), (25937,1,3,743,503)],
   [(26136,6,3,379,127), (26272,2,8,179,863), (26606,3,2,971,1063), (27259,4,12,647,0), (27517,6,2,599,199), (27532,1,2,367,211), (27949,1,1,199,251), (28815,2,8,331,463), (30641,3,2,947,367), (31957,6,10,131,0), (32167,2,10,1091,0), (32182,8,2,479,191), (32490,3,3,479,383), (32534,7,4,239,107), (32850,2,10,367,0), (34220,4,1,227,359), (34311,6,2,383,239), (34483,8,4,859,239), (35063,7,3,359,239), (35484,5,6,751,691), (35569,5,2,547,479), (36048,4,2,179,479), (36162,6,1,107,599), (36221,3,5,127,631), (36274,8,1,311,719)],
   [(36321,3,1,167,227), (36723,1,2,467,331), (37366,11,1,443,751), (37650,8,9,691,0), (37886,13,3,131,107), (38054,4,5,167,107), (38198,1,5,211,239), (38398,3,4,179,127), (38901,2,4,127,151), (39389,1,1,131,859), (39904,3,7,127,331), (40025,3,3,311,967), (40466,6,8,263,0), (40746,2,8,227,0), (41367,11,6,263,487), (41535,10,8,107,0), (41831,4,1,107,131), (41870,9,8,107,0), (42957,4,3,547,307), (43944,2,4,619,839), (44261,2,3,443,487), (44506,1,4,191,1123), (44616,2,1,127,383), (45433,21,1,563,1031), (45486,7,2,883,907)],
   [(46056,10,7,263,0), (46157,7,3,239,227), (46170,2,7,1019,0), (46269,5,4,127,191), (46480,1,2,491,311), (46637,1,2,163,167), (46856,1,4,131,659), (47093,3,7,727,0), (47142,7,7,179,0), (47329,2,2,227,631), (47933,8,7,107,0), (48458,1,7,683,0), (48971,5,4,719,443), (49021,4,7,743,0), (49410,1,7,107,0), (49769,5,7,263,0), (49915,1,7,563,0), (49974,6,7,167,0), (50027,3,7,491,0), (50855,3,1,607,199), (50887,2,7,719,0), (50920,2,5,107,191), (51126,5,7,463,0), (51932,2,6,787,0), (52489,1,5,131,167)],
   [(52546,1,6,211,0), (52747,1,5,647,919), (53044,2,1,719,199), (53136,8,6,463,0), (53543,1,6,1031,0), (53828,7,3,199,223), (54607,17,2,47,463), (54985,7,3,991,379), (55570,14,6,199,0), (55943,1,4,307,359), (56071,9,6,359,0), (56086,7,3,331,251), (56252,4,1,563,1163), (56275,4,4,179,131), (56632,4,3,547,911), (56914,2,1,1087,419), (56967,3,3,463,811), (57021,4,2,487,251), (57058,2,6,199,0), (57104,7,2,107,139), (57941,4,2,563,887), (58136,8,2,191,347), (58566,4,6,467,0), (59354,2,2,571,647), (59784,3,6,191,0)],
   [(60298,3,4,239,347), (60627,3,3,151,431), (61422,17,6,47,0), (61902,5,5,283,0), (62135,3,1,251,151), (62506,13,5,179,0), (62523,2,1,127,331), (62823,6,5,1187,0), (62952,2,5,503,0), (63622,9,4,263,967), (63967,7,4,139,151), (64121,5,5,419,0), (64286,2,3,1039,991), (64389,5,2,251,827), (65471,15,1,131,811), (65667,1,5,1123,0), (66348,12,1,131,479), (67072,5,4,223,359), (67711,2,5,191,0), (67811,3,5,379,0), (68401,2,5,199,0), (68679,8,5,239,0), (68874,2,3,179,743), (68915,11,4,283,223), (69702,1,5,827,0)],
   [(69926,6,5,359,0), (70087,13,5,491,0), (70434,8,3,787,179), (70839,17,5,163,0), (71233,5,1,487,863), (71721,3,1,223,379), (72007,3,3,619,283), (72252,1,1,983,151), (72286,4,3,1123,467), (72581,3,4,191,1123), (72628,6,4,1063,907), (72755,11,2,127,359), (72975,10,5,479,0), (73404,5,2,131,347), (73834,2,2,139,947), (74576,8,5,107,0), (74774,6,4,223,419), (75425,3,5,151,0), (75533,2,5,811,0), (76325,20,5,443,0), (76799,7,5,163,0), (76970,2,1,467,191)]].flatten),
  (73531, []),
  (73669, [(8586,3,8,139,311), (12225,4,4,167,547), (16784,2,1,227,191), (39915,11,6,151,191), (76357,7,3,1151,227)]),
  (73807, [(23453,11,1,379,191), (41548,4,8,251,0)]),
  (73991, [(26394,11,4,743,811), (73796,1,1,487,263)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part372_ok : Checked (Cleared 8 23 checks part372) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part384 : List Entry := [
  (74083, [(52702,4,6,827,0)]),
  (74267, [(2444,19,7,59,263), (22016,5,4,191,331)]),
  (74773, [(16064,8,3,131,167), (21961,3,8,127,139)]),
  (74819, [(35718,3,9,239,0), (47181,11,7,131,0), (52461,1,1,743,107), (58782,2,2,179,191)]),
  (74911, [(14535,4,19,131,479), (60852,2,6,179,0), (62181,4,2,211,331), (67210,11,5,127,0)]),
  (74957, [(12792,7,6,523,467), (13066,5,6,487,127), (22491,12,3,227,151), (54241,19,6,107,0), (71143,1,5,199,0)]),
  (75233, [(25441,2,5,739,379)]),
  (75877, [(22618,4,3,367,179), (38560,17,7,199,1019), (47276,20,2,487,547), (60443,11,4,199,499), (65048,6,1,983,911), (74150,2,3,311,163), (76727,3,1,179,127)]),
  (75923, [(7611,1,9,131,163), (34629,9,2,139,1039), (43860,10,2,683,691), (75952,2,2,127,139)]),
  (76061, [(18936,1,8,491,859), (40078,4,1,151,191), (42830,9,8,191,0), (47875,1,2,131,283)]),
  (76199, [(5325,8,8,127,151), (10311,3,3,887,127), (11991,6,13,251,991), (30207,3,4,907,211), (33562,5,1,283,191), (35297,1,8,131,139), (54404,3,6,691,223)]),
  (76291, [
   [(551,2,3,431,659), (1728,7,3,131,311), (1813,3,2,439,727), (2330,4,15,227,383), (2408,10,3,179,491), (2473,8,10,179,227), (3936,8,2,331,211), (3948,3,15,127,547), (4532,3,4,827,127), (4618,3,4,571,263), (4750,1,3,167,419), (5444,7,3,331,271), (6212,1,1,163,1187), (6622,3,1,199,971), (6906,16,4,79,1031), (7078,11,9,131,1039), (7783,8,2,607,523), (7962,3,4,131,419), (8233,5,2,647,1051), (10191,5,7,367,347), (10227,3,6,151,1063), (10234,6,10,307,139), (10724,9,14,751,619), (10743,13,2,139,307), (11387,14,2,127,631)],
   [(11590,1,9,127,199), (11918,1,7,139,167), (12134,6,1,127,491), (12599,1,8,167,547), (13986,2,2,191,991), (14026,12,1,239,251), (14465,7,4,227,139), (14941,2,2,191,271), (15343,15,2,739,311), (15491,3,2,163,379), (15549,1,4,211,463), (16959,17,1,227,379), (16962,7,1,227,1091), (18129,6,1,131,167), (18335,16,2,347,127), (18366,1,2,463,139), (18842,2,1,179,1063), (19118,15,8,383,463), (19674,7,3,211,127), (20371,1,2,239,151), (20633,3,10,947,227), (21962,1,2,367,347), (22453,1,2,199,619), (24005,4,7,563,151), (24030,14,4,431,587)],
   [(24460,2,3,199,619), (24828,4,2,311,239), (26402,8,9,131,179), (27064,2,13,271,0), (27083,4,8,727,311), (27288,4,4,283,211), (27730,1,3,1039,191), (28552,1,12,463,0), (28767,4,3,191,919), (28937,4,6,163,151), (30224,4,1,439,379), (30307,4,1,467,263), (30323,6,1,467,151), (30401,1,7,251,271), (30616,3,1,311,139), (30710,4,2,139,839), (31385,3,2,251,467), (32981,12,1,379,211), (33271,3,5,283,499), (33664,1,1,251,479), (33686,3,7,199,479), (33970,22,3,59,227), (34276,2,7,683,331), (34377,2,3,1103,251), (34448,16,5,67,863)],
   [(34780,4,9,311,227), (34835,13,4,907,131), (35725,4,5,571,431), (35842,3,1,383,163), (36342,1,2,563,1187), (36668,6,4,211,907), (36672,2,6,523,163), (37581,13,3,727,127), (37937,6,5,199,263), (38305,5,1,271,191), (38380,5,6,1163,383), (38435,3,6,479,347), (38861,1,6,911,547), (41890,2,6,383,223), (42919,10,8,307,0), (44752,3,8,1019,0), (45253,3,4,227,419), (45382,17,2,439,239), (46040,2,6,223,383), (46948,16,2,311,379), (46964,2,3,139,379), (47034,1,1,223,367), (48324,6,5,419,199), (48444,3,2,647,983), (49149,2,1,367,503)],
   [(49676,2,7,263,0), (50052,4,3,379,139), (50434,1,4,263,311), (51540,1,7,571,0), (53862,5,1,179,463), (54266,1,6,227,431), (55549,5,6,347,0), (56341,2,2,127,431), (58319,9,2,251,1063), (58614,5,4,227,199), (58695,5,5,179,383), (60524,12,6,311,0), (62554,8,2,467,1171), (64136,14,4,139,163), (64277,2,1,499,131), (65610,6,4,683,331), (66134,7,1,163,127), (66814,2,2,179,211), (67244,1,2,211,223), (69187,5,5,139,0), (69886,13,5,643,0), (70312,3,5,383,0), (70743,4,1,167,719), (71615,7,2,751,647), (72885,3,5,983,0)],
   [(76403,6,1,643,311), (76637,2,5,743,0), (76652,1,2,719,547)]].flatten)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part384_ok : Checked (Cleared 8 23 checks part384) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part396 : List Entry := [
  (76337, [(51180,3,1,163,251), (58717,4,4,107,619)]),
  (76429, [(25063,1,3,607,587), (31886,3,6,487,359), (43591,15,7,167,107), (49088,8,6,311,167), (68600,1,1,359,191), (76470,2,4,571,139)]),
  (76567, [(2922,6,4,199,307), (5813,5,3,151,431), (21207,6,4,191,139), (44161,3,1,683,431), (48964,2,7,199,0), (50167,19,7,431,0)]),
  (76613, [(38980,1,7,283,179), (48633,8,1,431,251), (65143,3,2,307,107)]),
  (76751, [
   [(104,4,7,607,179), (355,0,0,0,0), (1065,0,0,0,0), (1870,5,1,1051,367), (3896,2,4,271,359), (5056,2,9,1031,131), (6476,10,4,619,191), (11641,5,2,563,179), (18510,1,4,127,151), (18593,6,2,439,227), (19930,2,7,383,619), (22730,4,5,179,479), (22813,1,2,283,631), (27159,2,1,131,263), (27661,9,13,151,0), (30217,2,3,107,739), (30960,3,10,547,131), (42252,7,5,199,839), (42846,12,5,1019,191), (43704,23,2,691,127), (52702,6,7,743,0), (52907,2,5,631,479), (53707,2,7,191,0), (56950,9,4,163,167), (58162,2,6,571,0)],
   [(62006,2,3,919,311), (62066,2,3,347,131), (70049,7,5,139,0), (70508,2,5,547,0), (71267,1,5,251,0), (72283,1,5,991,0), (74101,6,1,307,359), (74456,8,5,107,0)]].flatten),
  (76889, [(8596,4,1,223,283), (44996,12,5,331,823)]),
  (76981, [(22710,1,7,643,199), (23359,1,12,107,239), (26832,5,13,307,0), (26835,3,4,839,719), (44849,16,1,1163,139)]),
  (77257, [(25933,1,4,107,163), (63450,2,6,811,0), (67256,6,1,107,1163)]),
  (77303, [(9212,19,1,83,179), (55695,5,2,107,127)]),
  (77533, [(20210,4,7,359,463), (28529,3,1,991,727), (48574,7,1,619,251), (51354,5,1,587,491), (68598,13,1,571,127), (68825,2,4,127,347)]),
  (77579, [(28333,7,1,283,131), (60300,8,6,1103,0)]),
  (77947, [(14061,7,6,331,131), (32725,8,10,191,347), (56345,11,7,503,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part396_ok : Checked (Cleared 8 23 checks part396) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part408 : List Entry := [
  (77993, [(17395,5,1,151,199), (27571,4,6,239,131), (30848,4,3,251,607), (36816,6,1,467,751), (53528,3,2,127,211), (68123,9,3,131,167), (68135,15,6,127,0)]),
  (78131, [
   [(4257,0,0,0,0), (5712,3,10,139,151), (6491,9,1,139,883), (7553,9,11,271,139), (7661,18,16,251,971), (9884,11,7,131,479), (11258,4,13,107,163), (13912,7,3,283,227), (14828,1,4,127,163), (17711,21,6,211,107), (18023,3,4,983,719), (25573,2,6,1103,911), (25902,7,11,463,443), (31683,3,9,163,487), (34641,15,2,307,223), (38485,0,0,0,0), (39165,10,5,503,107), (42402,2,2,179,743), (46146,4,3,251,227), (47119,4,1,263,179), (50107,2,2,283,347), (50987,7,7,547,0), (55468,1,5,127,503), (58891,7,3,487,787), (60813,2,1,367,283)],
   [(62555,4,4,1051,199), (64360,5,6,179,0), (73306,6,4,719,811), (74688,4,5,431,0), (75076,5,5,223,0), (76790,6,4,859,439), (76826,11,2,1051,347)]].flatten),
  (78361, [(15600,2,4,167,367), (48851,1,5,1087,127), (68551,12,6,131,0)]),
  (78499, [(1775,6,1,367,199), (4498,1,3,419,139), (11809,1,3,631,131), (20536,17,4,43,167), (61808,3,4,179,151), (64110,2,2,331,239), (73590,2,2,151,419)]),
  (78959, [(24070,5,4,751,727), (46999,7,6,347,239)]),
  (79327, [(14083,4,3,1031,251), (47622,2,1,107,311), (50851,3,3,487,127), (53831,5,1,443,1123), (68246,1,3,547,179)]),
  (79511, [(20190,2,3,107,379), (34551,4,2,1051,307), (65592,16,1,947,739)]),
  (79603, [(12685,1,3,479,107), (15304,3,5,271,227), (24080,5,5,1187,191), (26716,2,1,1103,271), (34644,1,6,463,107), (58967,3,4,383,719), (63282,15,4,1171,1091)]),
  (79649, []),
  (79741, [(18092,10,19,643,71), (23461,5,10,347,523), (25101,2,2,479,1063), (27639,1,3,163,283), (46997,3,2,967,131), (69748,16,5,431,719)]),
  (79787, [(7094,10,10,191,151), (25156,2,2,191,967), (33099,1,2,151,191), (37368,3,8,131,443), (45795,2,1,127,379), (48609,10,4,439,131), (62040,10,2,139,359), (74801,5,5,283,0)]),
  (79879, [(8591,2,2,107,419), (9204,4,11,227,1103), (11643,2,5,167,263), (16134,9,7,631,907), (30530,2,1,431,311), (57254,1,5,619,107)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part408_ok : Checked (Cleared 8 23 checks part408) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part420 : List Entry := [
  (80063, [(1247,7,2,167,1019), (2817,14,1,919,463), (6661,1,1,163,131), (9507,9,9,131,1187), (12771,5,7,463,239), (15932,2,4,223,1103), (31816,2,2,1151,727), (41732,6,3,883,139), (47984,3,7,347,643)]),
  (80293, [(12179,1,9,563,479), (16762,2,2,487,179), (45927,7,1,479,419)]),
  (80477, [(16127,16,1,59,607), (17088,1,1,131,547), (54567,13,5,523,883), (59522,5,7,1087,0), (74207,13,5,127,0)]),
  (80753, [(19436,1,2,547,271), (42957,1,4,547,251)]),
  (80891, [(22401,1,2,139,239), (45095,1,7,691,211), (63354,2,4,191,227)]),
  (81121, [(816,2,4,1171,283), (11938,20,1,43,823), (19112,2,1,991,283), (22919,1,1,127,547), (73707,6,6,1151,0)]),
  (81167, [(1034,11,6,1103,331), (8340,11,7,283,199), (21500,1,6,251,283), (71041,1,6,1123,0)]),
  (81259, [(18582,1,5,167,151)]),
  (81397, [(7486,4,1,239,503), (7681,11,7,271,199), (16323,2,1,547,107), (18161,6,1,167,911), (19068,16,5,563,251), (45369,14,1,127,1163)]),
  (81443, [(22735,7,14,787,967), (29541,1,13,283,0), (70553,19,6,43,0)]),
  (81581, [(26689,2,9,151,127), (34259,14,12,139,0), (55251,5,2,1171,271), (56412,2,7,1103,0)]),
  (81811, [(35319,24,9,151,211), (57898,1,5,199,311), (63187,9,4,587,139)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part420_ok : Checked (Cleared 8 23 checks part420) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part432 : List Entry := [
  (81857, [(34945,2,2,383,163), (68929,2,6,787,0)]),
  (82087, [
   [(1523,2,13,839,1051), (5781,6,9,739,151), (7698,18,1,79,479), (8087,4,3,443,127), (9592,17,3,127,211), (9628,0,0,0,0), (12264,2,3,151,331), (12503,7,3,859,139), (13853,6,4,239,283), (15466,23,9,47,107), (17283,13,7,307,467), (21075,3,8,439,163), (21704,2,3,199,443), (23073,18,1,47,179), (23074,0,0,0,0), (28357,3,7,359,151), (28820,18,3,179,499), (30734,9,3,271,283), (32445,5,7,107,223), (37469,1,1,239,127), (39383,4,10,523,0), (39446,2,4,571,487), (40452,4,2,331,619), (41094,3,10,151,0), (41313,4,10,887,0)],
   [(43807,17,5,223,151), (49942,1,1,887,311), (50062,3,8,131,0), (55235,7,5,751,223), (57202,6,2,139,499), (60476,3,6,227,239), (61519,11,7,283,0), (68002,3,1,659,179), (70123,3,1,199,223), (72578,8,6,139,0)]].flatten),
  (82133, [(15486,2,1,787,431), (18010,4,6,419,683), (21864,4,1,947,251), (27627,8,3,463,727), (36957,5,2,163,107)]),
  (82363, [(17696,1,10,179,223), (21972,3,4,347,251), (65977,10,6,967,0), (72638,11,2,967,487)]),
  (82409, [(2876,1,4,263,419), (3851,5,6,107,131), (55833,3,4,131,1031), (60627,4,4,367,347), (72061,1,6,691,0)]),
  (82639, [(50284,1,1,107,131), (58119,1,2,487,599)]),
  (82961, [(27287,4,6,487,439), (35954,2,4,859,167), (46974,7,9,719,0)]),
  (83099, [(9289,7,3,127,491), (21462,1,9,127,179), (55354,6,1,271,431), (70730,1,6,191,0), (75782,5,6,463,0)]),
  (83191, [(658,5,1,811,167), (40949,6,7,463,211)]),
  (83329, [(3525,12,4,107,199), (4587,5,13,151,163), (4989,4,4,191,523), (12166,5,11,191,367)]),
  (83513, [(38615,5,6,367,131), (38800,1,4,431,163), (39689,8,11,211,0), (50260,1,7,223,1031)]),
  (83651, [(43788,2,3,151,1031), (58203,3,7,479,0), (73915,6,6,163,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part432_ok : Checked (Cleared 8 23 checks part432) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part444 : List Entry := [
  (83789, [(57605,1,7,227,0)]),
  (84157, [(7196,10,1,419,1051), (24185,2,16,271,43), (37318,7,3,1039,239)]),
  (84433, [(7557,2,3,179,1039), (14852,7,4,607,347), (37529,6,7,383,167), (40078,2,1,283,139), (62181,2,5,131,419), (76385,5,6,151,0)]),
  (84479, [(6685,1,4,811,127), (56279,1,1,139,463)]),
  (84571, [(4615,4,8,487,263), (64942,3,7,823,0), (71290,8,6,683,0)]),
  (84893, [(32799,7,2,283,307)]),
  (85031, [(2657,11,3,107,251), (23036,1,2,383,367), (25608,8,9,479,499), (31825,2,3,163,571)]),
  (85123, [(4857,3,17,151,571), (28782,1,4,719,787), (45668,8,8,151,107), (74854,1,4,107,227)]),
  (85307, [(25498,2,12,347,163), (50612,7,7,571,263), (59902,11,7,191,0)]),
  (85399, [
   [(297,3,2,523,251), (3834,1,6,307,283), (3984,1,2,167,151), (4785,7,6,139,199), (11560,13,3,151,199), (13917,7,2,419,239), (17368,10,4,107,223), (19185,13,17,131,223), (23044,4,1,379,163), (23134,6,4,151,107), (29197,2,3,599,191), (32534,3,2,751,367), (32836,6,8,523,179), (33670,10,13,647,0), (35487,4,2,331,191), (35571,11,2,139,359), (36850,3,1,107,431), (39387,5,8,739,107), (39599,14,4,107,467), (45307,1,3,131,283), (45329,2,4,179,151), (45365,2,7,163,191), (48030,3,6,443,587), (48078,17,2,43,751), (50470,8,1,283,787)],
   [(53152,2,3,127,359), (55724,3,1,283,307), (59610,19,1,59,151), (68371,10,1,199,367), (70188,1,4,251,131), (72838,0,0,0,0), (73050,3,6,719,0), (75899,2,3,211,131), (75939,2,1,331,223), (76669,1,1,191,199)]].flatten),
  (85537, [(5036,4,4,179,107), (38817,4,5,643,211), (47973,4,3,431,463), (57792,8,8,211,0)]),
  (85721, [(28039,1,1,307,199)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part444_ok : Checked (Cleared 8 23 checks part444) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part456 : List Entry := [
  (85859, [(8361,11,7,199,151)]),
  (85997, [(10428,2,2,439,251), (25433,5,3,191,383), (41405,1,2,167,383)]),
  (86227, [(2773,8,1,491,647), (61557,4,1,283,487)]),
  (86503, [(9860,3,3,859,191), (17759,7,1,1187,571), (27197,3,5,167,163), (46352,1,10,199,0), (52743,2,1,599,1091)]),
  (86641, [(35678,7,4,131,647), (41985,11,2,131,991), (53694,4,1,223,659), (62026,15,7,487,0)]),
  (86687, [(2377,7,8,239,811), (12240,2,5,227,107)]),
  (86917, [(24858,21,3,43,127), (30893,2,4,167,787), (50091,5,5,983,1171), (51189,1,9,683,0), (59172,1,2,139,467), (74830,1,5,571,163)]),
  (87239, [(27609,3,6,151,251), (71815,7,7,127,0)]),
  (87331, [(16743,2,17,107,503), (45693,16,6,463,743)]),
  (87469, [(7476,6,8,139,907), (22531,4,4,163,263), (40161,8,1,151,239), (47773,2,6,227,151), (59688,4,8,199,0), (68978,7,2,107,1063)]),
  (87883, [(5714,4,1,271,223), (12900,6,13,167,179), (32055,14,14,599,0), (64941,4,7,167,0)]),
  (87929, [(5648,4,3,211,107), (17485,4,3,107,127), (44980,8,6,419,619), (71159,2,3,191,367)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part456_ok : Checked (Cleared 8 23 checks part456) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part468 : List Entry := [
  (88159, [(6157,3,7,139,211), (38972,3,2,271,947), (40541,9,4,127,347)]),
  (88343, [(26456,1,2,443,151), (32024,3,2,383,683), (46459,9,2,1063,251)]),
  (88481, [(6953,4,14,107,347), (42850,2,6,163,439), (67383,10,2,223,227), (69701,6,3,227,263)]),
  (88573, [(11854,3,20,839,67), (16581,8,4,211,443), (42269,2,6,499,271), (75436,1,6,251,0)]),
  (88619, [(12157,3,2,1031,331), (15626,12,5,1187,839)]),
  (88849, [(21221,6,3,191,379), (35082,2,5,199,691), (39335,3,2,571,691), (41290,11,1,163,787), (45156,6,10,487,0)]),
  (89171, [(14263,12,6,211,127), (14870,18,2,179,307), (26823,11,5,139,271), (41272,2,2,239,131), (48859,2,3,563,263), (64642,1,2,107,607), (71820,1,3,563,479)]),
  (89263, [(21138,3,4,691,199), (66892,16,1,283,499), (70121,1,3,683,563)]),
  (89447, [(3927,5,13,307,563), (5289,8,2,983,251), (24744,2,4,359,227), (36253,1,13,787,0), (68714,6,2,883,631)]),
  (89723, [(2717,13,7,859,631), (6430,1,5,331,683), (7024,2,3,227,1091), (7321,2,1,179,107), (8976,2,5,547,167), (8981,4,3,139,263), (9664,18,4,179,1163), (15044,1,17,127,43), (26597,15,1,179,223), (32144,1,3,239,839), (34762,3,1,151,179), (38190,4,5,491,127), (39302,5,4,1151,631), (42920,7,2,251,139), (43775,4,1,359,263), (45464,1,5,907,283), (49336,21,4,859,191), (51099,2,8,211,131), (56753,4,4,751,1019), (62098,7,3,163,311), (65998,6,5,223,151), (70480,2,1,163,643), (71446,10,6,1151,839), (71481,3,1,283,659), (74195,1,2,643,139), (74329,4,3,643,971), (76216,3,4,347,1123), (76343,2,2,263,503)]),
  (89861, [(35974,1,5,467,191), (39957,8,12,139,0)]),
  (89953, [(14955,18,6,43,419), (16247,9,15,827,383), (41749,9,2,307,131)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part468_ok : Checked (Cleared 8 23 checks part468) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part480 : List Entry := [
  (90091, [(34029,4,6,283,523), (48176,12,6,251,643), (71681,1,7,863,0), (74564,5,7,431,0)]),
  (90137, [(17,4,7,163,563), (13943,4,17,199,127), (18361,16,8,199,107)]),
  (90229, [(22525,6,12,107,419), (31619,5,9,151,167), (39589,9,3,127,223), (41511,7,12,167,0), (53863,2,9,467,0), (65059,3,1,107,983), (66598,3,1,283,251)]),
  (90367, [(38366,2,2,283,311), (45820,10,11,139,0)]),
  (90413, [(40203,3,1,883,643)]),
  (90551, [
   [(17,6,4,487,983), (142,6,9,827,179), (411,8,6,467,811), (705,16,4,139,271), (843,1,1,743,131), (1158,3,2,383,467), (2680,5,1,179,523), (2799,3,16,283,383), (3282,1,5,307,379), (3434,1,3,659,743), (3618,3,18,359,43), (4213,2,5,211,479), (5546,2,1,167,463), (6297,7,3,479,487), (6315,6,6,947,383), (6909,18,7,883,239), (7311,8,13,283,1123), (8040,7,9,199,383), (8930,3,6,167,283), (9459,3,4,139,107), (9497,8,7,503,211), (11371,1,17,1039,43), (11639,5,7,367,787), (12550,4,9,139,107), (14061,5,1,347,503)],
   [(14147,2,2,151,271), (14262,16,8,83,983), (14571,18,13,43,431), (14750,4,14,331,991), (14878,17,5,47,787), (15265,10,2,251,191), (16082,1,3,199,379), (17014,2,8,191,463), (18509,3,11,719,647), (19091,1,1,607,503), (19966,4,17,107,79), (20014,6,8,179,863), (21629,22,11,59,151), (23181,1,5,827,139), (23221,11,19,971,59), (23262,5,4,1039,107), (23783,10,8,307,367), (24226,4,6,139,151), (24590,3,10,283,563), (24848,1,2,347,167), (26666,3,5,311,911), (27460,8,6,191,443), (28062,12,2,131,191), (28624,4,14,839,991), (28867,8,4,151,131)],
   [(29266,8,3,227,163), (29307,3,2,199,131), (29345,8,14,307,179), (29891,10,15,991,283), (30096,10,1,463,163), (30332,4,3,431,151), (31029,1,1,163,311), (31366,8,1,283,131), (31634,2,11,359,919), (32374,1,8,179,311), (32514,3,3,283,107), (32944,7,1,1051,307), (33566,11,2,307,683), (33729,2,10,179,599), (35426,6,6,131,239), (35776,5,5,467,911), (38104,4,2,151,607), (38758,5,2,151,191), (38886,2,11,199,307), (39245,2,4,739,347), (39847,4,4,167,107), (41022,8,3,311,131), (41324,1,12,179,0), (42209,6,7,223,227), (43129,7,1,859,151)],
   [(43533,5,2,131,191), (44038,3,4,971,199), (45629,5,11,131,0), (45778,18,9,191,1063), (46154,8,4,131,151), (46231,1,1,271,1031), (48590,5,3,683,907), (49206,2,1,347,787), (49517,11,3,359,919), (49820,1,1,503,107), (50008,3,2,271,227), (50038,0,0,0,0), (50797,11,1,863,163), (52529,1,3,1063,151), (52585,2,1,727,491), (53400,3,7,467,131), (54396,10,2,347,467), (54481,2,3,1019,139), (54758,2,4,347,211), (54765,7,4,271,223), (54905,2,2,571,331), (55143,6,3,223,383), (55410,15,6,1031,503), (57032,7,2,547,199), (57190,1,9,131,0)],
   [(58007,1,5,331,107), (58054,1,1,743,223), (59096,1,8,139,0), (60808,4,8,383,0), (60912,2,4,983,563), (61041,1,8,439,0), (61258,3,8,251,0), (61620,21,1,43,1187), (62258,2,6,907,271), (64024,15,3,347,199), (64329,5,3,311,179), (64757,16,2,331,431), (65096,1,5,163,467), (65407,16,5,43,439), (65809,8,4,719,131), (65962,4,8,1039,0), (67166,2,2,283,131), (67595,2,3,379,211), (69899,8,7,227,0), (70385,2,2,367,107), (70931,6,4,167,163), (72436,9,4,151,991), (72474,3,3,739,367), (73986,3,3,211,907), (74692,7,5,107,431)],
   [(75107,3,3,491,503), (75250,4,3,151,223), (75896,11,1,107,151), (76110,2,3,1171,239), (76325,2,5,251,719), (76607,1,1,467,211), (76754,4,7,167,0), (76781,14,7,503,0)]].flatten),
  (90689, [(16082,6,10,107,227), (33782,15,2,107,211), (54693,2,1,163,211), (56292,10,9,503,0), (56846,1,2,151,719)]),
  (90781, [(33755,5,3,163,131), (43983,8,1,131,431), (50546,11,10,191,0), (50783,4,6,467,547), (58571,13,2,271,787), (61281,2,8,947,0), (73336,1,5,127,163)]),
  (90919, [(2327,5,1,571,107), (8601,3,7,499,131), (10279,14,1,967,151), (14367,1,2,503,139), (16254,1,10,1171,631), (16345,7,1,571,223), (27105,21,1,47,179), (33832,6,4,503,107), (38996,6,1,139,163), (54013,14,4,127,751), (58609,1,1,691,107), (68798,8,6,131,599), (69875,5,7,223,0), (70161,3,7,151,0), (73052,6,4,367,131), (76832,1,7,211,0)]),
  (91241, [(43946,3,5,211,107)]),
  (91747, [(25016,2,5,859,379)]),
  (92023, [(5310,3,2,307,179), (19000,1,10,307,151), (44727,9,4,271,487), (56780,7,5,1103,271), (74523,12,1,283,179)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part480_ok : Checked (Cleared 8 23 checks part480) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part492 : List Entry := [
  (92069, [(42097,3,1,691,107)]),
  (92161, [(53298,4,3,307,127), (59856,6,4,263,983), (66296,1,8,139,0), (66994,5,5,151,211)]),
  (92299, [(76129,4,3,127,311)]),
  (92437, [(17928,1,1,251,151), (57297,13,5,163,191)]),
  (92483, [(12340,5,1,227,839), (15390,14,8,251,347), (52757,1,1,787,107), (54728,4,1,331,523), (58468,16,6,271,199), (72271,1,5,467,199), (73455,4,1,967,547)]),
  (92621, [(774,4,4,307,571), (28403,4,1,971,127)]),
  (93127, [(3349,3,1,311,823), (11231,2,3,239,167), (22884,16,4,59,131), (35161,3,5,199,251), (39272,1,6,643,467), (42342,4,1,179,463), (65115,4,8,463,0), (69134,9,2,127,107)]),
  (93173, [(25579,10,8,271,839)]),
  (93311, [(28110,17,3,167,571), (57835,5,8,367,271)]),
  (93403, [
   [(1264,3,5,211,887), (1468,10,8,179,263), (1542,6,6,127,223), (2063,5,10,191,331), (2073,3,2,167,239), (2351,2,3,467,379), (3039,1,10,647,211), (3163,3,1,179,659), (3337,1,2,1063,379), (3962,15,3,179,883), (5222,24,9,47,163), (5733,3,12,139,463), (6304,1,2,191,1063), (8239,3,2,331,263), (8371,1,7,227,379), (8601,10,1,163,631), (9977,3,11,1163,127), (10091,3,1,107,823), (10905,6,1,331,439), (11118,1,2,311,607), (13442,6,5,431,163), (14606,8,1,271,587), (15370,10,15,503,151), (16174,9,2,367,239), (16511,3,14,107,151)],
   [(17530,18,1,647,239), (17808,7,11,563,139), (17902,1,4,179,311), (18516,1,3,887,503), (18894,4,4,971,331), (19227,13,1,811,643), (19417,2,2,151,599), (19422,4,5,179,311), (19731,18,9,43,1103), (20440,12,1,659,743), (21156,1,1,547,383), (21438,1,15,359,211), (22546,4,10,811,239), (23350,5,1,151,379), (24294,3,1,463,347), (24295,1,5,239,191), (25568,1,20,563,0), (26101,3,6,863,167), (26403,4,9,179,479), (28581,2,15,263,223), (28872,2,1,811,643), (29035,2,1,919,379), (30592,2,8,211,463), (30739,14,4,107,163), (31476,16,3,163,619)],
   [(33093,4,2,431,127), (33569,6,5,163,383), (33970,3,4,167,263), (34128,8,12,587,227), (34371,6,4,463,499), (34869,20,7,283,743), (34890,3,1,151,107), (36096,4,2,139,199), (36278,3,14,179,0), (36298,5,1,727,211), (36852,2,5,223,491), (37172,5,6,359,179), (37238,4,4,127,107), (37318,4,4,1087,947), (38855,7,5,191,571), (40406,1,3,571,691), (41365,6,1,1151,823), (41366,12,3,331,127), (41876,6,1,263,139), (42784,14,9,739,599), (44119,1,2,151,619), (44316,13,1,307,211), (44461,4,1,503,887), (45455,2,1,347,331), (45574,1,1,107,487)],
   [(45777,13,1,347,919), (47061,14,6,251,283), (47367,9,1,199,191), (47729,10,7,647,367), (48331,2,3,179,107), (48547,2,5,163,199), (48781,13,9,479,107), (48819,2,2,523,227), (48885,3,9,907,547), (49408,5,3,743,283), (49966,2,2,347,599), (50635,11,2,167,227), (51617,1,10,163,0), (51686,3,5,563,827), (51884,15,1,167,139), (52030,3,4,179,139), (52327,1,2,907,107), (52400,0,0,0,0), (52782,4,8,167,307), (54333,1,1,739,151), (55100,6,4,223,167), (55585,3,9,283,0), (56132,2,1,167,211), (56602,8,5,107,1019), (57904,9,5,1031,971)],
   [(59360,12,8,859,863), (59596,9,2,139,859), (59701,3,7,479,191), (60028,4,8,211,107), (60070,2,4,191,223), (60206,3,5,331,227), (60343,2,1,211,631), (60644,3,6,1039,419), (60673,7,2,199,107), (60945,12,2,191,379), (61706,21,3,43,107), (62135,11,1,379,499), (62281,14,4,487,167), (62650,8,7,307,127), (63105,7,7,367,199), (63314,2,4,1019,727), (63684,21,4,43,503), (63770,4,8,107,0), (64671,3,2,823,359), (64672,7,1,647,139), (65460,1,6,751,239), (66798,1,3,439,751), (67033,24,7,83,631), (67553,17,5,67,983), (68584,1,6,431,263)],
   [(69273,2,2,139,739), (69358,1,8,487,0), (70354,6,1,199,223), (70458,10,4,227,127), (70589,1,3,1031,419), (71624,10,1,263,191), (71773,2,7,331,0), (72051,12,7,463,0), (72193,17,3,499,359), (73512,7,1,463,283), (74912,2,4,311,163), (75335,12,1,443,1123), (75373,3,1,1103,599), (75534,1,7,107,0), (75723,2,2,1087,599), (75805,8,7,587,0), (76139,18,3,103,163), (76192,1,1,167,107), (76643,3,4,751,167)]].flatten),
  (93679, [(1215,9,8,587,919), (18189,2,1,971,227), (28079,5,8,479,131), (37829,1,4,311,479), (63216,1,3,211,607), (75569,7,2,151,719)]),
  (93817, [(5917,4,1,431,211), (23596,3,3,223,383), (43094,7,1,127,367), (43396,11,1,167,139)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part492_ok : Checked (Cleared 8 23 checks part492) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part504 : List Entry := [
  (94093, [(15187,12,2,347,107), (41426,5,6,619,151), (46577,3,1,227,251)]),
  (94139, [(15773,7,4,431,1051), (21424,5,1,127,131), (43655,15,2,107,199), (53277,4,3,443,191)]),
  (94277, [(1848,4,3,659,491), (9156,21,1,47,379), (15649,17,9,127,163), (18370,11,2,239,179), (26681,10,4,479,587), (35400,17,4,647,307), (39106,2,2,307,491), (48460,1,1,503,223)]),
  (94553, [(16152,2,2,251,443)]),
  (94691, [(4894,6,2,131,727), (23303,4,5,383,311)]),
  (94921, [(23147,1,5,167,151), (60187,2,3,163,1019)]),
  (94967, [(18404,1,4,163,1103), (19694,3,1,127,151), (22860,2,1,167,263), (39430,2,9,1151,991), (48537,2,1,1091,1019), (70877,1,3,1103,347), (72338,1,8,139,0), (73385,3,8,811,0), (74471,1,2,419,239)]),
  (95059, [(17286,2,3,367,251), (19927,4,5,1051,487), (58605,13,1,743,719), (64315,1,9,1063,0), (70860,3,4,127,227)]),
  (95197, [(9115,6,12,659,491), (23822,14,6,359,467), (55112,16,1,607,571), (75293,1,2,227,211)]),
  (95519, [(21508,4,1,211,367), (33516,1,4,139,1091)]),
  (95611, [(10448,13,7,263,739), (16726,6,7,547,467), (71442,3,7,1171,919), (76798,3,7,199,0)]),
  (95657, [(6418,2,2,139,151), (26316,5,2,863,211), (42576,4,1,227,127), (61212,1,1,283,347), (63049,11,1,227,683)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part504_ok : Checked (Cleared 8 23 checks part504) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part516 : List Entry := [
  (96071, [(10862,5,1,163,863), (11924,9,4,131,379), (23958,1,5,971,271), (27196,2,5,131,139), (43774,5,7,199,359)]),
  (96347, [(1171,11,2,131,199), (1782,2,1,467,827), (5539,17,2,43,863), (8817,3,3,691,107), (17214,15,5,739,211), (29511,1,1,823,331), (34823,4,15,107,151), (35473,3,3,151,199), (36413,7,1,227,239), (47945,11,11,251,379), (55618,1,2,107,139), (72915,2,8,151,0)]),
  (96623, [(19690,12,14,283,127), (29096,6,4,331,211), (60157,4,3,211,479)]),
  (96853, [(13296,16,6,463,311), (15402,3,2,139,883), (21144,1,11,283,307), (34022,13,5,251,331), (42671,1,5,431,499)]),
  (96991, [(46812,3,3,719,307), (61374,5,3,239,191)]),
  (97037, []),
  (97267, [(8545,6,7,131,107), (11428,12,3,1103,599), (27566,8,2,127,151), (32423,1,1,163,107)]),
  (97313, [(946,7,3,223,191), (29776,6,10,491,479), (59573,15,10,127,0), (70493,3,5,163,139)]),
  (97543, [(1290,3,11,239,131), (57028,11,3,179,1151), (61014,13,6,1187,1163), (67025,6,5,107,127), (69456,1,3,151,347), (74579,10,8,227,0)]),
  (97589, [(26862,3,5,211,167)]),
  (97819, [(76506,7,8,151,0)]),
  (97957, [(40397,2,1,631,127), (70782,9,1,467,163)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part516_ok : Checked (Cleared 8 23 checks part516) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part528 : List Entry := [
  (98003, [(21801,2,5,383,683), (32965,1,6,131,659), (33153,9,13,179,431), (65229,6,2,283,503)]),
  (98233, [(2397,17,6,347,191), (3967,1,14,347,463)]),
  (98279, [(7170,5,7,491,283), (25972,23,3,71,263), (32599,1,7,179,271)]),
  (98509, [(9442,2,5,163,859), (27841,4,4,251,307), (37431,2,3,131,911), (43581,12,9,1087,719), (54196,3,2,139,727), (61168,8,1,739,827)]),
  (98647, [(42300,2,6,643,167), (64673,1,2,751,491)]),
  (98831, [(27206,1,17,211,727), (30233,1,3,859,199), (32818,2,6,719,227)]),
  (99107, [
   [(43,1,15,283,179), (327,9,4,191,571), (448,3,5,131,367), (1010,6,9,131,191), (1077,4,6,379,167), (1226,1,1,127,359), (2801,3,2,367,107), (3221,14,2,307,659), (3305,5,8,499,587), (3371,6,6,379,443), (3594,14,4,383,107), (4497,1,10,523,883), (5334,3,1,179,283), (5522,4,2,179,487), (5533,8,5,331,307), (5803,1,5,419,547), (5909,16,10,883,199), (6144,1,3,631,379), (6702,2,1,379,211), (8201,0,0,0,0), (9607,1,3,163,107), (9958,3,7,191,659), (11092,7,8,107,151), (11261,15,3,107,271), (11444,1,6,211,223)],
   [(12169,5,3,107,251), (12508,1,3,223,167), (13226,6,2,107,1019), (13889,5,12,547,127), (13934,4,14,163,1163), (14147,3,3,107,227), (14442,5,2,743,499), (14899,5,10,151,311), (15055,6,3,727,227), (15222,2,5,271,431), (15892,2,11,191,179), (18613,2,8,199,227), (18730,5,10,479,223), (18922,1,2,167,359), (18963,6,1,167,659), (19862,11,11,359,251), (19904,3,5,271,571), (20188,12,4,151,523), (20817,2,10,167,239), (21389,17,8,1123,971), (21887,22,1,71,191), (21955,1,13,967,131), (22913,7,20,263,127), (24418,8,3,107,283), (25192,2,4,439,263)],
   [(25365,8,6,191,127), (25929,4,19,599,883), (26728,6,3,239,199), (27029,2,2,127,379), (27119,14,7,151,199), (27377,5,12,907,151), (27584,4,4,131,167), (27846,2,1,883,859), (27974,5,1,179,283), (28253,2,5,263,1087), (28695,3,2,523,107), (28702,14,7,307,691), (29794,3,4,383,131), (29973,23,17,1051,43), (30014,3,4,743,631), (30770,6,5,179,223), (30836,2,19,307,0), (30911,21,3,107,239), (31180,13,2,127,251), (32214,1,2,127,839), (32342,8,3,211,283), (32642,2,5,151,379), (32932,16,17,619,0), (33233,3,4,647,107), (36175,14,1,211,1123)],
   [(36741,4,1,439,839), (36829,23,2,47,887), (36942,6,6,443,359), (37224,4,2,239,227), (37295,7,1,271,859), (38694,9,10,167,131), (38780,16,15,47,0), (39531,11,9,547,251), (40200,1,2,263,131), (40377,5,1,431,107), (40961,6,7,223,163), (41567,11,3,179,263), (41751,6,1,131,191), (41966,1,5,491,443), (42298,3,2,251,179), (42416,4,3,107,1039), (42436,2,6,211,163), (42785,1,11,151,271), (43917,3,6,199,191), (43960,13,1,619,263), (44898,6,7,107,239), (45069,6,11,431,179), (45145,4,4,643,499), (45800,9,4,647,311), (46176,3,2,431,263)],
   [(47257,5,1,1063,131), (47408,4,2,179,631), (47615,9,1,131,379), (47959,3,1,107,659), (48588,2,11,1039,491), (48955,5,6,887,227), (50027,4,7,127,571), (50312,2,1,547,251), (50461,5,12,127,0), (51390,11,5,619,151), (52392,1,7,107,199), (52568,8,7,131,263), (52756,2,8,911,131), (52804,4,11,347,0), (52922,17,1,431,359), (53056,2,7,599,127), (53492,16,11,683,0), (53621,1,1,431,971), (54573,1,5,1171,1151), (54780,3,1,151,443), (55409,5,9,839,199), (55605,2,6,263,571), (56047,2,8,151,911), (56883,5,1,631,239), (57532,1,3,503,499)],
   [(57552,10,4,127,443), (57599,8,1,271,467), (57641,4,9,503,311), (58114,4,10,227,0), (58161,2,5,151,571), (59297,7,2,887,107), (59361,10,7,347,479), (59451,4,3,239,263), (59555,14,3,311,463), (59684,5,8,191,107), (59788,1,6,947,383), (60182,8,2,727,547), (61078,1,4,479,911), (61404,5,1,503,647), (61538,3,1,127,359), (62356,11,1,443,307), (63516,3,9,571,0), (63634,8,4,487,239), (63747,2,9,211,0), (63943,5,7,211,691), (64140,15,3,491,199), (64629,12,7,263,227), (64826,4,6,787,487), (65618,5,9,647,0), (66285,6,9,163,0)],
   [(66840,3,1,239,163), (67188,1,2,463,227), (67539,4,6,131,331), (68118,19,9,727,0), (68504,5,4,151,1151), (69015,5,2,271,367), (69283,6,2,383,151), (69353,9,3,463,863), (69635,4,8,131,107), (69748,2,7,167,883), (70237,4,3,359,1151), (70713,8,8,739,0), (71910,9,8,919,0), (72254,3,5,491,107), (72675,8,1,107,743), (72976,2,5,739,431), (73395,1,2,907,271), (75035,2,6,127,283), (75053,3,2,431,1039), (75336,8,3,491,983), (75533,1,3,751,151), (76159,2,8,1051,0), (76370,1,2,167,659)]].flatten),
  (99521, [(19880,25,2,47,307), (54557,2,11,331,0), (72926,1,1,491,283)]),
  (99751, [(45004,2,4,379,163), (53535,10,4,571,191)]),
  (99797, [(45186,3,8,743,211), (48726,1,4,127,523)]),
  (100027, [(10294,1,5,347,131), (35948,5,1,367,887), (58233,2,8,947,811), (59194,5,8,167,131), (69868,11,8,719,839)]),
  (100211, [(1717,4,15,499,491), (5136,4,1,139,179), (24089,4,2,311,739), (26246,5,1,503,491), (60112,10,10,443,0), (66317,5,2,1123,139), (72615,3,7,131,163)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part528_ok : Checked (Cleared 8 23 checks part528) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part540 : List Entry := [
  (100349, [(4171,8,2,139,107), (8342,4,1,139,107), (30437,2,1,251,127), (49278,1,2,827,211), (49754,1,1,199,139), (68142,1,9,163,0), (74215,1,8,811,0), (74651,1,4,139,983)]),
  (100579, [(7313,1,5,643,163), (24034,12,4,167,179), (35257,1,3,439,467), (39555,3,3,523,211), (42823,15,1,271,379)]),
  (100993, [(2590,6,3,367,347), (11614,18,12,47,271), (13047,1,3,491,151), (34760,9,3,151,211), (42073,4,4,223,743), (56474,1,3,311,167), (75469,7,7,487,1103)]),
  (101039, [(8654,3,2,151,599), (15615,1,2,503,479), (20716,3,11,379,131), (59899,2,3,131,499), (61930,1,10,991,0), (71758,18,3,151,263)]),
  (101131, [(26569,11,4,503,179), (56344,2,5,503,523), (72583,3,5,439,139)]),
  (101407, [(43043,2,2,587,131), (65702,6,4,151,523)]),
  (101683, [(3663,2,12,199,479), (11713,8,2,307,599), (28273,2,11,331,191), (52653,2,2,359,311), (64438,12,2,131,263), (65246,4,1,107,443), (69294,3,1,727,547)]),
  (101729, [(8520,6,2,719,691), (40807,3,8,199,151), (62901,1,8,131,127)]),
  (101867, [(4990,1,1,983,107), (13425,6,1,359,599), (20939,2,7,347,647), (23726,3,3,163,191), (24316,4,3,139,179), (24607,1,7,179,167), (25522,5,22,719,199), (26200,3,5,487,167), (26705,3,8,467,107), (32101,3,5,263,331), (38731,3,1,191,823), (39198,2,1,359,719), (39826,5,4,619,163), (43134,3,8,107,191), (44594,5,10,239,283), (45555,1,1,311,991), (50739,7,2,227,599), (51952,1,2,431,331), (53391,7,7,751,127), (56408,6,2,131,191), (59176,22,4,47,127), (61562,7,4,131,223), (66338,9,5,131,139), (76589,3,1,127,823), (76695,3,7,443,523)]),
  (102143, [(31289,3,6,571,251), (36783,11,8,463,151), (62962,3,6,983,211)]),
  (102281, [(3116,3,6,167,911), (12269,10,6,131,283), (68561,1,2,359,727), (76970,6,1,127,191)]),
  (102373, [(3129,2,3,751,503), (3538,9,7,487,139), (8037,2,10,331,227), (47952,4,3,179,163), (51639,8,1,419,503), (56601,9,7,263,179), (74703,11,1,307,499)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part540_ok : Checked (Cleared 8 23 checks part540) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part552 : List Entry := [
  (102511, [(21199,2,5,239,139), (27570,7,1,127,1031), (42649,3,2,691,163), (70134,1,8,887,907), (75410,19,1,131,787), (76722,2,1,131,419)]),
  (102649, [(26087,9,1,443,503), (35137,1,7,419,643)]),
  (103063, [(4090,3,2,727,359), (7831,5,16,107,863), (56617,1,4,727,383), (61422,2,2,479,167)]),
  (103109, [(53234,3,1,439,251), (65833,5,6,191,211), (69668,1,1,443,1187), (73444,6,9,151,0)]),
  (103247, [(10209,5,4,127,167), (14809,1,8,1171,907), (29816,6,3,107,907), (40571,1,1,1171,383), (43270,1,3,251,383), (44566,7,5,191,563), (61685,7,1,479,131), (70543,1,6,523,563)]),
  (103339, [(21418,20,5,1019,223)]),
  (103661, [(3784,4,4,167,1123), (21182,2,1,1151,127), (62894,16,1,727,131), (74529,2,2,383,107)]),
  (103799, [(2460,8,2,251,167), (6704,4,6,443,947), (27047,3,2,163,131), (43867,1,8,191,631), (70563,1,2,463,307)]),
  (103891, [(6731,8,12,379,863), (29304,13,15,139,211), (39775,2,7,107,607), (41839,2,3,283,911), (50159,1,13,659,0), (67257,7,5,167,487), (68863,3,3,191,251)]),
  (103937, [(20726,7,3,883,479), (37791,13,9,647,683), (38522,7,7,139,283), (43037,15,9,719,307)]),
  (104029, [(21500,1,2,691,911), (39759,3,2,163,191), (43223,2,2,251,139), (54711,1,3,131,647), (70546,13,6,683,311)]),
  (104581, [(971,2,2,139,239), (11123,1,13,863,167), (13132,1,2,223,751), (17932,4,4,191,139), (24045,2,2,107,311), (25628,7,5,691,199), (38442,9,4,107,227), (52859,25,9,47,151), (53925,3,4,307,199), (67260,4,8,443,199), (74516,6,9,919,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part552_ok : Checked (Cleared 8 23 checks part552) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part564 : List Entry := [
  (104627, [(17023,24,1,43,439), (21197,3,3,499,1051), (27835,3,1,223,383), (40328,6,5,211,571), (57513,4,2,811,1151), (67215,4,8,967,127)]),
  (104903, [(9064,6,3,523,191)]),
  (105041, [(14899,3,3,991,347), (28245,15,5,251,139), (50891,10,2,619,223), (56222,6,3,283,719), (58607,2,1,383,151)]),
  (105271, [(171,12,4,311,131), (25413,1,7,647,1151), (43416,9,13,131,211)]),
  (105409, [(13344,4,8,907,127), (46205,4,3,311,727), (63554,6,1,619,179), (68808,5,6,251,487)]),
  (105593, [(2795,8,5,151,439), (27800,2,2,571,971)]),
  (105731, [(4865,15,1,223,431)]),
  (105823, [(1514,1,13,823,347), (1777,4,3,211,191), (4169,7,7,719,691), (5476,7,2,163,151), (7086,2,6,367,163), (8013,4,5,479,167), (10849,4,2,223,383), (13125,5,12,443,139), (19278,2,3,419,331), (32819,1,3,307,419), (33033,3,15,607,127), (34469,8,7,487,239), (44148,12,6,127,719), (44895,8,7,307,479), (54369,4,1,619,307), (55357,2,3,263,331), (57538,5,4,283,131), (59963,1,5,467,151), (73453,18,4,167,347), (73707,16,1,47,1187), (75074,2,4,167,127), (75375,7,1,431,487), (76602,15,1,151,139)]),
  (105869, [(19974,1,1,827,643), (33837,7,1,587,919), (35912,4,16,163,59), (40893,7,3,251,199), (46431,4,1,167,1051)]),
  (106283, [(9094,1,13,1039,211), (17456,5,7,251,719), (51517,1,1,311,167)]),
  (106651, [(23359,8,3,227,127), (38343,14,1,631,199), (40844,2,2,127,347)]),
  (106697, [(17612,7,7,563,223), (22298,5,2,367,379), (61582,14,3,983,167)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part564_ok : Checked (Cleared 8 23 checks part564) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part576 : List Entry := [
  (106789, [(10801,3,1,199,719), (34872,3,19,239,0), (61619,16,1,587,859), (61671,1,5,107,283), (62327,10,5,431,359)]),
  (106927, [(10387,2,3,107,1163)]),
  (106973, [(2924,2,7,191,223), (20898,5,6,179,971), (58787,1,2,1151,383), (64850,6,1,179,167)]),
  (107111, [(27587,7,5,163,139), (30611,9,2,227,283), (31304,6,3,691,547), (61248,3,3,563,151)]),
  (107203, [(7767,12,3,311,107), (8491,3,11,1019,719), (10209,2,9,631,727), (14938,8,4,379,167), (15763,4,2,139,383), (17785,1,1,887,191), (22985,1,3,571,719), (24240,6,1,163,139), (30078,3,1,487,139), (32123,3,7,823,127), (33556,2,2,127,163), (35119,4,3,311,463), (42883,1,11,883,283), (47499,2,4,251,331), (51170,1,3,439,139), (63413,1,6,971,887), (66151,1,2,107,263), (66671,5,1,239,467), (66883,9,4,227,131), (71665,9,1,191,107), (76867,0,0,0,0)]),
  (107249, [(128,15,9,107,223), (3525,1,1,107,271), (6407,14,4,439,239), (19539,8,2,839,179), (21868,13,5,127,643), (27157,1,10,163,151), (27997,3,3,439,659), (29472,2,2,691,191), (44462,11,15,487,0)]),
  (107479, [(10061,9,11,131,227), (39256,10,3,199,239), (39809,4,17,163,0)]),
  (107617, [(11278,1,1,487,983), (60416,8,10,331,107), (67907,1,4,107,367), (68652,3,10,499,0)]),
  (107663, [
   [(1166,10,15,347,211), (1795,9,13,911,947), (3440,1,8,311,251), (3709,3,1,127,199), (4095,2,5,347,631), (5082,5,20,743,79), (5640,2,3,139,1031), (5641,2,5,131,383), (5927,24,3,47,971), (6063,1,1,223,227), (6246,3,5,587,547), (7002,5,1,487,659), (9050,5,1,467,211), (9104,9,8,439,823), (9400,10,13,199,331), (9443,3,3,787,307), (9480,5,1,239,199), (10062,3,2,311,983), (11059,6,12,251,587), (11266,2,1,911,479), (11642,8,15,227,491), (11949,8,1,199,443), (12422,5,4,131,167), (12978,4,8,347,251), (14216,1,14,107,439)],
   [(14984,3,8,499,1063), (15316,3,1,331,107), (15374,1,7,239,127), (15712,11,2,211,131), (15745,3,5,199,463), (15835,1,1,283,131), (15932,2,8,163,863), (15989,2,4,107,479), (16046,14,3,1019,727), (16163,4,8,179,379), (16710,16,1,211,163), (19049,3,5,619,107), (19275,2,1,479,107), (19312,3,2,431,191), (19350,9,3,191,263), (19548,2,3,823,251), (19754,2,1,479,271), (20116,21,5,43,659), (20147,5,6,283,439), (20546,8,6,691,271), (21569,3,4,167,211), (22039,1,1,1163,787), (22047,17,1,491,379), (22059,3,2,563,127), (22524,3,2,191,131)],
   [(23627,1,4,523,619), (23640,9,5,131,467), (23729,3,4,379,139), (23741,1,2,827,1171), (24048,3,8,1039,1091), (24097,4,4,199,863), (25651,1,12,239,751), (25893,4,11,619,191), (26170,8,5,227,167), (26591,7,1,199,191), (26643,9,7,1123,211), (27171,1,6,491,139), (28397,1,3,823,607), (29235,2,4,211,199), (29945,1,5,107,811), (30315,3,1,823,743), (30831,4,1,167,107), (32759,7,17,127,523), (33000,5,21,367,0), (33102,6,1,131,1123), (33265,6,5,1031,227), (33611,4,9,127,839), (34549,10,9,787,859), (34690,7,5,419,547), (35897,2,7,1019,223)],
   [(36582,6,3,587,463), (36834,5,5,419,131), (36937,16,2,223,331), (37319,1,1,167,131), (38023,4,3,643,191), (38804,13,9,139,607), (39006,1,1,359,191), (39474,1,2,199,487), (41355,6,3,131,1123), (41359,10,11,127,443), (41918,2,7,347,223), (42692,6,1,163,571), (42952,3,1,127,131), (43287,7,8,107,163), (43929,7,5,107,163), (44075,5,1,467,787), (44688,2,7,383,607), (45225,1,10,191,683), (45272,2,10,163,131), (46478,3,1,547,263), (46687,1,5,127,983), (48023,1,4,431,419), (48800,1,12,503,331), (49106,7,1,211,251), (49670,6,9,127,163)],
   [(50431,3,4,863,131), (50581,17,3,331,307), (51479,1,4,379,127), (51600,14,8,467,163), (51939,1,5,787,251), (51976,2,12,167,239), (52594,9,2,887,383), (54390,5,13,283,0), (54412,2,6,499,107), (54484,1,1,523,647), (55073,4,5,163,911), (55192,5,6,263,131), (55595,8,3,1091,191), (55778,10,1,283,379), (55822,1,2,131,419), (55991,1,5,199,163), (56337,8,8,439,379), (56495,5,1,167,983), (57104,11,8,179,199), (57198,2,3,359,131), (58045,1,12,443,0), (58222,10,9,419,251), (58702,1,9,811,139), (58738,2,11,139,263), (58933,4,7,239,139)],
   [(59372,6,1,631,563), (59590,16,4,479,251), (60114,4,6,467,139), (61611,6,6,331,131), (62886,8,9,307,911), (63575,5,2,199,823), (64578,5,3,283,311), (65128,7,4,131,719), (65195,1,4,719,127), (65871,6,11,211,0), (65936,15,1,491,163), (66736,4,3,167,251), (66833,1,4,347,743), (67346,0,0,0,0), (67521,5,10,971,0), (67773,1,2,607,443), (68062,11,5,443,811), (68620,1,7,227,911), (68886,15,2,211,223), (69081,4,10,331,0), (69247,1,7,743,523), (69325,2,1,211,419), (69601,6,4,107,883), (69837,9,2,467,139), (69972,9,10,163,0)],
   [(70165,3,6,227,263), (70176,2,3,227,311), (70589,7,7,907,643), (71087,5,10,283,0), (72275,19,10,47,0), (73178,3,1,127,179), (73823,1,7,719,487), (74155,16,1,71,199), (76357,6,1,1087,131)]].flatten),
  (107893, [(16634,21,1,47,227), (22697,1,6,179,271), (68570,1,3,647,167)]),
  (108169, [(16366,3,2,463,139), (25145,3,4,683,163), (39242,15,8,1051,227), (55817,2,10,431,151)]),
  (108583, [(2236,1,2,283,439), (10150,15,8,239,211), (12637,7,2,631,227), (30223,5,14,271,151), (37749,12,1,523,443), (45058,3,2,571,347), (56937,5,1,719,523), (59053,3,11,167,179), (62645,1,1,151,127), (76448,2,5,107,251)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part576_ok : Checked (Cleared 8 23 checks part576) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part588 : List Entry := [
  (108629, [(3307,6,3,151,311), (4089,1,2,223,167), (17151,9,1,127,1163), (68966,18,1,683,167), (71585,6,10,643,0), (73573,9,5,727,127)]),
  (108767, [(29772,13,1,263,239), (34860,1,3,1051,643), (52723,6,4,167,347), (69544,5,10,359,0)]),
  (108859, [(10234,16,6,211,107), (17592,4,4,1187,991), (20552,1,4,191,151), (46388,1,4,139,751), (50153,1,1,383,491), (52465,4,3,131,587), (56328,1,3,131,331), (65269,5,1,367,599), (70743,1,9,263,331)]),
  (109273, [(305,6,2,571,691), (28548,5,6,587,439)]),
  (109411, [(6217,3,5,127,863), (9159,0,0,0,0), (9979,13,3,199,479), (10940,3,1,239,127), (15082,9,5,107,223), (18565,5,1,251,239), (26241,1,18,283,103), (28914,4,5,359,331), (30584,8,2,139,211), (31344,2,6,643,983), (33929,2,3,907,479), (40194,4,12,107,1039), (43413,8,3,571,491), (47383,1,1,619,199), (57150,12,7,151,443), (58248,12,1,631,311), (58994,7,2,887,719), (71198,5,7,199,419)]),
  (109457, [(517,12,4,107,131), (19318,14,2,967,719), (27609,1,2,431,239), (61712,5,1,167,227)]),
  (110009, [(41941,1,6,271,827), (55884,3,5,1163,283)]),
  (110101, [(15995,3,1,131,223), (23512,2,3,251,167), (25328,9,10,919,191), (39336,3,4,379,107), (75294,17,10,43,0)]),
  (110147, [(25325,2,3,347,367), (57222,3,13,883,0)]),
  (110239, [(4528,2,4,827,383), (12166,3,2,487,823)]),
  (110377, [(73378,4,4,523,127)]),
  (110423, [(30733,6,7,131,127), (31047,5,10,563,239), (34672,4,5,419,167), (38599,1,3,683,271), (48640,2,6,227,647), (61523,6,10,419,547)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part588_ok : Checked (Cleared 8 23 checks part588) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part600 : List Entry := [
  (110699, [(7384,3,18,107,43), (11608,1,2,683,107), (34742,2,2,1151,191), (42436,1,5,131,359), (43475,3,17,127,0)]),
  (110791, [(14822,1,13,191,967), (56292,11,3,107,839)]),
  (111113, [(461,6,20,131,43), (36600,1,18,491,47), (66520,8,11,139,0)]),
  (111343, [(1294,2,7,463,1063), (4104,2,2,311,139), (6341,1,1,223,107), (8727,2,9,211,883), (8909,9,1,263,107), (16397,10,5,347,479), (16467,14,8,127,191), (22298,1,5,443,191), (26142,3,2,383,199), (27804,2,4,251,227), (30345,3,15,151,1051), (31906,6,6,191,211), (33081,7,7,139,131), (35713,9,5,251,211), (38700,9,4,359,227), (39531,6,4,179,1039), (40492,4,2,523,839), (44013,8,2,179,523), (52790,13,6,107,419), (55184,1,7,107,139), (58543,1,2,331,107), (58881,1,5,491,227), (59192,1,2,223,263), (59426,3,2,823,139), (64309,2,2,443,127), (66716,7,6,127,379), (68491,13,9,167,719), (68614,3,5,131,107), (75763,5,2,359,131)]),
  (111619, [(27055,18,1,47,199), (62916,1,4,191,151)]),
  (111803, [(46248,12,2,307,463), (46334,2,6,347,107)]),
  (112033, [(6021,7,11,503,167), (18361,2,11,727,859)]),
  (112171, [(18553,12,11,1091,491), (46518,10,11,239,359), (63036,16,7,107,907), (70877,1,1,491,283)]),
  (112447, [(16067,2,8,127,691)]),
  (112631, [(10356,2,8,479,151), (12572,2,1,487,167), (12651,4,1,131,283), (12787,8,1,887,127), (14042,0,0,0,0), (15628,7,5,139,499), (20597,8,1,191,179), (25555,1,6,467,751), (39547,1,5,179,271), (44048,1,3,331,167), (49468,0,0,0,0), (53737,2,9,1087,367), (56383,4,6,683,827), (56541,6,6,263,151), (56914,5,3,131,211), (60227,3,1,359,107), (64014,4,12,839,0), (64229,2,7,971,283), (67586,6,5,251,307), (68819,1,4,967,199), (69859,12,1,571,163)]),
  (112769, [(3177,2,13,947,283), (39942,1,15,491,599)]),
  (112907, [(15228,11,6,499,359), (38971,7,4,499,491), (42772,3,2,211,863), (52337,1,10,139,523), (53801,11,5,127,107)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part600_ok : Checked (Cleared 8 23 checks part600) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part612 : List Entry := [
  (113137, [(1526,4,3,167,683), (39104,11,3,179,463), (49209,5,3,631,367), (65855,8,1,631,227), (74562,8,10,239,0)]),
  (113413, [(62691,6,2,131,523), (75411,6,4,227,643)]),
  (113459, [(16303,1,6,1123,431), (52093,18,1,43,991), (60802,1,8,347,167)]),
  (113551, [(2373,17,7,47,1187), (9159,5,1,607,691), (43411,2,11,307,983), (56870,4,5,139,487)]),
  (113689, [(23216,10,2,383,307), (50760,2,4,887,139), (75944,13,2,107,139)]),
  (113873, [(6414,15,14,263,1171), (45044,2,12,347,191), (46632,1,1,311,227)]),
  (114011, [(7593,1,4,683,251), (13530,6,3,431,263), (27907,2,20,619,67), (27964,2,1,163,331), (70004,5,2,271,827), (70667,7,4,179,307), (72332,2,2,487,431)]),
  (114241, [(8482,8,6,283,359), (25487,5,4,1187,587), (35833,2,8,311,919), (48217,8,6,163,467)]),
  (114287, [(588,4,2,131,211), (15866,5,12,199,263), (17788,3,14,127,179), (47302,1,8,167,151), (63464,13,3,131,263)]),
  (114379, [(13939,4,7,239,691), (54641,1,1,587,211)]),
  (114701, [(3612,18,4,907,587), (5418,1,1,167,107), (21573,1,4,307,983), (74905,8,11,179,0)]),
  (114839, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part612_ok : Checked (Cleared 8 23 checks part612) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part624 : List Entry := [
  (114977, [(17717,13,4,619,1019), (51557,4,3,467,659), (62046,13,5,1163,739), (69685,3,2,251,179)]),
  (115069, [(10614,10,20,503,367), (13105,1,2,971,251), (17384,8,7,107,163), (20848,6,3,431,367), (22533,6,1,139,1103), (68274,11,6,163,211), (72448,2,6,379,863)]),
  (115207, [(36391,5,6,239,1051), (36640,6,2,151,367), (55158,1,14,127,0), (67143,16,1,199,127)]),
  (115253, [(1441,7,1,107,311), (3605,4,1,311,179), (15136,2,7,283,659), (17778,1,3,151,419), (18459,3,4,151,163), (19620,4,2,151,107), (38918,1,3,151,211), (49787,7,1,479,179), (76519,3,2,863,827)]),
  (115483, [(24544,3,5,1051,139), (42995,4,2,467,127)]),
  (115529, [(23112,2,1,131,503), (69256,1,7,107,227)]),
  (115667, [(1096,2,6,271,467), (9295,3,4,131,151), (15989,2,5,151,647), (28935,2,5,467,311), (38442,14,3,179,983), (50618,10,5,991,271), (65340,3,2,347,311), (70258,8,1,1087,283)]),
  (115897, [(33428,5,4,311,227), (65934,8,1,347,127), (73121,4,5,439,239)]),
  (115943, [(13284,4,12,379,1187), (20048,2,2,127,227), (26117,12,1,107,191), (35833,4,2,431,223), (45374,1,3,271,179), (66856,3,3,787,167), (69399,8,3,239,811), (74449,12,2,131,307)]),
  (116173, [(17637,6,10,131,211), (35840,3,6,227,587), (38779,4,8,179,1091), (40429,10,2,151,139)]),
  (116219, [
   [(29,4,3,211,239), (829,2,16,263,107), (957,13,2,263,563), (1193,5,9,283,647), (1451,2,2,131,547), (2548,7,2,131,311), (2628,10,10,211,643), (2820,15,1,683,523), (4483,3,14,251,211), (4870,4,1,563,359), (5250,2,4,131,863), (5473,1,18,1163,47), (6067,11,2,379,643), (7083,1,1,239,1031), (7303,2,1,271,743), (7984,7,9,179,523), (9159,9,1,647,127), (9234,1,1,239,607), (9378,7,5,563,863), (9686,1,12,467,499), (10148,4,6,643,383), (11968,3,12,227,383), (12096,3,6,307,643), (12284,2,16,359,227), (12324,2,3,131,127)],
   [(12784,6,4,223,191), (13084,16,1,1151,859), (15665,16,2,179,139), (16569,3,4,139,487), (16930,2,3,419,139), (17196,2,8,1151,199), (17582,1,11,179,167), (17770,8,1,487,199), (18289,2,3,311,547), (18821,3,10,631,419), (18924,6,2,167,599), (19382,7,1,587,263), (19620,2,3,223,443), (20113,5,1,223,1163), (21082,17,1,211,179), (21385,3,4,983,139), (21641,5,6,631,823), (21830,1,2,227,311), (23435,2,9,107,487), (23765,3,8,191,607), (23876,1,1,863,271), (24842,7,8,463,907), (25021,4,20,947,223), (25370,2,9,479,599), (25636,1,4,503,199)],
   [(25786,2,3,523,127), (25793,6,3,311,1051), (27524,6,17,719,199), (28006,3,2,587,283), (28864,17,8,647,479), (28982,1,6,223,431), (30217,2,4,439,379), (30948,2,7,367,331), (31179,5,2,491,271), (31782,13,2,967,311), (31892,3,1,283,127), (32024,13,3,839,443), (33208,3,2,919,191), (33826,20,6,443,263), (34112,8,2,631,487), (34147,3,3,751,331), (34480,1,3,151,643), (34927,6,2,467,191), (34997,1,4,131,211), (35334,1,4,311,239), (35471,6,3,191,331), (35977,7,3,211,587), (36002,1,11,239,379), (36468,2,1,251,659), (37062,7,2,743,283)],
   [(37141,1,2,647,271), (37492,1,1,359,739), (37741,6,4,919,367), (37792,2,1,307,263), (39658,7,1,463,439), (40759,2,14,379,127), (40778,18,3,139,131), (41484,8,2,359,379), (42484,10,6,463,127), (42599,9,5,431,331), (42651,4,8,211,151), (42858,2,2,311,151), (43129,8,3,431,659), (43297,4,1,239,1063), (44021,4,2,131,139), (44129,23,9,479,179), (44433,3,1,311,491), (45197,1,2,127,859), (45843,5,7,839,331), (46325,1,16,211,647), (46383,2,2,151,887), (46902,3,5,251,331), (47010,2,4,251,439), (47423,3,6,367,191), (48533,6,3,479,523)],
   [(48604,4,1,823,239), (48862,12,2,127,467), (49274,3,11,571,251), (49884,11,7,659,587), (50495,15,3,1103,167), (50615,1,3,107,691), (51657,1,4,1151,359), (51931,1,2,139,683), (52145,1,1,1019,647), (52499,2,2,311,191), (53178,2,3,151,919), (53460,1,2,139,239), (53746,1,5,1031,227), (54879,7,1,191,127), (55251,1,8,191,971), (55329,1,8,823,307), (55943,8,8,167,307), (56077,9,1,827,479), (56274,4,4,479,139), (56584,2,5,179,139), (56592,3,7,151,947), (57994,3,14,1187,0), (58750,1,8,607,571), (58891,6,7,331,131), (60800,3,10,719,739)],
   [(61117,4,2,683,283), (61357,7,1,127,179), (61392,3,6,191,131), (61631,1,1,199,967), (61642,5,7,619,131), (61668,11,13,251,0), (61963,9,4,619,367), (62044,13,4,283,839), (62467,1,1,619,131), (63540,3,1,503,199), (63903,7,9,239,947), (64296,10,5,907,827), (65736,4,3,359,751), (65779,1,3,599,911), (66877,2,2,107,379), (69433,6,10,283,271), (69570,9,6,739,1171), (69906,2,6,127,107), (70594,7,11,431,0), (71342,8,6,599,647), (71581,1,2,199,107), (71755,5,1,107,607), (72068,3,3,1019,523), (72799,3,2,131,359), (72854,7,6,199,503)],
   [(72927,1,1,1163,271), (73475,7,11,491,0), (73743,3,2,199,131), (73974,3,10,107,283), (74015,11,2,223,947), (74274,1,1,1187,463), (74465,5,11,1031,0), (75265,3,4,251,919), (75496,5,3,1031,743), (76209,1,8,367,1091), (76687,11,8,331,443), (76828,2,2,107,167), (76888,4,4,139,307), (76896,6,3,127,107)]].flatten),
  (116357, [(9030,3,1,367,191), (30859,1,9,199,151), (62835,1,5,227,827)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part624_ok : Checked (Cleared 8 23 checks part624) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part636 : List Entry := [
  (116771, [(41010,2,10,643,383), (47402,13,2,379,347), (64070,4,7,151,859), (66865,8,5,839,863)]),
  (116863, [(16087,4,3,571,491), (19707,6,4,463,271), (43860,2,2,179,139), (62565,1,9,383,479), (66209,1,5,563,823)]),
  (117001, [(132,14,4,331,823), (6906,5,5,271,347), (32806,2,3,127,787), (52789,1,1,227,647), (57528,1,8,179,191), (71578,1,6,367,547)]),
  (117277, [(15488,7,1,599,271), (32618,11,12,599,131), (68389,2,2,631,179), (71963,11,3,827,107), (76768,6,4,131,127)]),
  (117323, [(11276,2,4,307,1163), (32841,4,5,131,827), (40926,1,4,199,283), (54610,3,2,227,271)]),
  (117461, [(8713,2,5,163,311), (43822,2,4,863,131), (52727,2,1,971,331), (74595,11,2,107,1087)]),
  (117599, [(22118,6,3,139,227), (48583,2,9,491,179), (52890,1,9,547,643)]),
  (117737, [(22882,2,2,1103,599), (27090,10,3,107,179), (39252,1,2,227,251), (43692,16,1,467,1031), (51822,2,2,971,331), (71186,3,12,347,0), (73252,6,4,167,967)]),
  (117967, [(2474,4,2,619,283), (29277,11,3,239,787), (62884,1,1,467,439), (65471,7,5,431,1031)]),
  (118381, [(3123,8,1,211,163), (34997,3,3,587,263), (40011,1,6,151,239), (44766,2,1,379,223), (48843,16,11,191,331), (60142,8,3,107,467), (63258,1,6,739,251), (65236,1,1,443,151), (69402,4,2,239,683)]),
  (118519, [(28887,6,4,359,367), (30156,2,5,191,367), (32753,7,8,223,647), (70314,8,7,523,347), (71792,9,3,311,883)]),
  (118841, [(269,1,1,331,107), (17767,3,11,463,107), (20978,1,4,127,311), (48676,4,1,379,1039), (67583,2,3,131,283)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part636_ok : Checked (Cleared 8 23 checks part636) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part648 : List Entry := [
  (118933, [(3311,5,5,431,719), (8780,3,8,607,239), (13871,3,1,547,311), (23632,3,2,599,1151), (59298,1,7,239,307), (68657,4,12,283,0)]),
  (119071, [
   [(1155,3,6,227,211), (1392,2,1,223,127), (1962,9,8,127,503), (2167,11,18,139,71), (3366,5,4,607,151), (5484,2,13,307,347), (5504,11,2,743,439), (5564,13,3,367,983), (6043,19,6,211,599), (6301,5,2,631,271), (6372,3,2,163,283), (6407,7,3,827,587), (6763,3,4,211,523), (6983,4,8,191,163), (8084,7,3,499,127), (8104,18,5,47,139), (8319,9,5,151,179), (8416,3,1,523,131), (8557,7,7,239,131), (8643,5,2,199,223), (8927,1,2,443,347), (9042,3,7,379,151), (9826,8,5,823,211), (9993,2,4,239,251), (10234,7,2,571,131)],
   [(10561,3,2,211,239), (13189,7,1,131,787), (13400,1,2,947,107), (14900,6,8,487,307), (15369,15,6,107,223), (15417,11,3,367,1087), (15460,8,5,251,1051), (15883,6,1,967,131), (17673,7,9,271,191), (18033,1,1,107,727), (18209,3,2,107,239), (18936,1,3,743,619), (19081,5,11,211,367), (19350,10,8,239,151), (20017,1,17,251,43), (20236,1,1,1187,359), (20448,2,8,151,739), (20662,1,1,151,487), (20824,7,1,251,227), (21414,15,7,431,419), (22028,6,7,199,151), (22231,2,2,107,587), (23189,12,8,151,307), (23326,2,4,179,131), (26488,2,18,151,47)],
   [(26978,4,1,131,463), (27116,1,9,911,179), (27199,4,10,787,823), (27460,8,1,151,283), (27891,4,2,151,227), (27966,3,7,503,839), (28574,1,2,283,131), (29128,3,9,239,263), (29783,5,5,131,271), (30032,1,24,347,83), (30639,2,6,419,367), (30718,14,6,223,163), (30724,3,8,563,251), (31072,9,4,107,1063), (31367,7,4,227,587), (31410,3,1,283,199), (32606,4,4,179,127), (33041,3,5,367,811), (33047,6,9,139,271), (33778,5,12,191,163), (35326,17,1,739,163), (35561,4,9,599,139), (35893,1,11,1163,563), (35969,5,14,1087,439), (37037,3,7,151,179)],
   [(38804,7,16,599,43), (38978,10,12,1039,127), (39714,2,5,379,199), (40049,3,2,127,283), (40076,1,6,359,631), (40658,19,3,163,139), (42156,7,1,659,199), (43423,1,3,379,107), (43442,18,4,163,607), (43480,3,17,499,163), (43754,0,0,0,0), (43977,5,2,619,211), (44134,3,1,151,107), (44917,2,1,131,967), (44999,5,13,1091,191), (46676,1,7,503,307), (47879,17,1,983,107), (48616,2,2,967,139), (48707,2,4,127,1151), (48913,9,6,743,971), (49063,1,16,107,599), (49086,5,5,379,419), (49161,4,3,199,491), (49204,3,1,239,307), (49825,5,7,151,163)],
   [(49880,1,1,463,227), (49896,7,6,347,211), (50719,8,1,163,967), (52009,2,9,127,263), (52444,1,9,523,199), (52907,8,8,727,619), (53062,5,9,107,223), (54206,7,15,239,0), (54458,2,4,191,1063), (54722,4,13,227,107), (54972,12,13,283,919), (55023,10,2,139,107), (56224,1,7,139,127), (56959,2,3,443,211), (57903,2,2,719,211), (59749,3,3,1151,1051), (60298,1,1,107,271), (60360,2,14,139,0), (60392,3,6,311,107), (60475,8,3,359,811), (61599,4,3,1163,163), (62463,2,1,107,1151), (62760,6,1,127,139), (63791,2,1,739,179), (63918,3,13,1031,0)],
   [(64531,15,4,179,631), (65767,19,6,47,223), (66177,3,2,443,223), (66413,8,13,131,0), (68229,5,1,823,367), (68605,2,12,1063,0), (68694,10,4,587,263), (69164,4,6,163,1171), (69377,4,1,107,991), (71061,4,4,1051,263), (71063,2,9,139,127), (72130,1,3,907,263), (72304,1,12,151,0), (72395,1,5,127,619), (72949,2,6,107,571), (73080,6,2,263,139), (73135,2,4,251,163), (73983,1,6,131,139), (75576,12,4,127,227), (75703,7,8,107,179), (76122,6,4,307,911), (76583,7,1,587,199)]].flatten),
  (119117, [(47329,2,7,523,107), (67190,13,2,227,947), (68141,3,10,1163,311), (74674,12,4,379,863)]),
  (119347, [(3440,6,1,907,883), (4385,1,1,283,859), (18106,8,10,139,131)]),
  (119531, [(9812,11,6,179,167), (19963,5,1,719,487), (35253,2,10,131,647), (59734,7,14,107,0)]),
  (119807, [(8507,2,2,631,691), (12796,4,9,167,523), (25119,4,12,163,239), (59866,10,2,283,199), (73694,4,7,487,151), (74554,3,9,643,107)]),
  (120083, [(2437,1,1,199,151), (33274,2,14,787,107)]),
  (120221, [(5369,1,5,179,191), (57872,3,5,659,163), (72472,2,2,283,587)]),
  (120313, [(14608,1,4,599,131), (23614,6,10,383,271), (40359,4,2,1163,127)]),
  (120359, [(10152,2,2,127,659), (56970,6,5,787,151), (57315,3,5,271,211), (72409,5,9,971,1087)]),
  (120451, [(948,4,4,191,619), (10110,7,10,307,163), (25736,1,1,139,599), (27882,7,2,191,179), (33049,1,13,163,131), (37840,5,14,139,419), (43091,3,8,211,271), (47243,9,4,443,283)]),
  (121003, [(1068,1,2,239,443), (5489,8,7,359,743), (14839,3,4,127,107), (18878,5,8,439,167), (49118,4,10,907,151)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part648_ok : Checked (Cleared 8 23 checks part648) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part660 : List Entry := [
  (121279, [(14962,2,6,311,131), (40022,1,7,199,179), (48730,1,2,883,263), (73575,12,2,911,131)]),
  (121417, [(11491,4,8,439,179), (24209,5,4,139,227), (32766,1,6,347,191), (46880,10,7,263,107), (48808,9,6,211,263), (55529,2,9,179,227), (56658,6,7,107,131), (65118,2,1,311,683)]),
  (121463, [(4781,7,2,523,503), (17466,5,3,163,127), (21560,1,1,211,131), (30780,1,8,167,463), (61165,3,11,151,587)]),
  (121739, [(578,2,6,523,167), (4265,6,2,167,127), (10047,1,7,311,379), (19394,3,15,439,547), (19657,10,2,251,131), (21369,12,20,107,43), (23996,2,12,107,131), (24252,2,17,863,71), (31053,18,7,43,227), (34213,5,8,163,179), (36780,3,2,191,107), (52389,6,1,1151,367), (54410,2,7,859,1151), (59281,8,4,211,131), (60456,1,14,347,0), (73403,6,1,167,179)]),
  (121831, [(32450,9,6,107,463), (53944,2,2,179,227), (60767,2,3,919,499)]),
  (121969, [(19554,1,2,887,499), (35816,12,18,787,71), (47883,3,5,839,163), (57050,8,3,211,359), (76189,2,12,379,0)]),
  (122107, [(11269,1,2,199,487), (60049,1,10,751,179), (70735,2,1,631,419)]),
  (122429, [(25458,12,10,131,127), (30297,3,4,719,151), (40297,6,8,1171,251), (73525,1,5,683,1031)]),
  (122659, [(15050,3,20,311,487), (15177,5,2,659,307), (39254,13,7,167,647)]),
  (122981, [(3526,4,2,107,1151), (4981,3,3,191,331), (18471,1,10,431,907), (29986,5,2,443,271), (34401,4,1,739,823), (39387,3,3,179,131)]),
  (123073, [(8151,6,7,199,107)]),
  (123763, [(23048,6,7,787,599), (45702,4,3,107,1039)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part660_ok : Checked (Cleared 8 23 checks part660) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part672 : List Entry := [
  (123901, [(19270,6,7,463,107), (25897,2,2,631,211)]),
  (124039, [(74984,6,2,107,151)]),
  (124177, [(9294,3,8,107,331), (16574,2,6,131,347), (22979,2,8,1171,251), (24828,7,1,239,139), (33448,10,4,1187,419), (58480,6,4,263,199)]),
  (124361, [(835,5,5,443,887), (1192,7,3,647,151), (4042,16,4,863,919), (28368,4,10,619,563), (48117,17,4,71,739), (56200,6,4,179,719), (64320,2,1,199,211)]),
  (124499, []),
  (124591, [(59926,2,5,367,523), (67179,13,4,131,751)]),
  (124637, [(4080,4,2,751,1151), (9803,2,7,331,127), (28529,2,3,223,107), (51315,15,2,139,191)]),
  (124913, [(29322,1,4,151,419), (35088,1,4,239,167), (61012,5,3,463,347)]),
  (125051, [(3540,2,13,151,239), (9735,12,2,271,223), (49722,4,5,167,599)]),
  (125143, [(29157,2,2,151,211), (51802,3,8,227,563), (54564,3,9,443,691), (59691,6,2,199,347), (62181,6,7,587,199)]),
  (125189, [(60395,5,14,163,859)]),
  (125327, [(12189,2,2,167,379), (21958,5,17,179,1031), (30788,9,3,499,491), (35548,1,14,443,139), (67697,3,3,151,907)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part672_ok : Checked (Cleared 8 23 checks part672) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part684 : List Entry := [
  (125603, [(14768,1,3,607,167), (15812,6,15,659,199), (16994,1,1,419,859), (17702,1,3,1031,1039), (20704,5,18,643,811), (22255,9,2,139,587), (31208,1,5,271,587), (31275,3,1,251,823), (37327,2,14,227,239), (41727,5,2,139,331), (53463,11,3,179,271), (54341,2,10,199,1063), (63524,1,4,263,139)]),
  (125833, [(335,6,4,439,127), (27966,12,3,107,739), (28562,5,6,607,151), (29366,1,5,487,131), (29820,3,10,239,271), (34499,5,6,263,1163), (69386,1,4,227,211)]),
  (125971, [(13406,2,1,283,619), (23136,5,3,191,283), (28090,10,1,443,131), (29809,5,17,1091,179), (46164,6,5,283,107), (68243,7,4,131,167), (71826,1,5,307,863)]),
  (126017, [(8479,9,3,1163,383), (13102,1,14,1171,263), (17069,4,1,1123,179), (35618,1,3,1091,283), (48828,1,4,1031,199), (62831,6,2,139,199), (64143,4,7,823,271), (67453,4,4,151,107)]),
  (126109, [(59689,4,4,211,1091), (72769,4,1,331,907)]),
  (126431, [(45881,2,14,499,283), (54943,21,2,151,163)]),
  (126523, [(2959,10,5,251,307), (61739,4,1,251,911), (62294,5,13,823,107), (64918,9,11,239,127), (68626,2,5,167,1031)]),
  (126569, [(20312,1,1,107,1187)]),
  (126661, [(5029,8,11,383,743), (8767,6,1,1031,239), (23913,1,4,691,179), (54079,5,1,227,479)]),
  (126937, [(12596,1,19,151,503), (60489,5,9,811,587), (70207,2,10,223,191)]),
  (126983, [(18201,1,1,863,211), (23724,16,7,139,223), (37083,3,3,107,863), (55298,1,5,607,967), (64989,12,14,167,131), (66280,6,1,163,251), (74929,10,1,107,199)]),
  (127121, [(9030,2,3,587,139), (9113,2,4,151,487), (33381,7,19,179,43), (52500,1,1,683,107)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part684_ok : Checked (Cleared 8 23 checks part684) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part696 : List Entry := [
  (127213, [(31562,8,3,131,151), (52916,9,7,131,151), (71722,1,2,167,631)]),
  (127627, [
   [(254,16,2,47,139), (752,2,2,263,967), (1914,1,4,811,127), (2257,2,15,491,607), (2729,12,3,199,787), (2774,4,3,311,463), (3462,7,2,139,911), (3494,2,8,131,263), (4008,1,5,911,283), (6100,1,3,659,139), (6540,3,1,431,607), (7188,8,9,647,419), (7460,1,5,211,199), (8365,16,1,199,211), (9222,1,20,139,127), (9437,7,3,439,467), (9675,1,10,283,431), (10071,7,3,167,607), (10797,9,1,947,643), (11610,6,2,251,271), (12148,7,2,499,227), (13022,2,1,347,199), (14986,9,1,311,547), (15459,2,13,167,911), (15858,4,11,139,271)],
   [(15936,7,3,199,251), (16061,3,1,211,1151), (16125,9,6,127,431), (16161,2,5,239,167), (16635,4,10,211,107), (17107,3,12,331,367), (17406,2,1,307,107), (17578,5,1,271,359), (17581,1,1,151,491), (17970,10,12,223,383), (18139,12,8,1051,479), (18468,2,4,367,1103), (18942,2,1,163,659), (19457,11,16,191,139), (19630,11,10,467,463), (20018,3,1,1019,151), (20260,12,1,239,131), (20676,4,3,307,547), (20726,9,3,271,419), (21294,8,3,211,463), (21375,8,15,131,139), (21479,8,5,227,311), (22423,8,13,131,223), (22597,4,1,127,307), (22893,3,7,571,107)],
   [(22899,4,8,191,631), (23587,5,3,491,827), (23672,7,19,191,47), (24962,5,1,599,199), (25662,4,2,107,359), (28638,7,15,191,107), (28972,2,4,919,379), (29188,2,14,683,211), (29365,1,1,199,491), (30308,2,2,151,227), (31440,4,2,107,643), (31442,5,4,347,163), (31584,12,3,199,283), (31863,2,6,523,347), (32332,6,2,347,499), (32443,6,1,251,131), (32762,2,3,223,919), (32809,11,8,199,811), (33407,5,1,491,1031), (34264,2,1,163,263), (35063,6,1,547,131), (35337,15,2,139,163), (36142,1,5,643,331), (36744,1,6,139,1039), (37459,1,3,787,1091)],
   [(38120,23,7,47,211), (38392,5,4,131,331), (39150,2,1,263,139), (41873,1,8,307,223), (43538,4,3,163,383), (43804,1,1,227,367), (43942,4,1,467,107), (43952,1,4,691,383), (43955,7,5,127,719), (45386,1,1,463,151), (46204,11,11,479,827), (46890,12,1,431,443), (47234,3,1,683,571), (48414,7,9,619,991), (48977,1,3,379,367), (49401,5,2,359,1163), (49443,8,8,787,107), (49742,1,14,563,199), (50095,2,14,1151,127), (50521,7,1,859,131), (50776,1,1,307,211), (51901,2,7,151,1091), (52464,5,1,1171,211), (52546,3,4,131,191), (53825,7,8,167,307)],
   [(54098,1,6,251,547), (54472,18,1,43,523), (54818,7,3,1051,919), (55799,1,1,379,571), (56541,2,10,167,983), (56998,3,2,547,283), (57233,3,1,167,727), (57353,3,2,227,167), (57371,11,2,463,263), (57471,1,1,167,163), (57706,5,4,239,359), (57941,1,10,331,127), (58041,14,10,223,659), (58643,5,1,107,131), (59750,4,5,167,439), (59919,2,6,331,223), (60022,3,7,367,107), (60567,1,16,131,0), (60634,21,1,199,107), (60922,4,8,199,227), (61241,1,1,239,151), (61868,3,7,263,139), (62131,2,9,107,743), (62359,11,7,983,971), (63124,9,3,547,251)],
   [(64767,9,2,563,499), (64779,1,1,163,647), (65139,3,5,107,479), (65331,17,7,67,503), (65552,11,9,263,251), (65611,8,7,691,151), (65612,12,3,139,163), (66415,6,7,127,167), (66865,3,10,263,347), (67632,2,4,659,199), (67790,5,1,983,571), (67962,1,4,1151,1187), (69165,1,14,199,0), (70111,11,6,163,191), (70443,7,7,659,151), (71574,1,5,983,563), (71644,5,6,967,599), (72003,3,6,1187,683), (73336,1,8,167,239), (74300,4,1,643,359), (74476,6,13,191,0), (74949,2,3,683,691), (75442,3,2,839,887), (75657,10,1,131,479), (76046,4,3,199,191)]].flatten),
  (127811, [(149,6,2,739,743), (59767,2,4,167,191), (65903,6,1,167,263)]),
  (127903, [(6856,2,7,139,179), (8084,4,4,727,683), (10241,3,2,631,139), (10872,3,8,139,683), (11312,1,10,751,163), (19349,4,3,827,599), (29971,7,5,311,131), (33868,2,1,131,487), (42915,11,7,271,491), (44701,5,3,127,683), (56932,2,2,211,179), (59134,6,3,823,307), (68776,9,1,131,431), (71294,13,7,151,743), (71745,3,13,367,0), (76117,3,2,751,991)]),
  (127949, [(26326,3,1,751,619), (32735,1,1,919,359), (56899,10,2,271,439)]),
  (128087, [(2610,8,2,251,139), (17556,2,1,211,107), (19078,2,1,379,839), (37206,4,3,379,163)]),
  (128179, [(36276,2,5,587,359), (45924,4,3,167,223), (51170,1,3,523,127), (68095,8,4,479,467)]),
  (128363, [(15399,6,4,251,439), (15776,1,2,811,199), (59182,2,12,139,367)]),
  (128593, [(27916,5,10,467,1123), (51025,4,3,307,443), (62764,3,10,547,179)]),
  (129007, [(15394,7,2,331,163), (17518,10,9,911,179), (25929,5,2,251,127), (32620,1,2,131,443), (34075,2,3,251,743), (34156,6,7,127,751), (36083,2,8,251,647), (43750,5,2,251,607), (48270,7,8,443,251), (51389,7,11,283,383), (52246,4,8,1187,1103), (60323,7,1,587,151), (61423,11,3,191,751), (68055,1,2,139,107), (72515,2,2,487,311), (75937,4,10,383,587)]),
  (129329, [(9818,11,12,211,167), (13137,4,16,359,43), (44128,11,7,383,127)]),
  (129559, [(1460,7,5,379,191), (3211,5,1,239,911), (3244,3,9,307,379), (3305,2,1,151,751), (7394,3,3,1091,127), (16032,11,2,251,431), (17626,5,11,367,127), (24319,3,1,271,347), (25150,2,4,1087,151), (28769,1,1,463,163), (42162,4,2,443,199), (47450,9,4,107,487), (52828,21,4,127,107), (59910,5,3,151,887), (70317,1,14,419,0), (73535,1,9,347,283), (74325,8,3,383,107)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part696_ok : Checked (Cleared 8 23 checks part696) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part708 : List Entry := [
  (129697, [(16090,6,4,163,379), (52873,1,3,787,359), (74949,11,13,439,0)]),
  (129743, [(64350,5,1,883,131), (67854,5,3,127,271)]),
  (129881, [(470,6,1,787,523), (11050,5,6,179,167), (52373,7,8,863,127)]),
  (129973, [(24252,2,6,631,719), (48248,13,1,907,191), (52226,4,6,367,191), (75156,5,2,167,271)]),
  (130019, [(39314,2,12,263,571), (56799,1,17,263,0), (74565,1,1,251,307), (74807,1,1,491,151)]),
  (130111, [(26514,5,15,127,1051), (32107,5,5,479,367), (64954,6,2,547,823)]),
  (130157, [(11378,3,17,107,47), (51471,18,5,191,499)]),
  (130387, [(54309,3,2,1151,311), (55777,7,5,251,607), (55894,5,2,683,419), (74036,2,2,811,139)]),
  (130709, [(3219,4,14,131,263), (15087,1,1,859,479), (16561,17,10,487,523), (34148,1,7,719,251), (35174,8,12,239,563), (35268,4,1,443,151), (56988,1,3,863,163)]),
  (130847, [(17420,1,9,479,743), (39134,17,9,167,227), (48833,4,3,251,179), (58391,15,5,167,311), (64024,1,1,211,127), (68109,3,7,127,107), (71728,10,2,211,179), (73143,2,6,227,139)]),
  (130939, [(10300,7,13,463,167), (13955,11,2,1103,743), (53690,2,3,523,127), (66498,5,1,227,331), (66888,1,5,599,107), (71656,1,6,263,331)]),
  (131123, [(3481,7,5,727,743), (30517,8,10,227,223), (32076,8,3,479,263), (38739,16,4,463,199), (44448,4,7,163,647)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part708_ok : Checked (Cleared 8 23 checks part708) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part720 : List Entry := [
  (131353, [(33247,7,1,127,607), (33444,3,11,131,1031), (37864,6,2,107,523), (42813,3,8,647,211), (48482,5,1,499,151), (57276,9,3,227,1019), (61339,3,3,983,107), (72574,2,1,223,419)]),
  (131491, [(3290,3,4,131,127), (18683,1,4,191,347), (66521,4,3,251,379), (69941,4,1,431,191), (74399,13,5,503,131)]),
  (131951, [(514,10,1,839,647), (25556,7,3,131,179), (33521,6,11,163,1151), (73659,3,5,227,131)]),
  (132043, [(12802,19,13,307,263), (50258,7,1,179,883), (50607,2,3,139,199)]),
  (132089, [(909,4,2,607,751), (18233,5,1,547,311), (31208,3,1,631,107), (47790,3,5,199,163), (71417,8,7,307,491), (76196,3,5,107,1187)]),
  (132227, []),
  (132779, [(3127,3,1,311,191), (4802,1,6,227,991), (47084,8,2,311,107), (48049,8,2,647,643), (56613,4,3,883,179), (67148,18,14,107,127)]),
  (132917, [(19588,6,11,587,131), (19806,13,1,307,607), (19888,3,6,251,151), (35932,1,11,383,167), (40655,7,3,683,263), (71489,1,1,683,547)]),
  (133009, [(6678,2,2,167,751), (27337,10,1,271,967), (27918,4,2,163,283), (59089,10,14,131,179), (68986,1,3,131,283)]),
  (133193, [(31387,5,16,383,431), (33798,11,1,211,251), (58222,4,8,127,163)]),
  (133423, [(14777,8,2,127,311), (25320,1,4,359,107)]),
  (133561, [(9077,1,1,419,467), (22380,5,16,359,163), (41730,2,4,947,239), (61705,4,5,787,419), (71890,2,4,239,127)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part720_ok : Checked (Cleared 8 23 checks part720) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part732 : List Entry := [
  (133699, [(14739,1,9,223,139), (18232,3,4,467,439), (28309,7,2,359,139), (37388,2,4,419,599), (75007,1,10,631,311)]),
  (133883, []),
  (134021, [(10136,5,6,659,131), (21486,5,8,467,263), (35729,2,5,151,743), (41151,1,3,167,1171)]),
  (134297, [(22983,3,5,179,971), (36247,5,2,199,587), (39130,6,2,479,227), (42095,7,2,199,691)]),
  (134389, []),
  (134527, [(1363,1,2,947,263), (4997,9,2,991,179), (22392,1,4,283,467), (34692,4,1,263,1103), (42956,10,2,331,107)]),
  (134573, [(2575,6,3,127,139), (21027,21,5,227,347), (36019,1,6,367,311), (64079,20,9,131,643)]),
  (134711, [(45691,2,13,311,139), (51387,6,2,463,107)]),
  (134803, [(11422,3,3,139,1063), (28966,9,14,1187,599), (45798,1,1,367,139), (48200,1,1,131,691), (64237,1,12,311,191)]),
  (134941, [(47,4,4,251,191), (7367,2,7,887,467), (23848,1,2,167,563), (42657,5,3,179,151), (58248,2,6,227,151), (60414,4,6,139,163), (73493,3,1,127,491), (76177,9,1,491,431)]),
  (134987, [(60618,3,9,643,1151), (71483,6,8,479,503)]),
  (135217, [(2813,7,2,751,151), (62115,3,2,211,971)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part732_ok : Checked (Cleared 8 23 checks part732) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part744 : List Entry := [
  (135263, [(24252,2,6,131,271), (30884,10,3,191,1151), (41719,2,1,487,271)]),
  (135539, [(4091,11,3,547,727), (7697,4,8,443,263), (17307,7,2,271,179), (19599,2,7,227,191), (31695,3,1,1091,271), (39668,1,5,163,691), (75012,5,1,823,1163), (76386,4,4,167,107)]),
  (135631, [(9624,17,3,727,151), (15970,4,13,107,263), (22697,1,7,587,347), (23084,9,5,131,191), (40065,2,3,947,191), (51230,4,2,643,863), (56201,11,4,191,947), (58641,3,6,131,619)]),
  (135769, [(12513,10,9,643,499), (69499,2,2,443,659)]),
  (136183, [
   [(298,4,3,131,367), (1763,4,8,263,811), (2626,1,2,823,167), (3316,5,3,179,199), (3478,2,13,131,271), (3644,12,5,491,467), (3769,3,4,331,283), (5004,3,3,587,503), (5380,4,11,443,227), (5593,1,2,463,1123), (6149,1,2,283,223), (6493,16,1,347,239), (6668,5,1,971,131), (7186,6,4,751,331), (7207,7,10,271,151), (8110,6,4,163,907), (8815,5,5,523,107), (8861,9,2,859,139), (8961,9,2,967,439), (9159,2,2,283,863), (9346,5,7,419,859), (9551,8,2,211,199), (10272,8,5,239,139), (10832,9,1,179,263), (11352,4,10,151,251)],
   [(11368,3,1,751,151), (11552,6,8,131,683), (11865,4,1,127,251), (12399,11,7,683,163), (13012,8,9,983,223), (13327,11,5,739,463), (13505,4,2,811,883), (14561,1,3,107,503), (15055,1,3,739,167), (15313,1,2,787,907), (15625,3,6,107,283), (15723,1,3,199,167), (16409,10,11,139,179), (16904,4,7,431,547), (17688,2,3,139,431), (17759,6,3,239,107), (18064,23,1,47,479), (18634,5,1,239,419), (19637,20,1,467,131), (20053,9,3,283,499), (21075,2,2,919,307), (21269,3,2,643,311), (21548,1,5,211,107), (21761,9,6,163,307), (23430,5,2,587,787)],
   [(24085,1,12,431,283), (24268,1,14,151,227), (24525,4,11,659,719), (25246,1,6,271,499), (25311,8,1,839,127), (26577,11,5,251,107), (26718,19,3,1187,211), (27062,6,1,227,107), (27307,1,2,163,131), (27438,4,2,683,131), (27563,6,14,263,311), (28837,14,15,419,443), (29025,8,4,139,727), (29116,7,4,431,151), (29212,5,5,523,151), (29329,1,2,719,283), (29666,18,2,43,311), (30012,1,6,131,107), (30447,4,12,307,587), (32164,2,2,419,179), (33997,1,4,211,107), (34319,1,5,251,139), (34341,3,1,271,491), (34568,3,5,487,263), (35275,4,1,131,571)],
   [(36167,1,16,967,47), (36253,1,1,971,227), (36636,1,4,919,223), (37436,0,0,0,0), (37438,6,3,659,719), (38138,18,1,1063,127), (38672,8,6,167,199), (39157,2,10,283,683), (39229,4,3,179,683), (39737,20,5,43,863), (39887,4,7,547,311), (42230,3,6,131,239), (42608,4,6,167,479), (43200,3,12,739,139), (43296,8,10,107,151), (44080,3,4,263,367), (44274,11,7,211,127), (45145,2,1,607,107), (45221,3,2,659,367), (45380,1,20,659,139), (45381,5,13,131,127), (45392,10,2,379,263), (46342,10,6,599,547), (47209,15,2,107,151), (48605,10,3,439,907)],
   [(49262,3,4,151,211), (50399,5,4,823,131), (50907,5,17,263,47), (51261,8,1,971,179), (51552,6,5,347,659), (51972,12,5,787,139), (52499,2,7,439,1019), (53148,10,5,131,331), (53366,7,7,659,139), (53809,6,1,487,1187), (55513,17,1,59,719), (55627,4,15,1019,199), (56755,3,5,167,1031), (56769,6,9,311,1123), (57925,4,4,283,163), (58226,1,8,311,1063), (58938,6,12,367,131), (59345,3,4,227,1031), (59668,2,15,431,151), (60389,1,3,751,919), (61131,6,3,1031,359), (61733,13,5,443,223), (62033,10,6,167,311), (64270,1,1,271,431), (64500,5,3,163,683)],
   [(66009,6,5,523,919), (66364,7,2,967,227), (66850,0,0,0,0), (67624,1,13,139,751), (69450,2,2,127,199), (69617,4,2,263,211), (69961,1,3,251,727), (70009,5,5,131,647), (70321,12,4,307,739), (70945,4,6,271,163), (71638,6,1,107,199), (71653,8,4,647,883), (71838,11,2,179,199), (72025,1,1,1103,179), (72029,4,8,271,347), (72546,2,7,359,163), (72740,8,3,167,659), (72756,2,3,251,179), (72794,9,5,151,359), (73170,2,7,131,911), (74172,1,11,631,163), (74385,4,1,863,307), (75075,1,3,167,911), (75513,5,1,1087,1031)]].flatten),
  (136229, [(20686,3,2,739,751), (30231,4,3,967,227), (34614,2,3,347,523), (72684,1,4,199,263), (74432,2,3,151,107)]),
  (136321, [(20904,1,1,107,587), (36765,1,1,727,607), (45801,3,16,163,263), (53697,4,2,107,631), (63113,4,4,107,227)]),
  (136597, [(7120,3,3,131,151), (7426,2,8,223,367), (17648,1,1,139,127), (43070,15,1,727,283)]),
  (136919, [(26878,3,1,179,163), (38511,2,8,191,659), (49838,1,5,859,647), (73977,2,1,683,911)]),
  (137287, [(4505,4,2,167,191), (18619,10,3,811,163), (21653,1,2,227,163), (26247,13,5,163,419), (29913,1,16,607,467), (39581,12,3,227,547), (40240,3,6,151,227), (43845,9,5,167,419), (45527,1,2,503,907), (51714,5,1,163,439), (55446,2,2,163,131), (56899,3,1,347,179), (72326,10,7,223,211), (74197,2,6,907,311), (75258,3,2,1187,179)]),
  (137471, [(1774,4,4,179,191), (3337,1,12,179,1103), (4923,3,1,263,1019), (5395,1,15,919,311), (6505,1,3,163,587), (7022,8,2,383,967), (8059,10,4,1151,647), (11591,1,7,107,223), (20698,1,1,271,1151), (22221,1,1,151,107), (38884,3,18,751,659), (41182,6,13,919,487), (50619,1,2,739,163), (60602,1,1,167,271), (67329,7,1,127,523), (73451,1,3,419,263), (75504,6,1,151,251)]),
  (137563, [(11939,3,2,379,307), (12623,10,1,179,127), (38700,12,3,439,811)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part744_ok : Checked (Cleared 8 23 checks part744) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part756 : List Entry := [
  (137701, [(5875,3,12,467,179), (16627,6,11,587,691), (28186,2,4,211,179), (34919,3,3,151,359), (38150,8,3,719,359), (40669,3,10,139,227), (45809,3,2,263,199), (70044,6,2,587,163)]),
  (138161, [(513,1,8,151,191), (13775,2,1,439,223), (21891,9,1,191,607), (53067,3,1,191,251), (54141,8,15,151,223), (56129,1,20,1163,0), (57147,4,8,419,107)]),
  (138253, [(8084,9,5,307,151), (57301,7,6,1171,239)]),
  (138667, [(14233,2,14,139,439), (28131,7,4,107,311), (47257,6,1,443,107)]),
  (138851, [(62866,1,5,619,331)]),
  (138989, [(1250,1,2,1123,223), (10188,5,1,191,167), (34603,6,1,311,487), (55449,3,5,587,139), (73838,2,7,151,167)]),
  (139081, [(8247,2,2,139,883), (15622,12,2,139,191), (33841,13,6,163,271), (42387,6,17,167,211), (65371,2,4,167,239), (73282,6,6,167,571)]),
  (139127, [(14498,1,3,983,859), (31820,3,17,563,47), (37980,5,5,479,127), (57904,4,3,151,107), (62382,1,3,467,131), (67519,1,1,467,179)]),
  (139219, [(31591,18,1,67,367), (35141,3,4,307,331)]),
  (139541, [(35038,3,18,739,83)]),
  (139679, [(745,7,2,107,223), (4574,5,1,107,127), (14520,2,15,367,223)]),
  (139771, [(646,13,1,223,971), (8976,17,8,47,479), (12762,7,10,167,1051), (14738,2,13,263,443), (15053,2,4,379,139), (26264,12,4,131,163), (32981,0,0,0,0), (49536,1,1,271,131), (57835,12,2,131,331)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part756_ok : Checked (Cleared 8 23 checks part756) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part768 : List Entry := [
  (139817, [(31959,11,1,191,307), (44839,3,7,1019,659), (72586,1,7,1039,199)]),
  (140047, [(12884,5,2,131,571), (17868,1,8,463,863), (44776,12,7,179,743), (75402,3,2,1051,347)]),
  (140093, [(71298,1,6,151,439), (76559,6,7,211,367)]),
  (140323, [(54858,21,2,191,971), (74592,5,6,179,151)]),
  (140599, [(13066,12,5,607,347), (42863,4,7,251,239), (64578,1,2,1171,239)]),
  (140783, [(32733,10,7,283,491), (35635,20,5,719,1051), (40040,4,5,631,239), (65660,7,14,127,271)]),
  (141013, [(46160,3,5,131,503), (51774,6,6,163,307), (59622,8,7,347,127), (71595,4,5,523,223), (74691,1,5,191,367)]),
  (141059, [(26,6,5,139,131), (774,9,2,107,379), (2238,3,1,163,971), (24262,1,2,383,311), (37564,3,4,367,131), (41753,4,1,1031,547)]),
  (141289, [(11031,5,4,631,211), (21680,8,2,151,331), (29033,1,6,307,347), (55341,3,4,431,211), (58057,2,3,443,947), (58824,4,10,127,383), (71615,7,8,379,383)]),
  (141473, [(18467,1,5,739,239), (28475,6,5,331,607), (46431,9,7,251,347), (60335,8,4,787,359)]),
  (141611, [(8794,3,2,199,811), (28703,7,7,491,1031), (30726,1,16,251,191), (31699,2,3,151,523), (37098,1,2,1103,107), (39285,8,4,859,787), (41994,10,1,443,1163), (43129,5,9,383,991), (45341,1,1,163,263), (49845,10,1,911,251), (51920,1,5,919,211), (59491,12,11,167,491), (69627,1,7,227,971), (72089,2,7,251,127)]),
  (141749, [(12427,4,2,547,1063), (16161,8,2,863,431), (27605,1,3,271,827), (70982,6,9,191,167)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part768_ok : Checked (Cleared 8 23 checks part768) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part780 : List Entry := [
  (141887, [
   [(304,3,15,467,439), (581,2,8,811,227), (924,4,4,463,167), (959,10,18,151,79), (1770,9,18,907,503), (1947,3,13,239,947), (2893,3,1,131,811), (3791,7,18,1123,163), (4260,3,7,1039,1051), (7331,13,2,487,367), (8442,7,1,307,127), (9137,1,1,151,131), (9258,1,8,191,151), (10221,8,7,151,367), (10876,3,2,271,1123), (11254,4,6,619,191), (12510,7,16,127,107), (12783,2,2,331,223), (12850,8,4,727,179), (12998,9,2,191,991), (13084,6,10,139,151), (13231,4,1,239,107), (13929,1,2,271,151), (14498,1,3,251,127), (15301,3,3,167,547)],
   [(16104,17,3,283,223), (16705,9,10,163,751), (17154,10,17,587,179), (17164,4,17,919,83), (17231,1,1,691,367), (17643,6,8,127,239), (18330,3,6,163,139), (18659,5,8,163,191), (19243,7,5,131,523), (21543,4,3,107,827), (22487,0,0,0,0), (22648,16,4,167,107), (22812,7,12,151,571), (23349,2,3,359,383), (23521,1,5,499,131), (23949,1,13,659,127), (24252,6,1,743,107), (24553,2,1,347,271), (25120,7,1,331,223), (25597,2,4,227,307), (26260,19,2,43,1031), (29167,4,10,463,263), (29443,3,1,947,467), (30485,7,5,107,227), (30571,7,4,431,179)],
   [(30786,4,1,491,271), (31928,9,3,283,1063), (32759,20,2,67,919), (32978,15,1,139,619), (33260,7,7,131,167), (34142,2,3,131,239), (35439,7,2,271,239), (35746,1,2,491,283), (36519,7,1,263,379), (37274,11,7,263,127), (37297,1,1,307,347), (37460,6,4,167,379), (38748,3,2,487,727), (39646,3,1,223,139), (39667,1,14,1087,191), (39840,2,3,619,379), (40279,1,3,139,127), (40542,2,1,211,151), (40580,1,4,127,487), (40764,3,1,263,239), (41108,4,1,431,311), (41250,2,4,643,379), (42850,3,8,359,467), (43409,1,10,467,379), (43495,4,5,163,439)],
   [(44819,5,3,107,167), (44837,5,2,1123,599), (45888,6,2,139,347), (46926,3,3,859,419), (48578,4,1,223,331), (48807,4,1,271,1187), (48955,4,1,139,127), (49137,3,14,163,227), (49558,15,9,983,131), (49751,18,16,827,47), (50697,12,3,251,419), (51493,3,21,227,43), (51794,1,2,523,131), (52430,2,11,739,191), (53280,1,10,127,191), (54709,1,1,211,163), (56589,5,6,107,347), (57221,6,3,331,1163), (57651,3,1,131,859), (60470,7,4,643,1103), (60660,8,5,167,643), (61073,2,6,163,107), (61540,1,2,1063,647), (62056,16,2,251,911), (62621,3,6,743,127)],
   [(63382,3,3,263,191), (64502,8,2,283,587), (64880,9,11,883,443), (65018,2,12,211,479), (65023,2,18,719,0), (65210,1,6,827,823), (65959,7,4,547,991), (67445,4,1,443,331), (67617,7,3,1171,223), (67897,3,3,307,107), (68449,8,15,547,107), (68502,7,3,179,131), (68573,5,6,107,131), (68730,2,3,1039,191), (68779,22,1,43,151), (69022,13,10,463,107), (70431,3,10,719,947), (70800,13,6,223,131), (74261,9,1,239,811), (74798,8,1,971,379), (74827,8,2,1171,167), (75152,12,11,263,167), (75735,8,2,419,359), (75874,2,2,263,967), (76000,13,5,127,191)],
   [(76891,2,12,239,307), (76892,3,6,379,727)]].flatten),
  (141979, [(12917,7,1,719,163), (76569,1,3,419,163)]),
  (142531, [(34189,8,6,223,271), (42775,3,8,167,139), (68837,6,5,571,107)]),
  (142577, [(4287,7,2,311,439), (11515,11,3,167,659), (26015,2,2,367,227), (27722,1,1,383,911), (73070,2,12,607,431)]),
  (142669, [(4514,2,1,151,107), (10011,1,4,431,739), (30581,1,5,127,167)]),
  (142853, [(2867,2,4,311,163), (5776,1,10,983,163), (33625,1,19,263,1163), (40378,1,4,271,331), (49665,5,6,739,647)]),
  (142991, [(52190,6,7,463,443), (58515,16,10,211,271), (69488,4,4,463,127)]),
  (143083, [(60071,1,9,743,971), (60998,4,3,199,1019), (75464,4,2,239,431)]),
  (143267, [(16394,6,1,223,151), (31972,11,7,223,383), (43078,3,2,503,151)]),
  (143359, [(9198,8,3,139,263), (17550,6,4,223,263), (55189,6,4,311,107)]),
  (143543, [(10423,11,1,467,199), (30641,2,2,379,479), (37331,1,3,179,107), (41038,12,5,467,107)]),
  (143681, [(14664,2,10,359,107), (32923,8,9,107,1123), (54386,12,1,347,199)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part780_ok : Checked (Cleared 8 23 checks part780) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part792 : List Entry := [
  (143911, [(3478,16,2,43,127), (24757,2,16,743,379), (26191,1,11,127,367), (38646,1,11,419,919)]),
  (144049, [(51590,3,1,431,811), (73112,2,3,151,491)]),
  (144187, [(24625,5,12,331,151), (38385,4,6,179,107), (57749,2,10,223,863)]),
  (144233, [(22317,1,3,619,179), (39507,1,4,379,199), (39743,16,1,191,179), (45786,5,7,163,151), (58233,3,4,179,1019), (59475,2,2,139,131), (61113,4,7,1091,191)]),
  (144371, [(5591,8,1,379,547), (23150,6,3,1103,787), (27697,1,5,727,271), (58119,8,1,227,1091)]),
  (144601, [(20258,2,1,127,163), (40141,9,6,239,131), (52413,17,2,67,211), (60716,1,16,131,307), (75400,18,1,839,367)]),
  (144877, [(59069,1,1,271,607)]),
  (144923, [(5124,6,5,523,647), (15855,9,11,131,1031), (19223,8,8,347,443)]),
  (145153, [(6127,1,19,191,107), (34476,2,11,167,359), (48289,1,6,251,199), (51974,1,2,227,223)]),
  (145199, [(15626,1,19,211,163), (23814,2,5,131,311), (37186,2,4,311,379), (42202,6,5,211,719), (50783,2,2,307,227), (55184,5,3,431,491), (58171,1,8,191,131), (76473,10,5,631,227)]),
  (145291, [(9668,3,2,251,487), (19463,5,1,239,811), (47522,2,8,359,139), (61423,3,8,983,263), (67872,2,3,179,683)]),
  (145429, [(3186,7,10,443,971), (6142,9,2,359,167), (11128,1,1,179,523), (16086,10,1,367,1103), (57963,3,12,619,347)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part792_ok : Checked (Cleared 8 23 checks part792) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part804 : List Entry := [
  (145567, [(21433,5,1,571,463), (37264,4,3,127,223), (45502,18,2,631,1091)]),
  (145751, [(47861,6,18,223,131), (53241,4,11,131,839), (57274,6,4,739,827)]),
  (145889, [(27465,1,3,151,647), (31894,1,7,163,383), (48647,9,7,547,227)]),
  (146119, [(67510,1,2,787,127)]),
  (146257, [(22876,2,6,163,1151), (32925,7,9,383,139), (34049,4,3,239,499), (36163,1,1,139,967), (66955,6,7,151,139)]),
  (146303, [(2365,3,7,199,631), (11139,6,1,167,223), (11314,3,6,571,131), (43504,3,2,271,967), (63000,8,10,907,107), (65881,9,1,263,1087)]),
  (146441, [(29931,8,6,883,139), (31375,14,2,659,1171), (35398,1,3,859,139), (50196,6,7,227,359), (60767,7,6,599,163)]),
  (146579, [(21201,2,8,151,443), (26796,2,4,127,167), (43147,1,6,467,139), (60033,6,3,911,383)]),
  (146717, [(13793,4,3,283,163), (32595,4,8,487,131), (41832,10,7,107,419), (61835,9,8,599,719), (75289,3,1,599,307), (75410,2,4,107,359)]),
  (146947, [(3776,1,1,131,683), (48356,3,4,563,307), (75657,3,7,211,467)]),
  (147131, [(14672,9,10,859,127)]),
  (147683, [(1422,6,3,167,443), (7645,4,1,163,151), (41062,1,1,107,607)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part804_ok : Checked (Cleared 8 23 checks part804) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part816 : List Entry := [
  (147821, [(13772,2,2,599,151), (15793,1,1,151,307), (20210,3,9,523,107), (40906,1,4,587,443), (66170,5,2,239,1019)]),
  (148327, [(2882,3,3,127,367), (22101,2,5,367,683), (38055,2,3,151,271), (58141,1,3,131,467), (66306,16,1,227,811), (76330,10,7,107,379)]),
  (148373, [(23333,4,14,131,479), (26300,3,2,383,1163), (38756,1,3,1103,131), (64034,10,3,107,503), (69231,8,1,163,127)]),
  (148787, [(24023,6,6,131,919), (31235,5,1,107,199), (60563,3,12,191,599)]),
  (148879, [(21722,9,6,131,1151), (34572,3,6,599,167), (36464,1,15,131,307), (54804,1,3,131,107), (74033,1,1,383,359)]),
  (149063, [(32,1,1,499,151), (9847,2,1,271,151), (10209,1,4,271,487), (43301,11,1,239,311), (47061,4,4,503,383), (49406,2,6,347,491), (56133,18,1,47,283), (69531,7,1,1087,127)]),
  (149293, [(27597,4,1,139,107), (34766,11,1,1151,107), (35217,5,2,367,151), (44956,3,1,691,167), (52030,14,8,367,127), (58222,3,7,607,107), (72696,1,1,947,131)]),
  (149339, [(4465,2,6,167,131), (6387,6,4,167,199), (6642,6,12,311,107), (20351,6,17,547,1019), (25071,2,1,727,383), (28482,3,11,827,199), (34766,2,9,919,131), (39231,2,1,307,1039), (40532,10,5,139,211), (41909,6,7,131,163), (42624,4,2,131,199), (49147,5,3,587,131), (53439,2,1,563,359), (57076,2,14,367,263), (63878,2,8,419,127), (68852,2,6,383,139), (70501,3,5,359,199)]),
  (149707, [(22167,2,2,139,199), (52556,13,2,179,331)]),
  (149983, [(72144,1,11,983,607)]),
  (150167, [(9079,18,3,191,131), (34260,18,10,1031,239), (60113,9,9,167,971), (74427,1,7,307,443)]),
  (150259, [(3302,1,2,151,443), (23220,18,7,311,443), (25593,4,2,199,283), (26752,1,4,199,311), (31921,5,2,251,211), (34388,3,1,127,163), (44196,2,3,1039,347), (44625,9,6,179,787), (50391,1,10,367,271), (56674,1,5,487,239), (56855,5,2,191,131), (57804,8,4,1039,167), (58267,5,9,431,523), (59607,13,1,283,131), (60553,2,1,227,179), (64595,16,10,239,439), (70465,2,2,419,127)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part816_ok : Checked (Cleared 8 23 checks part816) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part828 : List Entry := [
  (150443, [
   [(163,6,4,359,887), (562,5,7,151,127), (1561,3,9,251,191), (1707,2,2,151,139), (1905,1,6,167,487), (3631,3,6,263,199), (4238,2,5,271,379), (4571,7,3,491,127), (4985,1,2,367,643), (5695,4,5,163,487), (5809,3,7,383,911), (5977,4,3,463,547), (6884,5,11,127,131), (7257,9,7,283,367), (8949,10,4,331,1087), (8987,5,1,1063,419), (10650,7,5,167,571), (11309,4,5,139,167), (11352,4,3,107,523), (11721,20,3,347,107), (12925,4,4,223,431), (13564,3,4,283,179), (14504,5,2,127,331), (15619,7,4,163,223), (16499,7,2,107,167)],
   [(16697,5,18,199,563), (17519,2,5,191,331), (18463,8,6,127,487), (19853,3,3,463,107), (20621,2,1,631,911), (22579,1,6,139,571), (22750,1,5,347,479), (23149,2,12,151,439), (23263,4,1,139,239), (23287,10,2,307,1171), (24019,2,2,743,347), (24703,1,1,983,307), (24750,2,2,167,1091), (26389,4,1,859,107), (26980,1,10,131,919), (27109,2,2,179,859), (27366,4,2,479,191), (29904,2,6,571,691), (30401,3,2,1187,491), (32655,2,2,107,1171), (32710,20,11,43,139), (33060,4,3,199,331), (33286,2,8,691,811), (33765,1,2,151,827), (36368,6,2,199,239)],
   [(36999,8,7,139,131), (37205,1,1,223,151), (38528,2,8,1091,479), (38673,1,2,359,479), (39593,4,9,127,619), (40234,1,2,787,971), (40439,2,7,191,199), (41671,10,9,439,191), (42130,15,6,571,139), (42500,6,6,827,263), (42973,1,4,839,263), (43477,6,1,811,199), (44161,9,5,1187,683), (44462,13,2,859,311), (45045,1,3,719,347), (45813,7,2,463,503), (46350,2,3,311,467), (46464,9,6,823,271), (46981,5,1,107,487), (47190,1,3,227,659), (47468,6,1,239,107), (47583,9,11,127,139), (48694,9,1,239,619), (49303,6,7,199,167), (50168,1,13,127,251)],
   [(51071,4,5,419,1163), (51596,2,2,491,151), (51625,12,5,179,227), (52068,2,9,607,151), (53006,6,3,167,191), (53135,1,13,907,491), (53720,8,2,179,359), (53985,11,7,239,683), (54162,2,7,107,239), (54371,9,1,503,131), (54886,2,2,131,331), (54972,2,1,379,179), (55509,1,1,151,179), (57177,6,6,263,307), (57358,4,5,1087,503), (57667,3,3,347,1123), (58261,4,2,487,1187), (58957,4,3,367,179), (59645,3,2,271,191), (60347,18,10,131,167), (61285,6,13,587,283), (61474,1,12,499,751), (61560,1,3,727,223), (61881,4,3,239,139), (62105,11,11,431,107)],
   [(62196,2,6,1171,107), (62733,1,13,191,163), (62933,2,6,587,199), (63099,1,2,307,383), (63106,12,8,223,239), (63750,4,4,827,263), (63873,8,12,463,331), (64123,2,4,191,479), (64353,6,9,643,239), (64943,15,16,499,79), (64986,1,12,887,163), (65048,7,2,227,239), (65077,7,1,107,163), (65342,5,1,463,599), (66233,3,7,499,463), (66336,8,4,163,619), (66345,8,10,107,163), (67126,1,7,191,503), (67148,5,16,163,47), (67222,9,6,151,263), (67406,1,5,523,191), (67655,6,4,359,163), (67692,3,7,127,307), (69071,14,2,227,463), (69531,20,2,859,127)],
   [(70143,6,1,191,199), (70287,7,2,607,271), (70596,6,17,199,43), (71040,16,3,443,151), (72709,2,7,127,379), (72869,6,5,1051,163), (73010,4,1,263,691), (73884,9,18,191,0), (73921,1,3,971,1051), (73976,1,2,227,127), (74973,1,1,311,827), (75078,1,2,1087,883), (75680,13,14,223,179), (75870,2,17,1187,0)]].flatten),
  (150581, [(12126,3,1,479,739), (16297,4,11,151,907), (29154,6,4,107,151), (37155,1,2,331,311), (72355,1,1,131,479), (76059,3,2,283,367)]),
  (150673, [(53972,2,3,619,199)]),
  (150719, [(36667,17,2,223,503), (51747,4,2,431,163), (65687,4,8,223,887)]),
  (150811, [(4516,4,2,443,311), (18392,1,1,239,163), (18673,15,1,1187,311), (22650,1,5,139,751), (25081,1,2,227,643), (33540,1,5,719,163), (33768,1,8,163,859), (34300,1,4,179,139), (45709,2,6,971,139), (47184,5,6,347,163), (53721,17,3,199,523), (71927,8,3,983,283)]),
  (150949, [(31261,1,17,587,619), (65800,20,1,163,263)]),
  (151087, [(58738,2,10,479,163)]),
  (151133, [(21629,1,2,523,479), (35071,5,5,163,491)]),
  (151271, []),
  (151363, [(48296,2,1,211,151)]),
  (151777, [(13437,17,3,67,167), (24727,4,4,151,139), (26314,1,10,1171,503)]),
  (151961, [(34087,4,2,1039,107), (48446,2,12,431,139), (48559,6,6,331,1091), (64531,5,3,739,223), (65800,3,4,107,283), (67006,1,4,131,379)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part828_ok : Checked (Cleared 8 23 checks part828) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part840 : List Entry := [
  (152237, [(2365,4,6,1091,1187)]),
  (152651, [(11235,2,5,223,307), (11857,1,13,107,331), (30787,15,3,191,107), (36893,2,2,479,139), (57909,1,3,131,139)]),
  (153019, [(7569,2,12,191,967), (11413,1,8,127,271), (24009,4,1,431,607), (44107,1,8,359,107), (48995,1,6,863,419), (51138,19,19,479,131), (54896,4,18,139,131)]),
  (153157, [(57938,13,17,1151,47), (67545,4,2,251,379)]),
  (153203, [(29281,1,1,283,139), (31191,5,2,127,307)]),
  (153479, [(63614,1,2,719,271)]),
  (153617, [(5020,1,5,947,823), (13081,2,1,167,163), (39989,3,8,599,131), (41366,3,4,487,359), (48265,2,7,467,199), (51521,6,4,367,647)]),
  (153847, [(24,1,7,347,127), (7754,20,6,151,283), (15420,2,2,727,907), (30719,10,1,827,239), (34530,1,1,647,523), (52185,7,1,251,431), (57528,6,1,491,151)]),
  (153893, [(193,7,7,887,491), (7844,5,5,311,127), (42224,3,5,787,1087), (51713,6,13,1171,1091), (53556,1,1,107,547), (63233,2,14,479,107), (65426,5,3,659,491), (68296,1,5,163,127)]),
  (154123, [(28380,5,4,211,271), (36068,3,16,227,43), (57160,9,14,167,1019)]),
  (154169, [(31046,2,3,359,251)]),
  (154307, [(500,2,1,307,139), (4344,4,1,1187,419), (31424,2,9,431,251), (57041,1,1,1091,631), (68856,5,13,199,167)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part840_ok : Checked (Cleared 8 23 checks part840) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part852 : List Entry := [
  (154537, [(7513,8,1,491,199), (17068,4,1,503,127)]),
  (154859, [(23406,18,3,1051,607), (71345,7,2,463,107)]),
  (154951, [(12588,4,2,163,151), (33160,3,1,227,823), (61342,8,16,283,179), (69002,4,8,191,431), (69084,1,5,499,751)]),
  (155503, [(43863,3,13,107,139), (57610,1,23,227,59)]),
  (155549, [(7507,1,1,151,239), (34979,2,12,823,683), (55868,3,1,107,419)]),
  (155917, [(17064,1,2,751,379), (19479,4,8,571,479), (54426,9,1,163,263)]),
  (155963, [(27752,24,3,47,691), (60848,2,1,151,547)]),
  (156193, [(163,1,1,107,1019), (6845,3,6,271,523), (21201,8,3,647,827), (34928,5,7,359,179), (48721,7,1,283,131), (62937,13,1,563,151)]),
  (156239, [(6106,1,2,131,191), (36957,13,3,463,1051), (48671,8,11,107,463)]),
  (156469, [(16948,5,14,599,167), (35469,4,4,107,631), (47001,1,2,523,127), (49275,6,4,547,107), (53326,2,2,251,659), (57227,4,1,1039,659)]),
  (156929, [(9492,2,1,563,271), (17512,2,1,163,907), (20879,1,1,107,683), (24814,14,8,491,251), (42657,5,2,211,331), (44813,4,15,179,479), (47190,6,7,263,199), (64286,1,17,151,587), (76365,7,8,571,199)]),
  (157021, [(40582,4,2,719,251), (57856,4,9,107,1019)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part852_ok : Checked (Cleared 8 23 checks part852) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part864 : List Entry := [
  (157067, [(7717,15,6,359,743), (24575,2,9,211,127), (51923,3,3,1051,479)]),
  (157159, [(832,1,5,227,223)]),
  (157343, [(6113,1,16,647,199), (10064,7,7,263,223)]),
  (157711, [(51215,5,6,643,163), (59300,2,3,1103,1087)]),
  (157849, [(31562,2,5,131,491), (31875,1,12,311,199), (34326,1,4,859,163), (58756,1,5,331,271), (59228,1,8,127,503)]),
  (157987, [(8420,2,9,307,227), (46770,6,4,967,439), (65988,4,8,107,139)]),
  (158033, [(1198,17,5,263,271), (22577,3,6,587,787), (29778,2,6,1123,307), (63110,5,9,503,587), (75761,4,4,659,223)]),
  (158309, [(3913,1,3,227,139), (6911,4,5,883,151), (65074,2,2,107,223)]),
  (158447, [(3137,3,1,947,283), (12217,3,1,107,127), (18949,2,1,283,131), (47705,6,3,883,151), (59858,5,13,643,107), (69359,6,1,127,283)]),
  (158677, [(24811,1,10,571,359), (25414,1,12,151,911), (46827,15,10,443,127), (56164,12,1,127,487), (65791,7,3,659,191), (67195,2,2,107,1031)]),
  (158723, [(7837,1,4,127,431), (9073,1,4,683,199), (14100,8,5,151,179), (21820,6,2,151,491), (28977,3,5,107,211), (31035,4,8,211,271), (33013,7,1,1187,1163), (36077,1,3,223,587), (40882,6,2,191,547), (40984,1,4,127,139), (41973,8,1,383,223), (50396,1,12,239,151), (53100,3,1,359,211), (59267,3,3,491,211), (66750,3,15,859,463), (73573,2,1,139,163), (74223,4,16,607,43)]),
  (158861, [(54550,3,5,503,467), (66253,1,1,151,499)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part864_ok : Checked (Cleared 8 23 checks part864) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part876 : List Entry := [
  (158953, [(30120,7,1,991,607)]),
  (158999, [
   [(14,4,11,139,131), (1319,9,3,139,439), (1981,20,2,947,199), (2055,4,7,167,311), (2394,3,11,131,307), (2537,11,2,443,151), (2590,3,2,1187,379), (3215,2,8,263,307), (3554,1,16,239,103), (4223,3,5,719,307), (4671,2,6,179,151), (5095,7,4,127,443), (6606,7,2,1171,179), (6791,1,8,491,347), (6834,4,7,367,131), (7116,1,7,839,983), (7147,3,1,127,839), (8290,3,1,127,251), (8858,1,5,443,619), (8930,7,6,499,431), (9048,4,5,179,151), (9426,4,10,647,271), (10207,14,1,131,1031), (11515,14,14,863,107), (12105,11,11,379,1063)],
   [(12946,1,2,131,311), (13105,2,15,487,379), (13131,2,6,163,199), (13591,17,11,1031,127), (14147,1,5,199,719), (14285,18,1,131,151), (15188,4,2,271,863), (15907,3,10,263,107), (16082,12,3,647,283), (16168,3,14,631,547), (16497,9,5,571,179), (16589,7,17,239,107), (17726,8,9,251,127), (19409,1,12,127,139), (19479,6,4,331,467), (19670,9,6,227,739), (20140,2,13,163,139), (20583,1,7,107,251), (21084,2,2,563,1031), (21533,6,1,547,151), (21706,2,19,127,271), (22886,11,7,251,419), (22959,5,13,563,151), (23220,5,5,379,127), (23518,10,10,251,271)],
   [(25098,6,2,107,131), (25915,1,9,131,151), (25994,3,9,311,419), (26558,2,6,571,827), (26866,2,4,463,127), (27848,3,10,127,491), (27873,2,17,523,47), (28740,8,9,367,811), (28783,6,5,127,307), (28992,12,12,1103,827), (29978,6,12,467,307), (30172,4,1,487,787), (30229,1,7,859,271), (31873,5,3,151,107), (31978,3,11,647,131), (32991,1,3,947,479), (33070,6,1,263,163), (33210,8,6,1123,151), (34787,2,1,127,479), (35252,4,1,211,739), (35355,7,1,419,1087), (35398,3,1,659,251), (35525,2,3,271,127), (35790,4,4,131,347), (36498,12,2,883,263)],
   [(36824,2,3,199,151), (38284,6,5,307,199), (38872,1,1,487,491), (38888,10,5,887,163), (40090,5,4,107,1087), (40535,19,1,43,127), (41072,2,4,227,179), (41357,20,3,43,139), (41430,7,4,139,179), (41713,3,1,743,167), (43186,6,1,199,691), (44109,6,6,211,619), (44177,9,7,179,251), (44935,1,4,463,599), (45207,5,7,263,307), (45263,8,12,271,139), (45503,7,10,163,139), (45546,1,1,563,191), (45881,9,5,311,499), (46793,9,2,383,107), (47383,9,4,463,419), (48060,9,3,127,983), (48151,5,6,131,431), (48194,11,3,131,607), (48805,3,8,107,383)],
   [(49491,3,4,571,131), (49708,6,2,107,863), (50319,3,16,163,67), (50396,5,9,439,251), (51277,7,4,419,139), (51340,6,6,239,283), (52236,18,2,47,139), (52476,9,2,463,239), (53463,19,8,443,311), (53869,5,10,127,443), (54115,7,3,211,523), (55363,4,3,647,919), (55553,1,2,211,311), (55902,5,1,311,127), (57340,2,2,311,383), (57384,8,10,251,179), (57666,2,11,983,911), (58183,7,9,107,563), (59147,17,3,251,127), (59447,3,2,163,127), (59687,1,13,139,179), (60178,1,2,179,463), (61103,14,5,887,131), (61265,2,6,1151,947), (61920,3,1,139,167)],
   [(62178,1,16,191,67), (63048,3,1,859,479), (63269,3,12,1031,127), (63640,2,6,1063,307), (63772,2,3,227,359), (64361,3,14,347,199), (65793,5,10,199,467), (66014,7,7,463,251), (67562,5,6,263,251), (67709,1,4,263,251), (67777,1,1,443,251), (68714,2,8,163,479), (70550,4,7,199,383), (71046,6,2,199,179), (71531,1,4,587,347), (71652,4,3,719,983), (72937,4,2,1019,563), (73219,9,16,283,107), (73430,16,8,67,1103), (73552,4,2,151,179), (73834,14,2,643,719), (73860,6,5,211,907), (74639,6,4,107,547), (74664,19,2,0,211), (74892,14,15,467,151)]].flatten),
  (159091, [(3705,6,3,311,107), (45028,2,4,883,131), (59304,5,4,919,167), (65896,2,1,271,211)]),
  (159781, [(41175,3,1,439,487), (42759,1,3,443,1163), (42875,3,7,647,139)]),
  (159827, [(2979,1,3,127,1103), (23834,4,1,419,107), (30471,3,2,139,463), (38055,1,2,331,263), (61773,2,3,367,311)]),
  (160057, [(1884,2,1,211,139), (7022,3,2,127,823), (23359,8,11,251,139), (42579,7,14,127,379), (43873,2,9,211,379), (61542,1,14,167,967)]),
  (160103, [(7552,5,5,359,139), (12870,13,1,691,1123), (21728,2,2,827,487), (23889,3,14,239,887), (29244,1,1,151,607), (39026,2,9,131,439), (52648,1,4,859,239)]),
  (160241, [(25662,12,5,467,251), (30224,13,2,491,139), (46804,6,4,223,139), (58093,2,4,199,283), (65971,16,9,379,1103)]),
  (160333, [(5504,3,22,239,491), (25151,2,5,227,131), (45662,5,1,419,463), (64719,1,12,131,107), (68366,3,14,199,227), (74463,4,6,991,179)]),
  (160471, [(6313,1,6,151,439), (13021,9,1,619,823), (17845,2,9,599,179), (20806,19,1,47,179), (37978,2,1,463,367), (65847,1,2,107,271), (70291,1,4,491,631), (75032,10,4,191,827)]),
  (160609, [(50967,15,11,1031,239), (52910,4,1,271,523), (58930,2,4,107,1123)]),
  (160793, [(16354,5,7,163,139), (53344,2,8,107,523), (57950,5,2,283,127)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part876_ok : Checked (Cleared 8 23 checks part876) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part888 : List Entry := [
  (160931, [(7046,1,1,199,1063), (19265,1,2,167,263), (26073,4,6,491,251), (33565,3,17,211,223), (36841,7,5,127,227)]),
  (161023, [(7116,5,7,191,223), (12333,4,6,191,347), (55349,3,5,1019,499), (75959,5,1,947,163)]),
  (161207, [(9431,1,4,211,107), (14448,0,0,0,0), (16349,1,7,599,107), (17795,16,10,47,499), (24013,6,1,151,839), (24069,10,7,107,131), (26974,1,2,419,139), (27913,4,2,191,127), (41144,3,2,859,1171), (49614,2,7,439,131), (55606,8,3,491,223), (60555,6,2,139,467), (63784,10,5,239,107), (76051,1,4,751,479)]),
  (161299, [(8520,3,7,1019,227), (28493,2,2,107,1187), (32631,9,2,619,643), (40834,8,16,179,367)]),
  (161437, [(2332,2,4,263,251), (54662,2,3,463,911), (67940,4,14,191,211), (69730,3,2,359,263)]),
  (161621, [(15666,14,9,167,1051), (38848,1,15,271,739), (49814,16,4,47,227), (58417,2,2,223,811)]),
  (161851, [
   [(515,4,17,283,307), (1603,8,7,163,107), (1761,1,4,463,751), (2229,1,6,163,683), (2590,1,2,1123,911), (2842,17,10,43,331), (3599,19,10,199,599), (3837,9,2,239,139), (4257,16,1,71,331), (4441,5,6,311,167), (4686,16,6,47,131), (5288,14,3,223,163), (5729,2,2,179,383), (5804,4,5,331,127), (6672,3,2,379,251), (7016,7,3,239,743), (7354,1,9,151,991), (7468,6,4,719,419), (8045,16,1,383,503), (8341,8,5,131,179), (9173,3,4,331,307), (9539,9,13,223,167), (9682,8,1,271,239), (13428,3,2,631,139), (14092,12,4,691,151)],
   [(14243,10,4,127,151), (14343,4,5,359,199), (15656,3,7,347,607), (16032,3,6,547,199), (16734,4,2,727,163), (16868,2,6,383,107), (17110,5,3,251,1051), (18402,3,7,499,107), (18604,5,1,163,107), (19575,1,10,331,263), (19770,8,13,107,1151), (19787,12,5,239,251), (19811,6,1,131,751), (19905,10,6,179,139), (20022,8,9,163,463), (20136,2,4,151,367), (20468,3,3,127,107), (21017,1,2,479,587), (21242,3,7,179,359), (21813,10,11,191,131), (22339,4,1,983,191), (23310,1,4,191,719), (23364,2,10,163,331), (23705,2,16,811,331), (23834,1,6,1151,163)],
   [(24885,1,9,643,127), (25084,12,9,163,107), (27005,1,1,163,599), (27562,3,1,787,883), (30730,4,2,907,367), (30859,13,1,971,307), (31523,1,3,191,383), (32410,8,2,163,1063), (32673,6,17,107,359), (33183,16,26,79,83), (33533,6,6,179,1087), (33679,3,1,607,743), (34568,2,3,107,251), (34572,5,3,479,919), (34904,1,2,911,179), (34923,5,8,1151,263), (35678,2,5,223,311), (36027,14,2,379,571), (36378,17,3,127,487), (37288,3,1,283,199), (37382,1,5,443,347), (38234,8,5,743,179), (38282,5,2,547,347), (39903,7,17,199,607), (40378,6,4,131,739)],
   [(40685,4,8,139,107), (41335,13,4,359,691), (41553,7,6,983,223), (42042,1,1,463,863), (42362,1,1,131,571), (42558,6,1,743,347), (42859,2,3,967,811), (43035,1,2,223,139), (43301,6,3,743,131), (44197,10,1,251,619), (44558,3,9,167,107), (46409,5,2,523,191), (46688,17,1,67,379), (48621,1,8,139,863), (48809,17,1,43,467), (49536,3,1,839,439), (50016,7,13,139,199), (50085,1,2,271,431), (50451,4,2,1103,127), (50783,1,1,751,1103), (50790,2,1,139,239), (51169,1,3,271,1123), (51255,6,5,127,379), (51335,4,9,1087,167), (51395,22,8,47,131)],
   [(51585,1,3,283,239), (53555,3,3,163,283), (53932,4,13,839,163), (54448,2,2,971,463), (55208,3,12,523,127), (55584,7,5,359,419), (56922,2,7,191,107), (57147,1,13,211,379), (57154,1,2,823,367), (57785,4,1,683,199), (58050,5,9,163,199), (58401,7,8,239,139), (58562,3,12,1051,199), (59212,4,19,191,47), (59911,10,22,311,251), (59927,2,5,107,263), (60027,1,10,167,151), (60279,6,22,107,43), (60403,10,8,967,167), (60591,9,1,547,211), (61189,7,1,991,139), (61736,5,8,419,947), (61819,5,4,967,251), (62612,1,2,647,151), (62792,5,1,251,1091)],
   [(62916,5,1,131,1103), (63002,2,7,911,607), (63596,3,1,167,283), (63897,7,2,631,379), (65350,14,11,167,599), (65532,1,9,271,383), (65748,14,4,499,107), (65886,11,7,223,131), (66359,3,3,443,139), (66952,5,10,311,983), (67420,9,4,307,131), (68446,11,9,131,127), (68611,1,2,911,139), (69441,3,7,167,107), (69696,1,16,983,163), (71846,11,6,1031,547), (72924,4,2,107,271), (74099,1,12,523,211), (74641,8,1,743,179), (75238,10,8,991,727), (76702,1,10,563,743)]].flatten),
  (161897, [(9981,5,6,419,163), (10857,6,1,379,131), (14280,1,6,107,1063), (32899,2,8,607,839), (50657,4,11,1171,311)]),
  (161989, [(20724,5,3,199,163), (21323,1,3,107,167), (43713,4,4,263,139), (48830,1,3,739,1051)]),
  (162311, []),
  (162403, [(54978,1,8,151,263)]),
  (162587, [(26930,2,18,167,211), (44957,9,7,523,263), (60664,1,4,383,751), (68343,8,13,179,239)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part888_ok : Checked (Cleared 8 23 checks part888) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part900 : List Entry := [
  (162817, [(1064,4,8,107,131), (2526,8,2,367,811), (3020,5,1,127,107), (4181,3,3,1063,107), (39656,4,13,419,311), (46494,1,1,1039,503)]),
  (163231, [(27475,13,2,163,227), (35240,11,8,359,199), (41231,1,16,107,43), (41644,3,4,487,523), (43565,2,12,211,547), (54029,2,1,251,211), (61183,13,8,1031,619), (64066,6,6,139,127), (69509,3,1,167,311), (74797,3,3,599,307), (75100,5,4,139,691), (76454,3,3,311,743)]),
  (163369, [(38382,1,2,263,487), (55535,8,8,131,971)]),
  (163507, [(37063,2,2,199,107), (51022,2,10,151,359), (54191,20,4,563,307), (57789,4,6,139,1087), (60332,20,4,43,443), (75876,1,2,491,683)]),
  (163783, [(10820,3,5,431,347), (21273,2,7,691,827), (31320,4,2,467,419), (32310,2,4,463,107), (38855,11,15,283,1063), (55869,2,17,191,883), (55877,1,1,239,367)]),
  (163921, [(57938,10,9,311,383), (70455,5,3,367,271)]),
  (164473, [(27904,1,7,127,331), (60776,14,2,127,211), (70836,3,7,523,479), (72803,1,2,463,211)]),
  (164519, [(8722,5,7,463,167), (13466,5,2,191,1051), (13936,2,2,571,199), (15695,1,1,151,139), (24436,10,3,199,131), (58694,2,6,439,563), (72897,3,1,131,223), (74956,4,21,331,0)]),
  (164657, [(6740,5,3,491,191), (14115,2,2,367,223), (20027,5,3,383,491), (27119,18,8,43,151), (73843,4,15,647,251)]),
  (164887, [(18905,1,1,223,211), (46551,1,1,599,383), (56788,11,2,1091,383), (74740,3,2,419,127)]),
  (165071, [(30315,1,15,659,179), (42743,1,3,191,179), (44120,8,5,127,571), (76327,16,7,67,199)]),
  (165163, [(3134,3,1,563,503), (8933,20,5,251,359), (11564,5,8,563,1103), (13287,0,0,0,0), (14207,3,1,379,199), (16170,12,5,307,439), (18368,2,3,139,107), (25412,19,2,79,107), (27116,6,1,1051,131), (30042,7,3,127,223), (32047,2,8,107,1163), (32521,4,2,131,127), (36769,7,6,587,911), (40717,1,4,199,139), (48509,5,12,739,263), (48656,3,4,239,419), (51042,3,2,739,211), (58517,2,3,599,191), (59916,2,3,823,151), (63394,1,4,359,947), (72430,9,2,227,563)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part900_ok : Checked (Cleared 8 23 checks part900) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part912 : List Entry := [
  (165301, [(3337,1,12,347,251), (19432,17,4,163,859), (46877,1,7,199,1019), (46982,8,3,127,251)]),
  (165439, [(11475,4,3,167,127), (29886,2,9,263,311), (59297,3,6,647,251), (76899,12,1,1187,659)]),
  (165761, [(6548,5,1,131,863), (19410,21,12,43,167), (40647,3,1,619,107), (55233,5,8,419,127)]),
  (165853, [(13904,7,4,179,127), (30874,15,5,311,1091), (40812,2,12,787,811), (45767,21,11,43,487)]),
  (165899, [(9388,6,1,179,239), (23349,1,2,331,107), (42949,1,14,1019,907), (46222,12,2,179,619), (53535,4,1,1039,491)]),
  (166037, [(11927,1,8,251,907), (63314,14,4,223,647), (66195,2,1,139,383), (72812,8,1,643,887)]),
  (166267, [(39530,9,8,991,911)]),
  (166451, [(45757,8,1,751,311), (53151,1,1,599,383), (59464,3,3,683,383), (66073,9,17,443,59), (72311,1,2,127,431)]),
  (166589, [(18249,3,2,179,491), (23054,16,2,283,379), (58007,4,1,383,139), (74978,2,9,1051,1031)]),
  (166681, [(179,5,6,127,151), (21851,3,15,107,379), (27034,8,2,991,659), (50098,1,2,179,1163)]),
  (166819, [(12126,1,1,167,127), (13483,1,1,283,347), (20210,13,2,211,1187), (69864,4,2,491,271)]),
  (167509, [(5762,1,11,379,127), (11556,3,10,463,139), (53619,5,10,271,163), (60519,7,17,1031,43), (60546,1,3,263,311), (71090,6,3,139,167)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part912_ok : Checked (Cleared 8 23 checks part912) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part924 : List Entry := [
  (167831, [(10480,1,4,223,727), (22774,1,7,107,191), (71377,5,6,503,127)]),
  (168061, [(49918,2,13,239,751), (66552,2,3,787,191)]),
  (168107, [(34964,7,9,439,467), (75402,1,8,131,191)]),
  (168199, [(14147,4,6,571,919), (16110,1,15,491,419), (24293,5,4,127,359), (48161,25,2,47,191), (50619,1,3,131,587), (57433,1,7,191,1123), (58170,7,2,227,823)]),
  (168383, [(1448,13,3,463,487), (3985,7,5,683,151), (13783,1,7,367,379), (16724,2,12,223,199), (33661,4,5,479,179)]),
  (168613, [(57237,13,3,887,811), (64195,1,9,107,127), (67517,2,1,263,643)]),
  (168659, [(3096,1,8,839,107)]),
  (169027, [(35107,1,3,107,223), (39662,2,3,199,751), (62892,3,3,131,307), (72921,8,13,523,311)]),
  (169073, [(3333,10,6,383,307), (5870,1,2,499,163), (20619,2,1,467,739), (24686,1,2,359,283), (28258,4,3,239,211), (41846,14,5,107,431), (48269,13,2,151,167), (56038,2,9,239,991)]),
  (169487, [(8686,2,8,163,127), (33099,3,10,863,1103), (37701,1,3,151,199), (75296,3,2,911,271)]),
  (170039, [(7189,3,6,367,563), (25616,1,1,283,227), (32771,2,2,263,151), (35460,8,4,131,227), (76254,3,4,167,751)]),
  (170407, [
   [(817,8,8,383,359), (1091,17,22,43,83), (1846,2,3,251,139), (2133,4,3,107,227), (2767,6,1,547,227), (4778,14,6,127,487), (4906,4,18,131,43), (5031,2,1,347,1063), (5034,6,10,491,607), (5183,2,10,383,271), (5590,4,2,367,271), (6110,3,6,499,599), (6321,4,3,307,163), (6962,6,4,383,107), (7594,14,1,199,991), (7917,1,16,727,439), (8570,1,7,739,467), (8585,11,1,811,491), (8595,3,7,491,139), (8881,13,4,743,151), (8917,9,5,563,311), (9400,2,2,911,163), (10452,10,11,647,127), (12272,9,12,331,151), (12475,9,4,367,619)],
   [(13614,1,2,283,167), (13659,3,11,131,683), (13972,3,19,107,43), (14228,2,1,503,347), (14474,5,7,227,503), (16056,2,7,683,379), (16421,5,7,151,787), (16774,6,3,571,151), (17110,1,9,487,139), (17466,14,3,211,347), (17590,4,8,683,131), (19181,4,1,643,107), (19646,1,4,599,263), (20356,12,2,647,263), (20592,2,1,151,499), (20703,2,1,563,211), (21513,1,1,251,263), (21755,6,11,1087,127), (25280,12,1,1039,107), (25471,1,2,443,167), (26320,3,18,547,43), (26385,5,7,1039,127), (26590,3,2,179,991), (26913,6,2,163,443), (27007,0,0,0,0)],
   [(27924,3,15,1171,211), (28986,3,3,127,563), (29283,4,2,499,619), (29610,3,14,719,607), (30320,4,21,131,283), (30461,2,1,191,227), (30573,17,11,103,131), (30975,2,1,167,139), (31615,2,5,151,823), (31633,9,5,127,163), (32233,5,1,223,971), (33368,10,1,811,587), (33513,17,6,43,127), (33586,7,11,523,131), (33740,14,13,131,283), (35313,3,26,311,59), (35642,1,2,163,127), (35644,1,8,383,127), (36167,6,7,271,223), (36490,23,1,47,631), (36965,8,3,107,163), (37277,7,7,199,1031), (38715,3,5,379,359), (39157,7,3,263,307), (39952,15,1,151,503)],
   [(40577,16,1,283,743), (41449,2,2,211,227), (43005,1,4,907,163), (43187,15,5,739,1019), (43575,2,6,163,491), (44092,2,5,887,227), (44415,1,16,167,827), (45067,4,1,311,683), (45262,5,6,151,379), (45537,3,1,107,839), (45608,1,6,887,419), (47358,4,2,251,151), (47899,4,5,443,439), (48188,9,7,167,431), (49207,3,6,167,727), (49274,6,5,179,331), (50541,12,5,823,163), (50725,11,1,347,439), (50950,3,12,283,827), (50993,2,3,751,167), (52078,5,3,283,311), (52154,2,3,743,107), (52230,4,1,1187,907), (52757,1,6,163,331), (54739,3,1,107,491)],
   [(55313,6,2,211,571), (56100,5,7,1171,571), (56376,6,1,311,331), (56659,9,1,787,383), (56864,6,1,463,199), (59808,3,4,719,131), (59988,5,5,179,139), (60248,2,4,1039,107), (60562,2,5,499,211), (60928,1,2,431,131), (61688,1,5,383,283), (65001,13,1,167,563), (65578,4,1,811,179), (66946,18,4,0,211), (67009,1,5,587,107), (67192,3,1,163,523), (69570,4,3,191,383), (70216,10,3,439,443), (71160,1,1,599,151), (71567,2,3,491,271), (73702,5,6,307,463), (74565,2,1,107,131), (74824,6,6,107,379), (75824,1,11,683,907), (75934,10,3,151,863)]].flatten)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part924_ok : Checked (Cleared 8 23 checks part924) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part936 : List Entry := [
  (170453, [(38151,24,6,43,479), (46968,4,6,491,683)]),
  (170591, [(40604,16,17,383,431), (40839,2,2,271,211), (62045,12,3,367,359)]),
  (170959, [(28987,2,15,199,179), (35050,13,4,547,647), (45677,10,5,199,607), (73461,7,7,163,787)]),
  (171373, [(16360,1,1,167,131), (30214,1,1,263,139), (68522,2,7,151,359)]),
  (171511, [(9747,3,6,307,167), (21863,14,1,271,647), (28253,3,1,659,191), (32995,1,4,263,691), (58381,9,1,971,107), (74134,16,1,0,131)]),
  (171557, [(22244,6,3,1091,199), (28939,2,2,859,151), (35207,1,4,139,691), (45377,2,5,131,463), (47307,4,5,107,499), (58831,11,7,151,139), (67881,6,10,199,631), (70044,4,18,227,43)]),
  (171971, [(30162,8,4,419,503), (53869,2,1,167,691), (61060,6,8,379,271)]),
  (172063, [(39067,5,2,683,659), (66268,18,5,0,967), (71281,2,12,131,211)]),
  (172201, [(12515,1,5,647,311), (40252,8,1,439,107), (48502,4,6,139,463), (54070,2,21,151,367), (64840,6,15,443,263), (72885,3,3,251,191)]),
  (172247, [(16631,10,2,263,283), (48240,4,7,827,223), (48768,7,2,239,431), (66147,3,1,167,139)]),
  (172339, [(9898,2,7,547,131), (27649,5,7,227,439), (27678,2,17,211,43), (34816,3,1,139,983), (36327,4,13,571,983), (41169,2,5,739,971), (46268,3,1,1039,487), (58481,1,12,179,743), (61792,1,7,151,571), (68487,1,5,359,151), (72748,3,12,383,367), (73615,1,6,263,311)]),
  (172477, [(2176,3,4,127,607), (23263,3,3,331,347), (55539,5,9,1063,647)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part936_ok : Checked (Cleared 8 23 checks part936) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part948 : List Entry := [
  (172661, [(8452,21,5,79,239), (24222,4,1,283,431), (39149,1,6,139,239), (51576,3,5,359,163), (55155,8,4,167,599), (67475,2,7,163,131)]),
  (172891, [(23134,4,1,643,487), (63496,4,5,431,503)]),
  (173029, [(16161,5,9,587,227)]),
  (173167, [(6235,5,1,1151,907), (8598,3,8,179,631), (19270,7,3,619,223), (69684,5,2,491,607)]),
  (173351, [(969,1,5,167,163), (7854,4,2,283,151), (16325,1,1,503,463), (23048,12,1,911,1051), (24998,3,2,587,163), (39449,4,7,199,443), (56687,5,15,1151,419), (64236,2,3,239,211), (71210,6,6,691,1019), (72241,1,5,179,379), (75903,1,3,1063,431)]),
  (173443, [(15093,2,4,139,163), (18371,1,1,139,883), (21481,4,4,347,191), (58607,5,9,139,1187), (72301,1,1,227,127)]),
  (173581, [(6403,2,3,179,283), (9643,4,12,263,179), (42273,3,3,283,379)]),
  (173627, [(4326,3,2,347,211), (8538,7,3,419,127), (29223,2,5,211,223), (59726,1,1,199,367), (59925,1,1,199,211)]),
  (173857, [(5205,4,7,151,271), (5283,2,17,607,167), (21890,6,2,307,191), (36380,1,1,163,263)]),
  (173903, [(5299,12,3,307,139), (14997,1,1,271,127), (23037,2,7,883,211), (54750,6,2,491,383), (64242,17,5,103,331), (67649,9,2,1031,139)]),
  (174179, [(14104,11,5,151,127), (23718,5,3,179,523), (25615,10,5,827,107), (38747,19,15,71,787), (49675,1,4,179,827), (51696,7,4,191,947)]),
  (174271, [(22968,4,6,367,859), (64291,1,4,167,151)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part948_ok : Checked (Cleared 8 23 checks part948) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part960 : List Entry := [
  (174409, [(375,6,5,263,379), (4559,4,4,131,271), (33512,2,6,239,151), (43388,1,4,131,199), (46946,18,4,523,151)]),
  (174547, [(50056,2,3,283,647), (56197,1,1,179,1087)]),
  (174593, [(16906,1,5,163,1063), (43089,1,8,691,139)]),
  (174731, [(13802,9,2,263,491), (16685,0,0,0,0), (16774,8,4,199,283), (18317,1,4,151,307), (34409,4,4,787,163), (35744,3,2,283,947), (38271,3,1,787,191), (46355,7,1,827,907), (59128,4,1,151,271), (65406,2,2,151,127), (72302,15,5,1051,887), (76822,0,0,0,0)]),
  (174869, [(31097,1,12,263,547), (37787,4,1,307,151), (64156,4,14,431,607)]),
  (174961, [(7611,11,6,179,367), (21949,3,8,499,239), (37197,1,5,619,379), (45449,3,6,179,463)]),
  (175099, [(19529,0,0,0,0), (38076,1,9,151,263), (39141,16,7,311,683), (40959,1,10,107,947)]),
  (175283, [(14432,5,16,571,367), (38710,1,18,1031,43), (53833,7,3,163,151), (67113,1,3,211,263)]),
  (175697, [(20784,5,9,907,167), (35003,4,7,151,179), (54353,2,3,211,719), (71863,6,8,167,131)]),
  (175789, [(878,4,19,431,163), (31229,11,1,199,211)]),
  (175927, [(13750,4,2,211,127), (31959,2,3,911,107), (65817,6,5,127,787)]),
  (176203, [(9497,7,12,911,619), (10458,2,5,883,283), (11258,3,6,263,107), (14626,1,1,439,127), (31807,1,11,311,463), (34314,4,6,131,463), (35768,9,18,151,43), (57865,0,0,0,0), (66035,0,0,0,0), (70358,2,3,199,191), (70563,7,5,199,131), (70786,3,6,139,827)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part960_ok : Checked (Cleared 8 23 checks part960) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part972 : List Entry := [
  (176387, [(4128,11,10,151,223), (4772,3,5,743,307), (16985,1,7,331,503), (26624,8,8,191,383), (26919,10,8,151,263), (28333,2,3,167,283), (34530,4,8,191,131), (53674,2,3,331,1123)]),
  (176479, [(454,2,7,107,211), (13802,4,1,487,167), (20419,4,5,359,691), (33397,4,1,107,587), (34331,7,4,179,347), (40449,3,4,283,1063), (52802,16,4,659,499), (59192,9,1,239,131), (72449,5,5,191,727), (72688,5,6,787,151)]),
  (176663, [(29309,6,2,139,907), (36762,1,4,439,467), (68380,7,2,107,131)]),
  (176801, [(49060,3,7,563,431), (63828,1,18,811,1019), (68499,6,3,991,967)]),
  (176893, [(10277,1,1,331,283), (53186,3,1,331,107), (76145,3,6,271,131)]),
  (177031, [(2633,8,2,859,463), (15613,1,3,571,199), (18509,3,4,127,947), (21046,4,1,211,983), (26572,10,2,499,523), (31088,10,2,379,191), (38684,5,4,163,139), (38729,8,2,971,107), (41612,1,1,307,251), (42485,2,3,331,1063), (42620,1,1,283,431), (52631,1,2,431,379), (61793,3,3,431,571), (62754,1,9,827,139), (72988,4,2,223,311), (73273,7,1,599,359), (73602,5,3,563,131), (75208,2,9,827,107)]),
  (177077, [(5839,1,3,239,443), (8064,4,5,139,691), (32897,6,15,643,211), (39222,7,2,107,307), (65777,3,9,683,139), (69355,16,14,0,347)]),
  (177169, [(14299,1,1,563,139), (35931,12,1,359,223), (36275,8,6,251,383)]),
  (177491, [(10363,1,7,331,131), (34216,1,3,167,379), (35219,16,10,127,227), (39686,14,1,131,151), (49858,2,5,659,139), (76433,1,1,151,367)]),
  (177629, [(27326,17,8,43,139), (47925,7,17,107,67)]),
  (177721, [(103,4,5,179,887), (15007,4,6,163,599), (33881,4,5,659,443), (36848,8,2,239,347), (51362,10,1,643,131), (60114,18,1,0,151), (64902,15,2,227,331)]),
  (177767, [(6941,4,1,127,107), (15653,5,3,223,107), (31176,7,4,1123,631), (37837,3,4,199,463), (42496,1,8,127,163), (46342,1,6,163,127), (63959,1,10,127,139), (64815,1,2,607,331)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part972_ok : Checked (Cleared 8 23 checks part972) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part984 : List Entry := [
  (178043, []),
  (178319, [(28595,17,8,139,179), (51296,5,7,967,179), (64625,4,2,191,719), (72122,1,9,827,139)]),
  (178411, [(47269,12,19,211,107)]),
  (178457, [(20003,1,5,431,191)]),
  (178963, [
   [(1598,1,15,331,367), (2365,3,2,107,751), (2746,1,2,239,919), (3610,4,5,439,107), (4138,1,3,311,191), (4721,12,2,211,151), (5289,2,2,523,863), (5309,9,2,127,443), (5613,8,2,271,463), (5783,5,10,271,227), (6242,5,4,647,727), (6633,1,11,127,547), (6729,11,10,367,271), (7118,5,4,971,199), (7575,5,9,127,463), (7761,14,4,1039,227), (7847,1,3,619,311), (8493,3,6,227,211), (9494,10,5,331,167), (9550,2,1,859,283), (9596,6,6,571,443), (9782,1,6,503,659), (9797,2,2,347,271), (9870,1,7,359,263), (10019,1,3,431,727)],
   [(10578,1,1,523,863), (10684,3,5,487,659), (11603,3,3,479,887), (11662,2,13,419,431), (11805,4,8,107,1171), (12047,7,2,151,199), (12261,1,4,1019,523), (12904,1,5,991,139), (13031,8,7,227,307), (13119,1,1,199,907), (13932,14,2,227,151), (14196,10,4,743,107), (15201,3,3,491,1151), (15931,2,2,499,223), (17003,2,2,263,499), (17264,4,2,1091,107), (17739,11,8,367,191), (18054,8,3,443,223), (18180,11,2,199,743), (18338,12,7,467,1163), (18610,4,4,167,863), (18639,1,2,431,563), (19473,16,4,271,863), (19644,2,10,839,127), (19819,7,12,223,107)],
   [(19832,3,2,311,107), (20131,1,13,139,283), (20425,3,2,139,151), (21109,14,1,331,199), (22511,10,7,131,983), (22539,1,1,191,263), (22769,4,3,347,971), (23198,20,9,127,283), (23306,6,5,1051,311), (23494,1,7,191,983), (23931,2,12,107,199), (24331,3,4,571,139), (24532,4,4,859,1163), (25850,6,12,139,419), (25952,1,4,883,1171), (26553,2,6,1171,139), (27258,1,3,811,883), (27769,1,8,991,167), (27825,4,1,683,359), (29694,4,7,227,947), (31584,4,2,131,167), (31986,10,3,443,479), (32015,2,6,283,619), (32250,1,6,659,283), (32327,3,4,379,1103)],
   [(32874,3,2,727,467), (33520,2,2,179,191), (36980,4,4,167,139), (38137,13,5,167,307), (39754,3,4,131,199), (39865,13,11,283,683), (40722,1,5,1151,311), (40770,1,1,443,331), (40788,2,8,283,263), (41439,9,3,179,839), (41839,2,2,787,179), (43195,6,1,131,107), (43602,10,6,127,151), (44511,2,10,379,607), (44697,2,9,131,211), (45619,1,2,347,107), (45705,1,6,307,263), (46060,10,1,659,131), (46397,4,1,587,331), (46892,1,3,127,367), (47121,4,5,491,631), (47621,4,9,479,163), (47664,4,5,127,443), (47767,9,12,139,131), (47838,4,2,379,359)],
   [(47854,1,10,307,631), (48698,1,5,271,479), (49054,8,5,487,587), (49699,7,4,139,151), (49914,11,3,167,347), (52136,2,6,179,271), (53298,5,6,167,227), (53486,2,10,227,107), (53621,7,3,239,167), (54528,6,5,223,127), (54775,13,1,563,727), (55319,5,1,199,163), (55492,3,1,283,131), (56896,1,5,491,107), (58372,3,7,139,347), (59346,1,4,823,331), (59641,2,1,127,283), (59931,3,3,107,487), (60110,4,3,127,1019), (60286,2,4,131,127), (60867,3,3,263,631), (61053,4,8,223,271), (61726,7,1,151,263), (63717,1,3,1103,659), (64711,5,2,191,359)],
   [(64822,3,6,127,491), (65281,3,1,107,467), (65426,3,8,179,467), (65982,2,8,107,163), (66431,10,12,307,179), (66614,5,14,467,463), (67001,7,3,887,1103), (67016,6,11,223,587), (67189,7,9,263,827), (67686,4,7,691,211), (67768,10,2,811,107), (69366,4,6,727,739), (69468,5,6,271,383), (70069,10,4,167,547), (70306,2,3,431,127), (70473,7,13,307,127), (71025,6,9,139,283), (71143,8,3,227,163), (71568,3,5,1171,131), (72072,11,3,223,1063), (72562,3,5,523,127), (72842,1,2,619,887), (73723,1,13,599,199), (74728,2,1,1063,179), (75429,3,1,631,151)],
   [(75676,5,20,131,719), (76146,2,6,1039,131), (76463,10,2,919,271), (76798,12,1,191,479)]].flatten),
  (179239, [(27031,2,8,443,347), (56185,3,1,163,283), (66555,2,7,659,307), (69302,5,4,463,107), (70296,3,3,131,659)]),
  (179791, [(13937,1,1,107,1163), (28269,16,8,863,307)]),
  (179929, [(256,2,7,367,167), (25200,2,2,359,491), (26694,3,6,227,131), (39294,2,9,587,683), (49914,16,10,1163,127), (51256,6,9,227,211), (55240,2,19,139,47), (68487,5,1,467,691), (68729,1,11,751,379)]),
  (180067, [(27545,5,7,479,271)]),
  (180343, [(33103,15,2,151,131), (72832,2,4,163,107)]),
  (180527, [(648,7,11,659,587), (7537,2,2,563,107), (8292,4,3,131,1171), (9559,4,3,199,307), (11859,12,20,647,199), (16099,1,2,983,887), (22826,11,20,127,43), (34923,5,7,419,919), (35859,1,13,331,191), (38742,1,2,127,599), (45148,2,14,139,127), (47723,4,1,131,211), (51180,1,7,887,127), (57762,5,7,359,827), (61606,1,10,151,719), (69294,2,3,487,587), (72701,10,19,191,307), (75271,2,3,863,1019)]),
  (180619, [(18215,3,1,151,383), (33256,4,8,359,571), (52943,6,3,587,131)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part984_ok : Checked (Cleared 8 23 checks part984) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part996 : List Entry := [
  (180941, [(5203,1,2,331,131), (11074,2,5,499,331), (41687,10,4,107,271), (44570,6,2,587,151), (54180,6,3,547,479)]),
  (181079, [(16711,3,3,911,919), (36049,3,3,227,547), (48850,1,9,719,571), (61664,11,1,223,283)]),
  (181171, [(2303,1,4,443,967), (11333,1,8,163,827), (12874,5,3,127,211), (15558,19,1,211,139), (22467,2,3,211,151), (31622,1,10,107,691), (71313,1,4,307,191)]),
  (181217, [(3953,4,6,823,151), (11116,5,5,167,127), (21810,2,4,607,307), (61395,8,10,139,499)]),
  (181309, [(9226,6,5,523,571), (32454,2,1,971,223), (45872,3,2,263,139), (53417,6,7,1123,263), (56890,3,1,887,563), (59005,5,22,151,43), (74285,4,3,223,491), (76110,5,25,271,0)]),
  (181723, [(24989,8,6,167,563), (42644,4,3,163,131), (46867,6,1,439,1123), (46914,1,1,151,167), (48410,2,6,419,479), (56974,17,1,0,151), (59902,4,12,523,307)]),
  (181861, [(5939,3,4,251,443), (11035,8,1,223,1163), (18480,5,2,131,227), (24913,15,12,1091,751), (46201,2,4,331,751), (65944,2,4,107,311), (76092,5,3,347,191), (76140,13,7,0,283)]),
  (182137, [(23833,5,1,823,127), (25370,10,6,307,239), (44069,4,11,167,643), (52748,1,14,127,743), (52853,8,4,607,127)]),
  (182321, [(5258,5,10,167,571), (28333,2,17,967,43), (50988,6,2,283,139), (57152,5,2,887,991), (59383,5,1,307,127)]),
  (182459, [(14910,4,1,223,227), (53119,3,5,151,179), (63455,4,2,251,331)]),
  (182551, [(11135,5,3,239,991), (20814,12,9,107,431), (38837,4,7,563,419), (39073,8,1,631,907), (76833,13,10,0,751)]),
  (182827, [(19125,4,8,191,631), (54861,2,2,647,251), (56208,6,4,127,463), (62444,7,8,191,151)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part996_ok : Checked (Cleared 8 23 checks part996) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part1008 : List Entry := [
  (182873, [(23792,2,13,167,107), (66906,2,4,131,251), (70750,1,7,431,131)]),
  (183149, [(29746,1,6,251,311), (68734,1,2,647,571)]),
  (183563, [(8041,3,5,367,131), (18639,3,4,659,379), (43542,2,5,223,131), (59448,3,1,443,419), (61590,1,4,307,107), (68499,3,19,223,367)]),
  (183839, [(22089,3,3,487,227)]),
  (184207, [(13588,1,3,983,587), (36555,2,4,883,131), (76053,1,1,271,191)]),
  (184253, [(1531,7,10,139,127), (17110,2,4,127,107)]),
  (184391, [(2422,4,1,719,599), (30028,7,12,107,271), (30334,3,7,571,131), (35211,6,5,107,211), (44749,3,1,163,1087), (48100,4,2,383,727), (62178,3,16,359,479), (71601,3,3,883,283)]),
  (184897, [(7518,4,10,163,479), (20058,3,7,107,127), (60935,9,8,107,1091)]),
  (185219, [(8601,16,10,43,307), (52951,8,18,127,223), (55642,17,4,0,127)]),
  (185357, [(8279,11,2,179,223), (36139,14,5,479,571), (38810,8,2,431,271), (46244,3,4,499,191), (58843,3,12,283,947)]),
  (185587, [(35256,5,1,659,331)]),
  (185863, [(16547,1,2,439,1063), (26411,3,2,647,263), (48373,2,9,563,383), (66129,5,1,139,683)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1008_ok : Checked (Cleared 8 23 checks part1008) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part1020 : List Entry := [
  (186001, [(53953,2,2,727,443), (74820,4,17,227,727)]),
  (186047, []),
  (186139, [(7249,7,4,191,163), (19226,5,1,107,307), (49948,3,9,107,463)]),
  (186323, [(22936,1,4,131,347), (41644,2,1,491,1087), (54243,3,2,487,163), (54937,4,4,223,251), (74851,5,6,383,467)]),
  (186553, [(5444,11,9,367,167), (12460,1,10,167,151), (15693,1,6,163,139), (19884,8,5,283,107), (23693,11,9,359,151), (27537,4,4,127,1091), (51258,1,10,331,463), (74294,4,11,283,463)]),
  (186691, [(40621,1,1,307,811), (50122,7,19,1123,127), (51793,1,7,227,283), (57610,3,1,751,619), (58520,3,1,251,599), (69710,7,1,743,863), (73011,3,13,659,127)]),
  (186829, [(2209,6,3,127,887), (2446,2,6,239,151), (53185,9,1,167,239), (53486,12,5,131,587)]),
  (187151, [(3983,6,6,251,547), (6866,1,2,263,167), (6999,12,11,907,179), (26491,6,1,167,311), (41595,1,3,151,283), (63151,1,9,227,139), (64172,7,9,503,367), (69603,4,19,251,227), (75780,1,12,167,683)]),
  (187381, [(1905,1,2,199,479), (16684,2,5,139,239), (24212,1,9,211,263), (52310,7,1,331,127), (64961,13,5,523,131)]),
  (187519, [
   [(576,5,16,839,167), (1375,15,15,199,739), (1591,1,9,811,863), (1923,7,8,199,251), (2224,9,4,479,311), (2340,3,4,647,251), (2382,4,4,307,163), (2950,9,16,127,547), (2987,3,1,647,311), (4194,1,4,251,191), (4234,1,13,191,251), (4360,2,2,431,211), (4584,1,10,107,127), (6352,8,7,311,239), (6410,5,2,719,127), (7212,3,1,131,167), (7290,1,3,191,907), (7546,7,1,331,167), (7718,10,1,131,151), (7885,2,5,283,223), (7932,13,3,151,887), (8213,4,5,163,199), (9003,2,5,571,151), (9139,8,2,883,619), (9656,13,4,563,131)],
   [(10297,9,10,163,647), (10762,8,1,199,311), (12454,10,8,359,379), (12591,1,1,211,179), (12738,18,5,107,139), (12749,5,2,331,907), (13399,9,1,359,571), (13995,5,1,131,211), (15437,3,1,971,131), (16356,5,5,191,463), (16443,3,2,223,127), (16711,12,2,607,271), (16874,8,1,1187,307), (17040,3,1,503,619), (17115,4,1,127,547), (17436,2,9,167,683), (17463,2,4,523,311), (17613,3,12,127,491), (18091,10,11,1151,863), (18177,1,3,191,379), (18388,7,11,383,167), (19353,1,5,359,571), (19588,1,3,239,911), (20236,1,6,271,131), (21397,2,7,439,311)],
   [(21688,3,7,151,139), (22042,2,2,271,163), (22231,3,11,251,443), (23070,2,11,211,523), (23370,4,1,383,1063), (23673,2,4,419,131), (24393,2,6,463,311), (24404,4,4,131,179), (24617,2,2,167,139), (25133,2,8,151,131), (25568,2,16,239,971), (25698,3,5,631,131), (25763,3,5,523,379), (27145,7,4,107,467), (27966,4,5,383,439), (28142,18,3,67,151), (28403,2,3,307,683), (28832,11,6,223,1039), (28964,3,5,199,167), (29606,3,8,911,127), (31585,2,5,163,191), (33474,1,10,107,139), (33861,18,8,71,179), (33866,9,4,523,151), (34942,10,12,227,787)],
   [(35355,2,8,107,151), (35459,2,2,379,139), (36507,2,3,647,199), (36628,8,2,439,823), (36697,5,7,383,827), (36916,10,2,827,607), (37518,2,3,239,271), (37883,2,2,283,827), (38211,2,2,139,347), (38212,1,3,167,311), (38258,1,1,331,463), (38442,5,3,983,331), (38505,5,2,563,163), (38634,4,6,647,523), (38765,3,1,479,683), (39234,1,16,631,43), (39669,2,18,239,47), (39845,1,2,131,167), (40446,6,2,587,127), (40764,2,17,907,619), (40854,3,2,127,151), (41005,2,2,211,151), (41851,3,6,167,131), (42500,9,4,139,251), (43580,1,4,191,107)],
   [(43627,5,9,607,227), (43886,5,5,643,647), (44173,6,17,179,719), (44657,2,4,167,691), (44665,11,7,223,167), (45605,1,3,383,631), (45684,9,10,151,191), (46117,1,8,239,787), (46155,1,3,907,283), (47047,1,10,947,167), (47140,10,1,283,331), (47214,4,6,127,271), (47460,1,1,859,311), (47929,9,4,199,491), (47972,6,8,331,163), (48138,6,13,251,383), (48693,9,2,491,751), (48696,5,2,743,167), (51041,5,1,479,139), (51230,7,9,563,431), (52353,3,5,107,139), (53297,1,4,1051,467), (54039,7,2,587,971), (54203,3,14,911,179), (57079,11,5,367,139)],
   [(58196,7,4,211,127), (58291,5,4,139,163), (58331,11,5,307,563), (59785,15,6,0,919), (59879,6,6,499,227), (60040,12,20,359,59), (60630,14,4,0,499), (61516,1,7,827,311), (61936,1,4,107,311), (62003,4,1,163,307), (63414,1,2,331,251), (64328,2,4,467,563), (64861,5,18,419,47), (65059,2,4,211,139), (66963,6,1,251,911), (67062,1,4,787,331), (67236,1,1,347,599), (68511,9,4,227,107), (69122,13,9,0,131), (70348,6,2,827,139), (70385,4,6,131,139), (70747,0,0,0,0), (70887,12,8,0,431), (71310,7,3,179,163), (71325,11,5,379,331)],
   [(72025,3,12,379,163), (72387,6,7,751,167), (72955,2,5,571,499), (73122,3,1,1103,971), (73722,12,2,0,1051), (75447,12,7,0,383), (75680,1,2,211,991), (75869,2,1,151,163), (75895,9,4,131,163), (76045,8,7,179,487), (76092,5,8,967,131), (76606,3,8,479,607)]].flatten),
  (187703, [(10745,3,12,419,211), (13755,8,2,347,239)]),
  (187841, [(25636,2,8,127,547), (58263,2,5,251,719)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1020_ok : Checked (Cleared 8 23 checks part1020) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part1032 : List Entry := [
  (187933, [(8190,5,1,487,163), (42350,1,1,151,547), (46238,1,1,223,331), (70110,2,2,947,163), (76051,3,3,311,1051)]),
  (188117, [(29504,1,8,1151,419)]),
  (188393, [(3483,1,7,383,127), (12096,5,4,167,127), (70834,1,12,167,127)]),
  (188623, [(11112,3,7,199,127), (20112,12,6,151,167), (24295,3,8,251,827), (24356,8,3,1039,107), (30211,4,5,127,331), (34165,1,2,311,131), (43544,1,2,131,227), (69613,1,4,131,283)]),
  (188807, [(6573,2,17,283,359), (16183,14,4,179,823), (19356,9,3,547,107), (19393,1,6,631,239), (56776,2,1,827,431), (70891,2,2,947,479)]),
  (188899, [(2115,3,7,1151,491), (8111,16,3,67,587), (9006,15,18,859,571), (9994,5,5,331,499), (11165,6,7,863,367), (14146,5,5,463,283), (21009,4,1,227,359), (25221,4,6,239,107), (25851,9,4,491,167), (32738,6,2,127,307), (35690,0,0,0,0), (46551,2,8,887,283), (51766,5,10,647,947), (52951,2,5,107,563), (54584,15,2,0,107), (55482,1,7,307,1103), (56332,2,3,179,859), (57404,2,1,547,347), (59390,8,21,1171,563), (62369,1,1,599,1171), (67847,7,15,463,107), (68359,1,3,599,563), (68923,12,9,0,107), (70922,12,2,0,163), (76752,5,2,131,167)]),
  (189037, [(15303,4,6,191,439), (54068,7,10,751,151)]),
  (189083, [(5224,3,1,311,1103), (30244,5,1,107,223)]),
  (189313, [(2862,1,5,223,131), (8500,12,6,151,127), (51082,3,2,191,271), (53220,6,5,199,311)]),
  (189359, [(11292,1,13,239,587), (34357,19,1,227,239), (72314,3,4,883,139)]),
  (189451, [(14410,13,2,487,439), (22420,2,2,911,271), (33625,3,3,719,743), (67914,3,2,263,499), (70152,9,1,199,151), (76397,5,2,271,499)]),
  (189589, [(30279,10,2,151,179), (51294,4,1,379,991), (71595,1,1,107,227)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1032_ok : Checked (Cleared 8 23 checks part1032) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part1044 : List Entry := [
  (189911, [(20940,2,4,131,211), (24784,5,1,223,883), (36034,1,4,311,283), (42398,7,3,499,107), (57964,11,6,199,1151), (60888,5,6,251,151)]),
  (190049, [(16047,1,1,163,199), (75932,3,11,367,727)]),
  (190187, [(10841,1,19,439,743), (70396,6,10,211,263), (72202,1,2,127,463), (75375,5,1,127,179)]),
  (190279, [(21918,2,1,431,283), (30346,7,5,127,1103), (32138,3,7,167,127), (71964,9,2,631,139)]),
  (190601, [(18118,2,12,227,1063), (34127,4,4,859,419), (49422,1,15,239,127), (62811,8,6,107,1063), (63285,2,4,367,479), (66063,1,3,647,383)]),
  (190693, [(2021,4,5,479,547), (4706,16,2,167,1163), (58291,1,2,811,151), (65843,11,6,463,811)]),
  (190739, [(12352,1,6,107,127), (23615,8,2,419,131), (51847,5,5,151,383), (53734,8,3,131,107), (58703,3,12,631,191), (69901,12,1,0,683)]),
  (190831, [(29219,20,7,43,1103), (36907,10,11,563,1187), (39656,2,9,479,379), (43840,7,4,307,211), (52077,10,2,499,719)]),
  (191153, [(11936,7,1,131,443), (25390,1,1,811,883), (56852,12,4,251,199)]),
  (191291, [(33454,19,8,271,179), (58881,2,3,487,383)]),
  (191567, [(7611,4,11,331,1091), (11094,4,19,127,271), (14147,9,9,479,263), (40425,2,2,487,139), (51456,4,19,167,103)]),
  (192119, [(10553,1,1,283,547), (42347,1,6,1031,599), (46525,2,2,139,659)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1044_ok : Checked (Cleared 8 23 checks part1044) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part1056 : List Entry := [
  (192349, [(4468,15,7,167,331), (6919,1,13,163,239), (17685,2,4,443,743), (21469,8,5,131,107), (22752,11,1,139,619), (36905,1,2,251,571), (51587,2,10,151,367)]),
  (192487, [(13298,12,7,983,467), (17370,1,5,643,239), (23547,6,3,431,263), (67166,11,2,0,223), (76609,2,10,199,271)]),
  (192671, [(46077,4,2,631,167)]),
  (192901, [(16168,14,5,163,691), (56192,13,9,0,503), (68062,11,1,0,263), (76232,9,2,311,347)]),
  (192947, [(5640,1,1,107,431), (19387,4,1,191,251), (41295,4,4,127,887), (54328,5,3,1151,547), (73064,7,3,743,283), (76964,2,1,131,107)]),
  (193223, [
   [(16,14,2,439,619), (771,2,14,167,599), (862,11,14,659,439), (1206,1,4,619,379), (1247,16,8,239,487), (1666,3,1,283,347), (2492,5,2,127,619), (3967,3,6,251,331), (4513,5,11,151,127), (4719,2,7,347,859), (4956,3,8,107,619), (5436,4,12,131,383), (5499,14,8,367,587), (5760,2,8,347,251), (6225,6,14,367,859), (6690,4,1,683,367), (6925,1,5,379,491), (7566,3,3,1019,227), (7880,8,5,367,179), (8574,8,2,191,151), (8626,11,6,199,1087), (8883,2,2,347,127), (9192,7,5,619,127), (10309,4,12,443,167), (10920,2,7,491,127)],
   [(11843,4,3,491,107), (12503,1,16,647,383), (12596,4,3,347,1063), (14164,4,3,127,647), (14448,8,6,127,379), (14946,6,3,127,107), (15463,4,21,199,347), (16372,1,5,223,107), (16716,5,4,127,211), (17362,4,3,631,139), (17501,11,3,743,139), (18027,2,2,107,127), (18493,5,12,263,131), (18593,20,4,311,919), (18660,8,5,223,587), (19692,1,8,967,227), (20005,2,17,223,571), (20650,5,7,107,883), (21103,4,13,139,307), (21639,1,3,179,191), (21741,8,2,139,379), (22163,9,3,719,499), (22446,5,3,739,967), (22729,5,1,179,263), (22737,10,1,107,251)],
   [(23265,4,9,179,199), (23273,9,10,167,107), (23519,11,1,211,199), (23660,4,3,1123,499), (24220,15,14,307,151), (24371,14,9,499,223), (24843,1,9,823,367), (25097,2,3,563,919), (25316,3,8,307,131), (25660,2,6,563,179), (26554,2,2,283,251), (26572,1,14,191,239), (26642,1,16,151,379), (27608,8,9,131,179), (28851,1,2,463,487), (30476,2,3,191,1051), (31417,5,1,223,163), (32101,5,3,1103,983), (32174,6,1,151,859), (32318,1,4,379,127), (34010,4,14,683,191), (34496,1,17,523,163), (35045,9,2,419,107), (35176,4,5,439,547), (35606,10,10,647,131)],
   [(36075,2,7,127,107), (36312,2,3,839,479), (36454,16,1,431,199), (36540,1,12,727,599), (39011,9,2,463,787), (40305,4,3,479,107), (40938,9,3,911,179), (41219,3,6,379,631), (41333,4,1,199,211), (41624,3,3,983,499), (42138,6,1,131,563), (43311,4,3,571,643), (44839,1,8,631,607), (44903,3,4,443,251), (45234,2,1,607,151), (45383,13,13,211,607), (45526,1,4,347,127), (45621,1,8,311,131), (45762,3,3,131,107), (45777,3,5,887,859), (45852,16,1,0,131), (46551,9,9,563,127), (47986,2,2,739,307), (48291,3,14,107,1163), (49003,2,12,191,439)],
   [(49898,3,6,463,467), (50054,4,4,227,211), (51231,5,12,347,283), (51825,1,16,907,251), (53605,10,16,131,47), (53834,6,1,191,127), (55438,4,4,359,367), (55835,13,11,0,107), (56054,2,8,151,419), (56055,12,5,139,127), (56290,3,2,1031,151), (56416,1,9,439,827), (56427,5,9,239,179), (58396,1,6,163,443), (58706,6,2,367,151), (59480,4,1,239,439), (59759,7,4,191,199), (60491,3,10,191,499), (61501,1,3,379,607), (61879,8,1,739,1019), (62511,3,1,283,139), (62812,11,2,587,607), (63701,1,3,139,1163), (65445,12,1,0,683), (65686,4,6,487,1051)],
   [(66253,2,1,139,431), (67378,6,4,1103,283), (67467,8,1,619,131), (67510,1,2,691,419), (67512,1,9,107,467), (68137,8,5,463,347), (68407,3,9,107,919), (69118,6,8,419,127), (71036,1,23,151,83), (71741,2,1,107,127), (72025,3,2,263,163), (73533,3,10,1163,283), (73627,6,1,883,1187), (75483,2,14,331,607), (75508,5,3,131,107), (75549,1,1,1123,887), (76594,5,6,167,479)]].flatten),
  (193499, [(2611,8,2,107,139), (6328,3,7,787,191), (10707,5,9,479,151), (13055,3,1,479,739), (16548,1,2,439,211), (30888,14,11,379,919), (30959,1,4,971,283), (31314,8,7,379,211), (33014,7,1,251,167), (37422,3,9,107,347), (44753,3,2,443,859), (45224,3,7,263,131), (46409,16,4,0,191), (52515,3,1,683,643), (52644,4,4,131,743), (64254,10,3,191,491), (71623,2,3,503,239)]),
  (193637, [(8084,2,6,107,199), (8571,1,14,107,719)]),
  (193729, [(11184,1,4,227,167), (24586,2,3,367,599), (29511,6,6,263,379), (57100,5,6,647,179)]),
  (193867, [(16707,3,4,151,239), (37921,5,22,179,43), (73603,1,15,131,823)]),
  (193913, [(46096,4,2,599,107)]),
  (194143, [(17248,7,12,179,139), (21239,11,2,239,107), (42254,6,10,839,127), (42958,17,16,0,71)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1056_ok : Checked (Cleared 8 23 checks part1056) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part1068 : List Entry := [
  (194189, [(11732,17,3,307,347), (26347,3,3,107,367)]),
  (194281, [(2984,4,5,263,163), (3414,8,3,107,563), (50832,2,6,811,619), (74199,4,14,631,199)]),
  (194419, [(6485,5,2,127,367), (13568,2,12,199,599), (61052,2,4,307,359), (67512,1,1,139,131)]),
  (194603, [(52162,5,9,823,131), (54954,2,17,239,347), (55209,6,4,419,167)]),
  (194741, [(7423,1,1,107,1019), (21997,5,3,151,283), (55042,13,3,0,463), (56467,1,2,139,947), (56964,1,6,107,263)]),
  (195523, [(34361,2,1,1019,419), (45026,6,3,131,1019), (46640,1,3,947,139), (47768,4,4,223,139)]),
  (195707, [(11686,1,10,467,163), (13876,2,8,307,347), (19024,7,7,743,967), (60517,12,11,0,239), (64926,7,7,307,191), (71075,6,7,823,307), (75997,1,5,271,367)]),
  (195799, [(9459,1,3,971,503), (47240,15,2,0,1019)]),
  (195983, [(4333,1,5,499,211), (73272,1,11,227,127), (74486,1,2,1063,727)]),
  (196121, [(24440,12,2,587,367), (63557,11,6,0,907), (74179,1,10,131,107)]),
  (196351, [(16333,3,1,499,199), (50614,1,2,139,787), (57340,4,7,211,599), (69466,2,1,503,199)]),
  (196397, [(22297,1,2,163,751), (22575,7,2,1063,331)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1068_ok : Checked (Cleared 8 23 checks part1068) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part1080 : List Entry := [
  (196489, [(45616,1,2,823,283)]),
  (196627, [(2608,1,3,151,571), (2773,11,2,127,151), (4118,1,6,151,239), (9267,1,2,167,139), (18369,11,2,139,179), (26808,12,4,251,431), (28098,1,5,107,311), (32537,6,1,127,823), (51755,9,1,599,139), (66701,6,1,419,151), (71732,8,1,719,127)]),
  (196811, [(3387,8,1,1019,311), (9531,1,10,227,251), (13774,3,1,139,263), (14372,12,4,107,239), (15591,11,9,107,211), (16729,8,12,523,151), (18575,1,1,263,163), (24441,16,3,859,643), (30910,7,6,127,179), (32994,2,7,443,739), (33131,6,1,107,179), (37087,7,11,191,179), (48570,11,2,719,1051), (52214,2,1,139,311), (53859,12,6,0,727), (55695,8,3,307,191), (62171,11,2,0,151), (65190,9,1,883,251)]),
  (196949, [(28243,1,2,151,311), (48401,3,1,307,587), (60802,8,3,331,911), (73249,2,3,127,827), (74139,1,3,223,151)]),
  (197179, [(27260,2,4,179,107), (35207,4,5,139,283), (55038,1,7,1019,263), (55941,3,6,263,683), (71026,5,7,151,139)]),
  (197363, [(1352,6,6,971,683), (12771,1,4,359,227), (34205,3,4,307,563), (48791,6,4,419,263), (60821,1,1,499,163), (69015,9,2,127,151)]),
  (197731, [(26830,2,7,191,431), (54278,3,3,947,163), (62137,10,9,0,271), (62221,3,4,283,191), (71997,3,1,127,503)]),
  (197777, [(18877,20,5,107,383), (44515,1,4,211,151), (44892,7,8,499,463)]),
  (198007, [(2795,2,15,199,127), (11241,1,3,887,463), (13470,3,9,239,463), (28742,5,2,683,139), (42866,1,1,563,887), (76968,6,1,311,719)]),
  (198329, [(5827,2,10,151,379), (7227,5,3,419,431), (21798,4,9,659,619), (22759,2,9,227,131), (32163,12,4,191,467), (40948,1,1,151,263), (43695,14,1,0,463), (59643,11,6,0,823), (72614,4,5,191,359)]),
  (198421, [(17053,5,6,283,1051), (58376,1,17,127,179), (70737,1,11,431,239), (76228,5,2,383,571)]),
  (198467, [(38915,16,2,0,479)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1080_ok : Checked (Cleared 8 23 checks part1080) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part1092 : List Entry := [
  (198743, [(2731,6,3,727,331), (22278,8,3,179,1039), (23283,3,5,839,167), (49241,1,21,907,463), (61857,2,4,227,751)]),
  (198881, [(16582,1,1,659,127), (56895,6,8,251,359), (57622,2,3,127,283), (71447,1,6,191,419)]),
  (199249, [(5071,3,8,331,467), (12483,4,9,179,431), (24980,6,4,307,139), (39461,5,12,919,167), (43255,7,2,199,307)]),
  (199387, [(21011,7,1,307,331), (33047,1,9,211,311)]),
  (199571, [(15136,13,7,367,587), (48963,7,9,643,167), (64435,8,2,467,727)]),
  (199663, [(12833,4,7,607,823), (25394,2,6,487,139), (38270,1,4,127,211), (48952,6,8,883,467), (59301,9,3,151,359)]),
  (199847, [(3320,8,1,283,199), (41753,1,4,271,283), (60019,5,7,139,431), (65326,1,17,823,691), (74914,1,1,859,191)]),
  (199939, [(11739,15,2,367,251), (19082,1,4,523,127), (49696,3,8,151,167), (61523,10,7,0,163), (62876,4,6,383,647)]),
  (200077, [(1130,1,6,139,151), (9157,3,9,223,131), (14003,1,9,131,107)]),
  (200261, [(43804,8,3,991,223), (66912,3,15,331,631), (73492,4,9,587,619), (76683,3,5,1031,863)]),
  (200399, [(8368,5,1,839,163), (11266,2,19,647,179), (21761,7,4,191,331), (52513,4,10,163,419), (68467,1,1,307,283)]),
  (200491, [(41790,2,13,487,227), (45580,1,1,383,1187), (64167,4,1,131,739)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1092_ok : Checked (Cleared 8 23 checks part1092) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part1104 : List Entry := [
  (200537, [(2215,14,3,659,571), (3469,4,3,659,827), (51375,5,10,331,431), (75445,8,1,0,619)]),
  (200813, [(28114,5,17,151,131), (32203,6,1,199,271), (36989,3,11,127,223), (39254,5,3,307,499), (59361,7,6,1187,283)]),
  (200951, [(30057,3,7,271,727), (55186,5,1,151,967), (58764,3,1,599,607)]),
  (201043, [(30910,4,3,251,199), (47730,5,2,151,827), (53658,2,8,439,379), (73868,2,5,251,199)]),
  (201181, [(10119,10,2,443,107), (27202,1,5,127,571), (64014,3,9,367,307), (68878,7,6,179,479), (71566,1,12,487,1091)]),
  (201319, [(39844,1,2,163,479), (48035,10,2,463,263), (64646,5,6,107,467), (64830,9,5,0,227), (65660,9,8,0,107), (74072,4,2,419,263)]),
  (201503, [(55419,1,1,107,151), (76881,7,1,0,347)]),
  (201779, [
   [(758,7,4,307,1019), (1088,7,1,311,131), (1557,2,10,223,307), (1793,1,12,107,463), (2390,1,1,367,467), (2915,3,1,571,107), (3183,20,3,439,107), (3836,6,1,131,163), (4558,5,6,127,191), (6750,3,4,127,139), (8601,2,1,127,211), (10139,1,9,107,619), (10938,12,3,811,311), (11490,11,3,811,499), (12943,12,23,359,59), (13927,9,7,307,1051), (14281,1,5,127,167), (14447,3,3,383,431), (14765,3,2,307,199), (14805,4,9,683,479), (14844,1,18,431,139), (15586,2,16,127,43), (16425,3,2,223,163), (16732,8,3,191,167), (17626,12,12,127,659)],
   [(19452,14,9,823,839), (20438,3,9,659,211), (20678,1,3,311,179), (20968,7,3,163,599), (22488,17,5,383,743), (22935,12,4,163,131), (23964,10,10,487,571), (24003,12,9,1123,167), (24949,1,6,127,439), (25492,2,1,127,107), (26078,8,1,107,811), (26114,5,1,179,211), (26187,3,7,167,131), (26389,1,4,199,811), (26526,1,10,151,907), (26587,1,11,311,107), (27314,1,4,251,907), (27353,6,5,659,499), (29227,3,2,151,179), (29282,7,10,367,727), (30175,2,7,151,331), (31858,12,3,383,127), (32571,3,5,163,859), (32981,4,13,151,251), (34459,10,2,199,439)],
   [(34873,16,4,0,263), (34929,4,18,107,43), (35044,6,1,727,367), (35304,1,5,823,431), (35561,2,1,239,191), (35660,7,2,919,199), (35695,5,1,263,983), (35760,6,1,127,547), (36158,1,5,491,167), (37296,7,2,227,251), (37343,6,5,367,131), (37770,1,6,263,1163), (40163,6,6,499,463), (40937,1,8,419,347), (41049,2,7,439,983), (41723,8,3,431,307), (42543,13,1,0,1151), (42597,11,2,199,211), (42694,4,8,439,523), (42952,4,2,691,271), (44790,5,20,647,47), (45843,4,2,107,227), (46005,1,5,151,599), (46678,3,1,503,107), (47201,8,13,347,239)],
   [(47210,4,5,347,331), (47445,3,9,419,563), (48933,11,22,0,727), (49162,4,5,743,479), (49169,1,2,167,487), (49208,11,12,0,419), (49498,1,3,223,211), (50095,1,5,127,991), (50315,4,2,947,167), (50573,1,3,631,1031), (50731,2,2,163,107), (51835,1,6,631,1091), (51982,8,6,659,691), (53487,0,0,0,0), (54185,2,3,223,571), (54339,1,6,263,223), (54762,10,10,0,131), (54997,10,5,0,307), (55139,10,1,0,227), (56024,3,2,659,607), (56158,8,15,199,131), (56819,2,6,619,239), (57535,10,2,0,491), (57576,10,13,0,443), (57635,7,2,379,967)],
   [(57905,7,8,179,883), (58131,2,6,127,491), (59212,1,1,719,991), (59744,3,4,1031,191), (59759,1,13,887,1091), (61327,5,4,127,223), (61618,7,1,811,563), (61710,3,6,647,163), (62033,1,3,127,107), (62423,9,7,0,887), (62904,9,1,0,599), (63129,9,4,0,479), (63190,2,4,347,107), (63215,3,5,163,439), (63469,9,6,0,431), (63921,1,10,859,163), (64208,6,8,127,691), (65322,8,1,227,431), (65337,4,6,223,439), (65618,1,7,491,131), (66082,1,9,647,179), (66248,1,4,367,127), (66928,2,3,191,479), (68142,5,1,787,127), (68873,3,1,211,163)],
   [(68920,3,12,163,239), (69144,4,2,139,179), (69561,1,25,151,43), (70908,1,3,263,431), (71353,8,9,0,191), (72326,8,3,0,379), (74019,6,10,839,131), (74668,8,1,0,239), (74682,8,4,0,151), (74690,7,2,379,131), (74926,2,1,467,107), (75521,1,1,487,359), (75911,2,2,127,139), (76350,5,8,107,139), (76427,6,4,227,263), (76914,4,1,787,523)]].flatten),
  (201871, [(5004,3,1,239,499), (6346,4,6,467,487), (10978,2,7,227,107), (16826,2,2,643,647), (17557,1,5,619,223), (26206,13,3,283,443), (28576,1,2,827,347), (39808,14,3,0,199), (43082,6,7,107,691), (51487,8,1,431,107), (67236,4,3,191,487), (71097,2,13,383,271), (72334,8,2,0,263)]),
  (201917, [(11083,3,1,331,839), (24004,2,13,139,131), (45158,3,2,643,107)]),
  (202009, [(10474,4,1,967,151), (12255,4,2,151,239), (13886,3,12,139,463), (21671,2,5,367,307), (22579,10,7,1171,223)]),
  (202469, [(39889,10,8,419,107), (73696,7,2,0,223)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1104_ok : Checked (Cleared 8 23 checks part1104) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part1116 : List Entry := [
  (202561, [(28103,13,10,107,467), (58504,1,1,967,991)]),
  (202607, [(9262,15,2,127,283), (21440,1,2,643,631), (24730,8,1,503,167), (35814,13,15,167,863), (35905,4,7,211,839), (62170,5,8,463,283)]),
  (202837, [(13158,2,4,107,251), (38307,14,5,0,571), (75824,6,2,479,163)]),
  (202883, [(1387,10,4,1039,139), (3451,3,7,179,107), (5941,3,2,131,211), (58359,1,6,499,307)]),
  (203113, [(50585,7,3,431,179), (57395,1,2,859,283), (64672,4,17,127,151)]),
  (203251, [(37673,2,4,659,139), (38671,4,17,1091,71), (61889,1,16,263,107)]),
  (203297, [(3717,9,4,139,499), (4274,6,7,199,167), (7144,2,4,191,1051), (34874,3,2,131,251)]),
  (203527, [(45028,5,1,1163,107), (64948,5,5,719,131), (69740,8,8,0,131)]),
  (203803, [(14486,4,4,211,1031), (36284,9,4,199,443), (41596,6,18,419,47), (42426,7,12,487,263)]),
  (203849, [(2060,4,3,127,383), (4382,2,4,191,727), (9456,11,6,167,383), (44991,7,6,167,223), (62068,7,2,967,367)]),
  (203941, [(3892,1,6,107,359), (53768,9,1,0,487), (69365,2,6,719,107)]),
  (204263, [(5074,8,18,631,743), (16413,1,1,263,571), (27130,1,4,443,367), (52116,7,9,179,227), (56007,1,3,227,191), (56876,2,8,199,179)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1116_ok : Checked (Cleared 8 23 checks part1116) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part1128 : List Entry := [
  (204401, [(20557,5,8,419,251), (65351,1,2,607,127), (68867,1,7,139,131)]),
  (204539, [(5504,1,2,211,887), (11765,12,5,359,479), (14284,6,2,383,107), (55406,9,3,0,563), (74412,4,1,151,191)]),
  (204907, [(20390,12,2,347,167), (57534,2,4,227,947), (58495,3,3,167,251), (71399,2,8,691,271), (73745,6,2,347,211), (74509,3,15,199,263)]),
  (205229, [(7708,3,4,179,431), (61415,5,5,947,547), (73052,6,2,1087,727)]),
  (205367, [(27401,4,17,719,71), (38368,1,1,907,491), (56803,3,9,743,139), (57738,8,2,0,479)]),
  (205459, [(4490,2,11,127,599), (16014,4,16,631,151), (57337,2,7,179,827), (62788,8,11,0,443)]),
  (205643, [(35896,4,10,367,107), (67680,1,1,239,491)]),
  (205873, [(11468,7,7,199,263), (43849,10,9,0,127)]),
  (206149, [(7051,7,2,131,139), (8328,10,12,1051,487), (34414,1,5,191,283), (76718,4,4,491,331)]),
  (206287, [(23502,1,14,503,743), (41422,3,7,367,971), (59483,8,10,0,1039), (66078,1,1,379,127)]),
  (206333, [(3121,7,7,223,523), (10568,3,5,139,127), (12255,1,3,163,263), (26832,1,10,191,131), (32207,2,1,1103,739), (37506,6,2,127,151)]),
  (206471, [(9180,3,13,139,919), (9838,9,19,127,347), (13985,1,2,311,107), (22608,7,2,1123,167), (27136,2,8,151,311), (28353,7,6,839,139), (44796,3,10,359,1031), (57888,4,2,787,487), (67169,1,4,367,863), (68687,5,1,131,1171), (72998,5,3,431,883)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1128_ok : Checked (Cleared 8 23 checks part1128) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part1140 : List Entry := [
  (206977, [(20660,6,5,751,127), (24618,7,8,131,139), (30846,1,5,131,107), (40844,1,8,163,151), (55832,8,1,0,431)]),
  (207023, [(19824,1,13,283,839), (22961,4,3,251,563), (59939,5,6,383,107)]),
  (207161, [(11202,2,21,719,43), (17074,4,2,107,179), (21307,2,7,739,131), (35091,2,2,491,251), (45138,5,2,283,307), (51729,3,1,431,691), (55672,4,11,127,227)]),
  (207253, [(1875,3,3,947,211), (11186,2,1,139,107), (14004,6,7,163,223), (41949,5,8,227,739)]),
  (207299, [(9632,6,4,983,359), (12062,5,9,251,811), (25735,3,2,347,131), (44224,4,5,283,823), (47056,1,3,311,739), (52358,5,4,139,419)]),
  (207391, [(329,6,1,599,223), (16086,4,7,947,107), (39603,6,3,883,191), (39716,2,2,271,107), (49617,5,9,139,719), (52249,2,5,139,131), (52500,1,9,131,167), (58292,5,3,359,107), (65752,7,5,0,239)]),
  (207667, [(17044,8,2,823,239), (61631,2,15,463,1031)]),
  (207943, [(5985,1,7,179,571), (54826,8,4,0,131)]),
  (207989, [(39259,1,1,139,127), (50336,4,3,359,547), (55454,1,2,263,467)]),
  (208127, [(25839,12,16,107,43), (37209,5,3,359,859), (44357,9,3,0,463), (64109,6,2,0,631)]),
  (208357, [(13755,2,3,719,163), (15133,1,5,163,587), (35041,3,6,1091,107), (41453,5,3,967,311), (61071,2,2,151,179)]),
  (208541, [(17152,4,4,127,199), (43096,9,6,0,307), (64366,5,2,199,691)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1140_ok : Checked (Cleared 8 23 checks part1140) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part1152 : List Entry := [
  (208679, [(393,1,3,947,827), (1092,8,8,739,347), (3713,3,6,727,131), (4307,2,12,347,167), (5591,10,1,223,151), (7513,2,1,127,331), (10025,2,4,179,239), (14983,14,1,107,1063), (18084,8,1,523,643), (24844,1,7,691,347), (26078,5,3,199,443), (27834,3,4,107,179), (31946,6,7,139,983), (35522,5,6,163,439), (62933,1,4,307,163), (63568,6,1,0,491), (70178,4,3,991,107)]),
  (209093, [(25313,1,3,619,883), (51280,3,8,151,131), (65982,2,4,947,443)]),
  (209369, [(74049,5,5,0,199)]),
  (209507, [(10783,8,2,167,823), (70206,5,21,0,43)]),
  (209921, [(16117,7,1,131,1171), (55628,3,3,1019,163), (67105,4,14,151,227)]),
  (210059, [(241,16,3,499,383), (3127,5,10,107,359), (4205,5,4,691,1031), (10171,2,7,383,683), (14038,4,1,283,359), (38817,7,2,191,131), (55535,1,1,479,163)]),
  (210151, [(63455,2,8,1123,683)]),
  (210473, [(45296,1,4,379,139), (55451,6,4,0,751), (58703,1,6,227,127), (65001,3,3,179,859)]),
  (210611, [(596,4,5,211,283)]),
  (210703, [(588,4,2,131,487), (6040,2,3,491,467), (8319,7,7,503,887), (12192,1,6,839,907), (14826,12,3,211,311), (21006,8,6,647,199), (38334,6,1,163,587), (47021,7,12,0,251), (51148,7,2,0,151)]),
  (210979, [(9557,20,1,643,179), (44524,1,1,239,191)]),
  (211163, [(7220,1,5,347,163), (75254,5,1,0,463)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1152_ok : Checked (Cleared 8 23 checks part1152) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part1164 : List Entry := [
  (211301, [(20214,1,3,139,163), (42609,2,3,647,967), (44842,7,6,0,347), (74875,5,1,0,887)]),
  (211577, [(16069,14,8,167,227), (26273,12,1,0,863), (43215,3,11,127,359)]),
  (211669, [(49488,6,1,0,811), (55167,1,8,179,127), (56894,3,12,691,211)]),
  (211807, [(60643,1,10,163,607), (74250,2,6,163,587)]),
  (212083, [(28136,3,6,271,107)]),
  (212221, [(5711,4,1,431,151), (19364,5,3,271,163), (23099,13,9,0,283)]),
  (212497, [(13657,8,1,223,283), (22325,1,8,139,131), (41905,7,10,0,167), (75328,1,8,263,419)]),
  (212543, [(5262,4,11,659,151), (6018,3,12,191,827), (40404,7,9,0,839), (46311,3,3,467,127), (54207,2,4,227,167), (70862,4,7,0,743)]),
  (212911, [(5469,1,14,347,263), (12359,2,6,211,179), (44573,6,9,0,503), (69489,4,2,0,479)]),
  (213371, [(35624,8,3,0,139), (56602,3,13,223,131)]),
  (213463, [(482,1,1,479,107), (2537,1,5,131,163), (12335,4,4,479,967), (12393,2,1,167,463), (15738,6,6,607,107), (18022,10,3,367,491), (66136,4,2,0,1087), (75304,3,5,1171,211)]),
  (213509, [(23319,2,1,487,283), (26692,2,8,463,271), (27653,10,2,0,131), (33421,1,7,179,263)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1164_ok : Checked (Cleared 8 23 checks part1164) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part1176 : List Entry := [
  (213739, [(2389,4,2,367,163), (5339,2,6,107,191), (59594,3,3,127,263)]),
  (213923, [(10960,5,1,463,211), (28891,1,7,587,499), (39973,0,0,0,0), (49551,5,8,0,191), (60662,4,2,0,599), (70439,4,13,0,643)]),
  (214153, [(6180,4,1,107,467), (23561,4,5,311,227)]),
  (214199, [(1298,1,6,211,127), (2259,1,1,107,163), (5246,4,1,107,191), (9136,9,7,307,1091), (13612,2,9,191,151), (50775,4,2,223,199), (54021,1,2,331,131), (62092,4,13,0,107)]),
  (214337, [(16566,4,2,151,439), (24940,2,1,251,151), (26649,5,19,223,71), (52397,5,4,0,127), (61828,2,11,223,211), (62958,1,14,1103,151)]),
  (214429, [(723,3,6,727,659), (31347,8,4,0,347), (33394,4,7,107,163)]),
  (214751, [(7809,3,7,991,547), (8036,9,7,263,271), (61421,4,1,0,199), (64148,1,2,199,443), (76275,1,7,127,487)]),
  (214843, [(42844,6,2,0,107), (51333,4,1,227,367), (60369,3,15,1151,199), (61665,3,16,211,967), (68072,4,4,0,131)]),
  (214889, [(39760,2,2,263,223), (54535,1,3,263,1063), (69377,2,6,463,199), (74367,3,2,0,727)]),
  (215027, [(25636,8,2,127,139), (28851,5,18,127,43), (53505,5,3,0,227)]),
  (215119, [(4332,9,5,271,107), (11047,3,2,163,523), (11166,9,11,811,131), (16474,13,9,0,211), (16825,13,2,0,659), (30285,8,5,0,487), (38714,4,7,127,251), (42772,3,6,907,107), (43055,3,2,307,227), (49478,2,7,1091,283), (49782,2,4,431,263), (50385,5,5,0,127), (51482,2,2,151,163), (54063,4,9,0,631), (57889,4,2,0,479), (59353,3,4,1087,443), (62406,4,3,0,223)]),
  (215533, [(8251,6,14,691,179), (13289,5,5,283,991), (18614,11,4,0,263), (18756,11,2,0,139), (34951,6,21,0,271), (47470,5,4,0,127), (64552,1,11,479,127), (73287,3,1,0,163)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1176_ok : Checked (Cleared 8 23 checks part1176) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part1188 : List Entry := [
  (215671, [(21070,2,2,827,619), (44278,5,2,0,1039), (63671,4,6,0,131), (69324,3,4,0,359)]),
  (215993, [(2220,3,2,251,307), (6321,6,6,127,223), (27425,4,7,179,863), (33270,2,2,479,107), (35630,1,3,463,179), (44612,5,2,0,107), (47385,4,25,283,47), (57511,4,4,0,127), (67049,3,2,0,179)]),
  (216131, [(47571,4,9,0,719), (55930,4,4,0,251), (72693,3,19,0,47)]),
  (216269, [(54944,4,6,0,563), (59122,3,5,331,127), (74774,2,13,307,283)]),
  (216499, [(41501,1,22,503,43), (74139,2,9,443,239)]),
  (216637, [(23128,6,3,659,127), (47193,2,1,191,887), (54232,4,2,0,823)]),
  (216683, [(6130,6,6,223,359), (16389,3,11,1031,151), (17069,2,10,499,127), (24895,2,3,479,727), (44435,2,7,359,151), (66127,3,2,0,223)]),
  (216913, [(25843,4,13,443,487), (26051,6,8,503,223), (34088,3,1,271,163), (38492,2,11,919,439), (43046,4,9,0,439), (57097,1,8,211,151)]),
  (216959, [(17347,10,6,0,131), (19305,1,7,911,439), (57749,3,9,0,691)]),
  (217051, [(1354,3,2,487,223), (25248,1,7,227,659), (41148,3,3,739,683), (43529,4,2,0,139), (67765,2,9,347,439), (69122,3,13,0,499)]),
  (217097, [(17333,3,4,283,163), (22243,1,3,383,179), (22313,8,3,0,139), (42344,2,1,127,499), (43203,4,5,0,179), (54236,2,3,311,127)]),
  (217603, [(2055,4,5,263,191), (3854,8,3,787,107), (43489,2,15,1091,251), (46542,2,3,107,379), (56669,1,14,179,127), (69325,3,4,0,151)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1188_ok : Checked (Cleared 8 23 checks part1188) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part1200 : List Entry := [
  (217649, [(5774,17,2,59,199), (16778,4,2,887,223), (17314,6,5,683,131), (69531,3,2,0,599)]),
  (217741, [(2546,3,1,379,139), (2765,5,7,127,283), (5056,5,8,367,107), (10320,2,4,191,503), (13298,7,9,139,443), (13502,4,3,619,263), (16588,6,3,271,131), (40111,2,2,383,239), (53011,2,11,359,271)]),
  (217879, [(11441,13,7,0,107), (32040,2,1,743,131), (43255,4,4,0,251), (49982,2,6,911,179), (58764,3,1,0,131), (71205,2,13,727,139)]),
  (218017, [(14275,10,4,0,151), (16040,9,6,0,131), (18231,8,3,0,823), (21605,6,2,1031,1151), (22601,1,1,571,191), (46156,4,5,0,563)]),
  (218293, [(11653,10,8,751,823), (48209,3,3,0,1063), (48285,3,6,0,719), (48541,3,1,0,239), (71584,1,12,163,311)]),
  (218431, [(11602,1,2,571,131), (20210,7,5,0,347), (48100,3,8,0,107), (51807,3,4,0,139), (57760,3,6,0,199), (58254,3,2,0,467), (68668,2,2,0,251)]),
  (218753, [(3079,1,1,463,163), (3290,2,4,643,107), (30599,4,7,0,239), (59878,3,1,0,127), (73291,2,1,0,179)]),
  (218891, [
   [(1696,5,3,107,487), (2462,13,2,191,163), (3431,3,2,127,131), (3777,3,2,179,211), (3871,2,2,983,283), (4291,1,9,571,347), (4764,3,2,223,331), (5419,4,9,599,163), (5759,2,8,251,359), (6453,2,15,191,491), (7162,11,4,439,443), (7690,6,19,191,251), (7855,10,6,131,907), (8695,3,10,191,223), (9578,1,6,367,1171), (9725,3,3,439,691), (9856,7,9,431,419), (10941,1,5,107,383), (11566,4,5,523,1163), (11626,2,1,211,271), (12459,7,19,223,251), (12956,3,1,107,151), (13072,10,5,0,263), (13569,4,9,107,163), (13908,4,1,127,179)],
   [(15301,1,1,607,787), (15480,5,12,643,1163), (15575,5,4,199,163), (15694,1,1,227,571), (15989,7,8,839,983), (16648,6,2,751,211), (17545,2,8,199,239), (17783,2,7,127,859), (18595,7,5,0,263), (19264,6,1,263,227), (19816,4,8,167,499), (20510,6,12,0,127), (21089,3,8,587,107), (21180,6,4,0,223), (21500,3,7,359,727), (21992,1,16,571,691), (24046,5,2,0,199), (24050,5,2,0,1171), (26491,1,5,383,127), (26800,2,7,127,839), (26927,1,3,467,227), (27195,2,4,151,131), (27327,1,4,167,139), (27360,5,2,0,179), (30789,3,1,383,107)],
   [(30908,4,6,0,1123), (31285,3,15,283,107), (31691,4,2,0,599), (32003,1,1,167,563), (32413,4,4,0,443), (32980,3,5,1051,631), (33157,3,21,167,263), (33443,4,3,0,659), (33844,4,4,0,127), (34575,2,8,223,127), (34950,2,3,563,131), (35475,4,3,0,151), (36541,4,4,0,379), (36617,4,11,0,631), (36901,2,1,179,607), (36993,4,5,0,1031), (38519,4,10,0,131), (40659,3,5,0,163), (40732,2,3,587,239), (40745,3,3,0,139), (40806,1,9,359,179), (42051,3,1,0,751), (42149,1,1,947,919), (42529,3,4,0,1051), (42647,3,5,0,311)],
   [(43034,3,2,0,607), (43492,3,8,0,487), (43638,2,15,419,463), (45184,2,3,691,379), (46223,1,1,1087,907), (46234,1,8,127,107), (47137,3,12,0,163), (47663,3,1,0,919), (47676,1,1,827,587), (48075,1,8,823,1103), (48085,3,4,0,347), (48380,3,3,0,239), (48769,3,5,0,947), (48796,3,1,0,631), (49019,3,2,0,127), (49418,1,14,199,151), (49654,3,2,0,127), (49947,3,4,0,223), (50055,3,5,0,251), (50743,3,3,0,1187), (51812,3,2,0,659), (51910,2,5,271,631), (52926,3,6,0,547), (53182,1,3,151,167), (53750,1,3,443,991)],
   [(54140,3,7,0,151), (55011,3,2,0,691), (57998,3,14,0,431), (58921,3,1,0,907), (58964,3,4,0,211), (60095,2,5,0,251), (60381,2,1,0,439), (60537,2,2,0,367), (61309,2,4,0,571), (61352,2,2,0,191), (61423,2,1,0,479), (61972,2,4,0,199), (62101,2,3,0,127), (62222,2,11,0,179), (62271,2,3,0,439), (63121,1,3,719,107), (63305,2,2,0,1087), (64202,2,8,0,1039), (64372,1,16,863,503), (64629,2,2,0,947), (66005,0,0,0,0), (67929,2,3,0,1087), (68026,2,4,0,167), (68146,2,6,0,211), (68381,2,5,0,907)],
   [(68757,2,2,0,347), (68979,2,8,0,347), (69872,2,7,0,491), (70200,2,2,0,151), (70692,2,7,0,379), (71000,1,16,151,43), (71205,2,5,0,443), (71389,2,4,0,107), (71736,2,7,0,127), (71885,2,13,0,179), (72417,1,8,167,163), (72723,2,1,0,239), (74055,2,2,0,283), (74344,2,1,0,751), (75247,2,1,0,907), (75637,2,1,0,131), (75876,2,2,0,463), (76119,2,7,0,107), (76230,2,9,0,811), (76841,1,6,127,523)]].flatten),
  (218983, [(8534,1,2,643,479), (31686,4,2,0,571), (41835,3,3,0,359), (44700,1,3,647,131), (46635,3,5,0,151), (65604,2,6,0,191), (70539,1,1,887,311)]),
  (219259, [(30663,4,3,0,647), (43779,3,2,0,107), (47703,2,1,439,271)]),
  (219397, [(60583,2,12,0,271), (69224,2,1,0,683)]),
  (219581, [(20459,5,1,0,227), (44105,3,1,0,211), (63287,2,5,0,179)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1200_ok : Checked (Cleared 8 23 checks part1200) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part1212 : List Entry := [
  (219673, [(3698,7,3,151,359), (26470,3,2,1123,647), (36081,3,5,0,599), (54339,2,14,0,127)]),
  (220501, [(21973,1,4,307,199), (25499,4,1,0,631)]),
  (220547, [(5781,1,2,139,307), (8836,1,2,571,131), (20455,4,3,0,167), (20868,4,10,0,607), (21829,1,3,227,131), (38305,2,1,607,311), (40335,2,1,0,131), (43826,2,1,0,283), (61037,2,2,0,919), (63441,2,1,0,139), (67773,2,8,0,1039), (68002,1,1,107,547), (69147,2,2,0,107), (75978,2,12,0,263)]),
  (220823, [(6602,11,8,0,163), (7772,10,10,0,107), (31147,3,2,0,167), (66510,2,4,0,107), (68626,2,3,0,223)]),
  (221099, [(10492,7,4,0,107), (38519,2,2,0,347), (60034,1,8,991,167), (68740,1,1,0,191)]),
  (221191, [(5769,9,6,347,239), (6876,4,3,947,211), (35078,1,3,151,479), (40840,2,3,0,359), (41409,2,1,0,179), (42370,2,9,0,179), (44211,2,9,0,443), (47296,2,5,0,479), (51172,2,5,0,271), (68317,1,20,0,223), (72397,1,1,0,131)]),
  (221237, [(5371,3,14,211,163), (28718,3,13,0,271), (43077,2,3,0,487)]),
  (221329, []),
  (221467, [(17582,1,14,1103,167), (27902,2,14,0,199), (32026,2,9,0,331), (44239,2,1,0,239)]),
  (221513, [(20166,2,7,607,443), (46083,1,13,839,163), (51068,2,3,0,127), (68096,1,11,0,283)]),
  (221651, [(11438,5,1,0,631), (16866,2,2,131,1103), (62922,1,20,0,43), (63836,1,2,0,167), (71211,1,3,0,139)]),
  (221743, [
   [(688,10,1,191,151), (731,4,5,271,139), (846,11,8,1171,739), (3741,3,4,1123,211), (4047,1,1,131,359), (4166,12,1,0,223), (4282,2,14,127,271), (4477,1,5,283,367), (4751,4,1,227,107), (4931,5,10,911,151), (5346,1,2,499,191), (5400,4,2,1151,1163), (5482,1,4,1163,571), (5639,3,2,139,107), (5762,2,1,643,619), (6608,1,5,367,199), (6644,8,11,0,179), (6751,3,1,139,563), (6909,1,7,139,199), (6928,3,6,383,439), (7382,2,6,307,131), (8737,4,7,151,127), (8747,6,5,0,191), (9294,1,3,383,163), (9570,4,2,499,131)],
   [(9712,5,10,0,283), (10007,5,7,0,127), (10768,5,5,0,151), (11080,1,3,307,607), (12427,4,1,0,479), (12561,4,3,0,151), (12660,4,7,0,191), (13717,4,2,0,523), (14724,3,1,199,167), (14824,1,2,163,139), (14899,3,7,911,223), (14903,4,3,0,383), (15287,4,21,0,59), (15505,1,12,419,359), (16697,2,7,1163,739), (16732,3,17,0,163), (17280,3,2,0,911), (17372,2,5,607,683), (18570,1,2,359,811), (18746,3,7,0,643), (19583,3,12,0,859), (20253,1,2,139,179), (20321,3,12,0,263), (20450,3,1,0,131), (20497,1,11,907,239)],
   [(21009,3,4,0,191), (21287,1,2,199,431), (21373,3,12,0,263), (22102,3,4,0,347), (22741,3,9,0,127), (23152,3,13,0,139), (23277,1,1,199,331), (23951,1,10,1051,191), (24985,2,17,0,43), (25227,2,2,0,383), (26149,2,3,0,379), (26275,2,12,0,359), (26966,2,4,0,199), (27053,2,6,0,499), (28874,2,4,0,107), (29418,1,1,191,347), (29751,1,1,419,131), (29957,2,1,0,503), (30438,2,3,0,107), (30745,2,13,0,163), (31003,2,4,0,1091), (31471,2,1,0,439), (31884,2,8,0,739), (32096,1,1,563,151), (32202,2,17,0,179)],
   [(32917,1,3,163,127), (33518,2,1,0,419), (33905,2,7,0,167), (34164,2,4,0,751), (34468,2,4,0,283), (35751,1,2,223,827), (35798,2,12,0,743), (36083,2,3,0,251), (37299,2,6,0,239), (37557,2,2,0,1019), (38265,1,7,823,683), (39073,2,16,0,43), (39210,2,11,0,1031), (40420,2,8,0,271), (41071,2,5,0,307), (41642,1,13,191,127), (41689,2,6,0,379), (41954,2,15,0,107), (42283,2,1,0,619), (43162,2,1,0,191), (43221,2,5,0,179), (43381,1,7,383,467), (45351,2,3,0,887), (45496,2,3,0,479), (46114,2,7,0,131)],
   [(46526,2,9,0,107), (47282,1,2,0,179), (49260,1,2,0,211), (49339,1,21,0,43), (49644,1,2,0,1039), (49907,1,1,0,571), (50156,1,3,0,367), (50976,1,8,0,467), (51684,1,2,0,151), (52280,1,17,0,487), (53282,1,4,0,139), (53662,1,16,0,127), (54008,1,3,0,839), (54010,1,7,0,463), (54080,1,10,0,859), (54610,1,5,0,563), (55347,1,8,0,619), (55526,1,10,0,607), (55937,1,2,0,971), (57333,1,1,0,743), (58908,1,3,0,479), (59732,1,14,0,107), (59859,1,7,0,1163), (60096,1,8,0,367), (60155,1,11,0,283)],
   [(60382,1,2,0,1187), (60754,1,2,0,419), (60883,1,3,0,431), (61049,1,3,0,463), (61570,1,7,0,1171), (61660,1,4,0,347), (61871,1,2,0,683), (62024,1,6,0,139), (62104,1,1,0,631), (62458,1,5,0,379), (63086,1,1,0,647), (63622,1,3,0,179), (63638,1,1,0,683), (63720,1,11,0,643), (63744,1,4,0,383), (63979,1,6,0,163), (64113,1,4,0,631), (64912,1,3,0,211), (65464,1,3,0,223), (65593,1,5,0,163), (67598,1,3,0,419), (67633,1,3,0,307), (67645,1,2,0,223), (68051,1,10,0,1151), (68133,1,5,0,239)],
   [(68848,1,12,0,719), (70213,1,7,0,547), (72000,1,8,0,727), (72246,1,16,0,59), (73290,1,8,0,163), (73449,1,5,0,379), (74777,1,4,0,107), (75230,1,4,0,379), (75494,1,1,0,307), (75858,1,4,0,223), (75959,1,5,0,743), (76798,1,11,0,151)]].flatten)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1212_ok : Checked (Cleared 8 23 checks part1212) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part1224 : List Entry := [
  (221789, [(9306,1,2,191,691), (13101,3,2,163,683), (24485,2,8,0,139), (28329,2,4,0,191), (29639,1,3,503,743), (38389,2,3,0,131), (64888,1,6,0,599), (65567,1,12,0,131)]),
  (221927, [(8319,6,4,0,367), (49257,1,14,0,251), (49686,1,1,0,283), (50341,1,9,0,211), (55023,1,4,0,439)]),
  (222203, [(11930,3,2,0,151), (72595,1,8,0,131)]),
  (222571, [(5885,1,3,151,1063), (44987,1,1,0,239)]),
  (222617, [(2131,5,4,107,127), (33259,1,6,0,1063), (64011,1,1,0,179)]),
  (222847, [(13069,2,8,0,227), (19267,1,2,271,1171), (26135,1,1,0,631), (38055,1,1,0,127), (43000,1,3,0,379), (53628,1,1,0,307)]),
  (223031, [(7582,1,5,199,283), (22958,1,3,0,547), (34285,1,1,0,167), (53392,1,9,0,503)]),
  (223537, [(13769,1,4,0,107), (17306,1,4,0,131), (24970,1,2,0,107), (36512,1,5,0,647), (40378,1,2,0,107), (47101,1,2,0,523), (64943,1,9,0,163), (70468,1,11,0,523), (76234,1,3,0,311)]),
  (223583, [(12541,1,1,0,107), (12991,1,1,0,251), (16116,1,18,0,131)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1224_ok : Checked (Cleared 8 23 checks part1224) := ⟨by decide +kernel⟩

noncomputable def cert : List Entry := [part0, part12, part24, part36, part48, part60, part72, part84, part96, part108, part120, part132, part144, part156, part168, part180, part192, part204, part216, part228, part240, part252, part264, part276, part288, part300, part312, part324, part336, part348, part360, part372, part384, part396, part408, part420, part432, part444, part456, part468, part480, part492, part504, part516, part528, part540, part552, part564, part576, part588, part600, part612, part624, part636, part648, part660, part672, part684, part696, part708, part720, part732, part744, part756, part768, part780, part792, part804, part816, part828, part840, part852, part864, part876, part888, part900, part912, part924, part936, part948, part960, part972, part984, part996, part1008, part1020, part1032, part1044, part1056, part1068, part1080, part1092, part1104, part1116, part1128, part1140, part1152, part1164, part1176, part1188, part1200, part1212, part1224].flatten

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem covered : covers 9722 23 bad cert := by unfold covers; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem cert_ok : Cleared 8 23 checks cert := by
  unfold Cleared
  simp only [cert,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,Bool.and_eq_true]
  exact ⟨part0_ok.proof, part12_ok.proof, part24_ok.proof, part36_ok.proof, part48_ok.proof, part60_ok.proof, part72_ok.proof, part84_ok.proof, part96_ok.proof, part108_ok.proof, part120_ok.proof, part132_ok.proof, part144_ok.proof, part156_ok.proof, part168_ok.proof, part180_ok.proof, part192_ok.proof, part204_ok.proof, part216_ok.proof, part228_ok.proof, part240_ok.proof, part252_ok.proof, part264_ok.proof, part276_ok.proof, part288_ok.proof, part300_ok.proof, part312_ok.proof, part324_ok.proof, part336_ok.proof, part348_ok.proof, part360_ok.proof, part372_ok.proof, part384_ok.proof, part396_ok.proof, part408_ok.proof, part420_ok.proof, part432_ok.proof, part444_ok.proof, part456_ok.proof, part468_ok.proof, part480_ok.proof, part492_ok.proof, part504_ok.proof, part516_ok.proof, part528_ok.proof, part540_ok.proof, part552_ok.proof, part564_ok.proof, part576_ok.proof, part588_ok.proof, part600_ok.proof, part612_ok.proof, part624_ok.proof, part636_ok.proof, part648_ok.proof, part660_ok.proof, part672_ok.proof, part684_ok.proof, part696_ok.proof, part708_ok.proof, part720_ok.proof, part732_ok.proof, part744_ok.proof, part756_ok.proof, part768_ok.proof, part780_ok.proof, part792_ok.proof, part804_ok.proof, part816_ok.proof, part828_ok.proof, part840_ok.proof, part852_ok.proof, part864_ok.proof, part876_ok.proof, part888_ok.proof, part900_ok.proof, part912_ok.proof, part924_ok.proof, part936_ok.proof, part948_ok.proof, part960_ok.proof, part972_ok.proof, part984_ok.proof, part996_ok.proof, part1008_ok.proof, part1020_ok.proof, part1032_ok.proof, part1044_ok.proof, part1056_ok.proof, part1068_ok.proof, part1080_ok.proof, part1092_ok.proof, part1104_ok.proof, part1116_ok.proof, part1128_ok.proof, part1140_ok.proof, part1152_ok.proof, part1164_ok.proof, part1176_ok.proof, part1188_ok.proof, part1200_ok.proof, part1212_ok.proof, part1224_ok.proof,trivial⟩

theorem classify {t q j : ℕ} (ht : 1 ≤ t) (ht' : t ≤ 223606)
    (fac : ∀ p : ℕ, p.Prime → p ∣ t → p%4 = 3 ∧ 19 < p)
    (h : Peak t q j) (hf : 23 ∣ t) : Allowed t q j j := by
  have ⟨hl,hu⟩ := range23 h hf
  exact certified (n := 8) (lim := 9722) ht ht' fac h hf hl (by omega) (by decide)
    bad bad_ok checks check_valid cert covered cert_ok

end SquareWindow.F23

namespace SquareWindow.F31

noncomputable def bad : List Ban := [
  (2,12), (3,12), (5,11), (7,11), (11,10),
  (13,10), (17,9), (19,9), (29,8), (37,8),
  (41,8), (53,8), (61,7), (73,7), (89,7),
  (97,7), (101,7), (109,7), (113,6), (137,6),
  (149,6), (157,6), (173,6), (181,6), (193,6),
  (197,6), (229,5), (233,5), (241,5), (257,5),
  (269,5), (277,5), (281,5), (293,5), (313,5),
  (317,5), (337,5), (349,5), (353,5), (373,5),
  (389,5), (397,5), (401,5), (409,5), (421,5),
  (433,5), (449,5), (457,4), (461,4), (509,4),
  (521,4), (541,4), (557,4), (569,4), (577,4),
  (593,4), (601,4), (613,4), (617,4), (641,4),
  (653,4), (661,4), (673,4), (677,4), (701,4),
  (709,4), (733,4), (757,4), (761,4), (769,4),
  (773,4), (797,4), (809,4), (821,4), (829,4),
  (853,4), (857,4), (877,4), (881,4), (929,3),
  (937,3), (941,3), (953,3), (977,3), (997,3),
  (1009,3), (1013,3), (1021,3), (1033,3), (1049,3),
  (1061,3), (1069,3), (1093,3), (1097,3), (1109,3),
  (1117,3), (1129,3), (1153,3), (1181,3), (1193,3),
  (1201,3), (1213,3), (1217,3), (7129,1), (7789,0)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem bad_ok : ∀ z ∈ bad, Ban.Valid z := by
  intro z hz
  have h : bad.all (fun x => decide (Ban.Valid x)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h z hz)
noncomputable def s23 : Sieve := ⟨23,12,8,
  [],
  [
  (0,0), (401,0), (143,0), (494,0), (520,0), (255,0),
  (270,0), (353,0), (306,8388608), (479,12582912), (231,14680064), (118,15728640),
  (273,16252928), (459,16515072), (510,16646144), (177,16711680), (429,8355840), (236,4177920),
  (389,2088960), (354,1044480), (472,522240), (179,261120), (358,130560), (0,0),
  (171,32640), (350,16320), (57,8160), (175,4080), (140,2040), (293,1020),
  (100,510), (352,255), (19,127), (70,63), (256,31), (411,15),
  (298,7), (50,3), (223,1), (176,0), (259,0), (274,0),
  (9,0), (35,0), (386,0), (128,0)]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem ok23 : s23.Valid 24 7 := by decide +kernel

noncomputable def s43 : Sieve := ⟨43,11,6,
  [
  (0,0), (18,0), (9,0), (6,0), (26,0), (38,0),
  (3,0), (21,0), (13,0), (2,0), (19,0), (29,0),
  (23,0), (8,0), (32,0), (27,0), (28,0), (39,0),
  (1,0), (10,0), (31,0), (7,0), (36,0), (12,0),
  (33,0), (42,0), (4,0), (15,0), (16,0), (11,0),
  (35,0), (20,0), (14,0), (24,0), (41,0), (30,0),
  (22,0), (40,0), (5,0), (17,0), (37,0), (34,0),
  (25,0), (0,0), (18,0), (9,0), (6,0), (26,0),
  (38,0), (3,0), (21,0), (13,8388608), (2,12582912), (19,14680064),
  (29,15728640), (23,16252928), (8,8126464), (32,4063232), (27,2031616), (28,1015808),
  (39,507904), (1,253952), (10,126976), (31,63488), (7,31744), (36,15872),
  (12,7936), (33,3968), (42,1984), (4,992), (15,496), (16,248),
  (11,124), (35,62), (20,31), (14,15), (24,7), (41,3),
  (30,1), (22,0), (40,0), (5,0), (17,0), (37,0),
  (34,0), (25,0)],
  [
  (0,0), (190,0), (826,0), (1124,0), (1058,0), (210,0),
  (1465,0), (838,0), (228,8388608), (561,12582912), (578,14680064), (1405,15728640),
  (496,16252928), (266,16515072), (849,16646144), (285,16711680), (501,16744448), (1587,16760832),
  (689,16769024), (1257,16773120), (1794,16775168), (867,16776192), (380,16776704), (399,16776960),
  (420,16777088), (1676,16777152), (1122,16777184), (961,16777200), (532,16777208), (570,16777212),
  (1325,16777214), (665,16777215), (1734,16777215), (798,16777215), (1503,16777215), (73,16777215),
  (1140,16777215), (1330,16777215), (1596,16777215), (146,16777215), (811,16777215), (292,16777215),
  (584,16777215), (0,0), (1265,16777215), (1557,16777215), (1038,16777215), (1703,16777215),
  (253,16777215), (519,16777215), (709,16777215), (1776,16777215), (346,16777215), (1051,16777215),
  (115,16777215), (1184,16777215), (524,8388607), (1279,4194303), (1317,2097151), (888,1048575),
  (727,524287), (173,262143), (1429,131071), (1450,65535), (1469,32767), (982,16383),
  (55,8191), (592,4095), (1160,2047), (262,1023), (1348,511), (1564,255),
  (1000,127), (1583,63), (1353,31), (444,15), (1271,7), (1288,3),
  (1621,1), (1011,0), (384,0), (1639,0), (791,0), (725,0),
  (1023,0), (1659,0)]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem ok43 : s43.Valid 24 7 := by decide +kernel

noncomputable def s47 : Sieve := ⟨47,11,6,
  [
  (0,0), (32,0), (16,0), (42,0), (8,0), (44,0),
  (21,0), (18,0), (4,0), (14,0), (22,0), (20,0),
  (34,0), (35,0), (9,0), (46,0), (2,0), (24,0),
  (7,0), (19,0), (11,0), (6,0), (10,0), (30,0),
  (17,0), (37,0), (41,0), (36,0), (28,0), (40,0),
  (23,0), (45,0), (1,0), (38,0), (12,0), (13,0),
  (27,0), (25,0), (33,0), (43,0), (29,0), (26,0),
  (3,0), (39,0), (5,0), (31,0), (15,0), (0,0),
  (32,0), (16,0), (42,0), (8,0), (44,0), (21,0),
  (18,0), (4,8388608), (14,12582912), (22,14680064), (20,15728640), (34,16252928),
  (35,16515072), (9,16646144), (46,16711680), (2,16744448), (24,8372224), (7,4186112),
  (19,2093056), (11,1046528), (6,523264), (10,261632), (30,130816), (17,65408),
  (37,32704), (41,16352), (36,8176), (28,4088), (40,2044), (23,1022),
  (45,511), (1,255), (38,127), (12,63), (13,31), (27,15),
  (25,7), (33,3), (43,1), (29,0), (26,0), (3,0),
  (39,0), (5,0), (31,0), (15,0)],
  [
  (0,0), (1066,0), (157,0), (512,0), (1089,0), (326,0),
  (1196,0), (1005,0), (521,8388608), (1988,12582912), (1385,14680064), (1853,15728640),
  (833,16252928), (1962,16515072), (1419,16646144), (704,16711680), (1083,16744448), (1340,16760832),
  (853,16769024), (489,16773120), (998,16775168), (1886,16776192), (1608,16776704), (1675,16776960),
  (2132,16777088), (1024,16777152), (652,16777184), (2010,16777200), (1767,16777208), (1497,16777212),
  (1715,16777214), (1408,16777215), (471,16777215), (978,16777215), (1563,16777215), (1141,16777215),
  (2048,16777215), (1811,16777215), (785,16777215), (607,16777215), (1956,16777215), (73,16777215),
  (1413,16777215), (1214,16777215), (146,16777215), (219,16777215), (438,16777215), (0,0),
  (1771,16777215), (1990,16777215), (2063,16777215), (995,16777215), (796,16777215), (2136,16777215),
  (253,16777215), (1602,16777215), (1424,16777215), (398,16777215), (161,16777215), (1068,16777215),
  (646,16777215), (1231,16777215), (1738,16777215), (801,16777215), (494,8388607), (712,4194303),
  (442,2097151), (199,1048575), (1557,524287), (1185,262143), (77,131071), (534,65535),
  (601,32767), (323,16383), (1211,8191), (1720,4095), (1356,2047), (869,1023),
  (1126,511), (1505,255), (790,127), (247,63), (1376,31), (356,15),
  (824,7), (221,3), (1688,1), (1204,0), (1013,0), (1883,0),
  (1120,0), (1697,0), (2052,0), (1143,0)]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem ok47 : s47.Valid 24 7 := by decide +kernel

noncomputable def s59 : Sieve := ⟨59,11,5,
  [
  (0,0), (34,0), (17,0), (31,0), (38,0), (54,0),
  (45,0), (47,0), (19,0), (30,0), (27,0), (46,0),
  (52,0), (48,0), (53,0), (18,0), (39,0), (2,0),
  (15,0), (8,0), (43,0), (55,0), (23,0), (22,0),
  (26,0), (58,0), (24,0), (10,0), (56,0), (50,0),
  (9,0), (3,0), (49,0), (35,0), (1,0), (33,0),
  (37,0), (36,0), (4,0), (16,0), (51,0), (44,0),
  (57,0), (20,0), (41,0), (6,0), (11,0), (7,0),
  (13,0), (32,0), (29,0), (40,0), (12,0), (14,0),
  (5,0), (21,0), (28,0), (42,0), (25,0), (0,0),
  (34,0), (17,0), (31,0), (38,0), (54,0), (45,0),
  (47,0), (19,8388608), (30,12582912), (27,14680064), (46,15728640), (52,16252928),
  (48,16515072), (53,16646144), (18,16711680), (39,16744448), (2,16760832), (15,16769024),
  (8,16773120), (43,16775168), (55,16776192), (23,16776704), (22,16776960), (26,16777088),
  (58,16777152), (24,16777184), (10,16777200), (56,16777208), (50,8388604), (9,4194302),
  (3,2097151), (49,1048575), (35,524287), (1,262143), (33,131071), (37,65535),
  (36,32767), (4,16383), (16,8191), (51,4095), (44,2047), (57,1023),
  (20,511), (41,255), (6,127), (11,63), (7,31), (13,15),
  (32,7), (29,3), (40,1), (12,0), (14,0), (5,0),
  (21,0), (28,0), (42,0), (25,0)],
  [
  (0,0), (1568,0), (2023,0), (1624,0), (451,0), (1942,0),
  (2110,0), (2820,0), (2261,8388608), (148,12582912), (1856,14680064), (3055,15728640),
  (3120,16252928), (1523,16515072), (938,16646144), (1434,16711680), (334,16744448), (1005,16760832),
  (605,16769024), (185,16773120), (279,16775168), (1294,16776192), (200,16776704), (2913,16776960),
  (1206,16777088), (1651,16777152), (1912,16777184), (2842,16777200), (351,16777208), (1407,16777212),
  (3136,16777214), (3248,16777215), (403,16777215), (2159,16777215), (296,16777215), (2629,16777215),
  (3046,16777215), (2868,16777215), (2010,16777215), (370,16777215), (2588,16777215), (2345,16777215),
  (3302,16777215), (2203,16777215), (2814,16777215), (3015,16777215), (837,16777215), (1777,16777215),
  (2255,16777215), (740,16777215), (1209,16777215), (925,16777215), (2549,16777215), (73,16777215),
  (1480,16777215), (1850,16777215), (146,16777215), (219,16777215), (438,16777215), (0,0),
  (3043,16777215), (3262,16777215), (3335,16777215), (1631,16777215), (2001,16777215), (3408,16777215),
  (932,16777215), (2556,16777215), (2272,16777215), (2741,16777215), (1226,16777215), (1704,16777215),
  (2644,16777215), (466,16777215), (667,16777215), (1278,16777215), (179,16777215), (1136,16777215),
  (893,16777215), (3111,16777215), (1471,16777215), (613,16777215), (435,16777215), (852,16777215),
  (3185,16777215), (1322,16777215), (3078,16777215), (233,16777215), (345,8388607), (2074,4194303),
  (3130,2097151), (639,1048575), (1569,524287), (1830,262143), (2275,131071), (568,65535),
  (3281,32767), (2187,16383), (3202,8191), (3296,4095), (2876,2047), (2476,1023),
  (3147,511), (2047,255), (2543,127), (1958,63), (361,31), (426,15),
  (1625,7), (3333,3), (1220,1), (661,0), (1371,0), (1539,0),
  (3030,0), (1857,0), (1458,0), (1913,0)]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem ok59 : s59.Valid 24 7 := by decide +kernel

noncomputable def s67 : Sieve := ⟨67,11,5,
  [
  (0,0), (34,0), (17,0), (56,0), (42,0), (47,0),
  (28,0), (24,0), (21,0), (41,0), (57,0), (64,0),
  (14,0), (49,0), (12,0), (38,0), (44,0), (2,0),
  (54,0), (30,0), (62,0), (8,0), (32,0), (51,0),
  (7,0), (63,0), (58,0), (36,0), (6,0), (52,0),
  (19,0), (40,0), (22,0), (66,0), (1,0), (45,0),
  (27,0), (48,0), (15,0), (61,0), (31,0), (9,0),
  (4,0), (60,0), (16,0), (35,0), (59,0), (5,0),
  (37,0), (13,0), (65,0), (23,0), (29,0), (55,0),
  (18,0), (53,0), (3,0), (10,0), (26,0), (46,0),
  (43,0), (39,0), (20,0), (25,0), (11,0), (50,0),
  (33,0), (0,0), (34,0), (17,0), (56,0), (42,0),
  (47,0), (28,0), (24,0), (21,8388608), (41,12582912), (57,14680064),
  (64,15728640), (14,16252928), (49,16515072), (12,16646144), (38,16711680), (44,16744448),
  (2,16760832), (54,16769024), (30,16773120), (62,16775168), (8,16776192), (32,16776704),
  (51,16776960), (7,16777088), (63,16777152), (58,16777184), (36,16777200), (6,16777208),
  (52,16777212), (19,16777214), (40,16777215), (22,16777215), (66,16777215), (1,16777215),
  (45,16777215), (27,16777215), (48,8388607), (15,4194303), (61,2097151), (31,1048575),
  (9,524287), (4,262143), (60,131071), (16,65535), (35,32767), (59,16383),
  (5,8191), (37,4095), (13,2047), (65,1023), (23,511), (29,255),
  (55,127), (18,63), (53,31), (3,15), (10,7), (26,3),
  (46,1), (43,0), (39,0), (20,0), (25,0), (11,0),
  (50,0), (33,0)],
  [
  (0,0), (2379,0), (620,0), (4277,0), (1851,0), (650,0),
  (2574,0), (2168,0), (2433,8388608), (1314,12582912), (392,14680064), (399,15728640),
  (1957,16252928), (4404,16515072), (4233,16646144), (775,16711680), (4399,16744448), (806,16760832),
  (456,16769024), (2710,16773120), (1335,16775168), (3023,16776192), (4387,16776704), (1324,16776960),
  (1146,16777088), (532,16777152), (326,16777184), (3252,16777200), (4026,16777208), (588,16777212),
  (3637,16777214), (2117,16777215), (2434,16777215), (4354,16777215), (269,16777215), (4065,16777215),
  (1300,16777215), (4336,16777215), (2628,16777215), (798,16777215), (4319,16777215), (1550,16777215),
  (1612,16777215), (931,16777215), (1557,16777215), (2648,16777215), (1064,16777215), (2015,16777215),
  (1176,16777215), (4234,16777215), (4219,16777215), (3641,16777215), (4183,16777215), (1596,16777215),
  (3100,16777215), (1862,16777215), (807,16777215), (4030,16777215), (3979,16777215), (2793,16777215),
  (3192,16777215), (3724,16777215), (3571,16777215), (1097,16777215), (2959,16777215), (2194,16777215),
  (4388,16777215), (0,0), (101,16777215), (2295,16777215), (1530,16777215), (3392,16777215),
  (918,16777215), (765,16777215), (1297,16777215), (1696,16777215), (510,16777215), (459,16777215),
  (3682,16777215), (2627,16777215), (1389,16777215), (2893,16777215), (306,16777215), (848,16777215),
  (270,16777215), (255,16777215), (3313,16777215), (2474,16777215), (3425,16777215), (1841,16777215),
  (2932,16777215), (3558,16777215), (2877,16777215), (2939,16777215), (170,16777215), (3691,16777215),
  (1861,16777215), (153,16777215), (3189,16777215), (424,16777215), (4220,16777215), (135,16777215),
  (2055,16777215), (2372,16777215), (852,8388607), (3901,4194303), (463,2097151), (1237,1048575),
  (4163,524287), (3957,262143), (3343,131071), (3165,65535), (102,32767), (1466,16383),
  (3154,8191), (1779,4095), (4033,2047), (3683,1023), (90,511), (3714,255),
  (256,127), (85,63), (2532,31), (4090,15), (4097,7), (3175,3),
  (2056,1), (2321,0), (1915,0), (3839,0), (2638,0), (212,0),
  (3869,0), (2110,0)]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem ok67 : s67.Valid 24 7 := by decide +kernel

noncomputable def s71 : Sieve := ⟨71,11,4,
  [
  (0,0), (15,0), (43,0), (5,0), (57,0), (3,0),
  (38,0), (63,0), (64,0), (49,0), (37,0), (53,0),
  (19,0), (23,0), (67,0), (1,0), (32,0), (51,0),
  (60,0), (12,0), (54,0), (21,0), (62,0), (13,0),
  (45,0), (29,0), (47,0), (40,0), (69,0), (25,0),
  (36,0), (44,0), (16,0), (65,0), (61,0), (41,0),
  (30,0), (10,0), (6,0), (55,0), (27,0), (35,0),
  (46,0), (2,0), (31,0), (24,0), (42,0), (26,0),
  (58,0), (9,0), (50,0), (17,0), (59,0), (11,0),
  (20,0), (39,0), (70,0), (4,0), (48,0), (52,0),
  (18,0), (34,0), (22,0), (7,0), (8,0), (33,0),
  (68,0), (14,0), (66,0), (28,0), (56,0), (0,0),
  (15,0), (43,0), (5,0), (57,0), (3,0), (38,0),
  (63,0), (64,8388608), (49,12582912), (37,14680064), (53,15728640), (19,16252928),
  (23,16515072), (67,16646144), (1,16711680), (32,16744448), (51,16760832), (60,16769024),
  (12,16773120), (54,16775168), (21,16776192), (62,16776704), (13,16776960), (45,16777088),
  (29,16777152), (47,16777184), (40,16777200), (69,16777208), (25,16777212), (36,16777214),
  (44,16777215), (16,16777215), (65,16777215), (61,16777215), (41,16777215), (30,16777215),
  (10,16777215), (6,16777215), (55,16777215), (27,16777215), (35,8388607), (46,4194303),
  (2,2097151), (31,1048575), (24,524287), (42,262143), (26,131071), (58,65535),
  (9,32767), (50,16383), (17,8191), (59,4095), (11,2047), (20,1023),
  (39,511), (70,255), (4,127), (48,63), (52,31), (18,15),
  (34,7), (22,3), (7,1), (8,0), (33,0), (68,0),
  (14,0), (66,0), (28,0), (56,0)],
  [
  (0,0), (3139,0), (43,0), (2490,0), (270,0), (3482,0),
  (4156,0), (4536,0), (4608,8388608), (617,12582912), (5007,14680064), (2822,15728640),
  (4066,16252928), (2224,16515072), (848,16646144), (143,16711680), (2162,16744448), (335,16760832),
  (912,16769024), (154,16773120), (3320,16775168), (1370,16776192), (3044,16776704), (1007,16776960),
  (2530,16777088), (2585,16777152), (402,16777184), (182,16777200), (69,16777208), (1871,16777212),
  (3515,16777214), (4233,16777215), (3566,16777215), (1272,16777215), (3895,16777215), (3023,16777215),
  (1237,16777215), (4980,16777215), (1923,16777215), (4031,16777215), (1234,16777215), (603,16777215),
  (4448,16777215), (286,16777215), (670,16777215), (308,16777215), (2740,16777215), (2014,16777215),
  (129,16777215), (364,16777215), (3742,16777215), (3425,16777215), (2544,16777215), (1005,16777215),
  (4919,16777215), (3021,16777215), (1206,16777215), (572,16777215), (616,16777215), (4028,16777215),
  (728,16777215), (1809,16777215), (2010,16777215), (1001,16777215), (1144,16777215), (3015,16777215),
  (3618,16777215), (2002,16777215), (989,16777215), (4004,16777215), (2967,16777215), (0,0),
  (2074,16777215), (1037,16777215), (4052,16777215), (3039,16777215), (1423,16777215), (2026,16777215),
  (3897,16777215), (4040,16777215), (3031,16777215), (3232,16777215), (4313,16777215), (1013,16777215),
  (4425,16777215), (4469,16777215), (3835,16777215), (2020,16777215), (122,16777215), (4036,16777215),
  (2497,16777215), (1616,16777215), (1299,16777215), (4677,16777215), (4912,16777215), (3027,16777215),
  (2301,16777215), (4733,16777215), (4371,16777215), (4755,16777215), (593,16777215), (4438,16777215),
  (3807,16777215), (1010,16777215), (3118,16777215), (61,16777215), (3804,16777215), (2018,16777215),
  (1146,16777215), (3769,16777215), (1475,16777215), (808,16777215), (1526,8388607), (3170,4194303),
  (4972,2097151), (4859,1048575), (4639,524287), (2456,262143), (2511,131071), (4034,65535),
  (1997,32767), (3671,16383), (1721,8191), (4887,4095), (4129,2047), (4706,1023),
  (2879,511), (4898,255), (4193,127), (2817,63), (975,31), (2219,15),
  (34,7), (4424,3), (433,1), (505,0), (885,0), (1559,0),
  (4771,0), (2551,0), (4998,0), (1902,0)]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem ok71 : s71.Valid 24 7 := by decide +kernel

noncomputable def s79 : Sieve := ⟨79,10,4,
  [
  (0,0), (22,0), (11,0), (60,0), (45,0), (36,0),
  (30,0), (37,0), (62,0), (20,0), (18,0), (2,0),
  (15,0), (26,0), (58,0), (12,0), (31,0), (71,0),
  (10,0), (76,0), (9,0), (65,0), (1,0), (25,0),
  (47,0), (23,0), (13,0), (33,0), (29,0), (28,0),
  (6,0), (16,0), (55,0), (27,0), (75,0), (39,0),
  (5,0), (7,0), (38,0), (35,0), (44,0), (41,0),
  (72,0), (74,0), (40,0), (4,0), (52,0), (24,0),
  (63,0), (73,0), (51,0), (50,0), (46,0), (66,0),
  (56,0), (32,0), (54,0), (78,0), (14,0), (70,0),
  (3,0), (69,0), (8,0), (48,0), (67,0), (21,0),
  (53,0), (64,0), (77,0), (61,0), (59,0), (17,0),
  (42,0), (49,0), (43,0), (34,0), (19,0), (68,0),
  (57,0), (0,0), (22,0), (11,0), (60,0), (45,0),
  (36,0), (30,0), (37,0), (62,8388608), (20,12582912), (18,14680064),
  (2,15728640), (15,16252928), (26,16515072), (58,16646144), (12,16711680), (31,16744448),
  (71,16760832), (10,16769024), (76,16773120), (9,16775168), (65,16776192), (1,16776704),
  (25,16776960), (47,16777088), (23,16777152), (13,16777184), (33,16777200), (29,16777208),
  (28,16777212), (6,16777214), (16,16777215), (55,16777215), (27,16777215), (75,16777215),
  (39,16777215), (5,16777215), (7,16777215), (38,16777215), (35,16777215), (44,16777215),
  (41,16777215), (72,16777215), (74,16777215), (40,16777215), (4,16777215), (52,16777215),
  (24,16777215), (63,16777215), (73,8388607), (51,4194303), (50,2097151), (46,1048575),
  (66,524287), (56,262143), (32,131071), (54,65535), (78,32767), (14,16383),
  (70,8191), (3,4095), (69,2047), (8,1023), (48,511), (67,255),
  (21,127), (53,63), (64,31), (77,15), (61,7), (59,3),
  (17,1), (42,0), (49,0), (43,0), (34,0), (19,0),
  (68,0), (57,0)],
  [
  (0,0), (4920,0), (5146,0), (4721,0), (124,0), (6198,0),
  (5086,0), (5330,0), (1010,8388608), (1916,12582912), (4205,14680064), (871,15728640),
  (884,16252928), (1843,16515072), (5904,16646144), (4436,16711680), (742,16744448), (150,16760832),
  (2301,16769024), (155,16773120), (2379,16775168), (1882,16776192), (2134,16776704), (2395,16776960),
  (4708,16777088), (2946,16777152), (882,16777184), (1139,16777200), (5322,16777208), (186,16777212),
  (954,16777214), (1754,16777215), (5111,16777215), (3187,16777215), (2287,16777215), (5885,16777215),
  (6167,16777215), (1113,16777215), (3119,16777215), (3353,16777215), (3599,16777215), (3201,16777215),
  (6155,16777215), (4419,16777215), (3832,16777215), (1742,16777215), (3686,16777215), (2631,16777215),
  (300,16777215), (310,16777215), (3764,16777215), (4790,16777215), (5892,16777215), (2278,16777215),
  (372,16777215), (3508,16777215), (133,16777215), (5529,16777215), (2226,16777215), (465,16777215),
  (161,16777215), (2597,16777215), (3484,16777215), (5262,16777215), (620,16777215), (3339,16777215),
  (4556,16777215), (775,16777215), (4817,16777215), (930,16777215), (5194,16777215), (4283,16777215),
  (437,16777215), (1550,16777215), (1860,16777215), (2325,16777215), (3100,16777215), (4650,16777215),
  (3059,16777215), (0,0), (3182,16777215), (1591,16777215), (3141,16777215), (3916,16777215),
  (4381,16777215), (4691,16777215), (5804,16777215), (1958,16777215), (1047,16777215), (5311,16777215),
  (1424,16777215), (5466,16777215), (1685,16777215), (2902,16777215), (5621,16777215), (979,16777215),
  (2757,16777215), (3644,16777215), (6080,16777215), (5776,16777215), (4015,16777215), (712,16777215),
  (6108,16777215), (2733,16777215), (5869,16777215), (3963,16777215), (349,16777215), (1451,16777215),
  (2477,16777215), (5931,16777215), (5941,16777215), (3610,16777215), (2555,16777215), (4499,16777215),
  (2409,16777215), (1822,16777215), (86,16777215), (3040,16777215), (2642,16777215), (2888,16777215),
  (3122,16777215), (5128,16777215), (74,16777215), (356,16777215), (3954,16777215), (3054,16777215),
  (1130,16777215), (4487,16777215), (5287,8388607), (6055,4194303), (919,2097151), (5102,1048575),
  (5359,524287), (3295,262143), (1533,131071), (3846,65535), (4107,32767), (4359,16383),
  (3862,8191), (6086,4095), (3940,2047), (6091,1023), (5499,511), (1805,255),
  (337,127), (4398,63), (5357,31), (5370,15), (2036,7), (4325,3),
  (5231,1), (911,0), (1155,0), (43,0), (6117,0), (1520,0),
  (1095,0), (1321,0)]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem ok79 : s79.Valid 24 7 := by decide +kernel

noncomputable def s83 : Sieve := ⟨83,10,4,
  [
  (0,0), (56,0), (28,0), (74,0), (14,0), (61,0),
  (37,0), (8,0), (7,0), (80,0), (72,0), (73,0),
  (60,0), (49,0), (4,0), (48,0), (45,0), (57,0),
  (40,0), (51,0), (36,0), (58,0), (78,0), (71,0),
  (30,0), (62,0), (66,0), (82,0), (2,0), (42,0),
  (24,0), (50,0), (64,0), (52,0), (70,0), (68,0),
  (20,0), (6,0), (67,0), (44,0), (18,0), (54,0),
  (29,0), (65,0), (39,0), (16,0), (77,0), (63,0),
  (15,0), (13,0), (31,0), (19,0), (33,0), (59,0),
  (41,0), (81,0), (1,0), (17,0), (21,0), (53,0),
  (12,0), (5,0), (25,0), (47,0), (32,0), (43,0),
  (26,0), (38,0), (35,0), (79,0), (34,0), (23,0),
  (10,0), (11,0), (3,0), (76,0), (75,0), (46,0),
  (22,0), (69,0), (9,0), (55,0), (27,0), (0,0),
  (56,0), (28,0), (74,0), (14,0), (61,0), (37,0),
  (8,0), (7,8388608), (80,12582912), (72,14680064), (73,15728640), (60,16252928),
  (49,16515072), (4,16646144), (48,16711680), (45,16744448), (57,16760832), (40,16769024),
  (51,16773120), (36,16775168), (58,16776192), (78,16776704), (71,16776960), (30,16777088),
  (62,16777152), (66,16777184), (82,16777200), (2,16777208), (42,16777212), (24,16777214),
  (50,16777215), (64,16777215), (52,16777215), (70,16777215), (68,16777215), (20,16777215),
  (6,16777215), (67,16777215), (44,16777215), (18,16777215), (54,16777215), (29,16777215),
  (65,16777215), (39,16777215), (16,16777215), (77,16777215), (63,16777215), (15,16777215),
  (13,16777215), (31,16777215), (19,16777215), (33,16777215), (59,8388607), (41,4194303),
  (81,2097151), (1,1048575), (17,524287), (21,262143), (53,131071), (12,65535),
  (5,32767), (25,16383), (47,8191), (32,4095), (43,2047), (26,1023),
  (38,511), (35,255), (79,127), (34,63), (23,31), (10,15),
  (11,7), (3,3), (76,1), (75,0), (46,0), (22,0),
  (69,0), (9,0), (55,0), (27,0)],
  [
  (0,0), (6032,0), (1854,0), (4805,0), (4081,0), (4045,0),
  (4187,0), (3245,0), (2829,8388608), (1657,12582912), (736,14680064), (3808,15728640),
  (5123,16252928), (2539,16515072), (3075,16646144), (4032,16711680), (4195,16744448), (6033,16760832),
  (4854,16769024), (4284,16773120), (4352,16775168), (6200,16776192), (2236,16776704), (1814,16776960),
  (4180,16777088), (1639,16777152), (6623,16777184), (4896,16777200), (4484,16777208), (2781,16777212),
  (6083,16777214), (2623,16777215), (5376,16777215), (799,16777215), (2643,16777215), (5712,16777215),
  (850,16777215), (1168,16777215), (4715,16777215), (5605,16777215), (3172,16777215), (6528,16777215),
  (5175,16777215), (2721,16777215), (1201,16777215), (6490,16777215), (3314,16777215), (727,16777215),
  (5078,16777215), (1175,16777215), (5177,16777215), (1679,16777215), (5511,16777215), (3628,16777215),
  (3278,16777215), (2903,16777215), (5562,16777215), (5246,16777215), (1598,16777215), (4535,16777215),
  (2336,16777215), (4321,16777215), (6167,16777215), (5442,16777215), (6091,16777215), (1454,16777215),
  (2350,16777215), (3358,16777215), (367,16777215), (5806,16777215), (3603,16777215), (2181,16777215),
  (1753,16777215), (3995,16777215), (2908,16777215), (6716,16777215), (4723,16777215), (4362,16777215),
  (1101,16777215), (6543,16777215), (1835,16777215), (6197,16777215), (5505,16777215), (0,0),
  (1384,16777215), (692,16777215), (5054,16777215), (346,16777215), (5788,16777215), (2527,16777215),
  (2166,16777215), (173,16777215), (3981,16777215), (2894,16777215), (5136,16777215), (4708,16777215),
  (3286,16777215), (1083,16777215), (6522,16777215), (3531,16777215), (4539,16777215), (5435,16777215),
  (798,16777215), (1447,16777215), (722,16777215), (2568,16777215), (4553,16777215), (2354,16777215),
  (5291,16777215), (1643,16777215), (1327,16777215), (3986,16777215), (3611,16777215), (3261,16777215),
  (1378,16777215), (5210,16777215), (1712,16777215), (5714,16777215), (1811,16777215), (6162,16777215),
  (3575,16777215), (399,16777215), (5688,16777215), (4168,16777215), (1714,16777215), (361,16777215),
  (3717,16777215), (1284,16777215), (2174,16777215), (5721,16777215), (6039,16777215), (1177,16777215),
  (4246,16777215), (6090,16777215), (1513,16777215), (4266,16777215), (806,8388607), (4108,4194303),
  (2405,2097151), (1993,1048575), (266,524287), (5250,262143), (2709,131071), (5075,65535),
  (4653,32767), (689,16383), (2537,8191), (2605,4095), (2035,2047), (856,1023),
  (2694,511), (2857,255), (3814,127), (4350,63), (1766,31), (3081,15),
  (6153,7), (5232,3), (4060,1), (3644,0), (2702,0), (2844,0),
  (2808,0), (2084,0), (5035,0), (857,0)]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem ok83 : s83.Valid 24 7 := by decide +kernel

noncomputable def s103 : Sieve := ⟨103,10,3,
  [
  (0,0), (56,0), (28,0), (53,0), (14,0), (73,0),
  (78,0), (8,0), (7,0), (52,0), (88,0), (80,0),
  (39,0), (36,0), (4,0), (93,0), (55,0), (76,0),
  (26,0), (68,0), (44,0), (37,0), (40,0), (92,0),
  (71,0), (97,0), (18,0), (86,0), (2,0), (41,0),
  (98,0), (45,0), (79,0), (61,0), (38,0), (84,0),
  (13,0), (21,0), (34,0), (12,0), (22,0), (29,0),
  (70,0), (54,0), (20,0), (31,0), (46,0), (102,0),
  (87,0), (60,0), (100,0), (94,0), (9,0), (3,0),
  (43,0), (16,0), (1,0), (57,0), (72,0), (83,0),
  (49,0), (33,0), (74,0), (81,0), (91,0), (69,0),
  (82,0), (90,0), (19,0), (65,0), (42,0), (24,0),
  (58,0), (5,0), (62,0), (101,0), (17,0), (85,0),
  (6,0), (32,0), (11,0), (63,0), (66,0), (59,0),
  (35,0), (77,0), (27,0), (48,0), (10,0), (99,0),
  (67,0), (64,0), (23,0), (15,0), (51,0), (96,0),
  (95,0), (25,0), (30,0), (89,0), (50,0), (75,0),
  (47,0), (0,0), (56,0), (28,0), (53,0), (14,0),
  (73,0), (78,0), (8,0), (7,8388608), (52,12582912), (88,14680064),
  (80,15728640), (39,16252928), (36,16515072), (4,16646144), (93,16711680), (55,16744448),
  (76,16760832), (26,16769024), (68,16773120), (44,16775168), (37,16776192), (40,16776704),
  (92,16776960), (71,16777088), (97,16777152), (18,16777184), (86,16777200), (2,16777208),
  (41,16777212), (98,16777214), (45,16777215), (79,16777215), (61,16777215), (38,16777215),
  (84,16777215), (13,16777215), (21,16777215), (34,16777215), (12,16777215), (22,16777215),
  (29,16777215), (70,16777215), (54,16777215), (20,16777215), (31,16777215), (46,16777215),
  (102,16777215), (87,16777215), (60,16777215), (100,16777215), (94,16777215), (9,16777215),
  (3,16777215), (43,16777215), (16,16777215), (1,16777215), (57,16777215), (72,16777215),
  (83,16777215), (49,16777215), (33,16777215), (74,16777215), (81,16777215), (91,16777215),
  (69,16777215), (82,16777215), (90,16777215), (19,16777215), (65,16777215), (42,16777215),
  (24,16777215), (58,16777215), (5,8388607), (62,4194303), (101,2097151), (17,1048575),
  (85,524287), (6,262143), (32,131071), (11,65535), (63,32767), (66,16383),
  (59,8191), (35,4095), (77,2047), (27,1023), (48,511), (10,255),
  (99,127), (67,63), (64,31), (23,15), (15,7), (51,3),
  (96,1), (95,0), (25,0), (30,0), (89,0), (50,0),
  (75,0), (47,0)],
  [
  (0,0), (365,0), (4045,0), (3555,0), (1662,0), (2545,0),
  (5743,0), (2377,0), (2067,8388608), (9425,12582912), (1427,14680064), (8938,15728640),
  (5189,16252928), (3950,16515072), (4948,16646144), (4522,16711680), (6647,16744448), (3887,16760832),
  (438,16769024), (1201,16773120), (10035,16775168), (10028,16776192), (9104,16776704), (7096,16776960),
  (4500,16777088), (7822,16777152), (5168,16777184), (5236,16777200), (4740,16777208), (9105,16777212),
  (510,16777214), (10242,16777215), (6053,16777215), (3563,16777215), (8381,16777215), (5852,16777215),
  (5781,16777215), (2493,16777215), (3021,16777215), (8870,16777215), (8674,16777215), (7445,16777215),
  (1306,16777215), (5925,16777215), (8363,16777215), (4666,16777215), (3445,16777215), (7106,16777215),
  (9357,16777215), (3047,16777215), (3705,16777215), (1124,16777215), (730,16777215), (7110,16777215),
  (5090,16777215), (4754,16777215), (8241,16777215), (7267,16777215), (7900,16777215), (9044,16777215),
  (7774,16777215), (2402,16777215), (9447,16777215), (3583,16777215), (5035,16777215), (10472,16777215),
  (7601,16777215), (9875,16777215), (7126,16777215), (1095,16777215), (4986,16777215), (7131,16777215),
  (4281,16777215), (1241,16777215), (9332,16777215), (3603,16777215), (6094,16777215), (2248,16777215),
  (3611,16777215), (9508,16777215), (3925,16777215), (7479,16777215), (4804,16777215), (7166,16777215),
  (10335,16777215), (9141,16777215), (2190,16777215), (3653,16777215), (2482,16777215), (7206,16777215),
  (4496,16777215), (8407,16777215), (4349,16777215), (3723,16777215), (7673,16777215), (7306,16777215),
  (3803,16777215), (6205,16777215), (7446,16777215), (4003,16777215), (1801,16777215), (8006,16777215),
  (5403,16777215), (0,0), (5206,16777215), (2603,16777215), (8808,16777215), (6606,16777215),
  (3163,16777215), (4404,16777215), (6806,16777215), (3303,16777215), (2936,16777215), (6886,16777215),
  (6260,16777215), (2202,16777215), (6113,16777215), (3403,16777215), (8127,16777215), (6956,16777215),
  (8419,16777215), (1468,16777215), (274,16777215), (3443,16777215), (5805,16777215), (3130,16777215),
  (6684,16777215), (1101,16777215), (6998,16777215), (8361,16777215), (4515,16777215), (7006,16777215),
  (1277,16777215), (9368,16777215), (6328,16777215), (3478,16777215), (5623,16777215), (9514,16777215),
  (3483,16777215), (734,16777215), (3008,16777215), (137,16777215), (5574,16777215), (7026,16777215),
  (1162,16777215), (8207,16777215), (2835,16777215), (1565,16777215), (2709,16777215), (3342,16777215),
  (2368,16777215), (5855,16777215), (5519,16777215), (3499,16777215), (9879,16777215), (9485,16777215),
  (6904,16777215), (7562,16777215), (1252,16777215), (3503,16777215), (7164,16777215), (5943,16777215),
  (2246,16777215), (4684,16777215), (9303,16777215), (3164,16777215), (1935,16777215), (1739,16777215),
  (7588,16777215), (8116,16777215), (4828,16777215), (4757,16777215), (2228,16777215), (7046,16777215),
  (4556,16777215), (367,16777215), (10099,8388607), (1504,4194303), (5869,2097151), (5373,1048575),
  (5441,524287), (2787,262143), (6109,131071), (3513,65535), (1505,32767), (581,16383),
  (574,8191), (9408,4095), (10171,2047), (6722,1023), (3962,511), (6087,255),
  (5661,127), (6659,63), (5420,31), (1671,15), (9182,7), (1184,3),
  (8542,1), (8232,0), (4866,0), (8064,0), (8947,0), (7054,0),
  (6564,0), (10244,0)]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem ok103 : s103.Valid 24 7 := by decide +kernel

noncomputable def checks : List Sieve := [s23, s43, s47, s59, s67, s71, s79, s83, s103]
theorem check_valid : ∀ z ∈ checks, z.Valid 24 7 := by
  simp only [checks, List.mem_cons, List.not_mem_nil, or_false]
  intro z h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok23
  · exact ok43
  · exact ok47
  · exact ok59
  · exact ok67
  · exact ok71
  · exact ok79
  · exact ok83
  · exact ok103

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part0 : List Entry := [
  (31, [(23566,5,1,227,0), (31885,2,1,163,0), (35349,5,1,179,0), (48581,1,1,179,0), (58284,2,1,131,0), (74734,5,1,683,0)]),
  (713, [
   [(6,3,5,211,0), (107,8,1,179,0), (369,10,1,107,0), (393,3,1,151,0), (811,7,1,167,0), (1167,1,1,379,0), (1580,3,1,163,0), (1846,9,1,43,0), (2397,1,1,223,0), (2586,7,1,139,0), (2739,6,1,139,0), (2786,13,1,107,0), (2868,9,1,223,0), (2998,1,1,571,0), (3041,1,1,199,0), (3268,1,1,919,0), (3525,6,1,199,0), (3673,1,1,167,0), (3728,2,1,1103,0), (3760,9,1,223,0), (3895,9,1,271,0), (4294,9,1,103,0), (4385,8,1,199,0), (5251,3,1,283,0), (5694,4,1,251,0)],
   [(5734,20,1,199,0), (5803,4,1,167,0), (5923,7,1,107,0), (6283,1,1,523,0), (6328,4,1,367,0), (6431,2,1,239,0), (6450,1,1,491,0), (6499,7,1,587,0), (6621,2,1,827,0), (6940,13,1,719,0), (7273,3,1,127,0), (7507,17,1,523,0), (7568,4,1,223,0), (7611,2,1,151,0), (7863,1,1,107,0), (8084,7,1,619,0), (8157,2,1,191,0), (8283,2,1,359,0), (8473,2,1,487,0), (8898,1,1,523,0), (8951,5,1,167,0), (8969,4,1,199,0), (9213,3,1,283,0), (9526,6,1,463,0), (9528,5,1,347,0)],
   [(10325,3,1,107,0), (10369,3,1,179,0), (10449,1,1,631,0), (10464,24,1,43,0), (10477,1,1,251,0), (10489,7,1,191,0), (10546,6,1,223,0), (10560,7,1,619,0), (10965,2,1,263,0), (11530,9,1,887,0), (11549,1,1,131,0), (11550,3,1,191,0), (12379,4,1,139,0), (12465,3,1,107,0), (12642,7,1,127,0), (12686,8,1,107,0), (12704,4,1,379,0), (12932,2,1,191,0), (12943,2,1,139,0), (14257,2,1,107,0), (14411,1,1,743,0), (14430,11,1,359,0), (14512,3,1,127,0), (14557,2,1,151,0), (14675,1,1,347,0)],
   [(14676,2,1,619,0), (14709,8,1,859,0), (14727,4,1,1187,0), (15087,15,1,283,0), (15733,2,1,227,0), (15973,10,1,599,0), (16371,2,1,599,0), (16794,8,1,191,0), (17093,1,1,607,0), (17202,8,1,43,0), (17378,13,1,379,0), (17397,6,1,463,0), (17858,5,1,107,0), (17933,3,1,443,0), (18157,14,1,251,0), (18275,5,1,823,0), (18299,8,1,431,0), (18836,2,1,563,0), (19707,1,1,491,0), (19883,8,1,311,0), (20039,1,1,167,0), (20070,6,1,271,0), (20146,11,1,223,0), (20160,9,1,47,0), (20437,2,1,983,0)],
   [(20680,2,1,827,0), (20962,4,1,1123,0), (21030,1,1,383,0), (21373,2,1,1019,0), (21401,8,1,223,0), (21407,10,1,43,0), (21544,9,1,311,0), (21549,5,1,239,0), (21849,4,1,1187,0), (22084,2,1,131,0), (22434,13,1,43,0), (22576,10,1,1171,0), (22631,14,1,811,0), (22646,5,1,743,0), (22810,6,1,439,0), (23085,2,1,503,0), (23089,1,1,127,0), (23200,2,1,431,0), (23328,1,1,383,0), (23837,8,1,499,0), (24251,1,1,223,0), (24814,7,1,191,0), (25443,4,1,347,0), (25487,6,1,223,0), (25628,7,1,523,0)],
   [(25633,3,1,139,0), (26055,1,1,191,0), (26157,1,1,523,0), (26270,8,1,83,0), (26524,8,1,127,0), (27790,8,1,479,0), (28128,1,1,827,0), (28170,12,1,211,0), (28545,1,1,491,0), (28559,3,1,683,0), (28573,2,1,719,0), (28615,1,1,367,0), (28823,2,1,887,0), (28920,1,1,191,0), (29425,8,1,823,0), (29454,2,1,1187,0), (29522,3,1,179,0), (29548,5,1,719,0), (29926,19,1,223,0), (29993,5,1,167,0), (30002,7,1,131,0), (30033,1,1,179,0), (30312,5,1,367,0), (30596,2,1,139,0), (30952,8,1,47,0)],
   [(31045,4,1,251,0), (31623,2,1,227,0), (31758,5,1,443,0), (31968,2,1,647,0), (32334,6,1,587,0), (32441,3,1,251,0), (32465,2,1,199,0), (32994,3,1,431,0), (33558,2,1,211,0), (34170,4,1,271,0), (34575,5,1,179,0), (34733,15,1,83,0), (35592,4,1,139,0), (35781,15,1,643,0), (36600,2,1,163,0), (36707,9,1,547,0), (36866,5,1,199,0), (36943,1,1,211,0), (37012,4,1,947,0), (37538,4,1,139,0), (37687,5,1,619,0), (37829,1,1,163,0), (38291,10,1,71,0), (38399,2,1,683,0), (38804,1,1,179,0)],
   [(39117,10,1,347,0), (39204,1,1,967,0), (39216,15,1,67,0), (39530,16,1,191,0), (39661,3,1,863,0), (40402,4,1,331,0), (40642,9,1,107,0), (40685,3,1,311,0), (41729,8,1,151,0), (41876,10,1,163,0), (42318,3,1,107,0), (42333,2,1,1103,0), (42444,1,1,263,0), (42548,4,1,971,0), (42676,5,1,163,0), (42834,2,1,311,0), (42970,1,1,263,0), (43040,1,1,199,0), (43114,9,1,263,0), (43140,4,1,347,0), (43147,2,1,107,0), (43331,1,1,683,0), (43346,4,1,283,0), (43817,1,1,139,0), (43897,2,1,211,0)],
   [(44086,6,1,127,0), (44181,4,1,347,0), (44211,2,1,503,0), (44290,13,1,47,0), (44585,2,1,367,0), (44697,1,1,683,0), (44744,2,1,967,0), (45293,2,1,631,0), (45784,2,1,191,0), (46154,5,1,787,0), (46458,1,1,139,0), (46978,2,1,863,0), (47020,1,1,199,0), (47303,1,1,619,0), (47408,6,1,163,0), (47712,6,1,271,0), (47745,2,1,823,0), (48026,14,1,43,0), (48037,1,1,227,0), (48206,10,1,643,0), (48214,1,1,199,0), (48381,2,1,151,0), (48450,6,1,227,0), (48605,1,1,271,0), (48873,14,1,907,0)],
   [(49222,2,1,139,0), (49324,12,1,647,0), (49664,2,1,379,0), (49973,7,1,163,0), (50009,9,1,211,0), (50376,7,1,839,0), (50396,4,1,191,0), (50691,2,1,227,0), (50907,6,1,167,0), (51054,1,1,331,0), (51526,10,1,1087,0), (51716,1,1,331,0), (51718,1,1,467,0), (51969,17,1,163,0), (52029,3,1,911,0), (52084,6,1,139,0), (52438,1,1,263,0), (52558,2,1,139,0), (52653,2,1,991,0), (52720,8,1,43,0), (52756,2,1,127,0), (52957,9,1,227,0), (53056,6,1,863,0), (53197,4,1,587,0), (53264,2,1,127,0)],
   [(53279,12,1,211,0), (53374,3,1,127,0), (53522,3,1,439,0), (53781,5,1,199,0), (53793,6,1,571,0), (53968,1,1,383,0), (54161,2,1,223,0), (54538,4,1,443,0), (54561,18,1,107,0), (54888,7,1,251,0), (55004,2,1,227,0), (55144,8,1,263,0), (55427,4,1,743,0), (55721,6,1,163,0), (56071,7,1,131,0), (56072,7,1,271,0), (56201,2,1,107,0), (56370,9,1,43,0), (56402,3,1,199,0), (56448,18,1,383,0), (56566,1,1,211,0), (56582,9,1,307,0), (56689,9,1,631,0), (56876,4,1,919,0), (56933,12,1,59,0)],
   [(56975,2,1,163,0), (57393,8,1,443,0), (57416,4,1,131,0), (57428,17,1,907,0), (57623,2,1,379,0), (58045,2,1,151,0), (58081,4,1,307,0), (58114,4,1,107,0), (58131,2,1,443,0), (58222,9,1,79,0), (58223,7,1,619,0), (58251,16,1,359,0), (58281,5,1,223,0), (58750,1,1,239,0), (58930,6,1,107,0), (59019,1,1,163,0), (59138,11,1,683,0), (59173,5,1,223,0), (59191,7,1,827,0), (59254,12,1,127,0), (59267,2,1,823,0), (59282,3,1,163,0), (59574,8,1,607,0), (59906,3,1,499,0), (59912,1,1,379,0)],
   [(59957,9,1,503,0), (60102,12,1,523,0), (60265,1,1,1123,0), (60455,9,1,43,0), (60632,8,1,43,0), (61083,2,1,647,0), (61964,14,1,67,0), (62006,3,1,107,0), (62136,8,1,739,0), (62173,3,1,199,0), (62504,15,1,1151,0), (62864,4,1,179,0), (63044,5,1,727,0), (63233,4,1,491,0), (63443,2,1,787,0), (63591,11,1,631,0), (63941,15,1,503,0), (64144,2,1,1087,0), (64678,16,1,83,0), (64813,23,1,223,0), (65637,5,1,283,0), (65704,16,1,167,0), (65811,6,1,1091,0), (65869,2,1,431,0), (65980,2,1,223,0)],
   [(66115,5,1,107,0), (66757,5,1,107,0), (66801,8,1,683,0), (67007,2,1,463,0), (67116,1,1,211,0), (67381,4,1,619,0), (67578,16,1,283,0), (67968,1,1,167,0), (68071,1,1,239,0), (68539,5,1,223,0), (68901,2,1,499,0), (68993,2,1,379,0), (69375,1,1,227,0), (69420,11,1,131,0), (69770,12,1,359,0), (69784,9,1,491,0), (69796,1,1,263,0), (70492,1,1,211,0), (70785,4,1,563,0), (71023,1,1,131,0), (71172,8,1,139,0), (71361,10,1,239,0), (71744,6,1,547,0), (71847,1,1,151,0), (71911,1,1,271,0)],
   [(72147,10,1,43,0), (72225,4,1,127,0), (72253,4,1,163,0), (72345,4,1,107,0), (72415,11,1,271,0), (72466,7,1,211,0), (72468,1,1,191,0), (72522,10,1,503,0), (72616,5,1,311,0), (72628,7,1,359,0), (72708,3,1,1091,0), (72806,15,1,607,0), (73444,2,1,971,0), (73455,3,1,107,0), (73525,6,1,239,0), (73596,7,1,1039,0), (73837,7,1,199,0), (74243,2,1,191,0), (74412,1,1,487,0), (74661,7,1,823,0), (74872,1,1,223,0), (74885,30,1,139,0), (75106,12,1,499,0), (75342,2,1,1051,0), (75816,8,1,107,0)],
   [(75847,1,1,503,0), (76288,1,1,191,0), (76578,6,1,743,0), (76588,1,1,379,0), (76852,2,1,107,0)]].flatten),
  (961, [(4862,5,1,163,0), (7810,1,1,383,0), (23555,17,1,71,0), (38710,9,1,307,0), (45685,6,1,863,0), (54125,6,1,191,0), (68266,8,1,47,0), (71384,3,1,199,0)]),
  (1333, [(4316,2,1,379,0), (5623,9,1,307,0), (14048,2,1,211,0), (18431,8,1,179,0), (19365,2,1,251,0), (20396,6,1,283,0), (28677,9,1,67,0), (30869,1,1,811,0), (31295,23,1,151,0), (31936,4,1,127,0), (33268,3,1,127,0), (44916,4,1,131,0), (53513,3,1,523,0), (53864,8,1,139,0), (54678,17,1,71,0), (55114,9,1,379,0), (56662,8,1,419,0), (58830,9,1,59,0), (61748,0,0,0,0), (61795,2,1,503,0), (64632,12,1,199,0), (64956,2,1,379,0), (67294,3,1,743,0), (69215,6,1,227,0), (70827,5,1,167,0), (76127,9,1,139,0)]),
  (1457, [
   [(556,2,1,419,0), (2979,3,1,499,0), (3304,9,1,43,0), (3833,4,1,283,0), (5281,13,1,179,0), (7211,2,1,151,0), (11611,2,1,239,0), (14163,4,1,563,0), (15740,4,1,107,0), (20380,5,1,1087,0), (25018,9,1,659,0), (25395,22,1,631,0), (28965,12,1,107,0), (30685,7,1,631,0), (31731,2,1,179,0), (38244,5,1,139,0), (41158,1,1,947,0), (43517,10,1,727,0), (45681,9,1,59,0), (46894,16,1,487,0), (49856,8,1,43,0), (53151,8,1,223,0), (56820,9,1,839,0), (58051,5,1,179,0), (59657,2,1,739,0)],
   [(68086,4,1,547,0), (70330,2,1,223,0), (71388,3,1,631,0), (75508,5,1,107,0), (76393,17,1,307,0), (76585,11,1,139,0)]].flatten),
  (1829, [(17198,1,1,127,0), (17716,1,1,223,0), (22447,1,1,1039,0), (28337,2,1,139,0), (30609,4,1,283,0), (35516,4,1,271,0), (35977,5,1,127,0), (39517,1,1,283,0), (40058,1,1,127,0), (43545,1,1,131,0), (55245,1,1,1063,0), (55386,4,1,163,0), (63251,2,1,971,0), (67723,8,1,139,0), (68012,7,1,107,0), (75462,9,1,179,0), (75720,8,1,263,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part0_ok : Checked (Cleared 24 31 checks part0) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part6 : List Entry := [
  (2077, [(7053,1,1,571,0), (11550,1,1,823,0), (16258,18,1,227,0), (19668,3,1,179,0), (24804,12,1,131,0), (26702,6,1,211,0), (47434,3,1,487,0), (51901,29,1,883,0), (53473,5,1,107,0), (56515,5,1,179,0), (57749,2,1,719,0), (73355,3,1,691,0)]),
  (2201, [(860,1,1,163,0), (3729,2,1,179,0), (5074,5,1,839,0), (12480,6,1,383,0), (14335,5,1,139,0), (15109,2,1,127,0), (36798,3,1,523,0), (40420,3,1,211,0), (52874,4,1,367,0), (55814,3,1,659,0), (60900,5,1,139,0), (62308,1,1,499,0), (72241,4,1,643,0), (73401,2,1,239,0), (74902,3,1,251,0)]),
  (2449, [(5304,12,1,227,0), (12169,1,1,131,0), (13239,2,1,191,0), (20812,7,1,151,0), (32796,28,1,163,0), (47965,5,1,191,0), (48666,1,1,227,0), (58324,10,1,139,0), (59791,4,1,251,0), (65699,4,1,127,0), (73792,1,1,263,0), (74905,18,1,179,0)]),
  (2573, [(4197,6,1,107,0), (8891,4,1,467,0), (30083,9,1,107,0), (30835,4,1,379,0), (34357,3,1,659,0), (35471,18,1,199,0), (37065,8,1,487,0), (39689,18,1,211,0), (49095,1,1,223,0), (55685,4,1,139,0), (64552,15,1,107,0), (66139,1,1,163,0), (70110,8,1,223,0)]),
  (3193, [(1892,3,1,1019,0), (6850,2,1,107,0), (28407,5,1,907,0), (35219,1,1,127,0), (37111,25,1,127,0), (44564,9,1,43,0), (50730,2,1,191,0), (55464,6,1,131,0), (65569,1,1,179,0), (67201,5,1,1171,0), (74607,3,1,911,0)]),
  (3317, [(9467,1,1,131,0), (26340,2,1,367,0), (35002,18,1,443,0), (69773,6,1,271,0), (69916,1,1,167,0), (72892,1,1,523,0), (74383,6,1,223,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part6_ok : Checked (Cleared 24 31 checks part6) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part12 : List Entry := [
  (3937, [(8987,2,1,263,0), (18513,10,1,463,0), (18518,3,1,211,0), (22926,2,1,263,0), (36073,7,1,523,0), (47618,5,1,151,0), (50878,7,1,179,0), (53001,11,1,487,0), (64546,2,1,739,0)]),
  (4061, [(9893,1,1,127,0), (18444,10,1,547,0), (32981,2,1,503,0), (37453,3,1,419,0), (38167,13,1,223,0)]),
  (4309, [(5525,11,1,283,0), (5922,6,1,1171,0), (11091,9,1,47,0), (30785,9,1,107,0), (35209,1,1,167,0), (39380,1,1,127,0), (40087,10,1,227,0), (42398,5,1,331,0), (74383,3,1,127,0)]),
  (4681, [(2053,3,1,431,0), (2435,6,1,1103,0), (5882,1,1,127,0), (8867,8,1,223,0), (20257,2,1,1039,0), (38687,2,1,163,0), (63795,8,1,359,0)]),
  (5053, [(25808,1,1,1087,0), (35518,4,1,359,0), (37155,4,1,223,0), (54083,1,1,283,0), (76154,4,1,839,0)]),
  (5177, [(11413,2,1,199,0), (23382,3,1,283,0), (37759,2,1,587,0), (48364,12,1,1171,0), (64867,1,1,127,0), (65825,10,1,139,0), (72544,9,1,983,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part12_ok : Checked (Cleared 24 31 checks part12) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part18 : List Entry := [
  (5549, [(1849,1,1,331,0), (2115,2,1,139,0), (21961,1,1,239,0), (38883,4,1,307,0), (39403,10,1,491,0), (53280,2,1,499,0), (56089,9,1,571,0), (66110,7,1,491,0), (66193,1,1,863,0)]),
  (5921, [(3397,6,1,107,0), (14589,1,1,271,0), (17843,4,1,811,0), (44334,3,1,163,0), (50357,2,1,1031,0), (71638,4,1,131,0), (74001,4,1,911,0)]),
  (6169, [(1208,2,2,619,0), (30914,2,1,127,0), (33766,8,1,59,0), (41941,4,1,151,0), (53279,4,1,727,0), (67791,12,1,167,0), (73381,3,1,911,0)]),
  (6541, [(33698,2,1,607,0), (48646,2,1,107,0)]),
  (6913, [(4420,1,1,307,0), (10774,4,1,743,0), (13507,4,1,859,0), (30246,1,1,491,0), (66748,2,1,1123,0), (67973,2,1,199,0), (71939,1,1,1171,0)]),
  (7037, [(7095,1,1,331,0), (13964,7,1,499,0), (22999,6,1,863,0), (37468,1,1,127,0), (61691,3,1,499,0), (65316,10,1,83,0), (73171,7,1,907,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part18_ok : Checked (Cleared 24 31 checks part18) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part24 : List Entry := [
  (7409, [(5815,1,1,379,0), (8791,6,1,571,0), (34866,3,1,227,0), (51858,3,1,191,0), (59771,10,1,47,0), (62414,3,1,179,0)]),
  (7781, [(436,6,5,107,199), (2881,4,2,491,0), (3642,1,1,191,0), (7528,5,1,191,0), (16281,1,1,167,0), (19677,9,1,691,0), (27386,20,1,239,0), (29017,6,1,439,0), (46257,1,1,139,0), (69945,1,1,503,0)]),
  (8153, [(648,3,6,191,0), (23373,6,1,223,0), (42648,5,1,167,0), (48033,5,1,971,0), (49964,2,1,151,0), (69875,8,1,751,0)]),
  (8401, [(14284,8,1,139,0), (21161,5,1,251,0), (30446,8,1,227,0), (30827,8,1,251,0), (63479,1,1,359,0), (73530,3,1,967,0)]),
  (8773, [(1239,4,4,1063,0), (6173,10,1,43,0), (21973,5,1,983,0), (23979,7,1,271,0), (26914,10,1,463,0), (38656,1,1,311,0), (43557,1,1,1019,0), (46797,1,1,887,0)]),
  (9517, [(43422,1,1,199,0), (67226,20,1,83,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part24_ok : Checked (Cleared 24 31 checks part24) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part30 : List Entry := [
  (9641, [(6146,7,1,1019,0), (6493,1,1,691,0), (6844,1,1,223,0), (27074,1,1,587,0), (29018,3,1,163,0), (30530,1,1,1171,0), (37711,19,1,859,0), (38712,2,1,179,0), (50404,9,1,811,0), (73762,4,1,283,0)]),
  (10261, [(15233,15,1,43,0), (19008,9,1,199,0), (19071,1,1,107,0), (21933,3,1,163,0), (32107,0,0,0,0), (46424,5,1,263,0), (46857,1,1,239,0), (72527,4,1,227,0), (76597,1,1,359,0)]),
  (10757, [(7568,4,1,547,0), (9446,4,1,479,0), (37710,1,1,179,0), (41810,1,1,787,0), (61742,1,1,563,0), (76516,3,1,151,0)]),
  (11129, [(4047,15,1,1039,571), (6176,13,1,743,643), (14197,2,1,151,0), (21345,5,1,239,0), (26487,8,1,467,0), (32343,6,1,227,0), (33364,2,1,139,0), (42886,3,1,151,0), (46433,1,1,179,0), (52546,2,1,139,0), (53270,4,1,239,0), (55220,2,1,367,0), (63394,1,1,331,0)]),
  (11377, [(64,4,1,919,127), (6766,6,2,347,0), (18114,8,1,383,0), (30518,5,1,127,0), (40124,4,1,467,0), (49837,7,1,827,0), (54696,3,1,971,0), (66205,2,1,167,0), (73691,1,1,191,0)]),
  (11749, [(12051,6,1,563,0), (20945,8,1,131,0), (35385,1,1,331,0), (48625,1,1,331,0), (56803,4,1,251,0), (57545,6,1,487,0), (61521,2,1,179,0), (66439,2,1,643,0), (74531,7,1,107,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part30_ok : Checked (Cleared 24 31 checks part30) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part36 : List Entry := [
  (11873, [(15574,4,1,271,0), (18552,8,1,43,0), (61618,3,1,307,0), (69464,5,1,107,0)]),
  (12989, [(34335,3,1,239,0), (39096,1,1,479,0), (57082,4,1,1051,0), (60845,16,1,127,0), (63999,15,1,43,0)]),
  (13361, [(14585,1,1,223,0), (42131,4,1,139,0), (51162,2,1,331,0), (51716,4,1,271,0), (60938,1,1,139,0)]),
  (13609, [(649,7,7,503,127), (12247,10,1,47,0), (15087,2,1,563,0), (35353,1,1,463,0), (41537,3,1,163,0), (50609,1,1,163,0), (66400,4,1,503,0), (68313,8,1,47,0), (68368,2,1,263,0)]),
  (13733, [(411,11,11,1091,499), (6962,3,1,743,263), (14342,7,1,503,0), (22454,3,1,191,0), (26006,4,1,263,0), (41177,2,1,167,0), (44629,4,1,359,0), (51901,1,1,907,0), (64202,5,1,191,0), (67376,1,1,271,0), (76411,4,1,719,0)]),
  (14353, [(5815,4,3,571,0), (8987,2,2,967,0), (34349,3,1,523,0), (44757,3,1,631,0), (44971,5,1,223,0), (60318,3,1,211,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part36_ok : Checked (Cleared 24 31 checks part36) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part42 : List Entry := [
  (14477, [(14190,5,1,199,0), (15488,1,1,139,0), (28473,6,1,1051,0), (28595,2,1,239,0), (31304,5,1,107,0), (35385,3,1,499,0), (53819,2,1,263,0), (55359,3,1,619,0)]),
  (14849, [(103,1,1,1091,1019), (923,7,8,251,163), (3440,3,4,151,0), (27477,2,1,1039,0), (29149,9,1,43,0), (40463,1,1,191,0), (42000,4,1,647,0), (71353,1,1,983,0)]),
  (15097, [(7588,2,2,263,0), (24276,3,1,547,0), (41211,12,1,227,0), (45709,5,1,271,0), (52586,7,1,467,0), (69009,4,1,907,0), (69944,6,1,167,0), (70647,8,1,467,0), (76579,1,1,727,0)]),
  (15221, [(25487,2,1,131,0), (52276,5,1,211,0), (54331,12,1,67,0), (64963,2,1,271,0)]),
  (15469, [(15033,1,1,431,0), (16228,1,1,743,0), (43215,7,1,487,0), (62935,1,1,167,0), (75134,9,1,199,0)]),
  (15593, [(2517,1,2,311,167), (4104,4,4,199,0), (54145,5,1,379,0), (55048,4,1,199,0), (58254,1,1,487,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part42_ok : Checked (Cleared 24 31 checks part42) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part48 : List Entry := [
  (16213, [(38829,4,1,139,0), (71310,1,1,251,0)]),
  (16399, [
   [(544,1,7,107,199), (1595,4,4,383,479), (1620,18,6,139,131), (1742,4,7,127,163), (1749,3,1,163,223), (1761,1,1,127,863), (1964,12,2,239,911), (1991,7,1,1123,131), (2019,1,1,359,1091), (2021,6,8,179,0), (2491,2,7,167,0), (2534,3,7,191,0), (2664,2,3,463,331), (2771,1,6,859,0), (2795,5,2,379,139), (2924,6,6,619,0), (3199,2,5,179,0), (3454,1,5,163,0), (3599,2,5,139,0), (3685,1,5,151,0), (3745,3,5,151,0), (3983,2,4,271,0), (4663,2,4,199,0), (5201,4,1,307,199), (5214,1,1,131,347)],
   [(5328,1,3,463,0), (5349,4,3,227,0), (5356,5,3,127,0), (5569,5,3,151,0), (5939,15,3,599,0), (6048,2,3,239,0), (6079,1,3,127,0), (6721,6,3,439,0), (7119,12,1,739,139), (7377,3,3,431,0), (7407,10,3,191,0), (7968,11,2,907,0), (7978,2,2,131,0), (8291,6,1,163,971), (8415,10,2,199,0), (8664,2,2,743,0), (8691,2,2,127,0), (8699,2,2,263,0), (8817,11,1,227,179), (8818,2,2,127,0), (8995,10,2,227,0), (9204,3,1,251,139), (9560,9,2,883,0), (9619,2,2,151,0), (9744,4,2,179,0)],
   [(9962,1,2,367,0), (10177,7,1,811,127), (10463,1,2,163,0), (10597,4,2,431,0), (10642,5,1,683,739), (10696,1,2,367,0), (10976,1,1,383,487), (11030,1,1,107,131), (11107,8,2,251,0), (11417,8,2,479,0), (11449,12,2,211,0), (11653,1,2,839,0), (11691,1,1,1123,367), (11762,3,2,751,0), (12068,6,2,887,0), (12663,1,2,179,0), (12681,1,2,131,0), (12782,5,2,139,0), (13314,1,2,139,0), (13366,8,1,251,107), (13373,2,1,647,263), (13419,2,2,199,0), (14137,3,2,163,0), (14163,1,2,523,0), (14276,4,2,419,0)],
   [(14364,5,2,347,0), (14394,3,2,967,0), (14476,2,1,179,163), (14491,11,2,79,0), (14652,2,2,239,0), (14861,3,2,587,0), (14901,5,2,571,0), (15018,8,2,683,0), (15313,1,2,251,0), (15585,1,1,307,0), (15972,1,1,467,0), (16039,4,1,1163,0), (16195,2,1,331,0), (16305,5,1,1019,0), (16311,2,1,127,0), (16375,8,1,271,0), (16499,9,1,359,0), (16688,20,1,631,0), (16729,11,1,211,0), (16754,9,1,227,0), (17614,5,1,107,0), (17798,1,1,163,0), (17817,5,1,599,0), (17910,11,1,463,0), (18083,2,1,1091,0)],
   [(18130,3,1,739,0), (18580,9,1,43,0), (18718,8,1,307,0), (19035,12,1,227,0), (19118,1,1,571,0), (19374,6,1,479,0), (19438,7,1,727,0), (19501,5,1,163,0), (19627,6,1,827,0), (19916,1,1,523,0), (19920,9,1,139,0), (19973,3,1,179,0), (19975,2,1,563,0), (20022,8,1,211,0), (20077,5,1,223,0), (20292,2,1,131,0), (20623,14,1,199,0), (20624,2,1,967,0), (20683,5,1,719,0), (20796,5,1,283,0), (21084,7,1,139,0), (21135,1,1,739,0), (21141,2,1,683,0), (21395,5,1,227,0), (22035,5,1,331,0)],
   [(22106,7,1,659,0), (22166,14,1,43,0), (22215,3,1,1151,0), (22357,12,1,379,0), (22775,11,1,347,0), (22833,5,1,1163,0), (22936,3,1,1163,0), (22973,3,1,683,0), (22981,3,1,167,0), (23169,2,1,127,0), (23220,1,1,947,0), (23500,2,1,739,0), (23691,7,1,311,0), (23747,3,1,1187,0), (24109,4,1,139,0), (24424,20,1,571,0), (24448,3,1,179,0), (24744,3,1,491,0), (25069,3,1,1171,0), (25310,1,1,271,0), (25671,2,1,283,0), (26461,13,1,43,0), (26469,2,1,179,0), (26687,3,1,523,0), (26809,8,1,523,0)],
   [(27109,2,1,251,0), (27477,1,1,1031,0), (28366,5,1,983,0), (28377,1,1,379,0), (28479,1,1,307,0), (28480,2,1,139,0), (28517,6,1,107,0), (28729,7,1,139,0), (28873,1,1,659,0), (28971,2,1,419,0), (28999,10,1,487,0), (29183,28,1,919,0), (29300,15,1,599,0), (29432,11,1,239,0), (29498,4,1,151,0), (29715,9,1,47,0), (29767,6,1,307,0), (30011,2,1,223,0), (30033,10,1,239,0), (30239,3,1,199,0), (30299,6,1,191,0), (30801,15,1,47,0), (31003,4,1,619,0), (31143,2,1,239,0), (31745,5,1,1151,0)],
   [(31799,5,1,311,0), (32164,10,1,443,0), (32319,3,1,439,0), (32571,2,1,151,0), (32618,4,1,383,0), (32880,8,1,263,0), (32951,3,1,239,0), (33299,8,1,239,0), (33825,6,1,727,0), (34122,2,1,443,0), (34312,1,1,307,0), (34443,9,1,251,0), (34602,9,1,487,0), (35045,5,1,307,0), (35618,5,1,151,0), (35634,3,1,107,0), (36034,26,1,463,0), (36233,4,1,751,0), (36247,7,1,127,0), (36321,8,1,467,0), (36400,3,1,971,0), (36563,3,1,251,0), (37279,5,1,151,0), (37365,1,1,179,0), (37824,9,1,479,0)],
   [(37939,5,1,719,0), (38038,8,1,43,0), (38078,1,1,431,0), (38673,8,1,139,0), (38800,1,1,863,0), (38872,5,1,167,0), (38963,9,1,139,0), (39267,1,1,523,0), (39386,6,1,919,0), (39509,10,1,883,0), (39571,1,1,311,0), (39824,10,1,163,0), (39829,5,1,419,0), (39884,8,1,523,0), (40205,3,1,463,0), (40275,7,1,491,0), (40478,8,1,83,0), (40565,6,1,163,0), (40588,1,1,283,0), (40741,4,1,167,0), (40959,4,1,907,0), (41000,6,1,139,0), (41041,1,1,479,0), (41062,4,1,131,0), (41291,10,1,163,0)],
   [(41947,3,1,107,0), (42030,20,1,43,0), (42084,2,1,151,0), (42221,2,1,179,0), (42282,1,1,683,0), (42335,5,1,359,0), (42449,1,1,239,0), (42507,1,1,227,0), (42567,5,1,127,0), (42629,4,1,199,0), (42855,3,1,439,0), (42989,3,1,239,0), (43002,4,1,463,0), (43215,1,1,307,0), (43542,1,1,619,0), (43634,4,1,191,0), (43702,8,1,199,0), (43714,2,1,107,0), (44043,5,1,107,0), (44400,5,1,911,0), (44525,1,1,179,0), (44586,8,1,47,0), (44838,6,1,1103,0), (45045,4,1,587,0), (45108,4,1,211,0)],
   [(45411,2,1,163,0), (45493,8,1,199,0), (45900,2,1,163,0), (45903,11,1,1163,0), (45904,2,1,503,0), (46311,3,1,887,0), (46389,2,1,107,0), (46405,11,1,983,0), (47257,6,1,443,0), (48085,1,1,379,0), (48120,8,1,151,0), (48998,1,1,971,0), (49556,1,1,503,0), (49642,6,1,331,0), (50290,6,1,499,0), (50503,11,1,59,0), (50631,3,1,307,0), (50641,6,1,199,0), (50916,9,1,43,0), (51111,4,1,431,0), (51117,1,1,379,0), (51326,1,1,131,0), (51396,7,1,163,0), (51903,5,1,463,0), (52001,10,1,167,0)],
   [(52188,6,1,503,0), (52820,3,1,151,0), (52890,7,1,383,0), (53101,4,1,107,0), (53186,7,1,199,0), (53231,5,1,139,0), (53570,6,1,127,0), (53946,1,1,131,0), (54023,7,1,491,0), (54180,1,1,139,0), (54475,9,1,283,0), (54497,10,1,47,0), (54596,6,1,239,0), (55047,5,1,239,0), (55134,4,1,107,0), (55601,8,1,107,0), (56263,11,1,443,0), (57022,7,1,151,0), (57437,1,1,1151,0), (57446,2,1,751,0), (57674,9,1,107,0), (57763,5,1,307,0), (57812,6,1,571,0), (57980,3,1,227,0), (58026,1,1,191,0)],
   [(58034,3,1,211,0), (58096,2,1,1171,0), (58183,2,1,271,0), (58265,5,1,419,0), (58703,4,1,443,0), (59216,7,1,1063,0), (59747,5,1,167,0), (59876,6,1,859,0), (59942,2,1,179,0), (59970,14,1,127,0), (60254,2,1,211,0), (60271,2,1,967,0), (60413,3,1,283,0), (60630,8,1,107,0), (60807,5,1,547,0), (61131,6,1,1171,0), (61298,14,1,383,0), (61439,5,1,151,0), (61664,1,1,911,0), (61748,1,1,107,0), (61862,1,1,199,0), (61872,4,1,227,0), (62049,11,1,47,0), (62096,1,1,167,0), (62737,7,1,463,0)],
   [(62804,2,1,683,0), (63307,4,1,139,0), (63425,5,1,131,0), (63579,3,1,127,0), (64140,1,1,311,0), (64171,1,1,211,0), (64815,5,1,163,0), (65145,10,1,359,0), (65227,1,1,347,0), (65347,2,1,311,0), (65515,1,1,127,0), (65984,17,1,587,0), (66156,6,1,163,0), (66280,1,1,359,0), (66285,2,1,167,0), (66456,1,1,107,0), (66661,3,1,419,0), (66878,3,1,107,0), (67144,6,1,107,0), (67378,22,1,223,0), (67529,3,1,211,0), (67594,8,1,271,0), (67677,10,1,43,0), (67871,4,1,487,0), (67981,14,1,311,0)],
   [(68182,1,1,127,0), (68254,2,1,127,0), (68649,3,1,227,0), (68656,3,1,139,0), (69090,6,1,163,0), (69148,4,1,1187,0), (69296,5,1,1063,0), (70309,2,1,647,0), (70800,3,1,1039,0), (71094,8,1,47,0), (71309,10,1,179,0), (71412,12,1,739,0), (71544,3,1,151,0), (71653,11,1,43,0), (72372,6,1,251,0), (72570,15,1,307,0), (72691,5,1,139,0), (72741,4,1,307,0), (72952,2,1,1039,0), (72957,3,1,179,0), (73001,6,1,127,0), (73035,7,1,1063,0), (73335,12,1,419,0), (73676,3,1,223,0), (73788,1,1,383,0)],
   [(73834,5,1,827,0), (74017,6,1,127,0), (74091,8,1,491,0), (74162,5,1,431,0), (74190,5,1,127,0), (74785,8,1,127,0), (75078,2,1,367,0), (75196,2,1,283,0), (75668,6,1,127,0), (75989,1,1,163,0), (76093,1,1,719,0), (76191,3,1,811,0), (76250,5,1,107,0), (76325,6,1,131,0), (76672,4,1,127,0), (76957,5,1,251,0)]].flatten),
  (16957, [(36602,2,1,311,0), (40624,7,1,227,0), (42623,4,1,127,0), (62006,16,1,683,0), (68777,3,1,643,0)]),
  (17453, [(4245,10,5,887,0), (26314,1,1,479,0), (30828,2,1,151,0), (56831,3,1,479,0), (76924,2,1,107,0)]),
  (17701, [(39001,3,1,139,0), (65852,15,1,127,0)]),
  (18197, [(18641,6,2,787,0), (31677,1,1,491,0), (42828,4,1,251,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part48_ok : Checked (Cleared 24 31 checks part48) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part54 : List Entry := [
  (18569, [(26302,2,1,563,0), (54434,8,1,223,0), (65490,6,1,887,0), (70185,2,1,179,0)]),
  (18817, [(20015,2,2,107,0), (23997,1,1,463,0), (24206,10,1,127,0), (26230,4,1,991,0), (41511,6,1,311,0), (45400,16,1,43,0), (66038,1,1,127,0), (70527,6,1,127,0), (74542,3,1,131,0)]),
  (19189, [(14008,12,2,251,0), (18467,10,2,311,0), (29335,4,1,263,0), (37679,2,1,211,0), (40024,7,1,199,0), (69024,6,1,431,0)]),
  (19561, [(15631,1,1,331,163)]),
  (19933, [(5040,7,5,1151,0), (5195,4,3,499,163), (15398,8,2,107,0), (18157,5,2,139,0), (39846,2,1,211,0), (41091,8,1,227,0), (66003,5,1,107,0)]),
  (20057, [(3016,2,1,227,487), (6640,6,4,487,0), (39126,1,1,127,0), (48117,3,1,263,0), (62844,4,1,107,0), (63425,4,1,223,0), (71900,4,1,167,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part54_ok : Checked (Cleared 24 31 checks part54) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part60 : List Entry := [
  (20429, [(18330,3,2,107,0), (61549,14,1,1171,0), (62448,5,1,223,0)]),
  (21173, [(12551,10,1,251,643), (13717,6,2,107,0), (35652,1,1,251,0), (66850,2,1,223,0)]),
  (21421, [(16890,8,2,127,0), (20843,4,2,307,0), (32158,5,1,1019,0), (35603,1,1,331,0), (37153,5,1,199,0), (39755,4,1,1039,0), (51559,1,1,107,0), (55385,6,1,947,0), (68551,3,1,431,0)]),
  (22103, [
   [(78,2,4,227,199), (208,1,6,167,443), (274,7,14,619,643), (475,3,8,151,167), (786,2,4,163,967), (946,2,3,563,311), (993,6,8,491,179), (1079,3,1,151,139), (1322,2,10,263,479), (1536,9,6,503,223), (1614,8,3,379,307), (1747,4,8,811,271), (2075,8,14,251,0), (2122,1,1,811,487), (2544,1,11,251,0), (2615,1,11,463,0), (2686,10,9,107,167), (2888,2,3,503,107), (3311,2,5,691,263), (3533,7,6,191,379), (3734,2,2,859,359), (3814,5,5,499,739), (3839,1,8,739,0), (4200,8,7,223,0), (4343,1,7,163,0)],
   [(4855,8,2,127,211), (4941,6,6,179,0), (5027,9,6,563,0), (5064,12,6,151,0), (5119,1,2,719,827), (5179,3,6,223,0), (5232,12,6,251,0), (5445,5,6,859,0), (5812,3,5,479,0), (5835,8,5,43,0), (5969,6,4,439,307), (6007,3,2,359,151), (6278,22,2,103,227), (6968,1,4,191,0), (7002,4,4,347,0), (7725,1,4,127,0), (7892,4,4,107,0), (7916,10,4,163,0), (8371,1,1,151,163), (8460,1,4,967,0), (8549,2,2,223,191), (8633,19,4,43,0), (8911,4,4,691,0), (8958,3,4,419,0), (9038,5,3,127,151)],
   [(9244,2,4,151,0), (9514,2,2,127,223), (10148,5,2,439,239), (10473,2,1,307,131), (11266,1,1,823,271), (11836,3,3,131,0), (12255,10,3,487,0), (12643,6,3,431,0), (12730,6,1,131,107), (12775,14,3,151,0), (12911,3,1,1103,1031), (12957,8,3,479,0), (13498,2,3,359,0), (13740,12,2,439,463), (14243,12,2,967,0), (14288,4,2,359,0), (14738,14,2,131,0), (15007,5,1,127,359), (15269,9,2,191,0), (15566,4,2,1063,0), (16041,4,2,163,0), (16476,9,2,919,0), (17016,1,2,107,0), (17075,1,2,167,0), (17559,3,2,971,0)],
   [(17643,28,2,199,0), (17899,12,2,139,0), (18033,1,2,911,0), (18056,5,1,503,127), (18088,4,2,167,0), (18486,2,1,271,1091), (18666,3,2,227,0), (18715,12,2,743,0), (18720,13,2,167,0), (19050,1,2,1031,0), (19135,3,2,743,0), (19413,1,1,167,151), (19490,6,2,151,0), (19544,13,1,263,251), (19566,4,1,547,139), (19585,3,2,563,0), (20018,7,2,463,0), (20306,4,2,683,0), (20425,1,1,127,907), (20546,4,2,283,0), (20640,2,2,443,0), (20675,6,2,311,0), (20898,2,2,131,0), (21082,1,2,107,0), (21414,4,2,199,0)],
   [(21558,1,2,223,0), (21808,7,2,547,0), (22182,6,2,263,0), (22188,1,2,283,0), (22201,12,2,223,0), (22305,9,1,151,251), (22736,2,2,439,0), (22875,1,2,251,0), (22903,2,2,563,0), (22904,4,2,359,0), (23059,4,2,431,0), (23210,5,1,463,191), (23427,3,2,151,0), (23535,3,2,479,0), (23577,1,2,163,0), (23780,2,2,131,0), (23829,2,2,283,0), (23931,9,1,443,727), (24348,5,2,887,0), (24414,2,2,347,0), (24682,4,2,563,0), (24896,2,2,211,0), (25145,4,1,827,131), (25359,1,2,199,0), (25401,2,2,151,0)],
   [(25844,10,1,367,167), (25889,5,2,283,0), (25956,1,2,199,0), (26045,2,2,1123,0), (26609,2,2,151,0), (26865,4,2,1151,0), (26950,18,2,131,0), (27133,1,2,223,0), (27219,15,2,59,0), (27395,1,2,107,0), (27606,11,2,587,0), (28050,4,1,439,0), (28259,3,1,151,0), (28837,6,1,107,0), (28838,2,1,107,0), (28898,2,1,199,0), (28946,2,1,643,0), (29441,5,1,739,0), (29631,9,1,491,0), (29896,3,1,139,0), (30133,1,1,239,0), (30170,4,1,199,0), (30381,4,1,271,0), (30414,15,1,1163,0), (30416,8,1,619,0)],
   [(30602,1,1,167,0), (30999,1,1,491,0), (31424,1,1,439,0), (31449,9,1,499,0), (31617,3,1,131,0), (31801,5,1,107,0), (32301,6,1,251,0), (32309,3,1,163,0), (32494,5,1,199,0), (32544,2,1,179,0), (32743,3,1,107,0), (32974,5,1,167,0), (33010,3,1,191,0), (33306,1,1,443,0), (33411,4,1,463,0), (33490,6,1,503,0), (33683,1,1,163,0), (33938,7,1,1163,0), (34114,7,1,691,0), (34442,16,1,47,0), (34519,3,1,487,0), (34644,1,1,139,0), (34795,5,1,131,0), (34951,7,1,199,0), (35031,3,1,479,0)],
   [(35103,6,1,139,0), (35149,2,1,283,0), (35270,7,1,283,0), (35419,5,1,619,0), (35436,13,1,359,0), (35455,15,1,659,0), (35705,6,1,223,0), (35737,3,1,251,0), (35761,2,1,743,0), (35962,4,1,179,0), (36292,10,1,283,0), (36609,6,1,1171,0), (36927,1,1,571,0), (37453,1,1,107,0), (37581,2,1,127,0), (37922,12,1,227,0), (38097,3,1,139,0), (38352,1,1,751,0), (38399,14,1,263,0), (38714,2,1,131,0), (39306,7,1,307,0), (39818,3,1,503,0), (40044,10,1,631,0), (40293,3,1,199,0), (40307,2,1,719,0)],
   [(40412,13,1,43,0), (40612,2,1,683,0), (40620,12,1,283,0), (40676,12,1,59,0), (41054,6,1,283,0), (41280,1,1,443,0), (41648,5,1,199,0), (42518,5,1,331,0), (42537,4,1,307,0), (42578,3,1,163,0), (42617,7,1,107,0), (42629,2,1,199,0), (42667,4,1,107,0), (42785,19,1,311,0), (43590,8,1,127,0), (43731,1,1,383,0), (43913,5,1,179,0), (43919,4,1,311,0), (43945,1,1,719,0), (44292,5,1,139,0), (44947,9,1,139,0), (45028,3,1,1151,0), (45087,5,1,491,0), (45112,3,1,431,0), (45323,5,1,619,0)],
   [(45451,5,1,487,0), (45489,6,1,523,0), (45513,1,1,263,0), (45666,2,1,811,0), (46315,6,1,199,0), (46610,7,1,1091,0), (47101,10,1,547,0), (47429,1,1,131,0), (47558,14,1,179,0), (47611,7,1,163,0), (47687,7,1,199,0), (47952,6,1,1039,0), (48167,6,1,271,0), (48223,4,1,239,0), (48848,2,1,307,0), (48911,8,1,83,0), (49438,1,1,199,0), (49463,2,1,827,0), (49491,2,1,683,0), (49838,4,1,643,0), (50008,1,1,479,0), (50161,8,1,719,0), (50384,5,1,131,0), (50396,1,1,739,0), (50578,11,1,607,0)],
   [(50717,11,1,47,0), (50760,4,1,163,0), (51897,2,1,883,0), (51908,6,1,383,0), (52000,2,1,887,0), (52109,1,1,223,0), (52299,6,1,563,0), (52749,4,1,211,0), (53277,8,1,211,0), (53855,8,1,283,0), (54208,10,1,163,0), (54255,5,1,691,0), (54587,1,1,271,0), (55113,4,1,419,0), (55239,2,1,227,0), (55255,13,1,103,0), (55357,1,1,359,0), (55740,15,1,379,0), (55751,11,1,127,0), (55828,4,1,107,0), (55856,1,1,367,0), (55963,1,1,643,0), (55994,4,1,727,0), (56273,5,1,479,0), (56400,10,1,107,0)],
   [(56687,3,1,1087,0), (57134,8,1,43,0), (57240,6,1,151,0), (57890,1,1,107,0), (57892,1,1,643,0), (57936,2,1,467,0), (57944,3,1,307,0), (58101,26,1,83,0), (58178,4,1,883,0), (58233,2,1,131,0), (58476,3,1,223,0), (58576,1,1,223,0), (58609,5,1,139,0), (58675,1,1,331,0), (58918,3,1,499,0), (59293,2,1,331,0), (59470,2,1,1163,0), (59555,12,1,1123,0), (59944,4,1,883,0), (59965,5,1,127,0), (60040,6,1,443,0), (60087,5,1,443,0), (60340,2,1,199,0), (60551,2,1,139,0), (60630,6,1,659,0)],
   [(60709,10,1,191,0), (60830,1,1,191,0), (61232,1,1,419,0), (62174,1,1,199,0), (62493,2,1,883,0), (62495,9,1,163,0), (62839,3,1,139,0), (62936,3,1,223,0), (63019,1,1,907,0), (63203,12,1,47,0), (63234,7,1,443,0), (63668,1,1,107,0), (63920,8,1,227,0), (64070,3,1,631,0), (64155,3,1,1123,0), (64313,5,1,251,0), (64464,2,1,863,0), (64527,4,1,271,0), (64828,3,1,523,0), (64907,3,1,191,0), (65102,7,1,491,0), (65232,6,1,127,0), (65330,13,1,151,0), (65332,3,1,631,0), (65490,1,1,727,0)],
   [(66035,7,1,239,0), (66255,4,1,131,0), (67014,5,1,163,0), (67366,5,1,139,0), (67854,2,1,379,0), (68183,11,1,59,0), (68346,3,1,859,0), (68514,1,1,1103,0), (69050,5,1,983,0), (69072,2,1,479,0), (69260,7,1,107,0), (69859,7,1,239,0), (70077,2,1,167,0), (70227,6,1,751,0), (70520,1,1,379,0), (71442,22,1,1063,0), (71567,5,1,191,0), (71810,2,1,139,0), (71822,19,1,751,0), (71919,11,1,239,0), (71966,26,1,71,0), (72039,8,1,179,0), (72098,8,1,43,0), (72164,6,1,647,0), (72233,10,1,283,0)],
   [(72517,33,1,43,0), (72521,1,1,479,0), (72635,8,1,383,0), (72677,8,1,151,0), (72803,1,1,163,0), (72924,4,1,251,0), (72963,2,1,487,0), (73030,14,1,83,0), (73373,3,1,227,0), (73632,5,1,331,0), (73962,4,1,223,0), (74057,1,1,211,0), (74076,3,1,127,0), (74119,8,1,43,0), (74281,2,1,467,0), (74420,2,1,107,0), (74460,17,1,179,0), (74904,2,1,367,0), (75215,2,1,227,0), (75326,4,1,211,0), (75602,11,1,487,0), (76120,5,1,271,0), (76138,2,1,491,0), (76239,2,1,107,0), (76604,4,1,131,0)],
   [(76665,8,1,691,0)]].flatten),
  (22289, [(11503,1,3,139,0), (15600,2,2,191,0), (23186,1,2,227,0), (24388,1,2,271,0), (30395,1,1,647,0), (54352,11,1,503,0), (56769,2,1,107,0), (65326,16,1,1123,0)]),
  (22537, [(15924,1,2,251,0), (18963,1,2,991,0), (21635,2,1,911,263), (52344,0,0,0,0), (55163,9,1,151,0), (62178,2,1,251,0), (68497,4,1,211,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part60_ok : Checked (Cleared 24 31 checks part60) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part66 : List Entry := [
  (22909, [(22001,2,2,107,0), (31055,1,1,107,0), (42359,4,1,211,0), (54238,9,1,43,0), (62148,1,1,251,0)]),
  (23033, [(9724,13,4,43,0), (51959,2,1,919,0), (61598,10,1,179,0), (64715,7,1,283,0), (72551,3,1,223,0), (73119,3,1,131,0), (73414,6,1,127,0)]),
  (23281, [(6592,2,1,739,227), (7891,6,3,911,163), (25444,13,2,43,0), (50622,4,1,719,0), (68607,9,1,127,0), (74205,2,1,107,0)]),
  (24397, [(9372,12,3,163,587), (12171,3,3,139,0), (12377,2,3,283,0), (13829,8,2,43,499), (22043,1,2,479,0), (36497,4,1,107,0), (46198,5,1,607,0), (69832,4,1,827,0), (73676,8,1,587,0), (74694,5,1,107,0)]),
  (25141, [(3051,6,6,947,199), (7732,3,5,211,0), (19411,3,2,239,0), (28890,11,2,163,0), (31299,8,2,71,0), (38045,2,1,967,0), (51719,5,1,479,0), (53753,5,1,563,0), (56691,5,1,307,0), (58298,1,1,271,0), (63074,4,1,499,0)]),
  (25513, [(8350,3,5,151,0), (29247,1,2,607,0), (35329,5,2,743,0), (42406,1,1,683,0), (46967,18,1,191,0), (50930,6,1,239,0), (58584,1,1,227,0), (67037,6,1,367,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part66_ok : Checked (Cleared 24 31 checks part66) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part72 : List Entry := [
  (25637, [(14114,2,3,227,0), (25370,4,2,907,0), (31189,2,2,163,0), (36942,4,2,967,0), (53767,2,1,1019,0), (57279,5,1,443,0), (63998,2,1,307,0), (67868,8,1,587,0), (69362,1,1,127,0), (72326,12,1,383,0), (74109,2,1,107,0)]),
  (26009, [(2935,4,1,151,167), (8686,2,2,251,787), (34357,7,2,307,0), (39812,13,1,643,0), (51744,4,1,311,0), (63369,2,1,311,0), (68480,13,1,179,0), (69225,1,1,487,0), (73923,7,1,211,0)]),
  (26629, [(2216,5,4,227,199), (3332,2,13,379,0), (21070,13,2,599,0), (35623,2,2,127,0), (37659,2,2,139,0), (40808,4,1,967,0), (43149,2,1,151,0), (54838,4,1,271,0)]),
  (26753, [(10903,8,4,263,0), (15532,11,3,227,0), (39833,4,2,239,0), (56287,1,1,487,0), (61261,1,1,167,0)]),
  (27373, [(5836,13,5,43,547), (9324,5,5,503,0), (20830,2,3,683,0), (23078,7,1,347,251), (39770,5,2,283,0), (54094,2,1,131,0), (69519,1,1,283,0), (75050,14,1,251,0)]),
  (27497, [(7108,11,4,131,379), (10345,2,5,383,0), (12155,2,4,271,0), (18698,2,1,107,751), (34902,2,1,131,443), (44503,5,1,331,0), (48124,2,1,467,0), (51822,11,1,107,0), (67682,6,1,263,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part72_ok : Checked (Cleared 24 31 checks part72) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part78 : List Entry := [
  (28117, [(20209,8,3,887,0), (36290,2,2,163,0), (42637,4,2,487,0), (51226,9,1,1103,0), (54697,6,1,131,0), (73461,4,1,691,0), (74377,6,1,307,0), (75521,3,1,227,0)]),
  (28241, [(11581,6,4,191,0), (12403,7,3,271,599), (13588,5,4,691,0), (20917,3,3,163,0), (47157,2,1,131,0), (50420,2,1,907,0), (56239,1,1,1187,0), (65679,5,1,227,0), (67240,7,1,139,0), (74003,1,1,307,0)]),
  (28489, [(12735,1,4,223,0), (16477,2,3,347,0), (54164,2,1,443,0), (54610,1,1,839,0)]),
  (29357, [(33231,13,2,283,0), (37308,1,2,431,0), (52358,1,1,191,0), (63925,10,1,347,0)]),
  (29791, [(14262,1,2,131,919), (26782,8,2,47,0), (27520,2,2,467,0), (76925,1,1,727,0)]),
  (29977, [(4676,11,1,79,139), (4957,3,6,1151,107), (18907,5,3,523,0), (45135,3,2,251,0), (54232,6,1,1087,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part78_ok : Checked (Cleared 24 31 checks part78) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part84 : List Entry := [
  (30101, [(2154,15,5,167,487), (7643,5,3,107,151), (8483,1,1,643,367), (11024,5,3,439,367), (12337,6,5,163,0), (24079,2,3,991,0), (26531,4,2,167,0), (38173,7,2,607,0), (39283,1,2,151,0), (39845,3,2,107,0), (46741,11,2,107,0), (47206,13,2,43,0), (50510,3,1,983,163)]),
  (30473, [(4596,3,3,199,239), (8557,2,7,463,0), (27008,6,2,863,0), (32455,1,1,331,307), (32945,2,2,587,0), (33806,15,1,179,1151), (34021,1,2,311,0), (54285,3,1,211,0), (70214,9,1,43,0), (75261,2,1,179,0)]),
  (30659, [
   [(6,2,2,383,167), (298,3,6,379,691), (319,2,1,127,607), (370,10,8,107,131), (407,5,2,127,271), (441,9,2,983,647), (511,1,1,127,179), (554,15,2,47,571), (574,10,1,547,239), (656,1,1,167,751), (752,5,13,887,127), (810,5,6,283,107), (835,7,6,127,191), (846,1,2,751,331), (909,1,7,967,503), (919,2,8,811,647), (921,1,16,179,67), (951,3,2,151,127), (975,2,11,827,47), (977,13,2,827,191), (988,1,3,227,239), (1057,13,10,311,271), (1101,1,10,131,419), (1128,5,7,239,199), (1144,3,3,127,211)],
   [(1206,3,5,1031,263), (1258,1,20,199,463), (1309,4,9,139,563), (1321,8,3,271,571), (1332,3,2,167,127), (1389,9,8,359,271), (1392,17,9,71,571), (1425,2,7,199,263), (1439,5,9,691,127), (1480,8,2,179,131), (1506,2,2,139,547), (1737,5,3,307,467), (1790,4,6,743,191), (1806,0,0,0,0), (1844,11,5,719,139), (1904,6,3,359,127), (1928,10,5,823,179), (1937,1,2,659,283), (1954,10,1,467,191), (1990,5,4,151,571), (1997,1,2,823,659), (2088,16,6,47,571), (2144,3,2,199,479), (2157,1,2,463,199), (2203,10,11,151,967)],
   [(2291,8,7,379,227), (2314,5,2,811,179), (2337,6,4,619,587), (2376,5,11,463,83), (2501,3,2,167,331), (2528,11,2,103,131), (2565,8,2,151,307), (2683,5,7,131,251), (2856,1,1,311,947), (2996,5,8,971,503), (3018,8,1,151,167), (3045,4,1,191,127), (3054,4,4,1091,467), (3071,3,1,271,443), (3133,4,6,431,907), (3139,0,0,0,0), (3154,14,15,139,863), (3160,3,2,491,827), (3173,1,7,163,211), (3230,16,5,379,1091), (3288,13,1,223,307), (3386,4,16,107,0), (3389,7,3,139,191), (3437,6,3,211,431), (3465,6,3,179,211)],
   [(3535,10,6,647,1103), (3556,6,4,223,139), (3635,4,2,439,283), (3655,0,0,0,0), (3792,3,5,239,523), (3801,9,5,263,971), (3807,1,1,107,127), (3869,2,6,139,439), (3984,4,3,283,479), (4062,1,9,1039,151), (4142,3,2,491,107), (4160,4,1,127,863), (4183,7,3,487,151), (4251,3,4,191,139), (4312,5,3,683,827), (4317,5,3,263,127), (4323,2,2,743,647), (4330,1,2,167,263), (4350,7,2,107,239), (4366,1,4,787,967), (4458,8,10,47,359), (4461,7,10,1019,1123), (4469,16,8,127,223), (4538,2,2,311,151), (4559,3,4,131,643)],
   [(4570,1,2,491,107), (4652,4,1,1039,587), (4684,1,12,239,0), (4690,3,10,131,199), (4695,5,3,179,139), (4698,3,1,163,211), (4705,11,3,479,179), (4749,5,2,199,139), (4751,9,3,131,523), (4763,6,3,127,1123), (4799,6,8,487,163), (4841,6,12,167,0), (4972,13,10,131,283), (4976,5,1,991,251), (4982,4,11,383,0), (4986,11,1,107,179), (5050,4,1,211,139), (5097,1,6,139,199), (5110,2,1,307,199), (5164,2,9,523,211), (5223,7,5,167,647), (5241,4,1,227,263), (5285,4,2,463,271), (5323,8,6,379,631), (5345,3,5,131,1103)],
   [(5539,2,9,223,587), (5572,11,1,383,283), (5638,7,4,199,283), (5676,0,0,0,0), (5689,3,5,587,127), (5857,8,1,571,167), (5891,0,0,0,0), (5982,1,1,227,419), (6005,13,5,107,1063), (6108,2,2,1091,467), (6122,5,2,127,383), (6183,2,1,151,347), (6204,11,1,1187,479), (6220,3,1,223,127), (6239,3,1,311,179), (6402,5,6,571,487), (6405,2,1,239,619), (6418,5,1,311,179), (6457,2,7,179,107), (6459,6,6,991,271), (6581,2,3,859,607), (6661,1,9,883,0), (6717,13,5,631,431), (6816,9,3,127,499), (6896,2,2,367,1051)],
   [(6987,8,1,1087,283), (6993,7,4,331,107), (7144,6,8,883,0), (7203,8,3,67,151), (7204,12,8,271,0), (7241,2,8,499,0), (7283,2,1,383,131), (7332,6,5,607,859), (7355,18,4,47,523), (7449,10,8,179,0), (7496,1,5,127,191), (7543,7,3,691,307), (7557,6,7,127,163), (7585,6,1,131,163), (7614,4,3,179,139), (7685,1,3,151,211), (7720,3,7,719,0), (7753,10,3,107,139), (7757,3,1,359,719), (7867,4,6,311,523), (7997,2,3,367,1039), (8024,1,7,199,0), (8037,3,2,587,383), (8058,11,3,479,647), (8064,10,2,647,223)],
   [(8201,2,7,211,0), (8207,9,4,499,131), (8290,2,4,1091,947), (8295,1,3,283,479), (8319,6,1,127,227), (8362,3,1,179,167), (8450,3,6,223,607), (8529,12,1,83,167), (8591,1,1,151,631), (8826,3,6,743,127), (8997,5,5,271,107), (9061,8,6,439,0), (9122,18,2,131,199), (9199,5,3,379,199), (9282,1,1,523,179), (9283,2,6,431,0), (9288,0,0,0,0), (9295,7,1,151,971), (9302,2,4,359,127), (9366,3,2,331,359), (9374,0,0,0,0), (9534,8,1,47,283), (9543,2,6,379,0), (9565,1,6,463,0), (9567,5,6,163,0)],
   [(9620,2,6,271,0), (9719,2,2,191,199), (9747,1,6,131,0), (9755,1,6,271,0), (9799,1,6,107,0), (9863,2,6,887,0), (9896,9,3,227,179), (9897,6,6,419,0), (9921,2,3,347,151), (9927,4,4,139,751), (9946,1,1,431,383), (9948,1,2,811,227), (10011,3,2,151,179), (10024,11,3,163,167), (10045,3,5,751,139), (10053,2,4,787,223), (10062,0,0,0,0), (10104,3,6,199,0), (10123,3,1,283,547), (10136,2,5,311,331), (10226,1,5,907,503), (10293,9,6,83,0), (10300,10,6,127,0), (10358,8,1,263,191), (10371,1,2,839,1019)],
   [(10403,1,4,151,443), (10530,10,6,499,0), (10546,8,6,331,0), (10645,5,4,223,139), (10685,3,6,107,0), (10692,5,3,883,167), (10703,2,6,131,0), (10715,5,3,283,107), (10723,3,2,239,499), (10812,7,4,199,691), (10823,4,4,719,179), (10846,7,4,179,443), (10951,12,1,179,131), (10961,4,3,199,691), (11018,3,4,167,239), (11027,8,1,131,139), (11039,4,1,139,151), (11061,10,3,487,211), (11094,0,0,0,0), (11116,11,5,131,0), (11174,6,2,107,131), (11217,1,1,331,547), (11238,6,2,359,127), (11275,13,5,607,0), (11298,3,4,199,283)],
   [(11320,8,5,47,0), (11384,6,5,131,0), (11401,2,5,331,0), (11420,6,3,199,619), (11437,2,3,571,607), (11564,1,5,311,0), (11575,2,5,967,0), (11658,9,5,107,0), (11693,10,3,59,719), (11698,6,2,271,131), (11750,10,5,491,0), (11770,2,5,151,0), (11911,0,0,0,0), (11923,1,3,271,139), (11934,6,5,239,0), (11948,8,5,199,0), (11964,5,5,127,0), (11990,8,5,163,0), (12001,8,5,887,0), (12005,8,5,83,0), (12008,2,4,571,331), (12021,4,5,167,0), (12048,11,5,107,0), (12110,3,3,1087,311), (12233,14,5,107,0)],
   [(12297,8,5,443,0), (12334,5,5,139,0), (12340,4,3,479,131), (12346,1,5,167,0), (12365,11,2,1039,563), (12444,13,5,163,0), (12482,4,5,883,0), (12602,2,2,883,271), (12655,3,3,191,1051), (12769,10,5,47,0), (12778,9,1,251,107), (12789,5,5,307,0), (12836,14,5,83,0), (12837,3,3,179,443), (12878,15,1,127,1031), (12886,6,5,107,0), (12941,3,3,431,151), (13015,4,5,131,0), (13045,5,5,107,0), (13126,7,2,307,227), (13164,5,5,151,0), (13191,5,5,683,0), (13314,4,5,251,0), (13350,2,3,419,431), (13418,14,2,163,1063)],
   [(13510,8,1,59,251), (13518,7,4,563,0), (13542,3,4,739,0), (13576,1,2,139,379), (13583,13,1,59,1163), (13719,1,1,127,239), (13723,6,3,263,443), (13791,4,4,383,0), (13816,4,4,251,0), (13899,1,4,191,0), (13954,9,2,163,211), (14017,3,4,367,0), (14022,1,2,619,347), (14100,1,1,127,367), (14129,4,4,839,0), (14478,2,4,659,0), (14486,7,2,283,179), (14499,2,1,1039,547), (14542,6,1,127,383), (14547,3,3,239,787), (14554,8,4,599,0), (14557,1,4,643,0), (14586,7,4,131,0), (14735,1,2,127,107), (14782,1,4,151,0)],
   [(14825,1,4,307,0), (14852,4,4,163,0), (14893,1,2,367,199), (15011,10,4,199,0), (15025,3,1,239,107), (15056,20,2,47,107), (15095,9,4,103,0), (15179,0,0,0,0), (15248,2,1,239,211), (15427,1,4,191,0), (15489,1,3,1091,751), (15490,4,2,179,199), (15522,1,4,139,0), (15619,3,1,163,419), (15651,4,4,191,0), (15721,4,4,487,0), (15788,7,4,151,0), (15792,6,4,139,0), (15797,2,2,211,487), (15839,1,4,151,0), (15868,6,4,1171,0), (15904,1,4,131,0), (15946,5,4,239,0), (15974,2,4,107,0), (16001,8,3,79,127)],
   [(16032,1,3,1123,1063), (16037,7,1,179,227), (16064,10,2,1019,127), (16074,2,1,131,383), (16131,6,4,631,0), (16366,2,4,331,0), (16387,14,1,307,163), (16396,6,2,443,271), (16405,9,4,727,0), (16544,11,2,163,251), (16626,5,1,491,151), (16644,1,4,419,0), (16672,9,4,131,0), (16691,12,2,599,263), (16756,11,4,107,0), (16799,7,4,383,0), (16842,1,2,431,139), (16849,2,2,443,467), (16921,2,2,239,311), (16956,2,3,127,631), (16965,13,4,283,0), (17231,7,2,227,631), (17251,3,4,431,0), (17259,3,2,151,139), (17272,4,1,227,107)],
   [(17311,7,4,739,0), (17341,2,4,251,0), (17353,3,1,379,467), (17410,3,1,151,307), (17518,10,3,947,839), (17529,1,2,127,179), (17557,8,3,283,199), (17594,3,2,547,191), (17602,7,1,467,263), (17677,11,1,79,379), (17685,7,1,227,1019), (17693,2,2,503,367), (17706,7,2,139,1087), (17720,2,4,499,0), (17735,1,4,571,0), (17790,3,3,131,263), (17883,5,3,199,0), (17906,2,2,367,683), (17941,5,3,179,0), (17983,16,3,751,0), (18028,3,1,179,251), (18090,1,3,211,0), (18165,2,2,1087,311), (18241,1,3,587,0), (18316,1,3,859,0)],
   [(18408,10,3,191,0), (18495,1,3,163,0), (18498,1,3,607,0), (18531,2,3,167,0), (18559,3,3,839,0), (18610,3,3,239,0), (18629,2,3,179,0), (18708,1,3,151,0), (18738,2,1,199,239), (18796,3,1,139,1039), (18827,7,3,827,0), (18852,5,3,467,0), (19077,2,3,107,0), (19080,4,3,431,0), (19082,8,3,79,0), (19084,5,3,227,0), (19100,3,1,131,563), (19187,2,3,983,0), (19237,8,3,307,0), (19249,4,3,179,0), (19395,11,1,467,1063), (19411,2,3,479,0), (19505,2,3,107,0), (19554,9,3,131,0), (19581,9,3,263,0)],
   [(19583,13,3,743,0), (19681,1,3,359,0), (19703,1,3,131,0), (19709,8,2,199,227), (19720,17,2,983,311), (19771,5,3,283,0), (19824,13,3,503,0), (19850,5,3,307,0), (19899,6,3,131,0), (19932,2,3,199,0), (19971,1,3,499,0), (19985,5,3,331,0), (19986,4,3,271,0), (20065,6,3,227,0), (20151,7,3,463,0), (20183,3,3,163,0), (20246,7,3,383,0), (20273,3,3,631,0), (20555,5,3,347,0), (20653,11,2,359,311), (20678,2,2,347,307), (20703,2,1,223,151), (20720,4,1,107,167), (20732,3,2,151,271), (20740,8,3,139,0)],
   [(20802,16,3,107,0), (20822,1,3,151,0), (20855,0,0,0,0), (20889,4,1,719,239), (20958,1,3,127,0), (21051,3,2,419,727), (21087,6,3,151,0), (21129,7,3,1171,0), (21314,2,3,131,0), (21353,7,3,479,0), (21408,1,3,271,0), (21446,3,1,1163,499), (21447,3,3,199,0), (21448,9,3,571,0), (21456,7,1,263,463), (21479,3,3,919,0), (21546,2,3,839,0), (21569,1,3,107,0), (21619,6,3,223,0), (21624,6,2,311,691), (21696,18,3,127,0), (21727,2,3,659,0), (21738,14,3,271,0), (21839,3,3,599,0), (21920,3,3,107,0)],
   [(21925,2,3,491,0), (21939,2,1,139,227), (21961,11,3,47,0), (22061,1,3,131,0), (22090,3,3,571,0), (22150,1,1,547,1123), (22161,7,3,383,0), (22208,4,2,167,311), (22210,7,3,787,0), (22278,8,3,67,0), (22325,2,3,191,0), (22327,4,3,719,0), (22395,4,3,379,0), (22431,9,3,503,0), (22507,6,2,607,151), (22515,9,1,223,107), (22526,3,3,503,0), (22565,15,3,59,0), (22631,4,3,467,0), (22774,4,3,211,0), (22842,9,1,859,139), (22858,2,2,163,751), (22895,6,3,643,0), (23040,2,1,167,239), (23053,5,3,739,0)],
   [(23066,1,3,443,0), (23144,10,1,599,523), (23218,14,3,311,0), (23310,7,3,383,0), (23328,1,3,727,0), (23395,1,3,823,0), (23411,2,2,367,811), (23430,11,2,131,127), (23457,13,3,227,0), (23488,2,2,919,131), (23493,8,3,47,0), (23502,1,3,131,0), (23576,1,3,211,0), (23643,5,3,131,0), (23687,2,1,127,827), (23712,2,2,271,1051), (23733,3,2,191,647), (23802,4,1,1171,487), (23813,6,3,127,0), (23836,2,3,163,0), (23876,4,3,239,0), (23908,0,0,0,0), (23931,7,2,107,139), (23981,11,3,811,0), (24134,17,3,59,0)],
   [(24217,1,3,1091,0), (24254,2,1,271,127), (24268,4,3,439,0), (24319,1,2,863,127), (24333,13,1,151,599), (24340,3,3,131,0), (24391,1,1,251,271), (24435,1,3,367,0), (24440,2,1,683,263), (24461,9,3,619,0), (24547,6,3,167,0), (24575,6,1,127,131), (24659,2,3,211,0), (24706,2,1,499,131), (24712,3,3,167,0), (24728,1,1,179,167), (24785,1,3,599,0), (24991,9,3,347,0), (25004,1,3,263,0), (25009,3,2,179,331), (25051,3,3,139,0), (25100,1,3,107,0), (25143,4,1,631,127), (25177,5,2,431,619), (25199,17,3,107,0)],
   [(25239,6,3,359,0), (25240,6,3,307,0), (25382,6,1,167,283), (25396,9,1,463,167), (25398,3,3,223,0), (25404,4,1,223,107), (25409,15,1,523,439), (25432,1,3,547,0), (25454,8,3,823,0), (25508,14,3,331,0), (25562,3,3,163,0), (25574,14,2,167,547), (25594,4,1,311,619), (25633,6,2,223,263), (25680,5,3,127,0), (25696,8,3,659,0), (25803,6,3,211,0), (25813,2,1,151,607), (25882,4,3,167,0), (25917,8,3,683,0), (25924,11,3,1151,0), (25934,1,3,199,0), (25985,6,1,739,823), (26073,4,3,223,0), (26172,5,3,631,0)],
   [(26186,5,1,1151,331), (26216,3,2,191,523), (26227,2,3,127,0), (26284,4,3,107,0), (26349,8,3,431,0), (26378,6,1,1031,311), (26388,4,3,331,0), (26398,12,1,1087,167), (26416,10,3,359,0), (26425,3,3,359,0), (26485,8,3,131,0), (26497,3,3,211,0), (26524,8,3,271,0), (26526,1,3,547,0), (26550,3,1,503,443), (26581,15,1,383,107), (26582,1,3,263,0), (26614,5,2,439,211), (26661,11,3,47,0), (26681,3,3,1123,0), (26696,1,2,191,631), (26747,2,3,503,0), (26758,1,3,919,0), (26780,4,2,607,0), (26789,0,0,0,0)],
   [(26819,2,1,619,163), (26830,8,1,191,271), (26836,7,1,163,1063), (26879,2,2,251,0), (26897,2,2,199,0), (26931,2,2,727,0), (27009,4,1,659,107), (27152,1,1,251,379), (27197,1,2,1051,0), (27245,10,2,47,0), (27258,5,2,467,0), (27356,2,2,379,0), (27391,0,0,0,0), (27395,6,2,547,0), (27529,5,2,571,0), (27641,1,2,271,0), (27671,9,2,367,0), (27677,1,2,919,0), (27696,4,2,947,0), (27730,15,2,383,0), (27778,0,0,0,0), (27813,17,2,1051,0), (27819,13,2,199,0), (27867,1,2,239,0), (27884,4,2,691,0)],
   [(27978,5,2,283,0), (27989,1,2,107,0), (28025,5,2,107,0), (28065,2,2,107,0), (28132,2,1,127,587), (28158,8,2,227,0), (28202,6,2,739,0), (28218,1,2,131,0), (28292,10,2,1019,0), (28325,10,2,571,0), (28486,4,2,1171,0), (28556,12,2,167,0), (28647,11,2,167,0), (28718,2,2,167,0), (28785,2,2,587,0), (28835,21,2,103,0), (28905,13,2,227,0), (29022,10,2,311,0), (29114,2,2,383,0), (29230,5,2,347,0), (29252,6,2,991,0), (29427,5,1,487,163), (29469,13,2,131,0), (29528,1,2,131,0), (29536,4,2,439,0)],
   [(29652,4,2,131,0), (29731,3,1,107,223), (29763,11,1,47,151), (29874,6,2,503,0), (29882,1,2,151,0), (29949,2,2,479,0), (29981,1,2,587,0), (29997,12,1,47,307), (30005,15,1,599,107), (30090,4,2,239,0), (30115,2,2,811,0), (30121,13,2,587,0), (30140,2,2,139,0), (30234,6,2,211,0), (30244,7,2,107,0), (30257,1,2,239,0), (30279,2,2,139,0), (30295,3,2,211,0), (30302,3,2,251,0), (30321,3,2,239,0), (30326,9,1,227,107), (30331,4,2,487,0), (30346,7,2,691,0), (30357,4,2,491,0), (30450,1,2,107,0)],
   [(30474,14,2,523,0), (30479,1,2,223,0), (30739,5,2,967,0), (30765,8,1,223,139), (30772,6,2,131,0), (30826,1,2,991,0), (30842,2,2,359,0), (30850,9,2,251,0), (30881,3,2,331,0), (30905,4,2,599,0), (30991,1,2,127,0), (31068,8,2,331,0), (31069,1,1,719,223), (31120,15,1,59,179), (31149,6,2,463,0), (31167,3,1,139,347), (31242,4,2,179,0), (31275,1,2,643,0), (31302,2,2,191,0), (31348,3,2,283,0), (31362,1,2,131,0), (31401,1,2,1051,0), (31412,2,2,383,0), (31475,9,2,131,0), (31532,2,1,131,307)],
   [(31540,7,2,367,0), (31560,2,2,359,0), (31649,5,1,127,131), (31778,10,2,191,0), (31782,2,2,347,0), (31807,3,2,131,0), (31808,2,2,139,0), (31817,1,2,223,0), (31859,3,2,523,0), (31860,1,2,227,0), (32065,8,2,211,0), (32111,9,2,467,0), (32148,1,2,131,0), (32194,3,1,211,179), (32230,3,2,683,0), (32276,4,2,107,0), (32289,4,2,619,0), (32299,2,2,223,0), (32300,7,2,191,0), (32396,6,2,167,0), (32417,10,2,223,0), (32420,3,2,479,0), (32475,2,1,163,331), (32481,4,1,127,151), (32509,1,1,367,127)],
   [(32524,3,1,1039,163), (32548,2,2,811,0), (32587,4,2,839,0), (32647,1,2,239,0), (32661,3,2,151,0), (32712,1,2,311,0), (32714,6,2,151,0), (32716,2,2,751,0), (32744,5,1,307,167), (32785,9,2,131,0), (32801,2,2,163,0), (32819,10,2,919,0), (32830,2,2,191,0), (32835,3,1,139,227), (32879,23,2,227,0), (32889,6,2,139,0), (32902,1,1,151,347), (32978,1,2,439,0), (32993,6,2,163,0), (33090,1,1,547,131), (33106,17,2,179,0), (33128,2,1,179,139), (33244,13,2,359,0), (33247,2,2,331,0), (33250,8,2,139,0)],
   [(33288,3,2,307,0), (33319,2,2,683,0), (33422,3,1,179,499), (33564,4,2,167,0), (33581,7,2,131,0), (33587,2,2,467,0), (33616,2,2,163,0), (33642,3,2,907,0), (33653,8,2,367,0), (33662,6,2,587,0), (33712,0,0,0,0), (33779,2,1,163,127), (33850,2,2,431,0), (33851,1,1,131,191), (33958,9,2,227,0), (33979,9,2,467,0), (34028,8,1,263,503), (34043,2,2,743,0), (34344,1,2,367,0), (34424,4,1,151,191), (34433,5,2,167,0), (34535,8,2,1039,0), (34597,3,2,883,0), (34632,1,1,163,467), (34639,3,2,911,0)],
   [(34686,2,2,499,0), (34718,1,2,191,0), (34795,1,1,163,127), (34889,1,2,199,0), (34894,4,2,127,0), (34941,1,2,499,0), (34961,6,2,907,0), (35058,1,1,167,179), (35207,22,2,263,0), (35257,10,2,271,0), (35279,2,2,1039,0), (35412,9,1,107,1087), (35456,3,2,907,0), (35459,5,2,127,0), (35465,12,2,127,0), (35498,2,1,127,619), (35538,1,2,139,0), (35542,5,2,331,0), (35552,6,2,263,0), (35602,5,2,167,0), (35624,3,2,619,0), (35711,1,2,331,0), (35735,2,2,163,0), (35803,15,1,659,151), (35826,1,2,179,0)],
   [(35877,5,2,263,0), (35907,1,2,107,0), (35984,6,2,251,0), (36054,1,2,223,0), (36062,13,2,59,0), (36083,1,2,199,0), (36097,5,2,271,0), (36143,1,1,751,191), (36161,9,2,107,0), (36232,1,2,239,0), (36253,6,2,163,0), (36330,1,1,1087,311), (36367,7,2,523,0), (36396,13,2,227,0), (36429,8,2,307,0), (36435,2,2,263,0), (36451,3,2,739,0), (36459,2,1,191,1039), (36571,2,2,311,0), (36614,9,2,211,0), (36644,1,1,647,223), (36664,7,2,107,0), (36665,3,2,307,0), (36705,5,2,251,0), (36713,2,2,163,0)],
   [(36741,8,2,503,0), (36791,4,2,179,0), (36863,2,2,1031,0), (36880,1,2,743,0), (36885,9,2,691,0), (36922,7,2,547,0), (36953,7,2,167,0), (37026,8,2,331,0), (37036,5,2,359,0), (37057,7,2,491,0), (37118,3,2,1063,0), (37150,3,2,347,0), (37255,8,2,163,0), (37258,1,2,179,0), (37294,3,2,191,0), (37411,7,2,127,0), (37438,4,1,439,487), (37488,3,2,271,0), (37517,7,2,179,0), (37530,1,2,431,0), (37571,3,2,131,0), (37688,1,2,311,0), (37701,8,1,467,439), (37737,15,2,739,0), (37831,9,2,239,0)],
   [(37862,10,1,307,191), (37914,6,2,491,0), (37949,2,2,227,0), (38021,3,2,491,0), (38070,2,2,167,0), (38086,6,2,199,0), (38158,4,2,463,0), (38166,4,2,587,0), (38207,1,2,787,0), (38252,5,2,347,0), (38263,8,2,479,0), (38356,0,0,0,0), (38397,4,2,359,0), (38522,4,1,643,379), (38530,7,2,491,0), (38539,2,2,263,0), (38553,12,2,263,0), (38567,1,1,131,547), (38589,4,1,107,167), (38611,1,2,127,0), (38629,7,2,607,0), (38665,4,2,251,0), (38699,19,2,79,0), (38710,12,2,239,0), (38788,2,2,739,0)],
   [(38811,9,2,131,0), (38822,1,2,479,0), (38912,8,2,787,0), (38942,1,2,151,0), (38999,2,2,131,0), (39069,2,2,347,0), (39097,4,1,487,223), (39140,4,2,347,0), (39247,6,1,251,131), (39251,7,2,139,0), (39334,3,2,751,0), (39340,3,2,367,0), (39354,15,1,347,179), (39421,5,1,179,107), (39423,3,1,1151,367), (39427,12,1,239,151), (39443,4,2,211,0), (39695,5,2,311,0), (39704,3,2,523,0), (39731,2,2,139,0), (39746,1,2,131,0), (39778,11,2,211,0), (39825,2,2,503,0), (39850,6,2,107,0), (39851,2,2,211,0)],
   [(39937,11,2,971,0), (40017,2,2,727,0), (40038,16,1,443,379), (40117,2,2,263,0), (40164,8,1,151,131), (40190,2,2,631,0), (40206,2,2,607,0), (40208,2,1,487,547), (40261,7,2,347,0), (40326,14,1,223,227), (40328,2,2,443,0), (40415,2,2,307,0), (40443,4,2,163,0), (40487,1,1,311,239), (40521,1,2,263,0), (40577,3,2,167,0), (40621,2,2,379,0), (40691,2,2,107,0), (40725,9,2,127,0), (40798,1,2,311,0), (40853,4,2,271,0), (40931,12,2,131,0), (40980,6,2,163,0), (40989,1,2,163,0), (41004,2,2,179,0)],
   [(41019,6,2,151,0), (41089,1,2,211,0), (41232,14,2,59,0), (41240,8,1,59,107), (41253,2,2,359,0), (41284,3,2,659,0), (41349,8,1,211,359), (41505,13,2,167,0), (41552,2,2,967,0), (41575,4,2,1103,0), (41615,14,2,131,0), (41660,1,2,151,0), (41818,3,2,431,0), (41828,4,1,439,463), (41836,1,2,263,0), (41861,1,2,1123,0), (42020,5,2,211,0), (42028,6,2,431,0), (42034,12,1,491,127), (42061,12,1,83,263), (42132,6,1,383,863), (42157,19,2,331,0), (42185,6,2,643,0), (42194,5,2,463,0), (42249,3,2,431,0)],
   [(42259,1,2,1063,0), (42280,2,2,811,0), (42338,3,2,751,0), (42387,4,2,127,0), (42396,9,1,251,547), (42431,2,2,1187,0), (42446,1,1,239,191), (42464,3,2,107,0), (42475,3,2,683,0), (42551,3,2,179,0), (42572,6,2,619,0), (42669,5,1,467,127), (42759,1,2,131,0), (42802,1,2,127,0), (42821,1,2,283,0), (42824,1,2,743,0), (42898,5,2,107,0), (43000,0,0,0,0), (43063,5,2,487,0), (43093,13,1,131,367), (43098,8,1,79,167), (43099,2,2,419,0), (43235,4,2,179,0), (43293,5,2,131,0), (43339,9,2,79,0)],
   [(43381,6,2,107,0), (43396,2,2,163,0), (43408,1,1,167,439), (43430,0,0,0,0), (43488,6,2,107,0), (43490,8,1,307,547), (43575,1,2,167,0), (43645,0,0,0,0), (43653,1,2,751,0), (43665,4,1,383,911), (43692,5,1,191,139), (43745,5,2,739,0), (43751,4,2,167,0), (43806,6,1,491,151), (43813,9,2,79,0), (43921,6,2,563,0), (43968,5,2,107,0), (43991,9,2,47,0), (44008,2,1,107,179), (44093,1,2,359,0), (44145,4,2,751,0), (44225,14,1,163,131), (44245,12,2,179,0), (44339,12,2,263,0), (44373,13,1,359,1103)],
   [(44379,2,2,727,0), (44502,8,2,227,0), (44515,2,2,127,0), (44550,9,1,743,239), (44561,9,1,199,151), (44809,8,2,251,0), (44815,3,2,383,0), (44930,2,2,683,0), (44952,4,2,643,0), (44973,1,2,251,0), (44992,1,2,263,0), (44997,6,2,1103,0), (45036,16,2,983,0), (45069,11,1,163,463), (45071,7,2,359,0), (45091,7,2,487,0), (45276,3,2,211,0), (45292,2,2,107,0), (45306,7,1,607,107), (45312,9,1,523,1171), (45328,5,2,179,0), (45331,5,2,307,0), (45396,5,2,211,0), (45455,5,2,167,0), (45496,2,2,647,0)],
   [(45512,6,1,419,491), (45548,2,2,211,0), (45574,8,2,283,0), (45657,6,1,127,359), (45682,12,2,467,0), (45689,4,2,127,0), (45732,15,2,163,0), (45741,4,1,179,347), (45799,1,2,739,0), (45823,23,2,487,0), (45840,2,1,239,467), (45866,1,2,223,0), (45993,6,2,499,0), (46045,7,2,239,0), (46060,5,2,239,0), (46065,6,2,467,0), (46158,4,2,131,0), (46197,4,2,127,0), (46237,10,2,331,0), (46272,4,2,379,0), (46310,3,2,179,0), (46327,9,2,1123,0), (46346,4,2,383,0), (46501,11,2,227,0), (46546,3,2,719,0)],
   [(46595,6,2,223,0), (46666,4,2,919,0), (46684,2,2,463,0), (46718,21,2,127,0), (46731,5,2,163,0), (46802,2,2,151,0), (46827,0,0,0,0), (46949,9,2,199,0), (46951,1,2,131,0), (46964,2,2,191,0), (47004,1,2,587,0), (47068,1,2,463,0), (47093,3,1,1019,359), (47136,5,1,199,227), (47168,6,2,487,0), (47193,2,2,479,0), (47253,10,2,467,0), (47282,1,2,179,0), (47324,1,2,191,0), (47327,15,2,167,0), (47342,6,2,887,0), (47344,1,2,131,0), (47391,8,2,271,0), (47411,3,2,443,0), (47463,1,1,107,419)],
   [(47464,6,2,827,0), (47521,13,2,107,0), (47613,9,2,439,0), (47629,8,2,311,0), (47657,12,1,127,239), (47701,4,1,251,331), (47789,3,1,131,1091), (47873,1,2,223,0), (47913,3,2,311,0), (47924,3,2,839,0), (47980,8,2,47,0), (47987,18,2,107,0), (47992,4,2,131,0), (48023,1,2,199,0), (48055,5,2,1151,0), (48091,2,2,347,0), (48228,7,2,443,0), (48289,0,0,0,0), (48337,5,2,383,0), (48347,5,2,151,0), (48357,6,2,599,0), (48416,9,2,839,0), (48442,8,1,83,167), (48522,2,2,179,0), (48533,1,2,107,0)],
   [(48545,3,2,163,0), (48550,1,2,1019,0), (48562,2,2,131,0), (48600,10,1,683,919), (48694,4,1,191,331), (48759,16,2,199,0), (48768,1,2,743,0), (48879,2,1,503,607), (48885,1,2,227,0), (48965,1,1,839,367), (48970,4,2,199,0), (49032,5,2,491,0), (49034,3,2,163,0), (49075,4,2,107,0), (49117,13,2,1151,0), (49175,1,2,107,0), (49225,1,2,787,0), (49301,3,2,1171,0), (49340,6,2,127,0), (49407,0,0,0,0), (49481,10,2,103,0), (49486,5,1,283,607), (49525,3,2,647,0), (49572,2,2,107,0), (49585,2,2,263,0)],
   [(49592,1,2,271,0), (49706,5,2,151,0), (49727,5,1,743,131), (49731,1,2,823,0), (49762,3,2,167,0), (49767,6,2,131,0), (49773,26,2,59,0), (49862,11,2,179,0), (49883,18,2,139,0), (49962,3,2,419,0), (49998,1,2,191,0), (50143,3,2,479,0), (50183,5,2,227,0), (50219,4,2,131,0), (50228,2,1,359,107), (50253,7,2,107,0), (50303,6,2,983,0), (50317,5,2,163,0), (50426,2,2,151,0), (50493,4,2,587,0), (50537,11,2,47,0), (50615,9,2,263,0), (50666,13,2,587,0), (50672,2,2,647,0), (50713,4,2,251,0)],
   [(50890,6,2,887,0), (50901,5,2,283,0), (50905,3,2,139,0), (51035,8,2,47,0), (51040,22,2,59,0), (51069,6,2,263,0), (51079,1,1,911,199), (51118,4,1,467,211), (51126,9,2,863,0), (51177,2,2,107,0), (51183,3,2,139,0), (51207,1,2,199,0), (51298,11,1,67,107), (51384,1,2,139,0), (51389,3,2,1103,0), (51408,1,1,499,379), (51421,1,2,163,0), (51424,1,2,167,0), (51464,9,2,47,0), (51471,0,0,0,0), (51481,10,1,139,239), (51554,3,2,967,0), (51579,2,2,619,0), (51632,1,2,359,0), (51779,5,2,107,0)],
   [(51895,18,1,839,491), (51972,1,2,307,0), (51976,3,2,811,0), (51986,14,2,151,0), (52023,2,2,227,0), (52039,4,2,127,0), (52070,1,2,947,0), (52108,2,2,859,0), (52196,24,2,919,0), (52199,10,1,179,587), (52241,2,2,139,0), (52260,3,2,491,0), (52285,4,2,107,0), (52389,2,2,127,0), (52399,1,2,163,0), (52520,8,2,167,0), (52534,15,2,107,0), (52556,1,2,223,0), (52575,3,1,179,127), (52687,2,1,163,443), (52694,1,2,211,0), (52711,6,2,751,0), (52718,0,0,0,0), (52781,5,2,211,0), (52810,2,2,631,0)],
   [(52829,2,1,739,127), (52857,4,2,383,0), (52893,1,2,307,0), (52938,1,2,599,0), (52949,2,2,347,0), (52967,2,2,859,0), (53050,3,2,223,0), (53128,2,1,379,607), (53280,2,2,523,0), (53292,1,2,283,0), (53300,19,2,47,0), (53304,3,2,1039,0), (53379,5,2,311,0), (53419,7,1,907,251), (53517,4,2,307,0), (53528,12,2,239,0), (53533,17,2,151,0), (53585,1,1,331,0), (53600,6,1,139,0), (53833,15,1,179,0), (53893,11,1,311,0), (53960,1,1,211,0), (53962,6,1,263,0), (53966,2,1,239,0), (53982,3,1,239,0)],
   [(54016,8,1,107,0), (54037,8,1,739,0), (54039,6,1,127,0), (54044,8,1,163,0), (54051,0,0,0,0), (54185,3,1,599,0), (54209,9,1,727,0), (54218,5,1,811,0), (54264,5,1,487,0), (54295,6,1,107,0), (54352,0,0,0,0), (54392,2,1,383,0), (54516,5,1,859,0), (54530,6,1,479,0), (54552,4,1,359,0), (54580,5,1,283,0), (54619,8,1,827,0), (54690,5,1,131,0), (54724,10,1,131,0), (54729,4,1,251,0), (54806,2,1,163,0), (54825,0,0,0,0), (54881,5,1,163,0), (54885,3,1,227,0), (54978,3,1,631,0)],
   [(55013,1,1,251,0), (55019,6,1,307,0), (55021,2,1,139,0), (55042,1,1,307,0), (55060,1,1,107,0), (55133,12,1,659,0), (55227,9,1,491,0), (55240,1,1,331,0), (55267,4,1,499,0), (55278,5,1,467,0), (55395,6,1,359,0), (55406,1,1,739,0), (55434,12,1,79,0), (55436,6,1,127,0), (55437,1,1,211,0), (55503,2,1,179,0), (55578,6,1,971,0), (55597,1,1,131,0), (55771,0,0,0,0), (55823,6,1,443,0), (55826,3,1,211,0), (55926,14,1,47,0), (55948,5,1,911,0), (56020,3,1,227,0), (56061,10,1,59,0)],
   [(56196,17,1,547,0), (56199,1,1,1031,0), (56286,4,1,983,0), (56312,5,1,227,0), (56330,0,0,0,0), (56379,2,1,307,0), (56427,10,1,131,0), (56556,9,1,167,0), (56567,10,1,727,0), (56584,5,1,1019,0), (56601,1,1,167,0), (56786,1,1,239,0), (56824,4,1,811,0), (56843,11,1,179,0), (56865,4,1,127,0), (56888,5,1,491,0), (56896,2,1,191,0), (56999,2,1,251,0), (57076,1,1,683,0), (57092,3,1,211,0), (57098,1,1,367,0), (57112,6,1,167,0), (57146,5,1,383,0), (57317,7,1,163,0), (57360,1,1,1163,0)],
   [(57434,10,1,71,0), (57438,3,1,139,0), (57441,5,1,131,0), (57501,2,1,251,0), (57502,3,1,631,0), (57541,3,1,307,0), (57609,2,1,167,0), (57616,1,1,263,0), (57632,4,1,439,0), (57712,11,1,59,0), (57786,2,1,211,0), (57794,8,1,131,0), (57873,16,1,103,0), (57878,0,0,0,0), (58027,6,1,547,0), (58092,4,1,179,0), (58102,5,1,367,0), (58228,1,1,383,0), (58253,16,1,47,0), (58262,3,1,199,0), (58317,3,1,347,0), (58376,3,1,359,0), (58381,5,1,331,0), (58419,1,1,227,0), (58439,7,1,211,0)],
   [(58509,7,1,619,0), (58526,9,1,191,0), (58533,8,1,307,0), (58577,1,1,223,0), (58674,6,1,467,0), (58679,10,1,67,0), (58702,6,1,1019,0), (58879,1,1,439,0), (58911,2,1,131,0), (58942,2,1,271,0), (59005,12,1,67,0), (59052,2,1,139,0), (59072,2,1,439,0), (59113,10,1,107,0), (59147,1,1,311,0), (59183,3,1,127,0), (59208,5,1,127,0), (59220,10,1,107,0), (59256,6,1,239,0), (59283,6,1,167,0), (59359,10,1,179,0), (59444,5,1,239,0), (59449,2,1,307,0), (59479,3,1,239,0), (59484,2,1,271,0)],
   [(59506,7,1,463,0), (59703,4,1,179,0), (59711,1,1,691,0), (59733,5,1,139,0), (59747,1,1,347,0), (59782,1,1,251,0), (59811,5,1,443,0), (59849,9,1,919,0), (59862,10,1,107,0), (59905,3,1,107,0), (59909,9,1,307,0), (59937,4,1,359,0), (59959,2,1,131,0), (59976,6,1,199,0), (59983,1,1,263,0), (60156,9,1,127,0), (60175,1,1,751,0), (60180,2,1,239,0), (60236,2,1,347,0), (60239,8,1,691,0), (60250,7,1,179,0), (60285,5,1,971,0), (60297,2,1,271,0), (60348,2,1,163,0), (60394,6,1,107,0)],
   [(60416,10,1,71,0), (60501,0,0,0,0), (60509,1,1,263,0), (60554,11,1,163,0), (60662,2,1,487,0), (60672,8,1,967,0), (60675,4,1,127,0), (60677,2,1,307,0), (60954,6,1,283,0), (60972,5,1,839,0), (60994,12,1,139,0), (61001,4,1,347,0), (61018,1,1,907,0), (61022,7,1,431,0), (61026,9,1,383,0), (61090,1,1,127,0), (61171,3,1,647,0), (61254,2,1,751,0), (61275,0,0,0,0), (61324,1,1,311,0), (61388,1,1,499,0), (61424,11,1,1051,0), (61453,4,1,151,0), (61521,11,1,719,0), (61570,1,1,467,0)],
   [(61654,3,1,859,0), (61658,14,1,131,0), (61691,4,1,127,0), (61879,9,1,227,0), (61897,8,1,127,0), (61975,5,1,179,0), (61983,4,1,419,0), (62014,9,1,647,0), (62056,5,1,251,0), (62134,3,1,347,0), (62139,1,1,179,0), (62154,5,1,179,0), (62181,2,1,223,0), (62286,11,1,67,0), (62340,8,1,179,0), (62369,6,1,283,0), (62450,4,1,107,0), (62466,9,1,467,0), (62481,3,1,347,0), (62497,1,1,179,0), (62516,12,1,127,0), (62531,13,1,47,0), (62550,1,1,107,0), (62563,3,1,163,0), (62653,4,1,211,0)],
   [(62694,0,0,0,0), (62697,3,1,191,0), (62933,1,1,131,0), (62965,2,1,647,0), (62986,1,1,191,0), (63136,3,1,179,0), (63184,1,1,331,0), (63220,17,1,47,0), (63233,3,1,271,0), (63267,8,1,151,0), (63297,10,1,179,0), (63491,5,1,167,0), (63531,3,1,223,0), (63546,8,1,223,0), (63576,5,1,227,0), (63625,5,1,139,0), (63754,3,1,223,0), (63831,3,1,607,0), (63866,8,1,47,0), (63900,5,1,151,0), (63902,3,1,131,0), (63936,3,1,251,0), (63972,1,1,163,0), (63985,5,1,239,0), (64027,0,0,0,0)],
   [(64060,2,1,691,0), (64107,9,1,47,0), (64148,2,1,367,0), (64149,9,1,227,0), (64236,4,1,131,0), (64291,3,1,167,0), (64339,5,1,331,0), (64425,5,1,727,0), (64435,6,1,223,0), (64437,1,1,919,0), (64464,4,1,379,0), (64496,16,1,859,0), (64541,3,1,499,0), (64690,1,1,107,0), (64695,11,1,131,0), (64746,23,1,823,0), (64809,8,1,499,0), (64829,1,1,419,0), (64836,7,1,251,0), (64923,5,1,127,0), (64982,9,1,127,0), (65018,3,1,311,0), (65105,2,1,199,0), (65129,6,1,599,0), (65163,4,1,263,0)],
   [(65231,0,0,0,0), (65306,1,1,467,0), (65342,4,1,523,0), (65372,9,1,107,0), (65397,3,1,367,0), (65400,11,1,311,0), (65411,4,1,863,0), (65476,5,1,163,0), (65497,3,1,163,0), (65518,1,1,151,0), (65575,0,0,0,0), (65608,14,1,47,0), (65674,6,1,487,0), (65717,2,1,271,0), (65760,1,1,107,0), (65831,12,1,379,0), (65837,11,1,67,0), (65847,6,1,647,0), (65923,13,1,127,0), (65928,1,1,163,0), (65947,5,1,647,0), (65953,1,1,167,0), (65973,4,1,439,0), (65990,4,1,223,0), (66034,4,1,163,0)],
   [(66207,3,1,223,0), (66223,9,1,223,0), (66252,7,1,359,0), (66398,10,1,167,0), (66405,5,1,139,0), (66427,2,1,311,0), (66478,0,0,0,0), (66558,1,1,263,0), (66617,5,1,163,0), (66670,10,1,251,0), (66705,1,1,883,0), (66713,6,1,619,0), (66740,2,1,127,0), (66799,2,1,107,0), (66811,3,1,1039,0), (66886,8,1,719,0), (66970,6,1,191,0), (67011,3,1,563,0), (67059,1,1,127,0), (67228,4,1,883,0), (67273,7,1,311,0), (67286,4,1,859,0), (67299,6,1,167,0), (67308,3,1,131,0), (67335,1,1,523,0)],
   [(67362,11,1,283,0), (67375,2,1,127,0), (67385,3,1,811,0), (67441,1,1,1039,0), (67469,1,1,863,0), (67586,4,1,107,0), (67634,12,1,167,0), (67700,1,1,431,0), (67726,1,1,227,0), (67732,2,1,263,0), (67762,1,1,419,0), (67767,2,1,1151,0), (67816,7,1,479,0), (67819,2,1,131,0), (67822,10,1,503,0), (67861,6,1,251,0), (67941,3,1,863,0), (67956,5,1,223,0), (68054,18,1,227,0), (68154,9,1,107,0), (68176,4,1,191,0), (68177,4,1,383,0), (68248,4,1,151,0), (68337,2,1,983,0), (68353,12,1,643,0)],
   [(68387,1,1,151,0), (68412,11,1,479,0), (68463,3,1,491,0), (68573,5,1,163,0), (68588,12,1,463,0), (68594,2,1,227,0), (68622,14,1,107,0), (68643,2,1,139,0), (68730,1,1,211,0), (68750,3,1,151,0), (68779,6,1,823,0), (68801,4,1,167,0), (68814,4,1,571,0), (68829,1,1,463,0), (68834,1,1,1063,0), (68868,13,1,463,0), (68876,13,1,47,0), (68879,1,1,607,0), (68937,1,1,827,0), (68955,4,1,503,0), (69105,6,1,151,0), (69117,1,1,199,0), (69132,2,1,167,0), (69171,9,1,823,0), (69325,6,1,383,0)],
   [(69400,11,1,107,0), (69549,2,1,251,0), (69558,4,1,139,0), (69576,1,1,367,0), (69665,9,1,59,0), (69670,3,1,139,0), (69702,1,1,487,0), (69703,0,0,0,0), (69707,2,1,743,0), (69722,12,1,307,0), (69728,7,1,919,0), (69876,1,1,131,0), (69931,1,1,239,0), (69948,3,1,139,0), (70010,1,1,139,0), (70018,18,1,223,0), (70034,3,1,379,0), (70048,1,1,151,0), (70062,6,1,307,0), (70064,4,1,199,0), (70167,14,1,47,0), (70186,1,1,739,0), (70197,11,1,131,0), (70236,8,1,223,0), (70294,5,1,211,0)],
   [(70301,2,1,167,0), (70312,5,1,1087,0), (70355,11,1,919,0), (70410,2,1,227,0), (70412,2,1,863,0), (70474,1,1,787,0), (70532,9,1,151,0), (70545,7,1,331,0), (70588,9,1,443,0), (70634,2,1,911,0), (70667,3,1,223,0), (70772,4,1,283,0), (70872,9,1,467,0), (70943,2,1,163,0), (70958,4,1,683,0), (71062,2,1,523,0), (71123,1,1,127,0), (71142,5,1,619,0), (71182,18,1,947,0), (71246,5,1,683,0), (71315,4,1,643,0), (71336,3,1,223,0), (71375,3,1,127,0), (71439,2,1,127,0), (71450,5,1,151,0)],
   [(71477,3,1,139,0), (71514,2,1,503,0), (71698,3,1,479,0), (71767,0,0,0,0), (71810,0,0,0,0), (71816,13,1,59,0), (71905,3,1,271,0), (71910,3,1,227,0), (71961,5,1,419,0), (72010,1,1,431,0), (72025,0,0,0,0), (72050,9,1,47,0), (72109,5,1,107,0), (72127,2,1,359,0), (72132,1,1,167,0), (72145,1,1,367,0), (72221,1,1,1091,0), (72244,4,1,307,0), (72331,10,1,139,0), (72343,2,1,307,0), (72349,10,1,503,0), (72403,1,1,223,0), (72421,3,1,487,0), (72521,1,1,179,0), (72531,3,1,107,0)],
   [(72545,1,1,1103,0), (72682,1,1,443,0), (72713,0,0,0,0), (72722,4,1,107,0), (72829,4,1,107,0), (72832,1,1,587,0), (72860,10,1,307,0), (72884,6,1,719,0), (72944,6,1,271,0), (72957,2,1,307,0), (73081,13,1,971,0), (73116,11,1,211,0), (73121,4,1,127,0), (73206,1,1,811,0), (73239,14,1,163,0), (73242,13,1,487,0), (73263,1,1,163,0), (73380,1,1,1151,0), (73399,8,1,67,0), (73443,4,1,727,0), (73450,3,1,467,0), (73550,3,1,211,0), (73608,2,1,499,0), (73775,3,1,191,0), (73854,1,1,911,0)],
   [(73915,1,1,163,0), (73960,0,0,0,0), (73973,2,1,379,0), (74015,10,1,727,0), (74025,1,1,1019,0), (74035,3,1,151,0), (74038,7,1,503,0), (74132,0,0,0,0), (74189,5,1,139,0), (74197,6,1,107,0), (74219,7,1,307,0), (74266,9,1,359,0), (74295,11,1,191,0), (74317,8,1,239,0), (74318,2,1,251,0), (74389,2,1,271,0), (74406,14,1,523,0), (74464,2,1,463,0), (74591,1,1,251,0), (74630,12,1,811,0), (74678,7,1,151,0), (74789,6,1,347,0), (74871,13,1,223,0), (74872,4,1,691,0), (75032,14,1,163,0)],
   [(75132,5,1,859,0), (75260,5,1,887,0), (75337,1,1,271,0), (75353,10,1,79,0), (75435,8,1,587,0), (75436,3,1,431,0), (75445,6,1,631,0), (75627,15,1,271,0), (75685,1,1,359,0), (75694,7,1,443,0), (75749,3,1,599,0), (75799,19,1,163,0), (75862,6,1,163,0), (75939,11,1,359,0), (76042,4,1,127,0), (76057,3,1,887,0), (76077,6,1,431,0), (76097,1,1,251,0), (76117,8,1,271,0), (76172,3,1,199,0), (76294,6,1,199,0), (76352,1,1,227,0), (76370,11,1,139,0), (76398,2,1,151,0), (76484,6,1,167,0)],
   [(76668,10,1,83,0), (76680,3,1,1051,0), (76788,2,1,631,0), (76793,5,1,503,0), (76813,6,1,139,0), (76824,14,1,139,0), (76857,1,1,499,0), (76902,6,1,191,0), (76908,4,1,587,0), (76952,5,1,307,0)]].flatten),
  (30721, [(8797,15,7,431,0), (23335,5,1,167,631), (25145,4,3,487,0), (57520,3,1,907,0)]),
  (31589, [(31067,1,2,659,0), (33784,6,2,563,0), (40810,2,2,311,0), (49043,18,2,307,0), (54451,2,2,419,0), (68660,1,1,127,0), (69864,2,1,151,0), (71872,11,1,571,0), (76946,1,1,431,0)]),
  (31961, [(2059,1,11,211,139), (45966,4,1,127,191), (55328,9,2,487,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part84_ok : Checked (Cleared 24 31 checks part84) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part90 : List Entry := [
  (32209, [(1639,1,9,167,131), (5767,20,11,43,0), (7798,2,8,127,0), (34996,5,2,443,0), (36419,5,2,419,0), (37571,24,1,151,379), (47055,1,2,139,0), (60254,6,1,167,0), (63676,10,1,307,0), (63872,1,1,331,0)]),
  (32581, [(1277,3,2,239,223), (1701,8,1,599,191), (31521,3,2,191,0), (39976,3,1,139,283), (41034,11,1,811,139), (70089,3,1,331,0)]),
  (32953, [(15664,2,4,419,0), (21572,3,3,163,0), (21611,1,3,347,0), (29212,16,3,263,0), (56542,17,2,43,0), (65301,7,1,179,0)]),
  (33511, [
   [(6,14,2,43,347), (212,1,3,491,191), (265,1,3,151,1103), (284,1,6,223,419), (285,6,9,1187,139), (321,6,4,151,283), (387,12,4,151,107), (405,2,12,419,751), (646,1,9,499,211), (670,1,12,131,151), (723,5,3,163,223), (771,1,1,139,131), (802,14,4,443,151), (850,6,8,127,883), (877,2,4,631,239), (887,12,1,211,479), (953,1,4,223,151), (1019,2,3,191,151), (1029,1,3,347,379), (1086,10,2,883,599), (1217,11,3,211,743), (1258,10,8,163,43), (1272,1,3,239,139), (1339,2,4,283,131), (1578,7,7,179,379)],
   [(1591,5,1,431,191), (1654,5,9,251,383), (1682,8,1,383,619), (1766,4,5,311,199), (2075,4,8,563,43), (2088,1,2,311,223), (2157,2,4,211,359), (2180,4,6,967,227), (2218,4,3,151,163), (2243,3,1,887,491), (2266,1,1,1031,127), (2285,9,1,191,467), (2302,13,1,43,151), (2327,6,9,479,43), (2352,1,5,431,419), (2455,7,6,211,179), (2494,3,8,131,107), (2547,2,2,191,131), (2597,1,25,463,0), (2704,2,1,163,139), (2935,1,9,647,503), (3088,4,6,191,227), (3146,9,8,67,419), (3268,5,1,223,439), (3307,4,4,127,691)],
   [(3491,1,9,227,83), (3544,8,6,167,191), (3549,13,10,43,863), (3562,3,7,487,599), (3563,20,2,163,463), (3619,0,0,0,0), (3642,4,10,911,571), (3648,5,2,211,911), (3702,12,18,131,0), (3741,2,9,131,71), (3774,5,3,491,139), (3832,2,4,151,311), (3870,9,17,271,0), (3921,8,10,199,59), (4036,4,2,431,479), (4148,2,2,107,251), (4153,15,1,163,467), (4306,6,11,211,967), (4366,7,4,683,491), (4429,2,5,827,439), (4436,2,4,151,271), (4455,2,3,127,439), (4492,5,3,211,151), (4504,2,5,307,107), (4521,1,12,191,379)],
   [(4598,14,7,283,443), (4660,1,5,811,467), (4735,2,7,283,139), (4757,4,9,1039,1151), (4769,5,4,139,167), (4839,2,11,191,107), (4953,10,8,359,67), (5024,3,1,1123,163), (5080,1,2,139,1187), (5183,3,3,251,223), (5242,5,10,463,383), (5371,3,2,739,487), (5375,1,2,463,107), (5378,2,5,523,139), (5615,1,2,599,739), (5745,5,5,719,1123), (5749,3,11,587,179), (5792,16,1,283,503), (5891,3,2,127,271), (5894,2,1,239,419), (5897,1,9,163,283), (5948,3,7,983,127), (6000,6,8,887,563), (6055,3,4,167,131), (6146,3,3,787,311)],
   [(6232,1,9,971,239), (6235,6,5,467,863), (6252,4,2,179,347), (6496,7,1,131,179), (6500,2,10,443,0), (6545,8,3,151,131), (6559,10,7,1091,479), (6616,2,10,163,0), (6683,18,1,239,367), (6700,1,3,919,179), (6719,2,3,743,307), (6841,14,4,751,131), (6984,1,7,619,367), (6999,2,6,283,107), (7029,8,5,107,431), (7056,8,3,283,199), (7098,7,5,683,863), (7141,3,9,1087,0), (7267,2,2,307,463), (7287,1,4,179,163), (7290,4,4,191,347), (7388,2,1,271,1123), (7419,7,5,331,739), (7426,0,0,0,0), (7444,3,2,227,431)],
   [(7525,1,2,379,131), (7528,2,3,419,439), (7552,8,8,167,487), (7555,6,3,223,563), (7565,2,2,283,163), (7603,1,8,619,587), (7608,11,4,79,167), (7644,1,1,167,491), (7694,5,9,107,0), (7723,3,2,107,179), (7737,1,2,563,127), (7846,6,2,307,1171), (7906,7,6,647,199), (7972,7,8,107,179), (8033,3,5,499,479), (8120,5,3,283,251), (8133,4,7,127,659), (8216,2,7,547,263), (8223,17,5,43,659), (8245,1,2,359,127), (8283,1,1,379,1151), (8323,1,3,211,311), (8405,8,3,523,991), (8575,8,3,127,163), (8643,2,5,383,131)],
   [(8722,15,1,127,167), (8788,14,5,431,311), (8858,1,8,827,0), (8952,20,5,347,383), (9004,10,2,43,307), (9023,1,5,151,271), (9047,5,4,179,1087), (9153,3,1,139,563), (9189,13,2,331,751), (9195,2,2,967,163), (9253,6,7,191,0), (9261,8,2,227,127), (9263,2,7,283,0), (9397,6,2,227,367), (9464,5,7,379,0), (9490,2,2,139,131), (9559,15,7,139,0), (9597,5,4,971,439), (9616,1,2,587,331), (9626,1,1,383,199), (9632,9,1,331,127), (9771,7,7,131,0), (9794,1,6,107,179), (9804,2,1,227,191), (9847,1,2,227,163)],
   [(9970,2,2,691,139), (10056,25,3,107,359), (10215,7,1,599,107), (10264,10,2,211,283), (10325,2,7,151,0), (10482,6,4,863,419), (10508,7,2,199,463), (10517,4,5,1187,151), (10535,2,3,179,223), (10561,1,3,127,487), (10610,6,5,419,523), (10618,7,2,1163,107), (10737,9,3,239,131), (10803,14,6,59,0), (10970,5,5,199,151), (11101,4,1,211,683), (11228,1,6,443,0), (11234,11,3,227,823), (11305,10,6,127,0), (11328,6,6,179,0), (11336,9,6,911,0), (11438,1,3,683,151), (11443,2,6,1031,0), (11456,15,3,523,263), (11541,1,6,383,0)],
   [(11597,2,6,863,0), (11610,3,6,271,0), (11660,1,6,487,0), (11731,4,2,151,439), (11809,13,6,283,0), (11844,0,0,0,0), (11927,6,1,191,107), (11954,2,4,823,1123), (11979,8,1,379,727), (12000,3,4,887,563), (12047,6,3,107,131), (12058,1,4,971,199), (12134,9,3,383,751), (12161,1,3,191,163), (12237,15,5,443,751), (12324,3,1,107,271), (12341,16,6,139,0), (12427,6,1,523,223), (12446,1,6,263,0), (12451,3,4,719,167), (12543,1,4,191,179), (12566,7,1,419,211), (12738,8,6,163,0), (12751,5,6,863,0), (12838,1,5,863,0)],
   [(12905,10,3,131,127), (12976,7,2,643,263), (13004,1,5,107,0), (13029,1,4,643,919), (13108,7,4,107,271), (13128,8,4,107,631), (13193,11,5,43,0), (13254,0,0,0,0), (13266,2,5,643,0), (13267,3,5,163,0), (13347,8,1,83,131), (13383,11,5,127,0), (13413,8,3,131,127), (13449,8,5,107,0), (13470,3,5,619,0), (13502,1,2,367,263), (13540,3,3,191,127), (13723,11,2,383,139), (13747,6,5,499,0), (13803,6,3,1019,331), (13885,2,4,107,787), (13932,25,2,239,887), (14058,4,5,107,0), (14085,5,2,491,163), (14100,0,0,0,0)],
   [(14109,2,5,487,0), (14123,15,5,607,0), (14220,7,1,947,563), (14252,5,4,163,563), (14258,10,2,167,227), (14269,2,5,523,0), (14319,8,3,479,107), (14372,7,1,127,179), (14429,0,0,0,0), (14473,2,4,179,127), (14524,11,5,467,0), (14538,8,5,359,0), (14595,6,1,631,983), (14687,1,5,131,0), (14726,1,5,379,0), (15093,7,4,311,223), (15153,2,4,191,107), (15163,1,3,179,431), (15196,3,5,683,0), (15215,1,1,443,379), (15225,1,1,223,1163), (15265,4,5,347,0), (15349,6,1,139,503), (15398,5,5,107,0), (15543,3,5,127,0)],
   [(15558,5,5,491,0), (15579,14,3,251,607), (15586,8,4,811,179), (15657,4,5,151,0), (15721,15,5,131,0), (15769,6,5,251,0), (15863,1,5,379,0), (15910,8,3,107,163), (15940,9,3,131,523), (15963,3,5,523,0), (16044,3,4,151,0), (16045,1,4,199,0), (16065,7,2,563,307), (16075,3,2,167,107), (16115,1,4,499,0), (16130,1,4,211,0), (16133,5,4,127,0), (16188,9,4,743,0), (16294,2,4,211,0), (16347,2,4,167,0), (16365,2,4,151,0), (16391,1,2,263,1103), (16401,14,4,1187,0), (16517,8,4,739,0), (16518,14,3,43,359)],
   [(16530,1,2,127,163), (16598,2,4,1031,0), (16602,2,4,271,0), (16635,7,1,1019,107), (16661,6,3,227,983), (16697,5,4,163,0), (16733,4,4,107,0), (16766,8,4,107,0), (16850,9,3,419,307), (16867,2,4,223,0), (16985,8,4,907,0), (17084,6,4,191,0), (17153,1,4,743,0), (17206,8,4,191,0), (17237,5,1,1171,811), (17337,2,1,179,1039), (17346,1,4,503,0), (17395,9,4,883,0), (17405,2,4,839,0), (17431,4,4,211,0), (17466,6,4,191,0), (17493,3,2,139,547), (17513,13,4,103,0), (17524,1,4,239,0), (17538,5,3,107,739)],
   [(17606,8,1,239,827), (17673,1,4,127,0), (17690,3,4,131,0), (17759,2,4,223,0), (17809,10,4,683,0), (17815,4,2,163,271), (17901,1,1,223,163), (18044,2,4,127,0), (18122,1,4,163,0), (18150,21,4,43,0), (18164,5,4,163,0), (18529,3,2,211,131), (18642,3,1,1063,1151), (18644,18,4,227,0), (18705,2,4,467,0), (18771,2,4,311,0), (18813,6,2,271,223), (18821,14,2,359,179), (18841,1,4,139,0), (18870,1,1,491,503), (18955,7,4,947,0), (19017,5,4,419,0), (19108,3,4,1151,0), (19112,1,4,271,0), (19118,9,4,491,0)],
   [(19125,3,4,419,0), (19146,3,4,487,0), (19283,6,2,251,139), (19292,10,4,347,0), (19362,5,4,307,0), (19374,1,4,359,0), (19429,4,4,347,0), (19452,1,4,487,0), (19479,4,2,139,227), (19545,7,1,659,191), (19648,11,4,431,0), (19667,3,1,311,151), (19677,4,4,179,0), (19699,11,2,131,383), (19764,14,1,191,643), (19942,3,4,467,0), (19968,4,4,823,0), (19977,3,4,683,0), (20034,1,2,887,107), (20061,11,4,67,0), (20084,1,3,419,211), (20322,10,2,127,479), (20495,4,4,479,0), (20554,2,1,647,127), (20590,1,4,599,0)],
   [(20594,1,1,127,107), (20710,6,4,271,0), (20794,2,4,1091,0), (20934,4,4,487,0), (21003,3,1,199,571), (21062,4,1,131,127), (21355,1,2,547,1087), (21358,2,3,211,0), (21384,8,3,179,0), (21526,0,0,0,0), (21653,3,3,1051,0), (21656,5,2,983,1039), (21702,4,3,223,0), (21709,9,3,383,0), (21710,2,2,491,191), (21715,2,3,283,0), (21732,10,3,43,0), (21836,5,3,167,0), (21839,1,2,167,631), (21879,5,3,503,0), (21922,1,3,283,0), (22075,1,3,251,0), (22121,10,3,443,0), (22122,4,3,271,0), (22125,2,3,1087,0)],
   [(22171,13,3,139,0), (22188,4,3,191,0), (22192,2,3,167,0), (22341,10,2,863,139), (22363,6,3,163,0), (22411,2,3,191,0), (22430,13,1,919,487), (22497,3,3,139,0), (22505,1,3,907,0), (22562,5,3,631,0), (22594,1,3,139,0), (22613,1,1,151,307), (22656,3,3,179,0), (22764,1,3,151,0), (22767,1,3,911,0), (22823,1,3,307,0), (22826,8,2,199,883), (22833,1,1,947,467), (22849,1,3,163,0), (22951,1,3,1171,0), (23054,1,1,283,739), (23181,15,2,139,443), (23197,2,2,227,151), (23382,1,3,503,0), (23432,1,3,463,0)],
   [(23462,2,1,151,439), (23517,6,2,131,983), (23637,5,3,107,0), (23668,2,3,139,0), (23669,9,3,131,0), (23714,5,3,131,0), (23731,2,2,163,139), (23846,3,3,239,0), (23898,4,3,719,0), (24096,12,2,983,947), (24113,1,3,179,0), (24205,0,0,0,0), (24247,3,2,787,127), (24272,7,3,863,0), (24363,2,2,139,619), (24389,1,3,439,0), (24535,4,3,743,0), (24540,1,1,139,239), (24550,5,3,191,0), (24708,4,3,503,0), (24721,3,3,139,0), (25023,5,3,127,0), (25123,2,3,151,0), (25136,7,2,419,127), (25246,1,3,367,0)],
   [(25562,3,1,643,163), (25667,7,3,311,0), (25734,4,2,139,131), (25819,1,3,571,0), (25878,2,3,151,0), (26022,3,3,463,0), (26032,2,3,199,0), (26058,1,2,107,919), (26063,3,3,739,0), (26144,3,3,163,0), (26205,3,3,131,0), (26240,4,2,227,107), (26246,7,1,1031,227), (26290,1,3,443,0), (26481,15,3,263,0), (26483,3,3,223,0), (26531,7,3,947,0), (26635,12,2,223,311), (26727,4,2,383,823), (26751,17,1,227,139), (26776,16,3,103,0), (26806,3,3,139,0), (26882,12,2,43,107), (26888,7,3,271,0), (27082,4,3,547,0)],
   [(27196,10,3,139,0), (27223,3,3,139,0), (27294,1,3,151,0), (27484,3,2,1123,139), (27513,1,3,271,0), (27599,1,3,463,0), (27603,1,1,467,283), (27660,5,3,991,0), (27973,3,1,151,727), (27974,7,2,239,439), (28228,1,3,163,0), (28231,2,3,251,0), (28268,10,3,43,0), (28310,8,3,547,0), (28356,5,3,1163,0), (28406,11,3,311,0), (28548,1,3,1123,0), (28555,3,1,227,127), (28678,9,3,1187,0), (28742,3,3,179,0), (28749,1,3,379,0), (28828,1,3,223,0), (28866,8,3,211,0), (28873,2,3,1123,0), (28891,3,2,139,383)],
   [(28943,5,3,191,0), (28945,3,2,619,743), (28987,1,3,587,0), (28995,8,3,199,0), (29027,1,3,967,0), (29057,8,1,43,383), (29455,10,3,167,0), (29465,4,3,431,0), (29501,3,2,211,347), (29620,4,3,947,0), (29627,15,1,179,479), (29736,4,3,743,0), (29773,2,3,331,0), (29850,4,3,127,0), (29893,2,3,263,0), (29975,1,3,199,0), (29998,6,3,167,0), (30021,1,3,163,0), (30032,3,3,251,0), (30034,8,3,107,0), (30077,12,3,499,0), (30133,5,1,131,251), (30139,9,1,659,571), (30186,4,2,347,223), (30210,4,1,191,271)],
   [(30352,1,3,607,0), (30375,2,1,167,379), (30384,1,1,367,251), (30386,10,3,487,0), (30418,1,1,331,1091), (30435,2,3,331,0), (30479,2,3,139,0), (30500,1,3,127,0), (30670,15,3,107,0), (30684,2,3,107,0), (30737,6,3,271,0), (30960,12,3,631,0), (31036,1,2,271,599), (31043,2,3,167,0), (31069,1,2,151,191), (31264,11,2,647,467), (31437,9,3,431,0), (31568,4,3,211,0), (31575,1,3,907,0), (31594,7,3,619,0), (31707,2,3,367,0), (31764,9,3,251,0), (31783,9,3,271,0), (31981,2,1,743,643), (32011,13,2,619,0)],
   [(32015,2,2,179,0), (32094,9,1,223,1123), (32146,8,2,131,0), (32161,14,2,59,0), (32210,6,2,499,0), (32270,3,1,307,379), (32305,4,2,167,0), (32309,2,2,863,0), (32340,1,2,307,0), (32382,8,2,487,0), (32392,7,1,563,251), (32449,1,2,971,0), (32489,3,2,983,0), (32508,5,2,163,0), (32512,2,2,491,0), (32576,6,1,607,691), (32642,8,2,227,0), (32647,1,1,307,751), (32650,20,1,523,647), (32730,1,2,151,0), (32813,2,2,739,0), (32848,7,2,151,0), (32971,5,2,151,0), (32975,2,2,151,0), (33056,8,1,43,227)],
   [(33372,1,2,383,0), (33451,4,2,743,0), (33489,2,2,191,0), (33556,8,2,179,0), (33567,8,2,827,0), (33633,10,2,79,0), (33725,5,2,491,0), (33729,6,1,971,907), (33751,2,2,571,0), (33761,11,2,59,0), (33805,2,2,179,0), (33809,5,2,547,0), (33817,4,2,443,0), (33851,5,2,1087,0), (34105,7,1,211,263), (34139,9,1,463,739), (34222,3,1,1123,523), (34280,9,2,131,0), (34322,2,2,107,0), (34354,3,2,211,0), (34360,9,2,163,0), (34480,1,2,1051,0), (34505,5,2,719,0), (34542,1,2,151,0), (34548,1,2,139,0)],
   [(34568,5,2,467,0), (34688,1,2,347,0), (34754,2,2,499,0), (34767,4,1,163,151), (34834,4,2,151,0), (34893,2,1,571,307), (34913,10,2,131,0), (34963,10,2,251,0), (35048,3,2,443,0), (35105,4,2,199,0), (35161,6,2,283,0), (35174,7,2,251,0), (35227,4,2,811,0), (35285,1,2,647,0), (35394,6,2,127,0), (35510,2,2,251,0), (35525,2,2,859,0), (35601,2,2,419,0), (35783,2,2,199,0), (35826,5,2,223,0), (35846,24,2,59,0), (35933,1,2,463,0), (35953,2,2,179,0), (36052,1,2,151,0), (36163,2,2,191,0)],
   [(36210,4,1,211,179), (36236,4,2,331,0), (36246,5,2,907,0), (36368,1,2,167,0), (36464,1,2,179,0), (36589,4,2,367,0), (36661,13,2,131,0), (36808,1,2,211,0), (36862,7,2,107,0), (36918,2,2,467,0), (36933,5,2,431,0), (36997,2,2,107,0), (37074,3,2,967,0), (37102,2,2,907,0), (37220,4,2,311,0), (37520,2,2,263,0), (37539,2,2,131,0), (37586,2,2,163,0), (37589,5,2,271,0), (37678,10,2,191,0), (37703,4,2,151,0), (37754,2,2,547,0), (37852,2,2,467,0), (37879,11,2,271,0), (37987,8,2,571,0)],
   [(38007,8,2,503,0), (38062,2,2,379,0), (38090,3,2,151,0), (38098,4,1,647,991), (38101,1,2,419,0), (38117,0,0,0,0), (38147,11,1,199,463), (38208,16,2,191,0), (38290,2,2,823,0), (38340,3,1,1103,271), (38356,3,1,659,107), (38376,5,2,163,0), (38402,2,1,139,239), (38442,6,2,127,0), (38472,1,2,503,0), (38511,2,2,347,0), (38547,8,2,127,0), (38577,1,1,107,307), (38625,21,2,983,0), (38739,4,2,379,0), (38848,2,2,547,0), (38849,2,2,131,0), (38940,3,2,883,0), (38948,5,2,223,0), (38981,3,2,271,0)],
   [(39080,10,2,887,0), (39130,1,2,227,0), (39152,4,1,167,211), (39186,2,2,683,0), (39232,9,2,463,0), (39350,5,1,983,127), (39449,1,1,751,1087), (39534,6,2,311,0), (39573,15,2,1039,0), (39622,3,2,167,0), (39664,1,2,967,0), (39672,2,2,107,0), (39729,5,2,211,0), (39782,9,2,131,0), (39943,7,2,251,0), (39954,12,2,71,0), (39986,3,2,503,0), (40126,1,2,859,0), (40144,3,1,107,439), (40146,4,2,163,0), (40182,1,2,107,0), (40211,3,2,811,0), (40231,4,2,239,0), (40364,3,1,443,191), (40586,3,2,227,0)],
   [(40588,7,2,443,0), (40589,3,2,367,0), (40600,1,2,283,0), (40754,7,2,223,0), (40770,2,2,211,0), (40854,9,2,587,0), (40916,9,2,59,0), (41143,3,2,331,0), (41190,10,2,107,0), (41241,2,2,499,0), (41298,3,1,431,619), (41324,3,2,127,0), (41475,13,2,43,0), (41529,5,1,367,739), (41576,8,2,59,0), (41631,5,2,1019,0), (41648,1,2,619,0), (41667,1,2,719,0), (41735,7,2,131,0), (41796,13,2,71,0), (41809,3,2,179,0), (41864,6,1,211,151), (41888,14,2,43,0), (42091,2,2,283,0), (42150,2,2,163,0)],
   [(42186,2,2,151,0), (42312,4,2,419,0), (42411,19,2,439,0), (42417,8,2,883,0), (42502,5,2,503,0), (42801,10,2,127,0), (42824,8,2,443,0), (42838,5,2,311,0), (42928,7,2,367,0), (43008,3,2,419,0), (43080,4,2,163,0), (43132,21,2,619,0), (43133,5,2,139,0), (43298,2,2,827,0), (43422,3,2,163,0), (43440,3,2,751,0), (43536,17,2,139,0), (43678,2,1,1171,631), (43695,2,2,659,0), (43720,1,2,911,0), (43727,2,2,619,0), (43734,17,1,127,283), (43768,11,2,191,0), (43800,2,2,307,0), (43817,7,2,107,0)],
   [(43837,3,2,251,0), (43903,3,2,139,0), (43984,5,2,619,0), (44093,3,1,1039,223), (44136,3,2,179,0), (44168,6,2,727,0), (44204,6,2,1187,0), (44209,3,2,643,0), (44215,1,2,223,0), (44300,2,1,151,283), (44387,9,2,331,0), (44487,2,2,107,0), (44544,3,2,947,0), (44548,5,2,167,0), (44553,4,2,107,0), (44561,14,2,431,0), (44601,5,1,199,1091), (44604,3,2,839,0), (44647,5,1,631,911), (44755,11,2,43,0), (44955,6,1,839,479), (44968,2,2,127,0), (44985,11,1,67,223), (45061,9,2,151,0), (45091,8,2,239,0)],
   [(45227,6,2,199,0), (45231,4,1,359,971), (45253,4,2,151,0), (45318,1,2,107,0), (45375,7,2,739,0), (45401,18,2,239,0), (45408,4,2,1151,0), (45456,12,2,283,0), (45474,8,2,191,0), (45547,4,2,683,0), (45666,13,2,643,0), (45726,1,2,239,0), (45734,6,1,191,839), (45876,6,1,443,179), (45959,2,2,547,0), (45960,1,2,107,0), (45964,7,1,839,359), (46010,1,2,587,0), (46029,3,2,107,0), (46304,4,2,823,0), (46549,4,2,211,0), (46550,3,2,283,0), (46551,2,1,163,827), (46577,0,0,0,0), (46626,6,1,691,1163)],
   [(46649,5,2,487,0), (46768,8,2,59,0), (46787,14,2,367,0), (46788,7,2,383,0), (46859,0,0,0,0), (47085,5,2,251,0), (47118,7,2,283,0), (47138,7,2,127,0), (47174,5,2,179,0), (47224,10,1,163,127), (47249,4,2,127,0), (47296,1,2,271,0), (47375,5,1,127,419), (47383,1,2,179,0), (47386,6,2,359,0), (47418,2,1,223,883), (47519,7,2,127,0), (47558,2,1,251,107), (47668,3,2,223,0), (47722,7,2,487,0), (47812,5,2,439,0), (47884,4,1,127,223), (47905,3,2,151,0), (47919,8,2,151,0), (48142,2,2,443,0)],
   [(48168,7,2,719,0), (48179,1,2,251,0), (48209,5,2,919,0), (48270,2,2,127,0), (48271,1,2,691,0), (48332,2,2,739,0), (48494,15,1,599,127), (48522,16,2,191,0), (48524,1,2,283,0), (48554,1,2,827,0), (48573,10,2,107,0), (48590,2,1,419,383), (48610,6,2,199,0), (48631,2,2,599,0), (48666,2,1,691,683), (48797,17,2,71,0), (48828,5,1,911,283), (48832,5,2,139,0), (48865,1,2,139,0), (48946,5,1,491,227), (49051,18,1,211,419), (49070,2,2,743,0), (49106,5,2,239,0), (49157,9,1,347,239), (49167,3,2,859,0)],
   [(49301,13,2,43,0), (49361,8,2,359,0), (49446,6,2,239,0), (49587,7,2,379,0), (49660,2,2,487,0), (49671,1,1,311,587), (49684,7,1,743,331), (49770,2,2,947,0), (49831,4,2,199,0), (49833,1,2,419,0), (49960,3,1,127,283), (49966,6,2,347,0), (50055,0,0,0,0), (50185,1,1,127,463), (50187,1,2,251,0), (50244,1,2,823,0), (50292,5,2,587,0), (50323,1,2,643,0), (50363,3,2,251,0), (50436,3,2,139,0), (50447,9,1,263,107), (50456,3,2,311,0), (50463,2,2,163,0), (50512,3,2,283,0), (50572,0,0,0,0)],
   [(50670,2,2,263,0), (50707,1,2,227,0), (50736,7,2,251,0), (50786,6,2,607,0), (50790,3,2,223,0), (50800,2,2,107,0), (50858,6,2,331,0), (50875,3,1,263,107), (50907,2,1,107,127), (50980,4,2,211,0), (50987,2,2,859,0), (51002,4,2,179,0), (51009,4,2,167,0), (51114,4,2,1171,0), (51121,2,2,107,0), (51272,3,2,107,0), (51378,3,1,151,563), (51458,2,2,823,0), (51510,4,2,167,0), (51544,1,2,499,0), (51565,1,1,167,419), (51723,7,2,151,0), (51737,2,2,311,0), (51746,2,2,139,0), (51765,5,2,199,0)],
   [(51779,9,2,103,0), (51936,3,2,227,0), (52112,6,2,431,0), (52120,3,2,251,0), (52219,2,2,499,0), (52238,8,1,383,1091), (52329,2,2,467,0), (52444,3,2,491,0), (52460,2,2,463,0), (52467,1,2,587,0), (52510,6,2,419,0), (52529,13,2,607,0), (52602,1,2,307,0), (52632,3,2,467,0), (52695,3,2,191,0), (52711,3,2,211,0), (52736,6,1,491,151), (52753,1,1,179,1051), (52778,7,1,283,131), (52863,5,2,139,0), (52930,5,2,239,0), (53014,9,2,43,0), (53043,12,2,307,0), (53148,13,2,719,0), (53181,9,2,587,0)],
   [(53185,1,2,419,0), (53333,6,2,163,0), (53345,0,0,0,0), (53436,6,2,347,0), (53517,7,2,211,0), (53522,15,2,151,0), (53540,1,2,499,0), (53621,9,2,487,0), (53641,1,2,431,0), (53646,6,2,1031,0), (53680,2,2,439,0), (53760,3,2,307,0), (53868,1,2,127,0), (53929,4,2,883,0), (54054,1,2,199,0), (54081,9,2,743,0), (54147,1,2,139,0), (54290,2,2,199,0), (54359,1,2,823,0), (54388,4,2,227,0), (54446,2,2,503,0), (54524,6,2,211,0), (54657,4,2,379,0), (54696,1,2,223,0), (54802,0,0,0,0)],
   [(54990,0,0,0,0), (55004,5,2,223,0), (55083,3,2,263,0), (55086,2,1,199,503), (55106,2,2,179,0), (55142,1,1,223,271), (55147,4,2,283,0), (55187,2,2,107,0), (55202,4,2,139,0), (55220,1,2,751,0), (55222,17,1,43,443), (55239,1,2,167,0), (55282,2,2,859,0), (55290,2,2,587,0), (55391,4,1,503,163), (55440,3,2,139,0), (55451,8,2,223,0), (55497,18,1,811,907), (55634,3,2,251,0), (55695,0,0,0,0), (55718,1,2,1163,0), (55746,5,2,271,0), (55766,3,1,107,1019), (55779,14,2,131,0), (55790,6,2,211,0)],
   [(55857,3,2,139,0), (55860,4,1,1019,127), (55932,6,2,227,0), (55938,1,2,163,0), (55999,2,2,839,0), (56013,24,2,167,0), (56065,2,2,467,0), (56109,2,2,523,0), (56115,2,2,223,0), (56135,1,1,151,223), (56201,17,2,271,0), (56219,4,1,1091,139), (56363,1,2,547,0), (56400,0,0,0,0), (56413,3,2,139,0), (56578,2,2,107,0), (56581,8,1,283,223), (56631,5,2,227,0), (56636,1,1,647,139), (56706,3,2,191,0), (56742,1,2,167,0), (56760,7,1,251,107), (56773,3,1,1031,619), (56809,10,2,83,0), (56820,2,2,163,0)],
   [(56852,12,2,71,0), (56964,0,0,0,0), (57110,13,2,151,0), (57186,8,2,431,0), (57250,5,1,131,223), (57541,2,2,107,0), (57571,2,1,919,563), (57602,1,2,1051,0), (57620,6,2,1019,0), (57663,4,1,127,379), (57713,2,2,131,0), (57838,2,2,1031,0), (57853,11,2,683,0), (57876,4,2,971,0), (57882,1,2,683,0), (57971,1,2,227,0), (57990,4,2,199,0), (58007,11,2,431,0), (58291,11,2,107,0), (58375,4,2,563,0), (58402,4,2,163,0), (58460,3,2,751,0), (58480,6,1,739,227), (58584,6,2,179,0), (58611,2,2,107,0)],
   [(58705,2,2,211,0), (58708,6,1,727,491), (58758,4,2,599,0), (58761,1,2,743,0), (58819,1,2,947,0), (58824,3,2,131,0), (58875,2,2,571,0), (58891,0,0,0,0), (58906,16,2,139,0), (58917,4,2,1019,0), (58985,0,0,0,0), (59088,4,2,467,0), (59155,1,2,151,0), (59178,6,2,379,0), (59227,1,2,131,0), (59234,6,1,107,499), (59244,1,2,431,0), (59258,11,2,811,0), (59297,1,2,823,0), (59345,5,2,431,0), (59380,3,1,191,151), (59507,5,2,331,0), (59528,1,2,499,0), (59581,1,2,167,0), (59614,8,1,907,331)],
   [(59684,5,2,587,0), (59690,0,0,0,0), (59730,6,2,503,0), (59738,11,2,127,0), (59747,4,2,107,0), (59764,2,2,307,0), (59849,4,1,1031,523), (59876,5,2,463,0), (59922,9,2,647,0), (59966,2,2,367,0), (60001,5,2,131,0), (60019,0,0,0,0), (60068,4,2,107,0), (60114,1,1,491,131), (60367,3,2,107,0), (60471,6,1,419,647), (60483,11,2,967,0), (60557,4,2,571,0), (60564,5,2,1171,0), (60678,26,2,383,0), (60703,12,2,139,0), (60734,7,1,139,311), (60751,2,2,107,0), (60770,2,1,1019,163), (60892,17,2,79,0)],
   [(61085,2,2,431,0), (61121,7,2,311,0), (61182,3,2,131,0), (61189,3,1,163,1087), (61232,11,2,1187,0), (61307,5,1,887,211), (61311,5,2,131,0), (61340,11,2,191,0), (61344,3,2,151,0), (61384,2,2,163,0), (61463,2,2,887,0), (61573,3,2,211,0), (61599,3,2,199,0), (61619,4,2,223,0), (61622,5,2,107,0), (61753,4,2,563,0), (61758,0,0,0,0), (61810,4,2,307,0), (61841,3,2,163,0), (61889,12,2,67,0), (61914,5,2,199,0), (61924,3,2,227,0), (61953,6,2,251,0), (62001,4,2,859,0), (62017,8,2,179,0)],
   [(62025,3,2,127,0), (62044,9,2,43,0), (62232,9,2,211,0), (62237,4,1,379,163), (62254,7,2,587,0), (62303,14,2,163,0), (62326,1,1,151,683), (62363,1,2,571,0), (62390,3,2,139,0), (62419,1,2,179,0), (62430,4,2,139,0), (62441,15,2,823,0), (62444,2,2,743,0), (62455,6,2,251,0), (62718,5,1,151,127), (62833,8,2,227,0), (62912,8,2,179,0), (62927,1,2,547,0), (63002,2,2,127,0), (63022,3,2,379,0), (63058,7,2,743,0), (63101,4,2,967,0), (63128,13,2,191,0), (63248,4,2,919,0), (63259,8,2,211,0)],
   [(63267,7,2,127,0), (63285,1,2,271,0), (63339,7,2,463,0), (63468,1,2,263,0), (63511,7,2,727,0), (63668,5,2,227,0), (63769,1,2,487,0), (64019,1,1,499,0), (64063,2,1,643,0), (64097,12,1,167,0), (64229,13,1,647,0), (64255,2,1,359,0), (64267,1,1,827,0), (64301,9,1,227,0), (64353,4,1,659,0), (64484,0,0,0,0), (64537,3,1,191,0), (64629,3,1,859,0), (64741,4,1,223,0), (64784,7,1,1063,0), (64801,6,1,971,0), (64910,1,1,311,0), (64936,10,1,179,0), (64949,3,1,211,0), (64996,1,1,251,0)],
   [(65036,2,1,199,0), (65078,4,1,131,0), (65137,5,1,503,0), (65180,2,1,131,0), (65195,1,1,151,0), (65314,7,1,811,0), (65422,5,1,719,0), (65427,3,1,163,0), (65489,7,1,647,0), (65677,12,1,787,0), (65762,15,1,239,0), (65795,1,1,199,0), (65929,5,1,139,0), (65946,2,1,167,0), (66131,5,1,491,0), (66207,1,1,163,0), (66241,5,1,431,0), (66356,3,1,827,0), (66375,3,1,199,0), (66376,3,1,719,0), (66379,1,1,139,0), (66410,8,1,691,0), (66458,0,0,0,0), (66478,3,1,151,0), (66537,1,1,271,0)],
   [(66730,1,1,1123,0), (66786,9,1,311,0), (66817,9,1,43,0), (66845,2,1,331,0), (66865,5,1,107,0), (66888,10,1,379,0), (66908,15,1,163,0), (67099,2,1,179,0), (67119,2,1,431,0), (67150,1,1,263,0), (67318,8,1,239,0), (67320,2,1,127,0), (67486,2,1,359,0), (67590,5,1,487,0), (67592,2,1,139,0), (67663,4,1,1063,0), (67669,2,1,131,0), (67722,7,1,571,0), (67750,3,1,107,0), (67811,3,1,139,0), (67841,19,1,107,0), (67901,6,1,107,0), (67920,2,1,107,0), (67991,1,1,727,0), (68050,8,1,139,0)],
   [(68064,1,1,151,0), (68090,6,1,887,0), (68171,8,1,131,0), (68208,5,1,227,0), (68222,4,1,131,0), (68266,1,1,131,0), (68396,5,1,431,0), (68432,0,0,0,0), (68475,5,1,179,0), (68495,15,1,139,0), (68565,2,1,139,0), (68615,4,1,131,0), (68676,10,1,919,0), (68860,3,1,983,0), (68863,1,1,179,0), (68890,9,1,199,0), (68912,6,1,443,0), (68972,4,1,503,0), (69012,1,1,251,0), (69021,10,1,691,0), (69052,1,1,131,0), (69084,20,1,727,0), (69144,2,1,251,0), (69215,1,1,571,0), (69319,3,1,479,0)],
   [(69321,1,1,227,0), (69425,10,1,83,0), (69491,1,1,547,0), (69597,1,1,659,0), (69624,8,1,107,0), (69630,1,1,163,0), (69746,10,1,599,0), (69899,3,1,127,0), (70000,6,1,239,0), (70004,9,1,223,0), (70083,1,1,223,0), (70160,10,1,199,0), (70183,1,1,947,0), (70195,1,1,463,0), (70232,15,1,347,0), (70325,7,1,139,0), (70344,2,1,619,0), (70361,4,1,359,0), (70466,7,1,1091,0), (70485,10,1,179,0), (70557,3,1,599,0), (70563,22,1,283,0), (70803,23,1,103,0), (70858,2,1,179,0), (70908,8,1,107,0)],
   [(70953,4,1,163,0), (71026,11,1,1091,0), (71095,1,1,263,0), (71178,2,1,151,0), (71204,8,1,1091,0), (71239,6,1,659,0), (71257,2,1,127,0), (71275,4,1,191,0), (71301,2,1,491,0), (71309,8,1,599,0), (71355,13,1,659,0), (71357,12,1,151,0), (71380,2,1,239,0), (71405,5,1,827,0), (71416,2,1,827,0), (71471,10,1,107,0), (71506,4,1,127,0), (71515,11,1,71,0), (71558,2,1,107,0), (71568,2,1,907,0), (71589,4,1,883,0), (71770,12,1,307,0), (71813,7,1,883,0), (71818,1,1,227,0), (71964,1,1,199,0)],
   [(72019,2,1,127,0), (72107,2,1,887,0), (72148,23,1,223,0), (72214,8,1,71,0), (72375,11,1,199,0), (72429,5,1,107,0), (72455,1,1,331,0), (72512,1,1,1087,0), (72668,19,1,887,0), (72708,1,1,191,0), (72769,4,1,223,0), (72822,6,1,379,0), (73109,5,1,1051,0), (73151,3,1,479,0), (73166,6,1,131,0), (73210,5,1,283,0), (73213,3,1,347,0), (73237,6,1,307,0), (73245,1,1,107,0), (73314,3,1,107,0), (73420,7,1,1163,0), (73524,8,1,947,0), (73566,1,1,107,0), (73597,17,1,151,0), (73633,9,1,659,0)],
   [(73739,7,1,1091,0), (73850,1,1,379,0), (73871,4,1,107,0), (73884,0,0,0,0), (73901,1,1,599,0), (73980,8,1,127,0), (73992,8,1,43,0), (74054,1,1,179,0), (74095,1,1,1039,0), (74097,1,1,223,0), (74113,2,1,919,0), (74171,1,1,563,0), (74284,3,1,283,0), (74373,7,1,151,0), (74443,7,1,127,0), (74450,10,1,43,0), (74458,2,1,331,0), (74592,5,1,191,0), (74683,0,0,0,0), (74686,1,1,1087,0), (74694,1,1,911,0), (74718,3,1,163,0), (74726,2,1,227,0), (74814,11,1,239,0), (74889,15,1,127,0)],
   [(74893,8,1,379,0), (74906,7,1,167,0), (74960,9,1,887,0), (74966,4,1,467,0), (75022,9,1,307,0), (75098,2,1,139,0), (75287,1,1,251,0), (75382,1,1,191,0), (75569,4,1,439,0), (75766,2,1,983,0), (75812,9,1,823,0), (75859,2,1,151,0), (75925,9,1,163,0), (76067,1,1,151,0), (76263,10,1,139,0), (76264,6,1,787,0), (76309,10,1,131,0), (76431,1,1,487,0), (76473,17,1,67,0), (76520,1,1,151,0), (76532,13,1,103,0), (76579,7,1,179,0), (76580,1,1,823,0), (76615,1,1,167,0), (76634,2,1,167,0)],
   [(76661,4,1,151,0), (76704,0,0,0,0), (76715,1,1,727,0), (76716,10,1,167,0), (76768,17,1,151,0), (76782,1,1,167,0), (76798,0,0,0,0), (76828,5,1,631,0), (76917,5,1,859,0), (76927,10,1,71,0), (76934,9,1,1051,0), (76940,7,1,151,0), (76951,21,1,107,0)]].flatten),
  (33697, [(1312,3,2,271,1063), (13216,2,1,811,127), (31232,2,3,967,0), (36120,1,2,139,0), (46173,10,1,103,467), (56404,1,2,131,0), (60814,1,2,499,0)]),
  (33821, [(6812,3,8,263,743), (11427,12,3,239,151), (12164,2,1,479,191), (48042,2,2,491,0), (49132,2,2,211,0), (58093,1,2,647,0), (74112,2,1,131,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part90_ok : Checked (Cleared 24 31 checks part90) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part96 : List Entry := [
  (34193, [(2444,1,3,431,751), (4806,4,12,227,307), (7953,4,4,971,179), (21140,10,2,983,547), (46572,4,2,167,0), (65022,3,2,631,0), (65797,1,2,971,0)]),
  (34813, [(4497,3,2,359,131), (56398,5,2,271,0)]),
  (35681, [(8772,10,5,1187,211), (17678,3,5,127,0), (20780,4,4,463,0), (26316,18,2,71,607), (27441,2,1,163,971), (31519,1,3,487,0), (41875,11,2,647,0), (53208,2,1,131,191), (71499,2,2,379,0)]),
  (36053, [(4621,2,10,139,59), (15772,7,5,251,0), (34718,4,3,619,0), (44358,4,1,139,163), (62416,2,2,383,0), (67467,12,2,139,0), (68585,3,2,271,0), (76520,4,1,463,0)]),
  (36301, [(4489,4,8,619,659), (41761,6,2,739,0), (46945,2,2,811,0), (55530,7,2,131,0), (60349,5,2,167,0), (75909,3,1,383,0)]),
  (36797, [(1360,1,1,223,839), (16458,1,1,227,643), (26802,7,1,331,191), (33855,1,3,179,0), (37206,2,3,331,0), (50011,2,1,191,283), (59424,3,1,151,347), (62481,1,2,163,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part96_ok : Checked (Cleared 24 31 checks part96) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part102 : List Entry := [
  (37913, [(681,3,5,167,271), (17155,9,5,107,0), (20404,4,1,491,179), (35367,5,3,239,0), (65142,4,2,563,0)]),
  (38099, [(4773,1,1,151,487), (28067,5,3,691,0), (30652,10,3,727,0), (32254,3,3,107,0), (48683,5,2,443,0), (49716,1,2,811,0), (61431,6,1,227,211), (68800,11,2,499,0)]),
  (38161, [(3226,4,10,191,223), (12060,5,4,719,251), (15955,3,3,163,571), (24386,2,4,107,0), (26280,2,4,347,0), (35998,4,2,487,359), (43855,11,2,263,0)]),
  (38347, [(2388,10,4,359,971), (7938,2,2,743,647), (36894,3,3,107,0), (42305,2,2,127,0), (44169,1,2,163,0), (46018,7,2,263,0), (57792,3,2,811,0), (66193,10,2,67,0), (67581,12,2,103,0), (69032,3,2,1031,0), (72295,8,2,283,0)]),
  (38719, [(21103,5,5,283,0), (35819,2,2,887,263), (51450,7,2,563,0)]),
  (39029, [(7010,4,2,739,571), (9848,3,2,1151,127), (51631,3,1,271,307)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part102_ok : Checked (Cleared 24 31 checks part102) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part108 : List Entry := [
  (39587, [(12241,3,2,1087,131), (15926,4,3,107,307), (47137,11,1,179,439), (69043,2,2,379,0)]),
  (39649, [(44548,10,3,131,0), (48583,4,2,223,0), (70259,9,2,739,0), (75216,5,2,139,0)]),
  (39773, [(6745,1,2,1051,599), (56682,7,1,283,839), (59512,1,2,163,0), (69915,8,2,727,0)]),
  (39959, [(2601,1,4,107,271), (32604,3,2,163,1087), (32945,3,3,467,0), (55398,2,2,227,0), (57749,4,1,467,139)]),
  (40021, [(3077,5,6,1051,691), (18731,2,2,211,1091), (25198,7,4,127,0), (36357,4,3,283,0), (40539,3,3,131,0), (43594,8,3,107,0), (46311,4,2,167,0), (46358,18,1,67,263), (57974,4,2,263,0)]),
  (40207, [(1688,7,6,311,167), (22739,5,4,199,167), (24536,4,3,659,787), (33351,1,3,1051,0), (58182,11,2,1031,0), (65055,5,2,751,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part108_ok : Checked (Cleared 24 31 checks part108) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part114 : List Entry := [
  (40331, [(12311,8,1,431,191), (17965,3,6,1019,0), (33665,6,3,331,0), (36381,2,3,151,0), (41537,19,3,227,0), (73710,2,2,467,0)]),
  (40393, [(8036,6,12,491,0), (9514,1,10,887,0), (19810,1,5,499,0), (22510,1,2,1031,631), (39393,12,2,563,263), (39667,13,2,283,919), (61082,12,2,211,0), (67475,1,2,311,0), (70148,8,1,79,151)]),
  (40517, [(16788,2,2,251,139), (21863,8,2,59,967), (26101,2,2,131,139), (54596,2,2,107,0), (62548,1,2,227,0), (65382,2,2,691,0), (76356,4,1,439,487)]),
  (40889, [(3890,1,4,563,199), (6860,1,1,107,139), (11655,1,1,503,307), (27470,8,2,911,1103), (32938,1,3,163,0), (56586,7,2,163,0)]),
  (40951, [(10707,7,9,151,0), (24215,12,4,47,0), (24722,9,4,379,0), (33125,1,3,419,0), (33521,1,2,191,479), (46679,6,3,383,0), (55498,3,2,947,0), (60253,4,2,107,0), (69098,8,2,479,0)]),
  (41137, [(25029,1,1,211,227), (26265,8,2,163,479), (26609,5,4,139,0), (45328,14,3,43,0), (49184,3,1,911,139), (60848,1,1,659,211), (62256,8,2,599,0), (72994,1,1,167,439)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part114_ok : Checked (Cleared 24 31 checks part114) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part120 : List Entry := [
  (41323, [(577,13,1,139,751), (2637,1,1,887,1091), (9397,5,1,227,947), (9554,4,5,479,587), (13257,11,2,263,487), (13321,4,1,1187,547), (16375,7,2,863,263), (34882,2,3,383,0), (35318,11,3,47,0), (38096,6,3,211,0), (38521,3,2,131,607), (39877,3,3,199,0), (45542,3,1,127,1151), (48115,4,3,131,0), (49245,7,2,139,0), (50207,1,1,379,271), (53053,1,1,151,587), (53461,2,2,239,0), (56090,2,2,239,0), (56507,4,2,383,0), (60148,2,2,359,0), (66638,2,2,251,0), (70431,1,2,1051,0)]),
  (42067, [
   [(65,17,6,191,131), (80,21,6,107,223), (117,3,8,127,499), (139,1,1,463,107), (165,1,3,607,859), (185,2,9,1019,347), (241,3,2,191,199), (340,8,4,43,359), (473,4,7,179,239), (517,9,6,631,463), (540,2,3,163,251), (619,12,11,1163,131), (701,10,6,347,487), (705,2,9,307,107), (889,4,10,271,43), (1038,1,2,107,1051), (1245,6,6,131,431), (1429,1,7,151,239), (1558,5,15,191,163), (1562,10,6,43,647), (1591,24,1,103,151), (1666,7,2,131,127), (1742,3,1,283,151), (1809,3,3,1151,499), (1968,1,4,131,191)],
   [(2021,16,2,607,1123), (2060,1,1,191,839), (2155,1,8,571,823), (2348,4,14,307,499), (2359,3,1,131,347), (2482,7,10,307,643), (2678,7,1,599,419), (2680,4,1,571,263), (3074,8,13,199,523), (3106,1,7,263,211), (3170,6,4,127,383), (3229,3,4,683,151), (3314,4,1,347,167), (3361,9,9,107,139), (3470,14,2,223,131), (3487,5,4,151,823), (3502,11,1,199,307), (3784,15,6,443,251), (3805,3,2,271,599), (3810,1,1,719,163), (3830,1,1,227,283), (3873,8,1,263,359), (4009,2,6,967,331), (4084,1,1,139,607), (4331,11,11,227,547)],
   [(4364,4,7,251,523), (4580,5,4,307,223), (4625,1,1,691,163), (4648,1,4,367,359), (4714,5,2,491,127), (4779,0,0,0,0), (4799,2,3,107,179), (4849,11,11,263,67), (5052,1,8,499,127), (5074,0,0,0,0), (5173,9,2,163,131), (5295,4,9,911,127), (5444,2,1,547,523), (5459,7,2,751,431), (5461,1,1,359,659), (5502,6,8,463,283), (5716,2,18,251,0), (5726,2,1,283,311), (5741,3,7,227,479), (5760,5,3,191,347), (5785,9,1,271,139), (5929,9,1,107,163), (6024,2,1,263,107), (6070,5,17,311,0), (6228,2,2,227,191)],
   [(6247,1,6,743,107), (6319,2,14,1051,251), (6340,3,2,127,383), (6410,3,1,887,571), (6441,5,5,227,167), (6474,8,16,419,0), (6534,8,8,131,719), (6579,13,5,191,347), (6678,5,1,491,131), (6722,5,6,919,967), (6780,4,3,131,383), (6794,6,2,479,239), (6883,2,7,811,919), (6954,1,6,211,167), (7052,7,9,487,163), (7191,7,7,251,499), (7205,1,2,239,419), (7238,10,2,43,887), (7271,4,2,167,139), (7351,1,7,107,271), (7526,10,8,47,163), (7621,1,8,271,139), (7625,5,6,311,127), (7821,7,8,919,271), (7831,2,13,383,0)],
   [(7847,0,0,0,0), (7904,1,1,587,127), (8176,9,12,43,367), (8316,2,4,199,1091), (8340,2,2,151,251), (8431,1,4,211,139), (8557,6,5,587,271), (8562,2,2,991,967), (8590,4,4,619,587), (8629,1,10,263,43), (8667,13,8,43,163), (8791,0,0,0,0), (8980,2,6,239,487), (9000,7,4,487,503), (9006,13,8,839,191), (9165,5,6,227,491), (9634,3,2,1019,139), (9646,5,1,127,347), (9689,3,9,383,739), (9809,7,1,167,127), (9847,14,5,523,571), (9849,12,5,191,307), (9893,6,9,331,199), (10181,7,2,131,107), (10227,4,3,991,383)],
   [(10291,10,3,43,379), (10342,11,3,127,211), (10666,3,1,499,647), (10688,1,2,443,271), (10763,20,7,179,127), (10774,3,3,179,199), (10796,11,8,151,367), (10898,2,6,107,631), (11038,6,5,1039,227), (11425,3,9,683,0), (11655,4,9,107,0), (11706,2,7,211,239), (11794,6,9,271,0), (11797,13,1,743,163), (11863,4,9,139,0), (11971,2,9,719,0), (11987,1,4,419,151), (12046,9,9,43,0), (12218,7,9,751,0), (12367,5,2,131,827), (12403,6,3,139,431), (12520,8,2,479,947), (12582,12,1,43,607), (12659,5,2,971,523), (12859,7,6,127,1039)],
   [(12933,2,4,739,163), (13030,4,4,311,419), (13042,1,6,839,503), (13115,3,5,983,439), (13280,3,3,179,139), (13325,3,8,127,0), (13351,11,2,643,331), (13825,3,2,139,211), (13829,1,1,907,383), (13963,4,2,311,359), (14092,1,8,107,0), (14190,1,8,367,0), (14223,4,1,107,967), (14233,5,7,179,563), (14386,5,8,227,0), (14405,2,1,439,163), (14424,2,5,823,431), (14450,15,2,107,1091), (14625,3,2,971,571), (14664,6,7,307,0), (14816,3,6,167,163), (14834,14,7,227,0), (15000,6,7,131,0), (15031,4,7,191,0), (15040,1,2,199,359)],
   [(15083,1,7,127,0), (15315,4,6,283,631), (15695,9,7,151,0), (15740,3,7,367,0), (15952,13,7,131,0), (16113,2,7,683,0), (16168,2,7,607,0), (16223,6,6,107,1087), (16268,6,2,379,643), (16354,8,2,907,239), (16469,3,4,1087,251), (16505,6,1,127,419), (16638,0,0,0,0), (16774,5,3,139,107), (16849,8,1,499,191), (16949,1,3,359,191), (16975,1,6,643,0), (17068,1,3,919,479), (17396,1,6,439,0), (17441,12,5,43,431), (17500,3,5,967,271), (17531,1,6,191,0), (17599,1,4,311,431), (17715,1,2,211,307), (17716,2,2,823,163)],
   [(17787,3,6,107,0), (17857,2,2,727,223), (17881,12,6,367,0), (17912,5,2,283,359), (17945,9,6,47,0), (17953,15,6,379,0), (18034,3,5,251,523), (18134,3,4,139,839), (18361,4,2,647,1171), (18516,9,6,83,0), (18640,4,6,787,0), (18729,5,6,199,0), (18744,1,1,359,1151), (18824,3,6,167,0), (18894,9,4,563,271), (18937,6,1,151,271), (19176,7,2,191,1019), (19179,2,1,787,167), (19264,3,6,383,0), (19312,20,3,1039,491), (19566,9,5,71,107), (19652,1,6,139,0), (19704,2,2,383,107), (19931,8,6,239,0), (19957,9,1,199,383)],
   [(20124,17,4,127,107), (20127,9,3,439,199), (20301,4,1,331,263), (20310,2,2,631,223), (20382,2,1,479,199), (20395,7,3,151,439), (20400,1,1,167,431), (20513,3,5,487,0), (20793,12,2,79,443), (20886,0,0,0,0), (20917,4,4,907,587), (20922,10,3,251,167), (21027,2,1,131,479), (21109,5,1,619,211), (21154,1,2,107,439), (21233,4,5,151,0), (21309,1,2,227,107), (21371,6,5,227,0), (21431,24,5,439,0), (21572,2,1,631,887), (21625,4,3,331,179), (21627,5,5,359,0), (21806,1,5,199,0), (21844,17,2,179,107), (21949,4,5,163,0)],
   [(22045,2,1,211,1051), (22059,4,5,691,0), (22188,3,5,439,0), (22217,1,5,227,0), (22252,8,5,107,0), (22271,1,5,839,0), (22284,7,3,1031,263), (22370,9,5,347,0), (22459,3,1,199,887), (22618,1,1,787,751), (22696,12,4,131,727), (22890,4,1,107,127), (22983,4,5,139,0), (22999,1,2,1171,367), (23027,4,4,179,863), (23110,1,3,839,347), (23124,4,1,479,971), (23133,6,1,331,1123), (23263,3,5,887,0), (23633,5,4,131,431), (23865,2,1,139,239), (24093,8,1,167,947), (24187,1,3,283,151), (24302,2,5,131,0), (24307,3,5,191,0)],
   [(24338,2,3,163,151), (24344,2,5,307,0), (24419,5,5,131,0), (24486,14,3,191,691), (24491,5,2,367,631), (24636,7,3,107,251), (24768,5,4,1091,911), (24884,2,5,643,0), (24983,1,5,179,0), (25053,4,4,199,131), (25197,4,2,251,239), (25220,1,4,107,0), (25380,1,3,719,443), (25384,3,1,107,139), (25456,4,1,127,223), (25711,7,4,271,0), (25712,4,1,179,107), (25795,5,4,659,0), (25926,11,1,439,107), (25965,8,4,263,0), (26069,4,4,283,0), (26139,3,4,439,0), (26170,2,4,643,0), (26349,11,4,151,0), (26376,21,4,487,0)],
   [(26407,2,4,347,0), (26574,6,4,191,0), (26701,12,4,47,0), (26725,3,2,131,947), (26832,11,3,271,107), (26842,3,4,491,0), (26876,11,1,43,263), (26880,1,3,139,571), (27028,5,1,563,167), (27046,3,3,223,107), (27091,6,2,151,467), (27372,8,4,367,0), (27415,6,4,139,0), (27434,1,4,907,0), (27455,3,4,151,0), (27481,8,4,1091,0), (27647,2,4,367,0), (27711,16,2,107,743), (27730,0,0,0,0), (27821,12,1,1103,439), (27874,4,4,643,0), (27894,5,4,139,0), (27952,3,1,107,503), (27973,9,3,599,283), (27989,1,4,491,0)],
   [(28041,5,2,1091,787), (28202,0,0,0,0), (28295,5,3,167,131), (28318,3,1,191,151), (28333,2,2,179,587), (28337,14,4,127,0), (28424,4,1,223,131), (28436,4,4,199,0), (28506,2,4,1031,0), (28533,7,4,227,0), (28538,4,1,227,179), (28595,6,2,251,211), (28641,4,3,211,491), (28745,8,4,199,0), (28746,3,4,379,0), (28859,2,1,311,127), (28901,9,4,467,0), (28926,1,4,127,0), (28953,1,4,163,0), (28968,9,2,1171,491), (29042,7,4,199,0), (29111,8,4,127,0), (29147,2,4,139,0), (29346,4,4,239,0), (29374,3,4,163,0)],
   [(29415,3,1,419,139), (29725,8,4,307,0), (29767,1,4,379,0), (29769,4,1,1163,263), (29773,2,1,239,599), (29863,1,2,1039,151), (29885,8,1,1151,107), (29928,1,2,107,139), (29983,4,1,167,251), (30033,1,4,547,0), (30062,2,4,191,0), (30069,1,4,127,0), (30081,5,4,283,0), (30484,2,2,307,139), (30487,4,4,107,0), (30574,2,4,167,0), (30592,2,4,127,0), (30662,11,1,127,967), (30709,3,4,331,0), (30870,7,4,907,0), (30873,14,1,167,379), (30919,1,2,131,163), (30927,1,4,271,0), (31048,3,4,131,0), (31070,1,4,227,0)],
   [(31122,1,4,607,0), (31179,3,2,131,139), (31205,8,2,839,547), (31390,30,4,103,0), (31414,3,4,199,0), (31772,1,1,919,439), (31830,8,1,179,131), (31858,3,4,211,0), (31932,4,4,131,0), (31988,8,4,43,0), (32095,2,4,223,0), (32102,1,4,659,0), (32244,2,1,167,151), (32281,7,4,347,0), (32327,2,4,331,0), (32329,1,1,827,331), (32334,5,1,907,139), (32589,3,2,151,227), (32654,5,2,1163,127), (32774,3,1,1087,107), (32901,7,4,971,0), (32943,1,4,607,0), (33010,3,4,127,0), (33012,1,4,463,0), (33208,3,4,227,0)],
   [(33417,5,1,431,991), (33471,6,4,131,0), (33518,3,4,127,0), (33722,8,3,839,0), (33878,5,2,883,491), (33905,7,1,439,151), (33929,11,3,487,0), (34000,12,3,971,0), (34101,1,1,107,467), (34197,4,2,347,379), (34237,10,2,547,139), (34304,1,3,523,0), (34354,11,2,239,599), (34496,8,2,139,179), (34541,10,3,127,0), (34623,8,1,47,431), (34639,5,3,179,0), (34653,8,3,359,0), (34910,2,2,127,131), (34918,4,3,739,0), (35038,2,3,439,0), (35125,4,3,151,0), (35429,2,2,347,839), (35430,1,1,167,307), (35560,4,3,239,0)],
   [(35599,1,3,107,0), (35647,5,2,491,107), (35702,3,2,283,127), (35746,13,3,223,0), (35759,11,3,631,0), (35775,3,1,307,659), (35813,0,0,0,0), (35820,5,3,251,0), (35955,13,3,151,0), (36025,3,3,167,0), (36089,4,1,491,367), (36161,2,3,1123,0), (36336,1,3,491,0), (36470,2,3,347,0), (36472,19,1,139,151), (36512,3,1,107,211), (36590,5,3,283,0), (36636,4,3,547,0), (36772,2,1,1103,179), (36872,3,3,163,0), (37059,3,1,479,347), (37104,2,3,179,0), (37250,4,3,419,0), (37388,5,1,131,163), (37488,1,1,283,179)],
   [(37499,11,3,443,0), (37783,4,3,587,0), (37792,5,1,311,479), (37914,1,3,599,0), (38067,2,3,787,0), (38091,4,2,911,163), (38222,1,3,1171,0), (38399,3,3,211,0), (38400,11,3,43,0), (38402,12,3,463,0), (38435,16,1,719,151), (38447,4,1,151,347), (38609,2,3,631,0), (38731,8,2,379,167), (38970,2,3,1151,0), (39012,2,3,443,0), (39075,12,3,139,0), (39159,2,3,743,0), (39195,12,3,107,0), (39425,2,3,167,0), (39472,5,3,179,0), (39865,3,3,839,0), (40119,2,3,463,0), (40124,7,3,283,0), (40157,2,1,467,107)],
   [(40183,4,2,419,311), (40303,1,2,947,727), (40470,3,2,467,439), (40537,2,3,107,0), (40683,1,3,271,0), (40807,2,1,983,419), (40820,5,3,167,0), (40861,9,3,283,0), (40916,9,3,131,0), (40933,2,1,331,1031), (41067,3,2,859,131), (41311,1,2,983,271), (41316,4,2,151,263), (41403,13,2,271,167), (41550,13,2,691,487), (41621,1,3,239,0), (41784,10,1,283,179), (41880,1,3,127,0), (41926,2,3,331,0), (41928,2,1,107,331), (41990,7,3,379,0), (42041,2,1,359,631), (42178,4,3,347,0), (42224,5,1,1091,491), (42255,6,3,227,0)],
   [(42344,4,3,191,0), (42358,8,3,719,0), (42496,9,3,347,0), (42514,16,1,79,271), (42841,5,3,367,0), (43060,3,1,283,167), (43172,4,3,431,0), (43320,27,1,127,383), (43360,2,3,463,0), (43382,5,2,283,499), (43572,2,2,163,1123), (43686,4,1,239,211), (43818,2,2,439,131), (43827,5,3,571,0), (43924,2,3,563,0), (43984,9,3,619,0), (44315,1,3,179,0), (44333,9,1,683,307), (44397,1,1,263,163), (44461,5,1,239,199), (44504,4,3,107,0), (44538,7,3,107,0), (44631,5,2,619,211), (44703,1,3,691,0), (44720,2,2,311,619)],
   [(44725,2,3,1151,0), (44796,9,2,167,331), (44892,3,3,683,0), (44914,8,3,227,0), (44921,8,3,139,0), (44933,10,3,163,0), (45027,7,3,131,0), (45109,1,3,863,0), (45119,4,3,599,0), (45275,8,1,43,379), (45644,3,3,251,0), (45715,6,1,127,523), (45876,2,1,251,359), (45877,3,1,151,127), (45922,2,3,547,0), (46005,4,3,379,0), (46031,16,3,167,0), (46083,16,3,67,0), (46201,1,3,139,0), (46403,9,2,43,311), (46410,11,3,127,0), (46440,2,3,523,0), (46462,10,2,167,463), (46533,2,3,347,0), (46538,3,3,199,0)],
   [(46668,3,2,971,107), (46741,6,2,347,211), (46857,5,3,127,0), (46883,1,3,163,0), (46951,5,1,131,571), (47061,2,3,191,0), (47073,9,3,131,0), (47085,3,3,151,0), (47235,5,1,443,167), (47468,1,3,127,0), (47475,3,3,467,0), (47517,14,3,991,0), (47773,1,3,331,0), (47897,10,3,223,0), (47959,1,2,283,907), (48030,8,1,1163,359), (48074,1,1,179,131), (48104,1,3,331,0), (48246,10,3,67,0), (48401,5,1,823,151), (48414,5,3,331,0), (48504,1,3,503,0), (48812,2,3,383,0), (48927,3,2,239,131), (49020,9,3,163,0)],
   [(49066,3,3,347,0), (49108,3,3,419,0), (49111,2,3,167,0), (49161,2,3,1087,0), (49237,1,1,191,199), (49285,9,3,547,0), (49388,1,2,887,139), (49408,7,3,971,0), (49440,2,3,163,0), (49444,4,1,619,379), (49980,1,3,163,0), (50051,1,3,151,0), (50151,1,3,107,0), (50264,11,1,191,991), (50475,4,2,127,0), (50478,6,2,1171,0), (50532,2,2,331,0), (50612,1,2,379,0), (50666,24,1,211,151), (50702,2,2,107,0), (50762,7,2,503,0), (50802,9,2,199,0), (50998,6,2,107,0), (51070,2,2,163,0), (51086,3,2,811,0)],
   [(51087,14,1,67,131), (51090,1,1,251,503), (51199,1,2,439,0), (51253,1,2,563,0), (51277,9,2,1187,0), (51427,4,1,683,647), (51447,1,2,163,0), (51613,1,2,691,0), (51648,8,2,167,0), (51653,13,2,463,0), (51655,13,1,191,139), (51679,3,2,127,0), (51693,4,2,167,0), (51789,5,2,599,0), (51944,3,2,179,0), (52006,6,2,151,0), (52040,1,2,127,0), (52068,3,2,151,0), (52305,4,2,251,0), (52318,5,2,127,0), (52407,1,2,331,0), (52470,1,2,739,0), (52475,1,2,839,0), (52546,6,2,239,0), (52671,3,2,263,0)],
   [(52711,6,2,691,0), (52732,6,2,307,0), (52761,1,2,467,0), (52823,2,2,947,0), (52828,8,2,211,0), (52852,6,1,139,827), (53019,8,2,839,0), (53274,3,1,307,1151), (53363,4,2,167,0), (53529,2,2,359,0), (53667,6,2,151,0), (53807,2,2,787,0), (53998,10,2,499,0), (54008,8,1,331,491), (54235,3,2,131,0), (54324,1,2,107,0), (54382,7,2,107,0), (54503,1,1,491,163), (54517,2,2,443,0), (54632,8,2,263,0), (54650,10,2,383,0), (54753,3,2,271,0), (54823,4,2,263,0), (54830,3,2,139,0), (54849,2,2,127,0)],
   [(54875,2,2,107,0), (54887,1,2,911,0), (54904,14,2,107,0), (55272,8,2,499,0), (55319,5,1,367,443), (55409,7,2,139,0), (55511,9,2,743,0), (55556,2,2,883,0), (55644,11,1,719,163), (55768,2,2,547,0), (55840,9,2,67,0), (55953,4,2,107,0), (55984,14,2,131,0), (56202,1,1,131,199), (56241,3,2,643,0), (56256,6,2,127,0), (56299,4,2,223,0), (56457,6,2,347,0), (56485,1,2,127,0), (56486,3,2,571,0), (56588,7,2,599,0), (57056,3,2,107,0), (57061,5,2,263,0), (57081,13,2,467,0), (57159,3,1,191,151)],
   [(57264,2,2,151,0), (57395,1,2,239,0), (57492,5,2,1087,0), (57504,1,2,919,0), (57577,9,2,1039,0), (57719,5,2,883,0), (57902,3,2,127,0), (58040,7,2,467,0), (58044,18,2,487,0), (58087,4,2,199,0), (58106,8,2,151,0), (58225,3,2,163,0), (58301,14,2,199,0), (58353,24,2,47,0), (58424,5,1,227,167), (58569,1,2,271,0), (58611,10,2,787,0), (58612,4,2,271,0), (58794,6,2,811,0), (58865,5,2,107,0), (58936,12,2,43,0), (58941,0,0,0,0), (58977,1,2,167,0), (58983,3,2,263,0), (59172,1,2,179,0)],
   [(59201,19,2,647,0), (59385,5,2,163,0), (59469,2,2,331,0), (59498,15,2,631,0), (59619,3,2,463,0), (59641,3,1,179,503), (59643,9,2,107,0), (59925,11,2,167,0), (60157,4,2,547,0), (60273,3,1,223,107), (60384,9,2,503,0), (60458,2,2,131,0), (60670,3,2,163,0), (60685,2,2,251,0), (60755,3,2,607,0), (60771,3,2,523,0), (60869,2,2,211,0), (60874,23,2,307,0), (60898,5,2,107,0), (60952,5,2,179,0), (61024,6,2,619,0), (61060,5,2,379,0), (61168,6,2,863,0), (61262,7,2,1051,0), (61269,2,2,179,0)],
   [(61406,12,2,239,0), (61707,1,2,107,0), (61711,5,1,503,691), (62019,4,2,887,0), (62090,2,2,139,0), (62098,3,1,379,167), (62134,1,2,251,0), (62145,2,2,359,0), (62380,8,2,223,0), (62731,6,2,251,0), (62897,7,1,127,151), (62957,5,1,383,547), (63038,3,2,1123,0), (63114,2,2,107,0), (63157,10,2,523,0), (63332,7,2,139,0), (63451,5,2,911,0), (63544,3,2,151,0), (63592,1,2,523,0), (63750,6,2,163,0), (63781,7,2,211,0), (63819,6,1,191,439), (63826,1,1,179,283), (63833,6,2,139,0), (63924,1,2,211,0)],
   [(63971,2,2,479,0), (64063,6,2,983,0), (64069,5,2,443,0), (64070,6,2,487,0), (64137,1,1,1051,479), (64146,3,1,971,839), (64159,6,1,107,179), (64178,14,2,431,0), (64199,2,2,251,0), (64288,16,1,47,307), (64477,7,2,359,0), (64599,2,1,163,191), (64632,11,2,971,0), (64633,2,2,191,0), (64705,6,2,307,0), (64898,2,2,383,0), (64900,0,0,0,0), (64990,3,2,191,0), (65012,5,2,727,0), (65089,2,2,211,0), (65097,11,2,487,0), (65102,4,2,971,0), (65241,1,1,131,283), (65244,1,2,139,0), (65418,2,2,151,0)],
   [(65612,1,2,211,0), (65789,2,2,107,0), (66090,2,1,839,283), (66101,2,2,239,0), (66124,1,2,691,0), (66129,7,2,1103,0), (66134,7,2,647,0), (66135,1,2,547,0), (66220,4,2,227,0), (66223,4,2,127,0), (66325,1,2,167,0), (66552,0,0,0,0), (66590,6,2,367,0), (66593,14,2,883,0), (66603,8,2,43,0), (66732,5,2,131,0), (66748,3,1,683,659), (66834,4,2,1031,0), (66848,11,2,47,0), (66989,9,2,311,0), (67011,13,1,911,479), (67035,2,2,883,0), (67067,7,2,479,0), (67072,2,2,911,0), (67113,9,2,163,0)],
   [(67166,5,2,239,0), (67187,8,1,131,911), (67233,2,2,139,0), (67265,1,1,151,491), (67626,14,2,431,0), (67825,4,2,239,0), (67847,7,2,199,0), (67854,3,2,367,0), (67860,8,2,71,0), (67962,2,2,383,0), (68098,4,1,211,911), (68294,16,2,71,0), (68327,9,2,379,0), (68434,10,2,107,0), (68575,4,2,139,0), (68667,2,2,223,0), (68700,5,2,631,0), (68707,5,2,1163,0), (68756,1,2,607,0), (69283,8,2,131,0), (69306,4,2,359,0), (69321,4,2,311,0), (69358,6,2,191,0), (69361,3,2,107,0), (69403,11,2,43,0)],
   [(69447,2,1,239,139), (69514,5,1,311,239), (69655,7,2,131,0), (69701,1,1,643,503), (69975,2,2,523,0), (69983,1,2,151,0), (70002,2,2,971,0), (70024,4,1,359,347), (70182,7,2,467,0), (70218,7,2,107,0), (70336,4,2,719,0), (70782,10,1,367,167), (70788,5,2,1031,0), (70811,6,2,659,0), (70869,3,2,1151,0), (70900,6,1,107,151), (71062,9,2,367,0), (71165,1,2,179,0), (71257,1,2,239,0), (71337,1,2,107,0), (71422,3,1,331,1123), (71436,2,2,683,0), (71588,5,2,151,0), (71602,6,2,379,0), (71718,10,1,211,331)],
   [(71746,8,2,223,0), (71810,9,1,659,139), (71926,3,2,283,0), (72028,14,2,607,0), (72597,1,2,179,0), (72639,3,2,271,0), (72676,1,2,251,0), (72821,3,2,191,0), (72852,1,2,151,0), (72928,8,1,47,127), (72940,1,2,347,0), (73017,13,2,379,0), (73088,14,2,139,0), (73229,3,2,307,0), (73415,1,2,499,0), (73443,19,2,439,0), (73463,3,2,479,0), (73482,2,1,787,443), (73635,2,2,1039,0), (73658,3,2,743,0), (73745,1,2,199,0), (73887,1,2,131,0), (74044,2,2,139,0), (74049,2,2,503,0), (74158,3,2,127,0)],
   [(74194,13,1,271,1171), (74260,11,2,743,0), (74271,7,2,167,0), (74357,4,2,107,0), (74445,19,2,223,0), (74469,3,2,491,0), (74540,1,2,1039,0), (74775,6,2,727,0), (74867,6,1,131,463), (74915,1,2,331,0), (75080,6,2,859,0), (75294,5,2,911,0), (75453,5,1,271,131), (75511,5,2,787,0), (75597,7,2,127,0), (75626,1,2,379,0), (75710,1,1,719,607), (75894,3,2,359,0), (75952,3,2,431,0), (76134,1,2,787,0), (76304,2,2,439,0), (76490,2,2,1171,0), (76581,12,2,631,0), (76643,14,1,443,571), (76657,6,2,383,0)],
   [(76799,2,2,971,0), (76840,11,2,383,0)]].flatten),
  (42191, [(62927,1,2,107,0), (71252,6,2,967,0)]),
  (42377, [(1387,5,5,307,167), (37926,3,3,107,0), (50834,8,3,131,0), (61493,3,2,683,0), (65223,1,2,139,0), (65643,1,2,311,0), (71509,6,2,151,0)]),
  (42563, [(1231,10,9,251,491), (26273,3,4,1187,0), (27157,5,3,263,571), (55718,3,2,491,0), (56525,4,2,127,0), (70797,4,2,599,0)]),
  (42811, [(1314,1,6,307,419), (4339,9,5,223,487), (12095,4,2,863,907), (30315,8,2,151,223), (41642,6,3,211,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part120_ok : Checked (Cleared 24 31 checks part120) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part126 : List Entry := [
  (43369, [(3538,1,11,151,47), (7550,14,11,251,179), (7827,1,1,107,263), (8572,2,9,227,199), (10657,5,1,131,163), (23127,4,3,227,223), (25867,4,5,179,0), (29806,2,4,887,0), (30297,1,4,107,0), (48034,1,1,971,283), (56819,3,2,139,0)]),
  (43679, [(1006,1,1,227,127), (7664,2,3,1163,151), (15394,3,5,167,739), (19229,9,6,823,0), (19424,6,1,191,227), (37830,5,3,107,0), (44743,10,3,1187,0), (45441,4,2,151,191), (62766,2,1,683,607), (65424,1,2,487,0), (68783,3,2,383,0)]),
  (44113, [(430,5,5,443,131), (6189,1,2,167,467), (8728,6,7,947,643), (21027,18,6,263,0), (22906,2,5,971,0), (23938,7,1,199,251), (25259,6,5,107,0), (27904,5,4,643,0), (28494,1,4,151,0), (40242,6,2,227,167), (45097,1,3,227,0), (46464,1,2,467,607), (67316,3,2,131,0), (69729,9,2,127,0)]),
  (44237, [(10030,8,7,167,599), (10622,1,2,131,331), (15335,3,3,167,367), (47356,5,3,211,0), (62419,3,2,191,0)]),
  (44299, [(6543,7,9,167,271), (37016,2,1,251,139), (37587,14,1,127,683), (52861,9,3,607,0), (65568,2,2,223,0), (67144,2,2,751,0), (67197,1,2,571,0), (75110,5,1,911,467)]),
  (44423, [(4195,2,1,911,223), (15369,1,8,331,0), (28615,3,4,1103,0), (49740,3,3,199,0), (66605,12,2,59,0), (69185,2,2,919,0), (69856,1,2,131,0), (71126,1,2,439,0), (73039,9,2,379,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part126_ok : Checked (Cleared 24 31 checks part126) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part132 : List Entry := [
  (44609, [(4859,2,2,263,179), (9306,3,5,239,227), (18895,1,4,139,823), (26961,12,2,59,563), (27965,5,5,139,0), (40168,3,3,139,0), (69275,7,2,1051,0)]),
  (44857, [(1272,1,6,719,919), (1345,4,10,311,43), (13412,9,7,547,127), (18999,6,7,307,0), (22792,2,1,283,863), (33749,10,4,307,0), (36809,3,4,131,0), (39464,3,3,587,0), (47293,11,1,43,479), (68707,10,2,331,0)]),
  (44981, [(5637,5,14,107,311), (9125,3,6,379,163), (13622,12,9,179,0), (38981,1,3,907,0), (44089,1,3,643,0), (60196,5,2,211,0)]),
  (45043, [(38441,11,4,643,0), (38567,18,2,367,271), (47260,2,2,239,151), (48847,9,3,199,0), (51901,5,3,479,0), (66928,4,1,107,227), (69474,2,2,607,0), (75468,6,1,659,587)]),
  (45167, [(3531,14,2,659,359), (5793,5,4,163,839), (7697,1,3,479,883), (9313,9,1,787,499), (11332,1,5,151,283), (11929,2,10,971,0), (14455,14,9,83,0), (19197,3,2,991,107), (22427,2,4,151,367), (23615,13,5,283,0), (24205,0,0,0,0), (25366,2,5,251,0), (27545,5,1,223,347), (29181,3,4,263,0), (30024,2,4,499,0), (36807,1,4,139,0), (48176,1,3,151,0), (53123,3,3,239,0), (53318,1,3,131,0), (53667,7,3,347,0), (55571,7,3,127,0), (57663,10,3,179,0), (58164,1,2,347,0), (58848,4,2,487,0), (59539,8,2,43,0), (63609,3,2,419,0), (64035,1,2,251,0), (69410,9,2,1171,0)]),
  (45229, [(13818,9,5,719,227), (16424,11,2,43,811), (33302,1,1,331,523), (48633,13,1,443,367), (49914,4,3,359,0), (50490,6,3,163,0), (58896,1,2,131,0), (74001,7,2,659,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part132_ok : Checked (Cleared 24 31 checks part132) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part138 : List Entry := [
  (45601, [(14956,10,5,419,491), (22819,8,4,43,107), (36551,5,4,223,0), (41136,3,1,127,139), (52539,2,3,167,0), (56855,2,3,139,0), (60583,4,2,191,0), (66822,11,2,239,0)]),
  (45911, [(9447,6,1,239,367), (12816,8,7,983,863), (16978,8,1,971,283), (40304,12,3,151,0)]),
  (45973, [(11539,4,6,127,839), (26880,4,1,467,151), (30881,2,4,199,0), (67351,13,2,43,0), (67868,8,2,199,0)]),
  (46097, [(4750,9,2,107,619), (22714,8,2,163,443), (48172,1,1,503,359), (58021,5,3,251,0), (71950,1,2,139,0)]),
  (46159, [(3829,6,7,439,911), (5987,1,4,967,271)]),
  (46283, [(15436,5,1,107,139), (15449,4,2,491,283), (56038,7,3,587,0), (58178,7,1,151,131), (62933,6,2,1151,0), (69846,11,2,439,0), (71838,2,2,163,0), (72283,4,2,191,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part138_ok : Checked (Cleared 24 31 checks part138) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part144 : List Entry := [
  (46469, [(14796,1,1,307,131), (34696,8,4,79,0), (50191,7,3,163,0), (59549,10,1,1087,263), (63622,1,2,211,0), (74215,2,2,131,0)]),
  (46841, [(29945,3,5,251,0), (40430,5,4,787,0), (45684,1,2,239,163), (55857,6,3,263,0)]),
  (47213, [(2771,2,1,359,127), (5643,2,2,359,223), (9396,10,2,67,983), (25609,8,5,103,0), (39869,9,2,167,983), (40330,1,2,151,503), (46258,1,1,383,227), (50975,5,3,191,0), (71768,5,2,283,0), (74992,8,2,151,0)]),
  (47461, [(7097,5,11,691,59), (21050,9,7,47,0), (23014,2,6,307,0), (30420,6,1,107,139), (31964,10,3,47,199), (46463,9,3,523,0), (57551,2,3,587,0), (69093,2,2,163,0), (75250,11,2,179,0)]),
  (47771, [
   [(141,8,6,131,127), (163,2,5,191,167), (307,1,7,751,379), (510,8,1,659,307), (546,2,1,431,179), (699,2,4,863,463), (843,1,4,199,547), (1411,2,6,311,127), (1511,2,12,503,43), (1604,5,11,443,263), (1707,3,2,619,139), (1716,1,14,1171,131), (1733,5,4,907,191), (1806,2,3,839,127), (1919,10,1,211,227), (1990,2,14,127,83), (2059,3,9,139,347), (2397,1,6,151,1163), (2585,8,9,347,107), (2687,9,8,739,619), (2864,9,1,139,643), (3005,1,1,239,127), (3014,3,1,311,503), (3149,0,0,0,0), (3240,2,3,227,307)],
   [(3354,4,4,179,487), (3713,4,2,383,463), (3767,14,1,499,127), (3783,12,5,911,131), (3792,2,2,191,139), (3797,4,2,251,227), (3886,0,0,0,0), (4198,4,7,163,227), (4356,2,8,607,863), (4411,7,4,107,263), (4414,5,2,839,131), (4494,2,1,131,263), (4515,8,2,107,283), (4552,6,11,151,251), (4597,10,3,859,887), (4606,4,4,607,691), (4770,5,7,659,151), (4826,2,2,139,223), (4832,2,9,311,107), (4848,4,6,167,191), (4946,2,4,859,283), (4979,3,8,251,139), (4982,9,8,59,947), (5112,1,3,439,191), (5134,5,6,523,163)],
   [(5209,2,2,223,659), (5374,7,4,107,619), (5375,2,3,211,811), (5383,24,3,139,311), (5660,1,5,383,379), (5676,11,7,131,151), (5777,3,1,223,139), (5790,6,7,331,131), (5831,12,13,59,367), (5977,6,1,743,191), (6086,12,16,239,991), (6321,14,1,811,199), (6369,3,1,107,863), (6424,15,8,47,127), (6490,5,9,883,419), (6533,1,5,167,971), (6558,1,4,271,827), (6939,3,10,463,911), (6987,3,8,251,419), (7080,10,1,151,347), (7180,11,1,467,439), (7262,6,8,131,167), (7386,1,4,1051,179), (7396,20,1,839,211), (7397,11,3,47,167)],
   [(7443,3,3,151,239), (7455,4,1,1171,379), (7735,7,5,127,151), (7770,2,2,571,263), (7811,11,3,751,443), (7902,2,3,487,127), (8256,5,3,587,431), (8315,4,3,251,883), (8374,3,1,367,311), (8475,17,1,479,151), (8696,5,1,947,139), (9138,12,1,379,179), (9353,1,14,311,0), (9444,5,10,239,263), (9456,6,1,491,751), (9494,1,4,151,163), (9503,3,4,271,227), (9714,2,5,107,191), (10002,13,3,139,107), (10022,1,9,1187,907), (10034,3,3,811,139), (10058,4,2,139,499), (10105,3,1,227,607), (10132,3,1,127,691), (10176,4,8,271,151)],
   [(10519,0,0,0,0), (10575,3,2,307,383), (10616,9,2,167,107), (10651,2,1,131,839), (10701,5,1,659,823), (10733,10,3,367,647), (10793,1,1,199,131), (10981,7,1,491,487), (11206,11,12,167,0), (11361,4,8,167,43), (11442,2,5,547,163), (11451,6,4,467,127), (11519,8,4,239,367), (11600,1,1,127,331), (11735,11,3,499,163), (11777,5,3,751,487), (12023,2,2,127,1171), (12099,5,1,127,151), (12139,4,1,383,1031), (12367,1,9,1163,487), (12438,1,10,211,107), (12567,3,5,443,151), (12647,1,1,659,263), (12767,11,1,251,599), (12910,5,1,283,263)],
   [(12943,7,3,131,191), (13102,6,4,859,127), (13167,2,4,823,683), (13431,1,10,251,0), (13458,5,1,419,151), (13528,1,1,491,107), (13537,2,7,167,307), (13587,10,1,227,691), (13677,8,1,919,251), (13749,8,5,227,179), (13849,8,1,179,107), (13935,7,2,191,163), (14153,4,2,683,443), (14310,8,6,43,107), (14351,6,10,1039,0), (14365,12,2,467,1171), (14452,4,3,179,151), (14523,3,3,1103,499), (14609,3,4,199,347), (14637,14,5,283,199), (14813,2,4,823,467), (14832,3,3,311,163), (14921,7,3,1123,503), (14933,12,8,1087,47), (14990,3,9,347,0)],
   [(15076,8,2,251,163), (15140,1,9,643,0), (15291,9,9,347,0), (15394,11,6,127,331), (15416,6,9,139,0), (15420,7,2,311,271), (15470,17,5,227,431), (15678,0,0,0,0), (15716,8,1,359,1039), (15738,4,2,443,787), (15795,3,6,1171,659), (15845,4,1,251,167), (15862,2,1,811,863), (15880,3,9,431,0), (15882,4,1,199,107), (15986,7,4,607,211), (16359,2,5,223,131), (16517,3,8,283,0), (16615,9,8,367,0), (16907,5,2,691,719), (16923,5,8,311,0), (17099,3,2,523,179), (17249,1,2,983,311), (17265,1,4,487,683), (17501,1,2,619,263)],
   [(17544,2,8,191,0), (17645,8,2,571,131), (17679,6,3,311,139), (17706,5,3,167,107), (17931,2,5,743,131), (17984,3,8,839,0), (17985,2,8,179,0), (17995,2,8,227,0), (18092,3,3,919,163), (18103,2,1,787,271), (18106,10,2,239,107), (18236,6,1,919,107), (18401,6,1,127,619), (18477,18,4,239,439), (18522,2,1,179,131), (18529,8,2,223,463), (18530,2,3,263,223), (18576,5,4,127,107), (18580,5,7,547,0), (18582,5,4,739,131), (18641,3,2,127,107), (18672,5,2,811,271), (18710,5,2,347,179), (18783,9,7,43,0), (18838,4,2,439,127)],
   [(18925,15,5,283,379), (18991,2,5,163,107), (18995,3,5,107,563), (19019,11,6,43,311), (19098,6,2,1051,223), (19138,1,4,307,223), (19525,16,3,151,107), (19638,1,2,607,139), (19684,5,5,971,491), (19693,10,3,331,179), (19720,4,1,599,163), (19951,10,1,271,151), (20022,4,7,487,0), (20054,7,7,127,0), (20068,3,4,263,659), (20204,9,4,59,587), (20360,11,7,1031,0), (20851,2,7,1019,0), (20938,6,4,251,239), (21073,2,5,643,271), (21177,9,3,467,947), (21532,6,7,139,0), (21637,3,2,151,107), (21871,7,2,239,563), (21956,8,6,107,0)],
   [(22058,3,1,383,311), (22063,7,5,211,739), (22173,2,1,443,907), (22247,11,6,647,0), (22317,1,6,107,0), (22392,1,6,571,0), (22591,8,3,151,359), (22618,9,6,967,0), (22660,1,6,163,0), (22827,1,2,787,179), (22841,3,5,739,1019), (22959,1,2,107,607), (23135,1,2,139,107), (23191,1,4,659,919), (23409,12,2,443,131), (23614,1,6,787,0), (23652,8,6,307,0), (23680,4,6,139,0), (23697,13,6,131,0), (23735,4,6,1163,0), (23938,2,1,367,227), (24021,1,2,223,431), (24080,4,2,367,179), (24095,11,4,307,683), (24120,0,0,0,0)],
   [(24131,1,1,359,379), (24162,2,4,587,1171), (24194,7,5,167,151), (24299,3,2,139,127), (24319,3,1,739,443), (24329,2,3,571,1123), (24624,1,3,523,907), (24742,3,6,131,0), (24776,11,3,151,131), (24796,5,2,283,179), (24816,3,1,503,223), (24975,5,2,251,179), (25054,5,2,167,347), (25161,4,1,383,283), (25198,1,2,151,139), (25224,6,4,967,523), (25280,6,1,107,607), (25293,1,6,499,0), (25665,8,4,223,139), (25821,7,1,743,1123), (25832,4,4,199,367), (25929,0,0,0,0), (26179,9,1,43,1063), (26203,1,5,743,0), (26301,3,2,211,547)],
   [(26320,4,2,1087,587), (26429,2,5,1039,0), (26617,2,5,223,0), (26618,4,5,463,0), (26746,18,1,83,151), (26790,1,4,499,443), (26845,2,4,463,151), (26862,4,5,239,0), (26867,0,0,0,0), (26934,0,0,0,0), (26953,6,4,139,967), (27031,4,5,347,0), (27193,14,5,419,0), (27266,19,5,131,0), (27339,3,2,167,131), (27354,4,1,919,431), (27385,3,5,163,0), (27566,13,5,367,0), (27707,3,1,823,163), (27923,4,5,131,0), (28021,1,2,191,263), (28032,13,3,199,191), (28137,5,3,179,211), (28191,3,4,139,487), (28247,8,1,127,347)],
   [(28297,5,5,563,0), (28500,5,5,919,0), (28697,2,5,463,0), (28702,3,5,1039,0), (28858,2,5,587,0), (28913,10,1,467,127), (28982,5,1,163,751), (29243,2,3,607,619), (29536,3,5,263,0), (29740,1,5,191,0), (29832,1,2,163,151), (29966,5,3,379,983), (30020,8,4,271,239), (30127,1,3,587,127), (30158,1,5,163,0), (30316,10,2,47,563), (30321,1,5,163,0), (30326,7,5,431,0), (30440,1,5,659,0), (30509,12,5,107,0), (30621,7,5,491,0), (30676,4,1,227,347), (30744,6,3,347,283), (30762,3,3,227,127), (30788,11,3,83,331)],
   [(31207,1,3,239,359), (31208,7,4,167,439), (31239,2,1,167,211), (31294,22,5,443,0), (31454,1,4,991,239), (31578,2,1,311,151), (31755,4,2,1087,1039), (32050,7,1,431,179), (32163,1,5,239,0), (32165,5,1,127,659), (32172,2,2,211,227), (32210,7,2,167,431), (32309,1,5,139,0), (32427,5,2,139,127), (32486,3,4,419,107), (32509,3,4,151,0), (32514,10,4,211,0), (32809,1,4,127,0), (32852,1,2,263,151), (32943,12,1,223,311), (33035,5,2,151,271), (33282,1,3,139,167), (33437,2,4,151,0), (33448,8,4,787,0), (33637,13,4,43,0)],
   [(33708,8,4,127,0), (33745,16,1,127,823), (33813,8,4,1087,0), (34071,2,4,211,0), (34129,2,4,307,0), (34310,1,2,487,163), (34335,9,3,223,191), (34563,5,4,479,0), (34755,2,1,131,127), (34912,3,4,283,0), (34985,9,4,199,0), (34991,9,4,163,0), (35449,8,4,283,0), (35524,6,4,431,0), (35551,2,1,151,167), (35613,5,4,607,0), (35940,2,1,1123,139), (35985,5,2,383,131), (36049,2,4,367,0), (36072,3,4,547,0), (36222,3,4,107,0), (36236,1,2,131,383), (36281,1,4,211,0), (36292,11,4,379,0), (36375,3,4,499,0)],
   [(36528,4,4,1163,0), (36636,2,4,379,0), (36707,11,4,691,0), (37101,5,3,347,487), (37208,5,4,359,0), (37368,3,4,1187,0), (37418,2,1,167,331), (37453,0,0,0,0), (37475,6,4,1087,0), (37577,9,4,379,0), (37647,4,4,379,0), (37714,2,4,251,0), (37738,8,4,131,0), (37826,5,4,107,0), (38055,5,3,463,263), (38181,4,4,311,0), (38372,8,2,179,479), (38388,2,3,163,691), (38437,7,4,107,0), (38485,13,4,1051,0), (38486,1,4,151,0), (38603,2,2,139,619), (38697,3,4,643,0), (38713,2,4,211,0), (38786,1,4,307,0)],
   [(38912,3,1,1031,379), (39096,2,4,911,0), (39366,2,4,163,0), (39465,2,2,179,523), (39530,0,0,0,0), (39566,9,1,619,719), (40033,3,3,443,127), (40044,2,4,487,0), (40098,4,4,383,0), (40115,5,3,307,631), (40420,5,1,127,307), (40431,11,3,167,523), (40537,3,4,191,0), (40600,1,4,151,0), (40753,1,2,163,463), (40823,2,4,211,0), (40984,1,4,227,0), (41014,5,4,467,0), (41086,5,1,167,347), (41095,15,1,311,223), (41310,14,3,179,199), (41391,1,1,191,659), (41396,3,1,139,167), (41401,9,3,43,163), (41465,3,1,107,1087)],
   [(41532,6,4,643,0), (41547,4,2,131,1123), (41702,1,4,1019,0), (41740,3,1,431,127), (41780,8,1,523,347), (41845,9,2,167,491), (42104,1,2,167,251), (42112,1,4,107,0), (42398,14,1,191,167), (42528,8,4,563,0), (42703,3,1,167,163), (42813,0,0,0,0), (42877,2,4,131,0), (43052,14,3,491,263), (43075,1,4,107,0), (43129,8,2,883,139), (43135,12,3,107,167), (43157,1,4,239,0), (43243,10,2,659,167), (43370,4,3,151,0), (43486,5,3,367,0), (43607,1,3,167,0), (43667,1,3,179,0), (43714,3,2,479,131), (43757,5,1,283,503)],
   [(43938,4,3,211,0), (43949,8,1,139,887), (43998,8,3,107,0), (44031,3,3,179,0), (44174,1,2,283,619), (44204,1,2,179,607), (44371,9,1,283,883), (44386,3,3,251,0), (44404,9,3,983,0), (44475,8,3,47,0), (44717,17,3,107,0), (44823,0,0,0,0), (44849,6,2,479,379), (44855,5,1,223,787), (44952,1,3,491,0), (45010,2,3,283,0), (45144,1,2,131,691), (45178,3,2,131,839), (45210,3,3,107,0), (45319,2,1,859,151), (45382,1,3,127,0), (45452,2,3,107,0), (45503,3,1,191,227), (45559,1,3,251,0), (45784,1,3,191,0)],
   [(45902,11,3,71,0), (46057,5,3,1087,0), (46096,0,0,0,0), (46101,10,3,83,0), (46225,5,1,883,151), (46272,2,1,151,503), (46311,13,1,107,263), (46397,13,2,47,127), (46597,2,3,227,0), (46615,4,1,139,163), (46714,1,3,719,0), (46771,14,3,107,0), (46957,1,2,971,263), (47064,7,1,479,211), (47071,7,3,587,0), (47132,13,1,563,547), (47141,1,3,107,0), (47248,1,2,107,283), (47252,2,3,251,0), (47262,6,2,739,347), (47295,1,2,311,431), (47464,1,3,211,0), (47467,15,3,127,0), (47558,7,3,227,0), (47650,5,2,199,151)],
   [(47846,6,2,311,607), (47983,11,3,883,0), (48031,7,3,251,0), (48175,11,2,107,127), (48197,3,3,883,0), (48401,4,3,647,0), (48510,2,3,131,0), (48613,3,2,127,599), (48667,1,3,727,0), (48709,0,0,0,0), (48907,4,1,383,199), (49050,6,3,251,0), (49079,7,3,191,0), (49111,0,0,0,0), (49192,1,1,127,419), (49202,8,3,127,0), (49504,4,1,263,199), (49546,4,3,223,0), (49576,11,3,307,0), (49678,3,3,239,0), (49859,17,3,163,0), (49917,3,3,239,0), (50101,1,1,139,199), (50122,1,1,131,107), (50205,2,1,179,727)],
   [(50422,11,3,107,0), (50498,5,1,163,563), (50525,2,3,443,0), (50563,2,2,179,367), (50572,10,2,479,179), (50707,2,3,307,0), (50740,2,3,211,0), (50837,7,2,199,311), (50847,6,1,487,367), (50854,1,3,383,0), (51089,11,1,1103,643), (51245,2,1,487,863), (51264,1,3,647,0), (51294,1,3,907,0), (51380,3,3,631,0), (51402,4,1,107,487), (51725,4,3,811,0), (51798,6,1,307,379), (51818,2,3,227,0), (51897,4,3,139,0), (52315,1,1,863,367), (52364,2,3,139,0), (52444,3,3,179,0), (52456,2,1,331,179), (52468,3,1,787,223)],
   [(52665,4,3,599,0), (52671,2,1,823,443), (52678,3,3,607,0), (52906,7,3,179,0), (52975,1,1,179,131), (53008,2,2,563,1171), (53036,6,3,1103,0), (53187,6,2,647,379), (53285,2,1,1163,199), (53298,1,1,139,163), (53325,6,2,151,311), (53401,8,3,139,0), (53513,1,3,283,0), (53618,8,3,571,0), (53638,3,1,1039,239), (53680,1,3,223,0), (53685,2,3,271,0), (53992,1,2,347,151), (54043,3,3,823,0), (54218,3,3,271,0), (54276,1,1,919,163), (54336,6,3,139,0), (54339,1,1,347,251), (54509,2,1,643,107), (54561,2,3,263,0)],
   [(54724,2,3,1171,0), (55029,4,3,1123,0), (55050,4,3,283,0), (55122,6,1,571,139), (55169,6,3,167,0), (55256,7,3,131,0), (55272,3,3,331,0), (55288,1,3,127,0), (55290,4,3,263,0), (55664,7,3,107,0), (55668,6,1,107,479), (55696,1,3,971,0), (55734,2,3,571,0), (55771,3,3,919,0), (55786,2,3,251,0), (55868,4,3,643,0), (55939,1,3,139,0), (55960,1,3,739,0), (56157,17,3,439,0), (56164,7,3,379,0), (56255,1,3,331,0), (56300,2,2,983,179), (56416,21,3,223,0), (56474,3,3,211,0), (56588,5,3,211,0)],
   [(56640,3,3,227,0), (56671,1,3,191,0), (56716,3,3,659,0), (56720,11,3,227,0), (56813,4,3,907,0), (56981,2,1,127,211), (57037,2,3,199,0), (57098,3,3,179,0), (57410,2,2,599,919), (57519,7,1,127,643), (57793,7,3,139,0), (57825,3,1,359,211), (57857,1,3,463,0), (57924,1,3,1171,0), (57934,11,3,43,0), (58020,3,3,743,0), (58065,5,3,211,0), (58157,3,3,107,0), (58465,19,2,227,439), (58524,1,3,179,0), (58582,3,2,331,199), (58598,5,2,827,743), (58694,3,3,811,0), (58868,10,3,787,0), (58882,1,1,179,971)],
   [(58969,2,2,211,479), (59122,3,3,1171,0), (59205,8,3,263,0), (59357,16,3,43,0), (59499,11,3,571,0), (59699,2,3,239,0), (59712,1,3,599,0), (59813,2,2,211,307), (59926,12,1,223,331), (60084,2,2,263,331), (60270,4,3,163,0), (60368,1,3,127,0), (60424,3,3,127,0), (60425,3,3,691,0), (60539,2,3,107,0), (60641,1,3,167,0), (61242,10,3,43,0), (61305,0,0,0,0), (61315,6,3,307,0), (61426,2,3,127,0), (61436,1,1,643,167), (61440,3,3,127,0), (61447,4,3,127,0), (61711,8,3,131,0), (61829,3,3,139,0)],
   [(61966,19,3,43,0), (62134,2,3,131,0), (62138,9,3,631,0), (62145,6,1,1039,131), (62463,4,2,127,571), (62532,1,3,719,0), (62604,6,3,251,0), (62662,13,2,43,379), (62738,2,3,491,0), (62783,1,2,191,467), (62833,4,3,743,0), (62839,2,3,283,0), (62879,1,3,503,0), (63121,17,3,107,0), (63211,3,3,251,0), (63262,1,3,359,0), (63345,2,3,139,0), (63420,2,2,487,379), (63473,5,3,347,0), (63741,2,1,907,151), (63817,4,3,131,0), (63876,1,3,383,0), (63983,2,3,271,0), (64117,7,1,107,227), (64243,8,3,139,0)],
   [(64374,9,3,263,0), (64386,2,3,503,0), (64499,4,3,227,0), (65300,12,2,751,0), (65321,1,2,127,0), (65369,5,2,179,0), (65486,4,2,163,0), (65621,8,2,587,0), (65662,12,2,587,0), (65715,8,2,787,0), (65851,6,1,1031,107), (65970,4,2,167,0), (66059,10,2,383,0), (66176,16,2,443,0), (66269,3,2,131,0), (66293,13,2,863,0), (66434,2,2,1171,0), (66574,7,2,1103,0), (66693,2,2,271,0), (66780,8,1,347,167), (66865,9,2,191,0), (67214,9,1,211,151), (67274,24,2,167,0), (67785,4,2,283,0), (67897,1,2,431,0)],
   [(68017,3,2,179,0), (68069,1,2,131,0), (68142,1,2,211,0), (68197,3,2,263,0), (68338,11,2,71,0), (68374,9,2,587,0), (68419,31,1,43,107), (68496,1,2,127,0), (68617,1,1,271,167), (68623,1,2,127,0), (68676,4,2,739,0), (68757,2,2,827,0), (69021,7,2,719,0), (69144,0,0,0,0), (69308,2,2,211,0), (69310,1,2,1031,0), (69363,7,2,863,0), (69375,2,2,151,0), (69498,1,2,199,0), (69663,3,1,367,587), (69693,14,2,139,0), (69695,3,2,127,0), (69742,5,2,191,0), (69751,2,2,227,0), (69756,9,2,127,0)],
   [(70017,2,2,139,0), (70030,3,2,139,0), (70084,1,2,439,0), (70218,6,2,307,0), (70332,4,2,283,0), (70374,5,2,139,0), (70736,1,2,1151,0), (70811,2,2,107,0), (71023,8,2,659,0), (71128,7,2,223,0), (71143,6,1,151,1103), (71182,14,2,599,0), (71245,8,2,859,0), (71354,1,2,619,0), (71471,8,2,139,0), (71514,6,2,859,0), (71594,3,2,167,0), (71617,1,2,1063,0), (71681,4,1,967,191), (71926,5,2,1019,0), (71942,1,2,307,0), (71970,5,1,311,131), (72028,2,2,983,0), (72115,3,2,139,0), (72175,1,2,311,0)],
   [(72205,8,2,47,0), (72232,2,1,443,131), (72468,6,2,563,0), (72550,9,2,127,0), (72624,5,2,211,0), (72679,2,2,727,0), (72756,2,1,479,131), (72762,0,0,0,0), (72842,5,2,347,0), (72924,6,2,283,0), (73011,2,2,983,0), (73149,9,1,151,131), (73343,3,2,131,0), (73364,2,2,127,0), (73521,4,2,191,0), (73573,11,2,47,0), (73638,1,2,1039,0), (73705,7,2,283,0), (73707,8,1,691,151), (73796,4,2,563,0), (73803,9,2,283,0), (73934,1,2,659,0), (74036,1,2,719,0), (74095,1,2,131,0), (74231,11,2,43,0)],
   [(74390,5,2,227,0), (74499,5,2,307,0), (74583,2,1,211,991), (74644,2,2,587,0), (74739,1,2,587,0), (75005,2,2,211,0), (75035,2,2,191,0), (75117,8,2,907,0), (75154,5,2,167,0), (75239,5,1,139,311), (75379,4,2,239,0), (75497,10,2,139,0), (75654,9,2,211,0), (75669,8,2,359,0), (75706,7,2,227,0), (75761,3,2,251,0), (76033,9,2,191,0), (76062,3,2,347,0), (76077,9,2,59,0), (76099,3,2,311,0), (76202,8,2,191,0), (76357,8,2,607,0), (76641,2,2,523,0), (76684,15,2,131,0), (76868,1,1,643,967)]].flatten),
  (47833, [(30096,2,5,499,0), (31742,1,3,251,691), (33323,6,3,139,239), (36272,2,4,107,0), (41246,6,4,139,0), (57951,2,3,191,0), (61514,1,3,487,0), (67852,4,2,811,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part144_ok : Checked (Cleared 24 31 checks part144) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part150 : List Entry := [
  (48019, [(9149,6,1,227,131), (10599,2,8,223,1103), (43473,10,4,1087,0), (44115,11,1,239,563)]),
  (48143, [(5509,7,5,131,179), (9398,10,2,107,491), (14676,2,8,107,439), (29631,8,4,991,647), (34043,2,4,107,0), (41882,1,4,211,0), (52495,1,2,599,127), (54712,4,3,491,0), (60531,8,1,163,491), (61738,3,3,443,0), (66435,1,2,223,0), (67931,7,2,499,0), (74808,5,2,1187,0)]),
  (48329, [(2623,3,4,163,107), (4177,1,2,227,191), (14903,7,9,223,0), (43287,8,2,907,739), (47902,1,3,223,0), (61529,1,3,307,0)]),
  (48577, [(7257,9,1,691,127), (11014,3,9,971,271), (13944,12,10,439,0), (28810,9,1,227,619), (72066,10,1,347,139)]),
  (48701, [(9567,8,4,83,503), (10105,9,7,59,727), (23608,5,1,659,163), (47021,6,3,239,0), (56566,6,3,283,0)]),
  (48949, [(6794,8,5,347,283), (10448,4,6,107,163), (27176,2,6,347,0), (29987,1,5,359,0), (32843,4,5,787,0), (33614,4,5,359,0), (42441,1,4,787,0), (61198,1,1,179,683)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part150_ok : Checked (Cleared 24 31 checks part150) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part156 : List Entry := [
  (49073, [(14433,5,3,211,443), (14933,17,1,163,127), (67266,12,3,139,0)]),
  (49507, [(4969,8,3,563,467), (22686,8,7,107,0), (30804,6,1,379,191), (61685,7,3,883,0), (70149,1,2,271,0)]),
  (49631, [(20755,5,2,379,359), (24876,8,3,43,587), (28971,5,5,131,0), (35700,9,4,43,0), (53157,6,3,199,0), (60452,3,3,491,0), (61083,5,2,211,607)]),
  (49817, [(6651,8,9,139,431), (10770,6,10,151,431), (41477,1,2,223,163), (42971,5,4,787,0), (54601,8,1,227,643), (54609,3,2,151,131), (70072,2,1,827,151), (76333,5,2,139,0)]),
  (49879, [(1692,10,4,139,811), (7670,1,6,883,331), (9345,11,9,43,359), (16930,18,5,107,127), (34310,3,1,331,131), (61368,1,3,311,0), (64326,4,3,359,0), (67747,12,3,463,0)]),
  (50003, [(1961,3,8,991,223), (19646,7,8,443,0), (54943,1,3,239,0), (61877,1,3,199,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part156_ok : Checked (Cleared 24 31 checks part156) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part162 : List Entry := [
  (50189, [(1317,14,1,727,563), (1820,10,9,139,367), (8205,8,9,107,479), (10220,7,1,491,239), (13236,1,2,199,239), (22938,12,3,179,139), (24064,1,6,827,0), (35203,1,5,263,0), (46508,1,4,131,0)]),
  (50251, [(20226,4,4,827,983), (21379,2,7,379,0), (25693,2,2,139,571), (33947,1,5,283,0), (37683,4,4,251,0), (50109,15,2,283,859), (61302,8,2,199,467), (67725,10,3,347,0)]),
  (50437, [(1520,1,5,251,131), (16168,1,5,359,379), (26604,18,3,1019,499), (34760,2,3,839,167), (39334,4,4,179,0), (50743,3,3,359,0), (68688,1,3,199,0), (71251,7,3,167,0), (75688,1,2,887,0)]),
  (50623, [
   [(197,1,15,691,443), (258,4,10,443,47), (280,1,6,643,211), (357,1,4,419,131), (413,21,4,311,467), (498,8,1,607,811), (566,2,11,227,239), (574,2,5,163,167), (622,4,14,283,379), (723,2,2,331,239), (881,7,1,283,199), (996,4,11,607,419), (1145,1,4,251,191), (1348,10,3,271,547), (1570,8,6,647,1019), (1617,1,3,467,383), (1695,2,5,683,367), (1696,1,1,211,271), (1770,5,4,227,107), (1842,3,2,479,1187), (1996,1,2,947,223), (2115,5,1,107,1031), (2133,2,5,271,347), (2151,5,3,131,199), (2460,13,1,43,743)],
   [(2597,11,17,139,467), (2605,1,2,307,139), (2623,2,4,239,139), (2710,2,5,127,139), (2753,1,4,127,347), (3086,7,2,179,683), (3120,12,6,191,131), (3147,3,7,263,139), (3239,4,3,223,167), (3387,2,14,151,47), (3474,5,12,1163,59), (3478,2,19,131,191), (3590,1,3,223,139), (3664,7,2,139,163), (3676,5,4,179,271), (3870,2,1,311,107), (4022,3,8,911,43), (4065,8,1,251,199), (4087,13,3,151,227), (4187,4,3,347,883), (4250,6,4,647,199), (4343,1,4,691,223), (4457,8,3,139,823), (4602,6,12,151,43), (4729,1,17,131,947)],
   [(4786,2,2,947,239), (4794,8,10,431,1051), (4816,3,18,251,107), (4897,1,1,163,439), (4978,1,5,463,211), (4980,3,3,283,139), (5044,4,4,167,863), (5125,2,3,491,359), (5182,5,4,359,347), (5254,0,0,0,0), (5393,4,3,151,563), (5590,4,7,991,151), (5620,4,1,251,131), (5648,5,2,571,751), (5783,5,2,127,163), (5924,14,21,131,47), (5969,2,8,239,163), (6028,9,5,983,127), (6041,4,1,107,359), (6044,8,1,131,139), (6126,1,2,227,151), (6175,4,1,863,743), (6192,2,9,383,223), (6208,1,9,179,107), (6270,7,3,167,719)],
   [(6294,3,5,127,431), (6357,8,3,439,227), (6508,3,2,347,1087), (6643,8,2,79,107), (6958,0,0,0,0), (7010,2,6,1039,379), (7508,5,1,251,107), (7549,3,1,347,607), (7661,3,1,419,127), (7753,2,9,283,223), (7896,3,8,191,83), (7980,4,1,283,163), (8034,14,2,43,107), (8107,2,8,383,43), (8140,4,1,331,307), (8292,10,1,59,751), (8316,4,3,647,139), (8355,9,2,43,107), (8497,4,1,139,499), (8499,2,4,643,151), (8557,3,3,947,739), (8691,4,3,523,163), (8706,8,1,43,263), (8767,1,15,347,271), (8791,2,1,367,647)],
   [(8883,4,2,251,967), (9425,9,2,839,107), (9490,2,9,967,43), (9727,0,0,0,0), (9761,2,8,863,151), (9993,11,2,491,1103), (10124,4,2,191,211), (10128,5,6,691,463), (10348,23,9,79,127), (10406,5,2,659,787), (10597,2,2,619,251), (10680,2,3,163,619), (10990,3,9,239,379), (11018,6,6,107,179), (11136,12,3,43,163), (11378,8,9,227,167), (11396,1,5,727,227), (11437,3,6,179,811), (11466,1,5,947,431), (11499,2,3,911,251), (11505,3,6,751,367), (11695,4,3,131,643), (11918,7,2,283,139), (11919,4,2,367,227), (12017,8,8,43,647)],
   [(12032,4,3,503,227), (12099,8,2,499,347), (12108,2,9,127,487), (12169,8,12,107,0), (12250,2,8,467,251), (12452,1,4,199,251), (12661,1,4,167,967), (12748,3,4,443,439), (12809,5,5,419,151), (12819,6,12,331,0), (12921,20,2,251,151), (13098,14,2,619,911), (13148,3,4,131,239), (13157,3,1,523,239), (13311,7,3,127,463), (13474,16,1,719,811), (13572,11,4,571,607), (13579,2,11,347,0), (13697,12,7,47,131), (13821,16,1,211,107), (13873,17,1,151,131), (13916,0,0,0,0), (14009,9,2,199,911), (14147,6,5,491,163), (14190,6,9,139,59)],
   [(14300,3,1,227,491), (14314,9,1,79,691), (14345,7,5,163,199), (14458,3,11,131,0), (14525,1,3,227,311), (14599,2,4,271,727), (14673,5,7,127,1103), (14916,17,1,107,443), (15179,9,6,127,151), (15198,4,3,127,307), (15290,2,8,239,491), (15351,6,7,131,179), (15401,8,2,911,619), (15481,13,4,571,311), (15487,9,7,59,107), (15566,5,8,499,191), (16098,1,1,1039,887), (16156,3,10,547,0), (16280,2,3,331,199), (16452,1,1,739,359), (16535,4,8,419,43), (16555,3,1,199,647), (16579,3,4,107,379), (16856,8,7,47,659), (16873,3,9,191,0)],
   [(16942,1,9,503,0), (17276,4,9,107,0), (17562,5,3,499,907), (17697,12,7,131,307), (17746,1,6,383,151), (17766,2,1,251,967), (17774,1,3,163,251), (17878,3,2,163,107), (18052,7,2,439,199), (18604,11,8,967,0), (18811,7,8,239,0), (18886,0,0,0,0), (18939,2,8,167,0), (18949,12,8,827,0), (19115,1,1,139,1187), (19191,5,4,523,359), (19315,4,8,647,0), (19351,4,3,227,179), (19388,1,1,431,139), (19401,1,8,131,0), (19503,12,7,887,739), (19513,5,8,419,0), (19523,2,3,251,227), (19555,4,8,131,0), (19669,5,1,139,191)],
   [(19985,3,1,547,199), (20066,7,8,139,0), (20086,5,5,139,431), (20200,1,2,227,503), (20235,0,0,0,0), (20245,1,4,631,191), (20339,12,2,479,107), (20463,1,1,503,179), (20759,6,8,151,0), (20831,3,3,151,419), (20941,12,1,127,907), (20984,1,7,223,0), (21001,6,1,139,283), (21019,7,2,367,131), (21182,4,3,251,463), (21542,1,3,563,367), (21565,10,4,211,107), (21647,4,5,1051,211), (21722,8,2,439,643), (21736,15,4,1151,227), (21930,1,7,127,0), (21937,5,6,271,179), (22066,5,4,251,823), (22102,7,5,191,359), (22109,1,7,463,0)],
   [(22204,8,2,67,139), (22302,4,7,227,0), (22396,7,7,239,0), (22833,14,7,983,0), (23327,1,1,127,179), (23430,0,0,0,0), (23688,1,7,191,0), (23720,2,7,227,0), (23898,5,7,523,0), (23967,3,4,179,223), (23972,7,3,167,563), (24252,18,7,419,0), (24477,4,3,587,311), (24489,1,4,491,163), (24647,3,6,719,0), (24691,1,2,1031,163), (24724,1,4,127,139), (24835,7,5,571,131), (24914,6,1,131,167), (25133,1,6,271,0), (25204,7,6,199,0), (25335,5,6,179,0), (25427,1,1,131,227), (25499,8,6,191,0), (25506,8,2,127,163)],
   [(25962,1,1,491,499), (26010,1,2,263,107), (26035,4,6,619,0), (26187,11,1,1151,131), (26203,8,1,463,127), (26323,2,4,307,907), (26465,4,1,751,251), (26574,4,6,719,0), (26677,6,4,191,311), (26712,3,4,139,127), (26724,1,3,599,211), (26928,14,6,47,0), (26989,7,5,983,107), (27141,2,3,139,971), (27297,1,1,379,419), (27322,3,3,167,331), (27503,3,1,127,151), (27504,4,4,1091,139), (27606,3,2,263,463), (27726,3,6,179,0), (27734,1,6,1123,0), (27881,5,4,127,971), (28087,1,1,383,167), (28094,5,4,691,443), (28121,2,6,163,0)],
   [(28293,6,1,127,367), (28317,3,6,619,0), (28319,7,4,751,227), (28494,4,6,659,0), (28595,2,6,467,0), (28698,1,3,811,547), (28789,1,3,223,107), (28803,13,4,59,1163), (28838,5,3,199,179), (28877,6,6,491,0), (28916,4,6,239,0), (28960,4,6,823,0), (29431,11,1,47,571), (29536,0,0,0,0), (29585,14,5,163,0), (29904,1,5,223,0), (30160,5,5,311,0), (30246,0,0,0,0), (30409,4,3,467,127), (30513,1,1,139,107), (30973,4,3,199,139), (31208,1,2,139,631), (31210,4,5,827,0), (31309,25,5,487,0), (31364,5,5,131,0)],
   [(31412,2,5,127,0), (31633,8,5,787,0), (31760,7,5,131,0), (31827,12,1,487,379), (31949,7,5,163,0), (32035,4,5,283,0), (32104,4,1,367,163), (32148,3,5,283,0), (32151,12,3,223,467), (32206,5,1,643,379), (32211,3,5,359,0), (32308,3,5,107,0), (32355,10,5,107,0), (32594,13,5,223,0), (32662,4,5,191,0), (32690,8,1,859,311), (32730,2,1,263,647), (32797,5,3,163,199), (32823,7,5,167,0), (32885,21,1,127,1171), (32958,1,1,719,491), (33320,11,5,43,0), (33333,9,2,863,131), (33338,1,4,587,283), (33368,3,2,227,271)],
   [(33633,3,3,179,167), (34028,4,4,163,271), (34046,9,5,167,0), (34137,3,5,907,0), (34159,7,5,167,0), (34160,4,5,1103,0), (34306,4,3,367,751), (34449,5,1,811,151), (34563,1,3,163,359), (34641,2,5,163,0), (34757,1,5,107,0), (34795,2,1,151,523), (34846,3,2,691,227), (34972,6,5,719,0), (35174,2,5,547,0), (35325,7,4,1063,1031), (35510,12,2,467,359), (35520,8,3,1039,479), (35569,2,5,739,0), (35705,4,3,491,271), (35756,5,1,191,107), (35829,3,2,439,283), (35998,23,2,199,307), (36012,3,1,127,131), (36093,10,3,43,239)],
   [(36170,11,5,1087,0), (36254,5,1,179,251), (36362,1,5,107,0), (36403,2,2,439,463), (36406,6,5,787,0), (36522,2,4,823,0), (36576,1,4,107,0), (36619,2,1,127,331), (36722,1,4,211,0), (36801,1,4,1063,0), (36817,1,2,179,107), (36883,2,4,131,0), (36911,5,4,491,0), (37001,2,2,467,131), (37051,15,2,103,239), (37067,2,4,691,0), (37108,4,4,167,0), (37291,12,1,47,1163), (37400,1,1,367,1123), (37402,5,4,491,0), (37662,1,4,383,0), (37816,3,2,643,191), (38045,1,4,167,0), (38115,9,2,743,311), (38117,2,3,151,739)],
   [(38176,2,4,271,0), (38313,1,3,127,463), (38389,3,2,263,191), (38391,2,3,311,587), (38681,4,4,131,0), (38728,1,3,491,131), (38814,1,3,227,151), (38828,2,1,211,151), (38897,1,4,263,0), (38948,1,4,127,0), (39135,5,4,151,0), (39173,8,3,367,211), (39186,5,4,199,0), (39194,1,2,383,823), (39354,8,2,271,443), (39397,9,4,47,0), (39539,2,4,191,0), (39670,3,1,239,367), (39733,4,1,163,827), (40301,1,4,251,0), (40448,4,2,167,1171), (40822,11,4,139,0), (40872,6,1,431,643), (41027,6,4,131,0), (41116,4,4,167,0)],
   [(41172,2,4,659,0), (41375,5,4,199,0), (41417,11,4,491,0), (41473,1,4,983,0), (41490,9,4,79,0), (41573,6,3,139,191), (41875,1,1,383,199), (42030,16,4,439,0), (42054,2,4,607,0), (42170,8,4,67,0), (42235,3,4,127,0), (42243,2,4,1051,0), (42631,1,4,127,0), (42785,4,3,191,239), (42936,1,1,563,347), (43087,10,3,127,587), (43164,16,2,139,191), (43208,2,4,307,0), (43296,1,1,811,139), (43316,1,4,151,0), (43317,1,4,107,0), (43730,1,4,223,0), (43945,12,4,43,0), (44204,4,4,283,0), (44242,1,4,1063,0)],
   [(44324,8,1,223,347), (44368,6,4,607,0), (44419,4,4,467,0), (44670,12,2,47,443), (44746,2,2,331,487), (44829,12,4,443,0), (45026,5,1,127,463), (45069,19,1,883,547), (45192,6,2,199,727), (45499,9,4,151,0), (45515,1,2,467,227), (45623,4,1,859,151), (45666,7,4,983,0), (45684,3,4,971,0), (45899,10,4,647,0), (46103,6,4,163,0), (46182,16,4,587,0), (46293,4,4,167,0), (46397,7,1,839,607), (46553,3,2,127,743), (46634,1,4,107,0), (46660,4,4,179,0), (46718,0,0,0,0), (47032,7,4,139,0), (47059,6,2,1063,467)],
   [(47123,3,1,307,487), (47258,6,4,383,0), (47292,9,1,107,167), (47310,1,4,239,0), (47361,11,4,359,0), (47376,4,4,179,0), (47378,1,2,179,419), (47528,8,4,499,0), (47940,6,1,311,1051), (48100,10,1,263,211), (48108,25,1,139,1171), (48203,2,4,271,0), (48219,1,4,127,0), (48504,9,4,419,0), (48522,3,1,163,211), (48676,2,3,107,0), (48833,6,1,191,563), (48871,2,2,739,503), (48912,6,3,727,0), (49078,15,3,179,0), (49170,13,2,571,139), (49340,19,3,463,0), (49385,3,3,179,0), (49601,3,2,127,227), (49773,15,1,383,107)],
   [(49903,10,3,107,0), (49904,14,3,151,0), (50502,2,3,167,0), (50740,13,3,467,0), (50776,3,3,787,0), (51100,9,3,47,0), (51132,17,3,499,0), (51213,8,3,47,0), (51332,12,3,163,0), (51352,1,3,163,0), (51380,1,3,647,0), (51557,3,3,211,0), (51590,10,3,431,0), (51867,9,3,479,0), (51970,2,3,223,0), (51978,7,3,563,0), (51982,3,3,227,0), (52073,1,3,167,0), (52107,9,1,107,491), (52252,1,3,199,0), (52356,6,3,199,0), (52401,3,2,211,163), (52402,14,1,47,811), (52460,6,3,163,0), (52536,4,3,127,0)],
   [(52632,6,3,811,0), (52650,1,3,199,0), (52690,1,3,379,0), (52761,8,3,263,0), (52804,2,3,359,0), (52914,17,3,47,0), (52991,2,3,199,0), (52997,18,3,479,0), (53044,4,3,127,0), (53078,10,3,43,0), (53611,6,3,479,0), (53811,4,3,139,0), (53817,3,3,139,0), (54079,1,1,311,151), (54214,10,3,571,0), (54455,3,3,983,0), (54805,2,3,647,0), (54892,4,2,163,179), (54921,4,3,151,0), (55053,8,1,139,491), (55102,1,3,307,0), (55143,17,2,43,919), (55281,9,3,1051,0), (55469,5,2,347,743), (55586,5,3,179,0)],
   [(55693,8,2,131,239), (55832,4,1,983,251), (55967,1,3,191,0), (56102,2,3,307,0), (56294,1,1,751,1019), (56308,7,3,211,0), (56382,7,3,331,0), (56415,1,3,167,0), (56566,3,3,523,0), (56631,1,2,239,223), (56760,7,3,607,0), (56768,17,3,47,0), (56873,2,3,967,0), (56984,11,1,439,919), (56996,3,3,367,0), (57003,8,2,131,383), (57121,3,3,503,0), (57217,5,3,311,0), (57338,5,1,139,251), (57510,0,0,0,0), (57590,3,1,1051,643), (57611,1,1,211,239), (57620,1,2,251,283), (57699,2,1,179,127), (57817,5,3,331,0)],
   [(58229,10,3,563,0), (58335,3,1,179,271), (58377,3,2,263,127), (58386,3,3,607,0), (58470,3,3,431,0), (58539,7,3,251,0), (58779,3,3,419,0), (58816,1,3,839,0), (59296,2,1,643,107), (59487,1,3,131,0), (59564,1,3,139,0), (59640,0,0,0,0), (59646,3,2,991,971), (59898,10,3,191,0), (59922,1,2,167,359), (59943,17,3,887,0), (60003,5,1,727,383), (60124,3,3,1031,0), (60144,13,3,263,0), (60558,2,2,163,307), (60830,16,3,163,0), (60912,7,3,379,0), (60931,2,3,191,0), (61017,4,3,479,0), (61043,13,1,443,263)],
   [(61125,7,3,107,0), (61147,31,3,43,0), (61362,11,3,359,0), (61382,16,1,967,127), (61437,1,3,523,0), (61543,1,1,311,107), (61619,4,3,199,0), (61629,2,1,227,151), (61661,9,3,127,0), (61766,7,3,139,0), (61872,5,3,199,0), (61946,2,3,199,0), (62064,4,3,163,0), (62142,3,2,131,491), (62264,10,2,127,191), (62271,5,1,839,127), (62277,2,3,151,0), (62366,9,3,199,0), (62371,9,1,887,619), (62428,2,1,131,227), (62478,11,1,1163,139), (62773,4,3,151,0), (62952,2,3,131,0), (63004,6,3,1063,0), (63055,4,3,463,0)],
   [(63133,4,3,863,0), (63197,1,3,199,0), (63297,6,3,131,0), (63339,2,2,199,479), (63546,14,1,199,463), (63563,2,1,1019,163), (63759,9,3,199,0), (63898,6,3,199,0), (64186,12,3,739,0), (64318,5,1,823,179), (64328,3,3,919,0), (64484,5,2,271,331), (64493,4,1,443,167), (64543,5,1,719,827), (64586,7,3,439,0), (64909,1,3,151,0), (64956,5,3,151,0), (65145,1,3,107,0), (65283,4,3,263,0), (65287,4,3,487,0), (65336,8,3,199,0), (65416,5,1,443,331), (65422,20,3,127,0), (65489,5,2,251,127), (65670,3,3,607,0)],
   [(65919,3,3,467,0), (65949,3,1,379,643), (66023,6,3,191,0), (66082,3,1,739,191), (66207,6,3,859,0), (66241,23,3,83,0), (66442,11,3,131,0), (66542,15,3,523,0), (66665,7,3,911,0), (66674,1,3,163,0), (66720,2,1,787,599), (66795,7,3,199,0), (66832,11,3,239,0), (66844,4,1,283,1171), (66866,2,1,107,823), (67089,2,3,383,0), (67101,3,1,199,223), (67107,11,1,307,107), (67132,13,2,43,331), (67145,1,3,223,0), (67276,15,3,163,0), (67381,3,2,127,1171), (67398,7,3,1087,0), (67400,5,2,179,167), (67682,6,3,1051,0)],
   [(67738,2,3,587,0), (68056,2,2,163,271), (68289,10,3,487,0), (68300,8,3,67,0), (68318,9,3,211,0), (68319,3,3,251,0), (68346,17,3,127,0), (68529,4,3,107,0), (68602,3,3,379,0), (68686,2,3,811,0), (68732,6,2,271,751), (68838,4,2,167,239), (69040,7,3,227,0), (69065,2,3,239,0), (69125,10,3,331,0), (69288,1,3,151,0), (69321,8,3,127,0), (69329,1,1,367,191), (69336,8,1,43,167), (69341,2,3,271,0), (69444,2,3,967,0), (69446,2,1,347,271), (69489,3,2,199,131), (69738,4,2,383,167), (69880,19,2,227,107)],
   [(69918,5,3,127,0), (70249,14,3,523,0), (70253,19,3,107,0), (70304,2,3,199,0), (70305,18,3,379,0), (70384,7,3,139,0), (70409,3,1,619,163), (70424,2,1,311,107), (70450,5,1,163,643), (70455,3,3,307,0), (70685,6,3,379,0), (70735,2,1,311,163), (70791,3,2,587,383), (70839,14,1,263,167), (70892,12,1,163,223), (70900,2,3,211,0), (70907,4,1,131,127), (70967,2,3,271,0), (70992,6,3,223,0), (71146,1,2,131,163), (71223,3,3,179,0), (71423,8,2,47,1063), (71552,13,3,67,0), (71613,2,3,907,0), (71658,8,1,43,283)],
   [(71700,4,3,223,0), (71861,8,3,127,0), (71947,7,2,307,211), (72098,3,3,131,0), (72173,20,3,59,0), (72207,0,0,0,0), (72352,1,1,139,263), (72360,3,3,131,0), (72455,2,3,139,0), (72579,3,2,167,443), (72583,1,3,743,0), (72662,8,2,167,107), (72784,7,3,347,0), (72799,2,3,211,0), (73038,4,2,223,0), (73230,9,2,683,0), (73573,12,2,151,0), (73619,1,2,127,0), (73694,1,2,431,0), (73753,2,1,151,887), (73801,3,1,131,367), (73960,6,2,139,0), (74002,1,1,467,131), (74021,2,2,263,0), (74104,10,1,211,191)],
   [(74148,6,2,107,0), (74282,1,2,1039,0), (74317,1,2,239,0), (74364,2,1,503,311), (74399,6,2,967,0), (74605,1,2,311,0), (74626,3,1,331,971), (74933,6,2,139,0), (75050,4,1,607,131), (75225,13,1,659,127), (75420,2,2,179,0), (75513,1,2,823,0), (75521,4,1,239,151), (75662,9,2,463,0), (75930,2,2,139,0), (75943,1,2,251,0), (76031,4,2,127,0), (76042,1,2,227,0), (76102,6,2,211,0), (76177,11,2,1039,0), (76232,3,2,163,0), (76514,4,2,151,0), (76573,5,2,643,0), (76676,14,2,487,0), (76685,13,2,199,0)],
   [(76704,6,2,251,0), (76763,10,1,139,271), (76789,1,2,167,0), (76868,3,2,223,0), (76943,1,2,163,0)]].flatten),
  (50747, [(16309,2,2,587,199), (29206,2,6,503,0), (41386,4,1,127,647), (64279,2,3,467,0)]),
  (51367, [(11186,3,2,199,487), (19185,1,8,239,0), (34557,1,5,151,0), (40918,3,4,487,0), (45666,1,4,479,0), (47451,4,1,127,263), (54079,1,3,239,0), (54099,5,3,163,0), (54868,1,1,751,227)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part162_ok : Checked (Cleared 24 31 checks part162) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part168 : List Entry := [
  (51553, [(3741,25,4,331,163), (11363,3,5,383,131), (13630,10,12,163,0), (26676,6,6,331,0), (28291,4,6,223,0), (33755,7,5,863,0), (36352,11,5,1123,0), (51275,5,3,811,0), (63604,2,3,107,0)]),
  (51677, [(13531,2,1,223,179), (16953,8,3,151,439), (29885,1,2,619,151), (34787,4,3,1151,131), (49434,2,4,223,0), (51052,3,3,431,0), (54762,7,3,619,0), (55083,2,3,167,0), (63717,1,3,919,0)]),
  (51739, [(21887,2,1,127,191), (42287,4,4,911,0), (49898,12,4,179,0)]),
  (52483, [(22447,6,3,1103,971), (31983,9,1,311,107), (36032,10,2,443,359), (51782,2,4,127,0), (54956,2,3,503,0), (58331,5,3,443,0), (61773,1,3,691,0)]),
  (52607, [(1923,1,1,491,223), (3398,7,10,1103,463), (25882,2,6,107,751), (41312,10,4,787,0), (49919,1,1,347,547), (56257,5,3,199,0), (60206,13,3,971,0), (61325,2,3,503,0), (63732,2,1,227,1031)]),
  (52669, [(9260,12,1,163,131), (36857,1,5,179,0), (40115,13,1,127,211), (45671,1,2,199,587), (67714,5,3,283,0), (73704,2,3,107,0), (75195,3,3,127,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part168_ok : Checked (Cleared 24 31 checks part168) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part174 : List Entry := [
  (52979, [(3283,1,4,487,107), (9883,5,2,179,107), (14451,2,6,631,199), (18725,3,1,151,1051), (18795,4,4,1163,239), (25753,15,1,571,271), (32339,5,1,223,167), (33411,1,1,659,131), (41179,25,4,83,0), (47694,2,4,463,0), (57829,10,3,191,0), (62671,2,3,139,0), (67592,5,3,199,0)]),
  (53351, [(1764,4,12,331,43), (19927,10,4,739,1187), (32916,2,5,239,0), (35819,6,3,683,311), (38853,1,5,131,0), (39087,2,3,487,691), (62068,1,3,431,0), (62677,8,1,227,599)]),
  (53413, [(3305,8,1,199,239), (13936,10,7,839,211), (35311,8,5,643,0), (38551,1,1,223,179), (44635,11,3,487,131), (55943,6,1,251,359), (74390,1,2,523,107)]),
  (53723, [(825,6,2,443,467), (6609,7,6,139,683), (38913,6,5,1051,0), (40334,2,1,439,139), (42812,1,4,787,0), (64242,3,1,1087,139)]),
  (53971, [(9937,1,7,311,547), (20827,1,1,467,331), (35935,1,5,139,0), (36083,1,5,239,0), (38328,5,2,719,439), (49160,4,3,227,167), (49871,3,4,167,0), (68966,8,2,223,163)]),
  (54157, [(515,1,7,379,839), (30195,17,5,43,467), (45594,1,2,107,139), (47123,2,2,811,139), (61464,4,2,163,499)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part174_ok : Checked (Cleared 24 31 checks part174) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part180 : List Entry := [
  (54343, [(4730,3,4,379,107), (6798,6,9,619,347), (21239,13,1,43,811), (28093,1,4,443,787), (28136,1,6,307,0), (40764,3,5,271,0), (41182,2,5,463,0)]),
  (54529, [(4386,1,10,151,59), (8053,1,1,163,479), (16513,2,6,563,307), (29369,3,3,1039,167), (29971,4,6,107,0), (37316,9,5,383,0), (51170,5,3,727,379), (59066,1,3,1103,0), (60268,7,3,463,0), (63499,2,3,151,0), (65105,1,3,863,0)]),
  (55087, [(4429,8,4,223,499), (15538,6,5,191,179), (31229,8,3,127,139), (50525,10,4,347,0), (57706,10,3,47,0), (63314,2,3,139,0)]),
  (55273, [(6121,5,5,107,487), (6298,15,4,631,719), (6323,7,11,263,503), (22553,3,1,139,599), (35473,6,2,919,619), (46981,6,1,283,443), (54873,2,4,359,0), (70500,2,3,179,0)]),
  (55397, [(26918,7,1,127,179), (32122,1,6,563,0), (34555,8,2,47,571), (36119,3,3,251,439), (41923,1,2,131,107), (45876,4,1,691,379), (50931,5,4,1091,0), (52867,6,4,419,0)]),
  (55459, [(53487,6,4,571,0), (56644,5,1,223,251), (57620,6,4,431,0), (60632,14,1,643,1039), (62480,1,3,191,0), (69470,4,3,179,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part180_ok : Checked (Cleared 24 31 checks part180) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part186 : List Entry := [
  (55831, [(5760,2,15,863,83), (15781,1,1,467,307), (24568,9,1,199,463), (63124,2,3,163,0)]),
  (56141, [(5823,8,6,79,211), (40693,3,5,199,0), (49716,8,4,1171,0), (49889,5,4,131,0), (54447,1,1,659,107), (60428,9,3,139,0), (61018,6,3,503,0)]),
  (56327, [
   [(297,1,2,211,131), (408,16,3,107,499), (481,4,2,347,107), (497,1,19,271,1087), (498,9,6,43,191), (658,5,3,223,127), (767,5,4,151,167), (825,7,5,1087,503), (855,4,1,503,107), (926,2,3,271,487), (1003,1,8,659,107), (1029,2,4,547,163), (1152,1,1,227,571), (1352,1,3,211,239), (1353,7,3,563,367), (1425,3,1,431,283), (1562,2,2,191,463), (1606,1,1,107,727), (1652,1,8,179,83), (1772,12,4,367,211), (1800,11,3,283,211), (2342,8,9,499,107), (2351,10,1,131,863), (2359,3,3,523,251), (2502,4,10,419,383)],
   [(2802,8,1,179,971), (2867,3,5,311,367), (2979,1,5,127,211), (3017,6,6,283,643), (3204,2,4,127,859), (3275,6,7,1163,307), (3412,4,1,379,547), (3417,6,10,971,239), (3431,2,1,1087,443), (3492,3,4,479,367), (3604,3,3,439,131), (3747,2,3,419,431), (3807,2,8,139,167), (3831,1,2,239,859), (3948,4,3,359,863), (4207,5,9,251,683), (4244,4,3,239,107), (4343,3,5,823,139), (4379,1,4,883,719), (4530,3,5,107,283), (4543,1,2,443,127), (4610,5,3,643,227), (4816,1,2,107,283), (5077,11,1,139,823), (5087,5,4,887,223)],
   [(5191,2,8,191,43), (5240,4,8,1171,491), (5397,7,3,367,607), (5546,3,2,167,199), (5754,7,9,131,619), (5969,9,6,739,503), (6044,7,1,1019,191), (6284,1,1,167,751), (6336,2,10,1163,151), (6384,1,3,907,107), (6403,2,1,487,179), (6695,4,1,1123,727), (6901,14,2,311,107), (7012,8,4,379,971), (7077,1,1,523,251), (7228,4,3,947,151), (7246,6,4,139,683), (7718,5,2,163,127), (7860,9,1,283,223), (7897,2,3,647,127), (7966,6,10,263,227), (8026,1,2,107,131), (8037,5,4,167,523), (8084,3,3,223,379), (8271,7,1,479,787)],
   [(8389,1,14,307,131), (8414,12,11,311,59), (8507,2,2,107,463), (8521,2,1,227,859), (8522,7,3,499,239), (8909,5,1,223,179), (8940,3,5,491,523), (9150,4,2,431,751), (9156,4,1,347,1123), (9258,5,10,191,167), (9571,9,14,43,719), (9646,8,3,1171,607), (9784,2,5,139,479), (9789,15,7,739,487), (10238,1,2,751,151), (10372,3,2,227,659), (10434,4,3,151,239), (10598,3,2,239,1171), (10750,4,1,487,167), (10801,1,2,811,599), (10886,6,1,419,211), (11055,1,9,331,811), (11081,5,2,227,263), (11219,6,9,199,191), (11288,7,1,251,163)],
   [(11294,1,3,167,823), (11395,1,2,199,107), (11444,16,6,43,163), (11445,4,2,131,251), (11506,1,3,139,211), (11635,3,8,479,131), (11828,10,1,263,1171), (11949,3,5,151,179), (12032,1,11,983,431), (12277,4,10,839,1019), (12342,3,3,383,127), (12483,1,1,191,719), (12596,10,3,239,127), (12651,2,4,251,227), (12753,4,14,223,419), (13085,3,10,199,67), (13129,4,6,1087,223), (13145,6,2,503,191), (13280,1,2,383,859), (13338,11,4,523,223), (13481,5,1,239,107), (13536,2,3,107,547), (13659,3,2,223,131), (13699,2,1,571,499), (13982,1,2,199,523)],
   [(14113,2,13,131,0), (14194,2,13,683,0), (14262,18,1,907,211), (14468,9,3,139,383), (14555,4,4,271,431), (14693,2,5,263,523), (14702,2,1,239,367), (14745,5,11,211,251), (14749,5,9,251,439), (14772,1,2,227,163), (14853,13,9,1039,43), (14985,4,2,251,659), (15330,6,5,263,127), (15352,9,12,47,0), (15394,5,3,227,131), (15481,1,2,431,643), (15758,10,5,163,311), (15781,1,2,131,743), (16082,5,10,479,107), (16144,7,12,151,0), (16207,4,11,127,331), (16226,2,12,443,0), (16356,2,6,491,607), (16669,0,0,0,0), (16693,1,1,107,499)],
   [(16755,1,10,211,151), (16764,3,11,863,0), (16982,6,1,179,827), (17041,8,3,139,127), (17240,1,1,991,919), (17369,7,6,491,251), (17376,3,10,127,359), (17407,5,4,179,283), (17691,1,1,571,263), (17859,4,1,443,179), (17954,15,1,467,263), (18082,4,1,1051,107), (18504,3,5,1051,1187), (18554,3,4,487,131), (18597,5,1,199,227), (18670,11,2,859,359), (18675,2,6,251,887), (19002,8,9,991,1091), (19138,16,3,131,227), (19350,3,5,311,1123), (19719,4,3,983,283), (19795,15,1,43,263), (19823,3,1,179,487), (19913,2,2,619,839), (19989,1,4,907,139)],
   [(20001,1,5,751,443), (20038,7,4,127,191), (20360,3,9,179,0), (20419,1,6,311,107), (20425,2,4,907,911), (20432,2,2,251,223), (20481,13,2,131,251), (20510,2,9,167,0), (20760,5,4,547,631), (20868,2,9,151,0), (20891,4,9,263,0), (21026,2,6,107,439), (21113,9,3,163,1103), (21357,4,2,419,311), (21442,2,4,787,439), (21500,2,3,487,683), (21539,4,8,359,239), (21678,7,4,1103,199), (21703,1,2,347,571), (21772,3,1,419,167), (21874,5,3,751,1039), (21994,5,3,131,127), (22015,9,4,191,107), (22053,10,7,127,223), (22231,6,2,191,419)],
   [(22282,4,9,211,0), (22504,12,1,151,691), (22647,4,8,239,0), (22654,11,6,251,191), (22733,3,1,827,131), (23182,1,2,139,863), (23395,5,3,331,643), (23432,1,1,307,107), (23453,4,8,587,0), (23482,24,8,43,0), (23718,1,3,211,107), (23847,15,2,47,127), (23895,5,4,811,419), (23942,3,5,211,139), (24041,4,8,179,0), (24050,2,8,283,0), (24143,9,1,1187,727), (24179,4,1,919,211), (24401,7,2,179,131), (24557,2,8,107,0), (24746,3,8,599,0), (24983,5,8,311,0), (25121,4,8,991,0), (25163,2,4,163,479), (25221,4,1,947,199)],
   [(25262,9,3,191,139), (25320,7,4,1031,463), (25324,3,2,467,439), (25370,8,3,967,439), (25401,7,3,907,139), (25723,1,1,199,127), (25757,21,2,491,347), (25906,5,6,167,131), (26049,10,4,887,223), (26076,5,7,379,0), (26132,5,6,487,283), (26296,2,5,131,271), (26406,9,2,359,239), (26479,4,7,271,0), (26696,12,2,127,107), (26732,12,6,151,107), (26761,11,1,139,239), (26893,3,7,107,0), (27136,1,1,367,139), (27199,18,7,167,0), (27269,3,7,1123,0), (27283,4,1,359,167), (27308,4,7,487,0), (27379,4,6,839,883), (27387,3,2,823,211)],
   [(27542,1,3,151,211), (27667,10,7,907,0), (27793,9,4,463,107), (27846,8,7,47,0), (27941,10,3,151,163), (27997,1,7,523,0), (28036,3,7,191,0), (28059,9,5,431,179), (28144,1,1,179,307), (28279,19,4,311,223), (28294,2,7,307,0), (28333,4,2,467,1151), (28445,9,3,151,227), (28454,12,7,571,0), (28463,1,2,107,823), (28982,2,2,367,647), (29025,2,1,311,127), (29166,8,2,43,827), (29533,1,1,107,127), (29535,9,4,967,911), (29563,4,1,379,487), (29817,2,3,619,107), (29845,11,4,647,727), (29891,12,7,47,0), (29959,2,1,443,107)],
   [(29962,12,2,503,179), (29975,4,5,571,683), (30269,2,6,311,0), (30292,1,6,179,0), (30456,3,1,131,167), (30472,2,1,251,139), (30587,3,1,131,599), (30616,3,6,139,0), (30660,3,4,263,167), (30668,4,1,151,271), (30681,1,6,211,0), (30730,9,6,163,0), (30917,5,3,823,883), (30983,21,3,43,131), (31033,3,1,139,683), (31085,1,6,503,0), (31222,7,6,199,0), (31226,4,6,131,0), (31301,8,6,443,0), (31421,3,6,271,0), (31498,2,1,347,223), (31522,1,1,139,1163), (31528,3,3,499,167), (31678,3,5,911,347), (32035,4,6,443,0)],
   [(32106,6,4,271,487), (32109,5,5,947,131), (32118,1,3,1019,619), (32164,3,5,227,107), (32367,2,2,167,107), (32652,2,6,367,0), (32712,1,3,491,607), (32773,1,6,139,0), (32946,2,6,1031,0), (32994,4,3,439,163), (33103,2,6,263,0), (33209,10,3,47,311), (33242,11,4,1187,563), (33276,27,1,43,107), (33286,4,2,431,607), (33324,4,2,911,1103), (33454,8,6,151,0), (33567,8,1,127,587), (33689,8,6,599,0), (33698,11,3,167,179), (33711,11,3,139,439), (34185,1,1,491,251), (34208,7,6,547,0), (34249,12,6,107,0), (34250,1,6,571,0)],
   [(34420,8,4,71,739), (34443,4,1,151,563), (34602,0,0,0,0), (34864,5,1,659,179), (34953,7,3,587,107), (35038,1,4,131,271), (35131,1,1,811,683), (35518,11,6,139,0), (35536,7,2,491,131), (35553,1,6,139,0), (35565,3,6,131,0), (35605,6,2,439,443), (35646,4,4,163,467), (35690,1,2,719,179), (35758,2,3,163,191), (35871,7,6,467,0), (35876,7,5,691,419), (36077,6,5,107,151), (36134,10,1,107,167), (36349,8,5,467,0), (36369,6,5,239,0), (36378,1,5,179,0), (36529,3,5,439,0), (36693,5,2,463,823), (36716,10,1,271,163)],
   [(36745,9,5,131,0), (36787,4,1,163,971), (36826,6,3,107,211), (36887,1,5,1123,0), (36977,6,1,283,631), (37005,6,1,151,139), (37063,1,2,283,739), (37247,1,5,307,0), (37252,4,3,131,311), (37289,4,2,127,107), (37446,0,0,0,0), (37585,3,2,163,199), (37622,1,2,491,587), (37788,6,1,1031,127), (37994,2,1,223,239), (38054,3,5,131,0), (38126,2,5,431,0), (38234,2,5,191,0), (38266,2,5,1051,0), (38532,3,5,419,0), (38615,4,4,311,139), (38696,1,2,499,263), (38858,3,5,223,0), (38892,8,2,907,619), (39024,5,5,131,0)],
   [(39105,0,0,0,0), (39166,2,5,227,0), (39188,8,3,227,163), (39357,6,5,179,0), (39387,2,2,467,223), (39733,1,4,647,251), (39754,1,5,131,0), (40115,3,5,167,0), (40213,8,5,179,0), (40578,6,4,263,179), (40607,2,1,107,643), (40669,2,2,127,967), (40757,3,1,331,347), (40921,4,2,227,443), (41065,11,5,67,0), (41422,8,3,503,223), (41558,1,2,227,1063), (41711,3,5,547,0), (41821,2,3,211,307), (41945,1,5,107,0), (42272,5,5,167,0), (42332,8,1,107,751), (42334,16,1,83,191), (42337,4,5,431,0), (42648,11,1,439,223)],
   [(42739,0,0,0,0), (42746,6,1,619,439), (42856,17,1,131,503), (43052,6,5,331,0), (43367,2,3,151,211), (43537,1,5,383,0), (43728,3,1,479,199), (43955,5,1,431,131), (43988,3,5,179,0), (44431,3,4,163,227), (44490,4,4,167,307), (44634,6,5,307,0), (44815,12,5,227,0), (45089,6,1,659,151), (45094,6,4,1019,823), (45150,1,2,467,727), (45223,4,1,1019,523), (45279,6,1,107,211), (45294,2,4,239,0), (45336,2,1,547,307), (45525,6,1,167,887), (45568,7,2,719,283), (45576,2,3,179,659), (45648,9,4,43,0), (45852,10,4,47,0)],
   [(46024,13,4,43,0), (46083,15,2,223,251), (46186,5,2,163,227), (46563,3,4,191,0), (46577,1,2,163,347), (46661,4,4,167,0), (46812,1,2,139,107), (46893,4,3,107,311), (46969,3,2,863,223), (46974,1,1,107,1063), (47315,8,1,131,239), (47423,6,3,127,743), (47432,7,2,251,211), (47441,7,4,727,0), (47485,1,1,467,307), (47490,4,1,179,167), (47624,10,4,503,0), (47637,0,0,0,0), (47641,1,3,251,139), (47722,6,4,1151,0), (47765,5,4,107,0), (47808,10,4,131,0), (47838,1,1,479,523), (47979,2,4,463,0), (48203,2,2,1123,107)],
   [(48293,2,4,251,0), (48389,9,1,67,503), (48470,2,1,431,107), (48526,5,4,307,0), (48598,8,4,419,0), (48612,7,2,167,127), (48662,1,4,131,0), (48673,10,4,463,0), (48711,3,4,491,0), (48739,2,2,107,127), (48861,6,1,311,727), (48913,1,3,307,179), (49106,17,4,47,0), (49129,6,2,1031,167), (49149,3,1,107,383), (49247,4,2,107,127), (49371,11,4,191,0), (49408,4,4,347,0), (49430,2,1,883,163), (49454,0,0,0,0), (49492,3,4,499,0), (49523,1,4,367,0), (49656,10,4,311,0), (49880,6,4,107,0), (50037,6,1,683,1039)],
   [(50120,1,4,223,0), (50374,1,1,587,131), (50420,5,2,431,491), (50502,4,3,167,131), (50516,2,4,227,0), (50525,7,1,199,151), (50690,5,4,359,0), (50712,1,4,479,0), (50869,4,1,271,127), (50881,6,4,191,0), (50882,10,3,127,179), (51123,3,1,223,127), (51183,2,1,563,139), (51306,1,2,911,107), (52029,4,2,107,463), (52110,1,4,107,0), (52114,5,4,419,0), (52131,6,4,383,0), (52189,2,4,587,0), (52292,4,3,367,907), (52345,1,3,283,571), (52397,1,1,743,307), (52632,4,4,487,0), (52851,0,0,0,0), (52912,1,4,251,0)],
   [(53205,6,4,419,0), (53277,8,4,307,0), (53327,1,4,859,0), (53758,4,4,131,0), (53760,1,4,283,0), (53806,2,4,131,0), (53922,4,1,151,503), (54262,12,1,163,619), (54409,9,2,47,107), (54528,3,2,439,599), (54739,7,2,379,263), (54888,1,3,691,239), (54933,7,1,631,127), (54975,10,4,179,0), (55069,4,3,127,107), (55224,3,2,479,563), (55337,6,3,107,1151), (55347,8,2,967,643), (55424,1,4,467,0), (55612,3,4,631,0), (55648,6,4,211,0), (55721,2,4,263,0), (55731,3,4,191,0), (55931,1,4,443,0), (55943,2,3,607,283)],
   [(55957,4,2,443,1151), (56038,6,4,163,0), (56063,12,4,431,0), (56316,2,4,179,0), (56372,9,1,443,347), (56767,1,4,199,0), (56846,1,1,163,379), (56932,12,2,71,439), (57012,22,4,563,0), (57146,2,4,523,0), (57433,0,0,0,0), (57448,1,1,227,131), (57491,3,4,211,0), (57604,18,1,743,379), (57613,9,4,251,0), (57705,9,4,131,0), (57903,9,4,43,0), (57941,1,4,191,0), (58007,2,4,227,0), (58030,3,1,107,251), (58092,1,3,1091,307), (58185,3,4,1187,0), (58207,5,1,139,107), (58304,1,4,631,0), (58458,3,4,107,0)],
   [(58487,1,3,131,191), (58643,2,4,179,0), (58930,2,4,199,0), (59205,3,1,659,211), (59282,2,1,599,131), (59290,1,3,179,499), (59370,6,3,307,1171), (59383,2,4,1187,0), (59441,15,4,43,0), (59690,10,2,431,727), (59844,1,2,463,1031), (59856,1,4,151,0), (59933,3,3,191,419), (60285,5,3,863,0), (60653,3,3,283,0), (60771,1,3,479,0), (60781,7,3,331,0), (60841,19,3,43,0), (60951,2,2,647,1171), (60975,6,3,563,0), (61183,5,1,199,643), (61250,1,3,479,0), (61254,6,3,163,0), (61348,7,3,191,0), (61382,4,3,643,0)],
   [(61477,3,3,151,0), (61490,3,2,751,499), (61541,0,0,0,0), (61583,1,3,827,0), (61665,5,3,347,0), (61788,4,1,991,383), (61820,16,2,691,127), (61920,6,3,151,0), (61966,11,3,263,0), (62158,2,3,379,0), (62430,3,1,439,179), (62479,5,1,167,419), (62745,1,3,967,0), (63152,3,3,251,0), (63253,3,3,419,0), (63261,6,3,419,0), (63412,7,3,499,0), (63436,2,3,659,0), (63662,3,1,167,151), (63686,13,3,1039,0), (63768,3,2,887,691), (63895,3,3,239,0), (63990,0,0,0,0), (64155,2,1,131,419), (64157,4,1,563,839)],
   [(64163,3,3,167,0), (64179,4,3,907,0), (64766,4,3,191,0), (65165,3,2,167,1151), (65698,1,3,467,0), (65864,3,3,727,0), (65873,8,3,71,0), (65959,3,3,499,0), (66011,4,2,823,127), (66062,5,1,107,251), (66199,9,3,719,0), (66328,5,3,683,0), (66395,6,3,443,0), (66435,2,1,167,239), (66521,7,3,859,0), (66727,1,3,191,0), (66895,3,3,139,0), (67023,1,3,739,0), (67037,2,2,131,199), (67152,17,1,107,239), (67210,4,1,151,199), (67265,10,1,127,631), (67566,1,3,467,0), (67567,8,3,199,0), (67841,12,3,139,0)],
   [(67897,2,3,307,0), (67934,4,3,227,0), (68018,11,3,647,0), (68075,3,3,347,0), (68090,12,1,359,499), (68409,1,3,1039,0), (68499,5,1,131,619), (68503,4,3,223,0), (68511,1,3,127,0), (68671,7,3,359,0), (68737,5,3,107,0), (68772,1,3,991,0), (68822,16,3,151,0), (68865,4,3,883,0), (68886,2,2,151,227), (68925,1,1,431,491), (69071,1,3,163,0), (69101,3,1,131,571), (69151,7,3,179,0), (69359,2,3,379,0), (69484,6,3,379,0), (69543,4,3,331,0), (69809,4,1,263,139), (69906,7,2,491,283), (69961,4,1,419,587)],
   [(70038,2,3,227,0), (70090,1,3,691,0), (70105,6,3,1039,0), (70123,6,3,199,0), (70125,3,3,631,0), (70139,2,3,107,0), (70218,1,3,431,0), (70228,2,3,571,0), (70348,3,3,163,0), (70477,2,1,163,283), (70620,10,1,307,163), (70814,5,1,443,571), (70884,12,3,239,0), (70915,11,3,823,0), (70979,11,3,619,0), (71142,5,3,191,0), (71360,2,3,131,0), (71365,1,3,571,0), (71465,4,1,271,131), (71639,2,3,139,0), (71873,13,3,227,0), (71896,3,1,151,523), (71946,1,3,239,0), (71976,1,3,227,0), (72098,4,3,131,0)],
   [(72411,5,3,839,0), (72512,2,1,571,191), (72596,2,3,163,0), (72756,3,3,359,0), (72771,13,3,59,0), (72878,1,2,1019,887), (73014,3,3,167,0), (73053,7,3,283,0), (73054,2,2,127,151), (73109,1,3,1031,0), (73158,4,3,1171,0), (73215,4,1,107,271), (73437,2,3,967,0), (73523,3,3,179,0), (73663,17,3,167,0), (73675,7,2,151,263), (73714,2,3,1171,0), (73742,5,3,1051,0), (73775,3,3,311,0), (74132,5,3,131,0), (74231,4,1,431,191), (74318,3,3,263,0), (74340,4,3,179,0), (74433,16,3,179,0), (74576,0,0,0,0)],
   [(74777,13,3,59,0), (74892,0,0,0,0), (75070,2,1,487,607), (75122,5,3,463,0), (75388,2,3,359,0), (75465,6,3,283,0), (75471,3,2,107,311), (75473,1,3,199,0), (75638,7,3,151,0), (75681,1,3,811,0), (75941,3,3,607,0), (76174,3,2,331,1171), (76638,8,3,43,0), (76683,1,3,283,0), (76813,10,2,179,139)]].flatten),
  (56513, [(8375,7,1,607,619), (31520,4,5,839,547), (47522,9,4,223,0), (76470,2,3,379,0)]),
  (56699, [(3053,4,7,263,751), (5086,1,3,127,479), (9037,4,10,191,43), (10338,2,16,107,239), (10536,1,1,1123,239), (12126,2,4,743,347), (17200,3,5,463,619), (19528,8,9,479,419), (19568,1,6,311,499), (20590,20,4,307,359), (21205,2,9,163,0), (32187,2,3,743,419), (33002,1,1,467,239), (34585,7,6,787,0), (42275,3,1,251,643), (50055,6,2,283,131), (52779,16,4,71,0), (53229,1,4,743,0), (54531,3,4,131,0), (59448,1,3,131,107), (59762,10,1,107,131), (70070,18,3,787,0), (74574,3,1,131,971), (75662,1,1,163,199), (76258,1,3,191,0), (76947,12,1,151,647)]),
  (56761, [(6815,1,1,331,251), (15559,18,2,59,179), (16785,1,2,139,919), (17071,4,5,599,179), (63371,1,3,163,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part186_ok : Checked (Cleared 24 31 checks part186) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part192 : List Entry := [
  (57257, [(8094,1,3,331,739), (8233,1,4,223,647), (11416,7,10,127,167), (13767,5,8,199,239), (13920,3,1,139,1031), (22231,3,2,383,491), (28029,1,6,487,199), (34004,2,6,587,0), (43463,1,5,127,0), (60254,1,3,683,887), (65940,2,1,227,379)]),
  (57319, [
   [(235,10,6,547,1031), (1303,3,1,331,139), (3987,3,3,463,179), (6838,1,4,1031,307), (6994,14,10,107,587), (8170,0,0,0,0), (9110,8,2,383,607), (11964,5,3,151,383), (12380,2,8,311,59), (17604,2,11,167,0), (18927,4,2,563,127), (26240,3,1,631,359), (27753,4,7,179,0), (27939,1,7,1151,0), (29827,12,1,163,1187), (30006,1,7,283,0), (32759,2,3,863,151), (33714,6,6,307,0), (35404,7,3,631,619), (36359,1,6,251,0), (37843,7,5,887,0), (41804,5,5,887,0), (43084,17,5,227,0), (44475,1,2,163,823), (46765,23,5,823,0)],
   [(53194,2,4,251,0), (54168,4,4,439,0), (54869,4,4,307,0), (56985,1,4,839,0), (57342,1,3,967,719), (57519,9,1,167,1163), (59894,6,1,383,307), (62209,1,2,199,787), (62275,14,3,239,127), (62435,19,2,179,439), (69625,3,1,107,163), (70570,4,3,331,0), (71709,2,3,523,0), (74472,4,3,179,0), (74628,3,3,271,0)]].flatten),
  (57691, [(3752,9,3,47,691), (31912,8,3,227,971), (33684,2,6,463,0), (36292,4,6,563,0), (73041,1,3,239,0)]),
  (57877, [(23456,1,3,383,251), (60730,7,4,131,0), (75996,4,3,223,0)]),
  (58001, [(1563,1,4,239,379), (28025,1,1,751,227), (28494,2,7,787,0), (29618,1,7,131,0), (40213,8,1,263,499), (61792,4,4,223,0)]),
  (58063, [(8846,3,12,347,163), (10400,5,9,127,43), (13246,9,2,1039,211), (17024,1,1,151,139), (19164,3,11,151,0), (19224,14,6,67,787), (24811,4,2,127,683), (25752,3,6,263,151), (39290,2,4,179,1039), (55136,9,4,619,0), (70646,2,3,131,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part192_ok : Checked (Cleared 24 31 checks part192) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part198 : List Entry := [
  (58187, [(21123,6,1,1103,167), (23284,2,3,131,127), (34890,10,6,139,0), (37607,12,6,1051,0), (57645,1,4,479,0), (64522,2,3,271,0)]),
  (58249, [(4003,1,8,107,347), (8485,2,12,1051,107), (13373,8,4,167,151), (19175,2,5,107,431), (34896,1,2,1163,179), (51546,2,3,251,179), (51990,10,4,47,0), (57513,3,1,683,827), (58064,13,2,599,167), (66506,2,1,311,491), (72455,6,3,479,0)]),
  (58559, [(404,1,2,727,107), (36715,1,5,167,491), (46770,6,5,1163,0), (49106,4,3,643,383), (53756,6,4,467,0), (69274,4,1,163,211)]),
  (58931, [(2088,2,2,199,131), (7016,3,2,107,191), (52137,3,4,199,0), (55561,10,1,883,383), (70900,11,2,787,263)]),
  (59117, [(7907,2,2,1171,787), (10594,6,2,683,163), (13782,4,2,263,139), (16264,2,4,643,191), (23220,3,9,251,0), (24376,3,1,307,439), (30724,9,4,311,199), (37114,1,5,659,607), (47249,1,4,199,823), (69341,2,3,107,0), (72139,8,3,43,0), (76218,9,3,179,0)]),
  (59179, [
   [(146,2,3,167,271), (237,13,5,443,107), (344,7,2,151,431), (553,2,4,139,163), (611,3,2,211,307), (732,1,12,907,523), (830,0,0,0,0), (880,4,2,283,659), (1195,1,10,467,503), (1290,10,5,307,163), (1298,2,5,467,127), (1462,8,1,103,523), (1506,2,1,151,107), (1644,4,13,751,619), (1710,4,3,107,211), (2021,18,4,431,211), (2022,2,7,439,479), (2094,5,14,199,383), (2314,3,3,919,271), (2584,11,7,283,1187), (2726,15,1,467,151), (2746,1,1,191,367), (2803,2,6,347,179), (2836,2,8,239,571), (2840,8,10,127,347)],
   [(2869,6,2,439,227), (3053,7,5,1039,571), (3127,12,3,139,271), (3262,1,2,251,907), (3309,1,5,107,191), (3526,1,3,379,151), (3644,7,1,379,359), (3730,15,15,359,59), (3880,7,2,919,127), (3881,3,2,163,919), (3991,6,5,883,443), (4012,16,3,107,223), (4108,1,5,859,439), (4118,3,2,683,199), (4256,16,1,839,199), (4399,0,0,0,0), (4763,5,4,179,643), (4765,7,12,199,263), (4767,16,9,223,191), (4791,4,4,127,163), (5463,12,11,727,191), (5471,7,4,131,911), (5763,3,1,911,211), (5940,1,5,131,239), (5985,6,4,631,307)],
   [(6296,8,4,43,359), (6424,2,2,419,107), (6441,8,1,131,307), (6458,10,1,1063,823), (6511,4,2,587,367), (6528,5,8,743,107), (6721,1,5,311,347), (6994,1,2,347,271), (7206,5,5,167,431), (7644,6,7,139,107), (7648,3,2,151,139), (7838,5,1,163,199), (7877,8,7,179,659), (7896,4,1,211,311), (7942,3,7,311,367), (7982,3,5,883,131), (8084,12,1,827,211), (8115,1,2,127,163), (8216,3,5,683,151), (8279,5,14,1031,283), (8298,1,9,131,523), (8483,10,5,163,179), (8498,7,5,139,439), (8512,8,15,839,131), (8541,17,3,659,311)],
   [(8637,3,5,463,131), (8686,4,2,139,1031), (8952,3,3,251,787), (9053,10,3,43,1091), (9196,16,17,359,719), (9202,5,15,1187,571), (9258,1,10,127,139), (9268,10,10,43,739), (9515,1,3,107,307), (9677,5,5,1039,211), (9727,2,3,139,523), (9751,1,4,439,443), (9849,2,2,179,127), (9859,1,7,571,167), (10228,4,13,251,419), (10274,1,4,127,107), (10329,7,1,563,787), (10337,5,10,631,107), (10365,2,2,487,379), (10519,3,1,107,919), (10621,2,5,271,307), (10715,5,3,1091,271), (10922,2,1,911,107), (10931,7,6,163,131), (11214,3,12,127,163)],
   [(11233,1,2,479,191), (11300,4,8,727,499), (11524,13,1,47,587), (11545,1,9,251,107), (11755,5,14,1039,191), (11781,9,5,107,131), (11835,1,7,131,1103), (11860,4,4,191,251), (11918,2,3,239,967), (12050,5,3,547,179), (12066,1,1,607,167), (12128,4,6,307,107), (12147,7,1,359,563), (12272,11,3,43,107), (12287,10,10,139,227), (12296,1,2,191,727), (12358,4,11,131,271), (13379,6,2,811,107), (13725,4,1,467,491), (13771,1,3,491,727), (13901,3,3,131,631), (14431,3,6,307,827), (14620,4,7,439,463), (15037,3,1,419,307), (15253,12,1,359,127)],
   [(15394,1,9,151,283), (15445,1,3,199,331), (15695,3,8,179,263), (15729,3,6,251,127), (15954,9,1,107,751), (16018,3,12,167,619), (16074,17,1,163,167), (16280,4,2,719,211), (16324,1,7,167,631), (16363,1,4,107,379), (16733,3,12,251,0), (16876,17,1,151,331), (16987,2,5,131,139), (17146,9,3,151,131), (17173,3,1,223,599), (17254,4,5,439,179), (17354,2,3,463,743), (17370,4,4,271,1051), (17456,2,1,127,751), (17465,12,10,151,887), (17755,6,2,239,499), (17843,2,4,223,431), (17845,0,0,0,0), (17889,1,5,523,359), (17905,2,3,827,251)],
   [(18049,7,1,571,727), (18198,5,1,223,107), (18748,3,5,131,107), (18781,11,1,163,311), (18811,6,2,163,1103), (18892,2,2,587,167), (19006,12,10,227,79), (19124,3,6,151,479), (19145,1,1,107,179), (19270,1,4,827,887), (19413,2,2,419,359), (19430,12,6,163,151), (19581,5,1,419,167), (19600,7,6,971,139), (19997,8,3,1163,227), (20135,1,4,631,751), (20383,4,4,151,443), (20510,3,1,683,223), (20519,2,5,223,239), (20540,2,1,107,439), (20624,2,6,839,251), (20628,5,1,107,919), (20694,3,9,167,367), (20853,1,2,647,139), (20898,3,2,107,127)],
   [(20940,11,6,443,151), (21004,2,1,283,503), (21037,7,9,163,211), (21076,6,10,311,0), (21122,1,3,139,211), (21162,8,10,139,0), (21311,9,10,443,0), (21368,3,3,131,191), (21498,9,3,139,599), (21631,11,10,131,0), (21683,1,6,1123,587), (21807,6,1,367,347), (21877,2,10,163,0), (22081,6,5,131,971), (22146,5,10,443,0), (22189,1,1,151,659), (22222,22,6,1091,859), (22401,1,3,163,151), (22446,1,3,131,367), (22456,13,9,1031,0), (22457,11,7,719,151), (22543,6,9,971,0), (22769,10,1,467,239), (22811,9,3,283,647), (22812,5,9,859,0)],
   [(23047,1,4,283,163), (23424,14,4,179,823), (23640,1,9,359,0), (24006,1,9,167,0), (24091,9,3,587,311), (24253,9,8,839,251), (24414,7,5,659,179), (24484,2,9,191,0), (24485,0,0,0,0), (24498,1,3,127,211), (24613,1,3,263,131), (24648,1,3,683,367), (24717,1,8,359,347), (24768,3,2,1091,151), (24854,3,2,191,467), (24888,5,2,223,227), (24930,3,1,127,347), (25020,13,4,827,211), (25338,6,1,503,1051), (25636,4,7,307,383), (25641,1,1,127,271), (25669,3,2,311,547), (25692,1,8,311,0), (25720,3,2,211,587), (25722,5,4,607,283)],
   [(25927,3,1,107,167), (26066,6,3,883,167), (26127,2,2,443,151), (26132,4,4,443,179), (26153,1,5,359,347), (26188,8,3,991,251), (26392,6,5,107,163), (26875,2,8,947,0), (27003,1,2,191,199), (27100,12,4,359,1171), (27307,0,0,0,0), (27325,3,3,307,443), (27402,7,3,139,167), (27694,2,3,271,251), (27746,1,6,271,479), (27799,4,1,499,331), (27938,3,7,719,239), (27985,2,4,887,223), (28070,6,2,251,647), (28124,2,5,127,751), (28229,1,4,151,127), (28350,1,1,139,719), (28434,4,2,223,1051), (28638,3,4,1103,179), (28651,16,4,139,167)],
   [(28687,9,6,107,487), (28712,3,2,743,239), (28853,6,2,107,263), (29057,3,1,239,139), (29068,2,1,191,379), (29356,6,5,127,151), (29488,4,7,787,0), (29640,2,7,311,0), (29811,1,4,239,1103), (29858,3,1,263,127), (29887,7,3,167,139), (29958,2,1,331,1187), (29971,5,1,607,1087), (30127,1,5,883,127), (30175,1,6,131,463), (30313,2,7,607,0), (30341,1,7,839,0), (30692,2,4,839,383), (30758,18,2,547,571), (30810,4,3,251,503), (30857,1,3,499,151), (31089,3,3,179,491), (31283,2,7,1171,0), (31284,1,5,347,691), (31699,3,7,263,0)],
   [(31707,2,5,463,827), (31726,6,7,787,0), (31990,8,7,1063,0), (32070,2,1,659,227), (32101,2,3,647,691), (32143,5,7,199,0), (32229,15,1,131,307), (32257,8,5,239,547), (32294,8,6,1151,211), (32443,1,1,331,131), (32531,4,2,643,131), (32649,12,6,43,191), (32764,10,1,383,331), (32768,5,5,439,331), (33153,4,2,1063,307), (33154,2,3,491,307), (33276,5,6,743,0), (33398,8,1,1031,311), (33634,3,6,983,0), (33767,1,2,331,307), (33917,4,6,107,0), (33980,16,4,223,191), (34102,1,1,523,719), (34307,8,2,47,719), (34470,3,5,139,419)],
   [(34735,24,1,1091,1039), (34781,17,6,103,0), (34818,4,4,139,683), (34874,1,5,107,307), (34928,5,1,167,547), (35183,1,6,479,0), (35187,10,2,431,151), (35192,0,0,0,0), (35776,2,1,607,367), (35813,4,6,1151,0), (35935,19,4,743,571), (35954,3,1,463,127), (36190,4,3,751,239), (36272,8,3,107,131), (36380,12,3,307,163), (36540,4,5,151,131), (36550,10,1,739,151), (36602,3,1,739,107), (36839,5,3,631,191), (37066,6,6,191,0), (37110,2,3,139,179), (37130,8,1,127,311), (37186,5,6,383,0), (37251,6,6,139,0), (37392,1,5,227,839)],
   [(37619,1,5,227,631), (37871,2,6,199,0), (37942,7,6,383,0), (37960,1,6,127,0), (38098,12,6,751,0), (38350,1,1,503,223), (38417,3,2,431,107), (38549,3,4,983,227), (38614,6,6,379,0), (38827,4,6,127,0), (38885,9,2,271,607), (39030,1,6,179,0), (39044,9,6,127,0), (39130,7,4,163,139), (39131,2,3,499,191), (39396,8,6,211,0), (39442,3,6,719,0), (39585,2,6,347,0), (39646,3,3,211,383), (39653,4,6,727,0), (39788,8,1,139,167), (39855,1,6,523,0), (39955,1,1,719,167), (40211,3,1,571,307), (40226,2,2,167,163)],
   [(40261,2,3,227,167), (40493,3,1,751,971), (40561,9,1,359,107), (40576,3,5,179,0), (40815,1,5,223,0), (40860,1,1,139,563), (40959,10,4,43,131), (41001,7,5,127,0), (41042,11,5,263,0), (41048,1,3,131,179), (41059,3,5,127,0), (41080,1,1,107,151), (41288,12,1,859,127), (41298,2,4,107,659), (41334,0,0,0,0), (41507,10,3,307,311), (41569,3,2,167,587), (41989,4,5,1171,0), (42185,4,5,139,0), (42280,13,1,67,347), (42334,1,1,499,631), (42376,1,2,167,107), (42863,4,5,571,0), (42984,8,4,191,251), (43159,4,5,167,0)],
   [(43174,3,5,859,0), (43260,18,1,683,199), (43625,4,5,227,0), (43715,2,2,419,659), (43740,3,2,167,1031), (43774,9,5,107,0), (43830,1,5,1171,0), (43844,9,2,619,263), (43883,1,2,503,631), (43974,1,5,787,0), (44085,2,2,1051,191), (44161,4,5,127,0), (44212,10,5,151,0), (44255,1,1,883,199), (44339,3,5,139,0), (44462,1,2,359,571), (44755,2,1,139,163), (45120,3,4,163,127), (45417,1,5,1151,0), (45429,1,5,431,0), (45515,2,3,331,251), (45689,10,5,43,0), (45758,3,5,127,0), (45761,8,1,227,151), (45762,4,2,331,131)],
   [(45872,4,3,239,139), (45890,16,5,43,0), (46171,7,2,439,127), (46268,6,2,271,439), (46341,5,1,331,191), (46398,1,2,503,239), (46410,2,3,883,151), (46462,2,5,131,0), (46642,3,5,283,0), (46715,8,2,47,179), (46801,8,3,1031,491), (46844,2,5,227,0), (46870,15,2,251,107), (47320,4,5,643,0), (47612,1,4,127,179), (47636,20,5,107,0), (47736,1,5,239,0), (47816,4,2,467,251), (47884,2,5,491,0), (47900,1,5,367,0), (48007,2,5,239,0), (48171,2,4,223,151), (48295,10,4,179,127), (48348,2,5,751,0), (48354,3,5,131,0)],
   [(48462,2,5,1123,0), (48502,2,5,919,0), (48805,6,5,131,0), (49008,5,4,1087,107), (49043,9,2,79,311), (49069,23,3,47,139), (49179,9,5,463,0), (49277,6,1,743,223), (49341,2,2,211,439), (49652,2,2,431,107), (49706,6,2,331,563), (50154,3,4,607,0), (50343,8,4,223,0), (50363,1,4,211,0), (50441,8,4,503,0), (50461,3,2,631,239), (50534,5,4,347,0), (50681,6,1,107,503), (50724,6,3,227,163), (50740,1,2,719,131), (50832,15,2,167,179), (50870,5,2,163,127), (50896,4,2,311,271), (51153,2,4,463,0), (51154,8,1,1187,107)],
   [(51157,2,4,227,0), (51234,21,4,239,0), (51993,6,4,151,0), (52089,6,4,127,0), (52151,2,4,263,0), (52234,1,4,419,0), (52245,3,4,199,0), (52337,5,1,163,127), (52481,12,4,67,0), (52687,6,1,179,139), (52801,6,2,263,179), (52880,7,4,571,0), (52931,3,4,191,0), (53062,16,1,59,383), (53099,2,1,547,127), (53132,1,4,1187,0), (53146,14,3,43,107), (53204,6,4,163,0), (53414,16,4,47,0), (53487,1,2,1051,367), (53836,12,4,59,0), (54081,4,2,619,163), (54202,7,4,107,0), (54353,6,4,311,0), (54358,4,4,151,0)],
   [(54627,3,2,211,263), (54737,3,4,163,0), (54774,2,4,643,0), (54823,2,4,379,0), (54965,3,3,691,107), (55461,12,3,107,127), (55479,7,1,127,311), (55599,4,4,191,0), (55621,9,3,311,151), (55674,6,4,199,0), (55715,2,3,151,127), (55770,1,1,607,211), (55857,4,4,491,0), (55960,2,3,379,503), (55977,2,1,359,379), (56190,2,1,191,223), (56510,10,4,383,0), (56558,6,4,479,0), (56791,4,4,227,0), (56906,10,4,139,0), (57049,15,1,523,947), (57276,10,2,383,179), (57461,2,3,127,239), (57547,14,2,439,823), (57631,5,2,379,239)],
   [(57723,1,1,379,503), (57857,3,1,499,131), (57997,3,4,163,0), (58044,5,4,571,0), (58255,10,3,151,127), (58372,8,4,199,0), (58469,9,1,283,523), (58945,6,2,307,467), (59095,11,4,191,0), (59190,4,1,151,383), (59285,3,4,547,0), (59437,2,4,191,0), (59460,2,2,571,163), (59641,2,4,151,0), (59793,1,4,827,0), (59848,12,4,107,0), (59856,2,3,163,311), (59881,11,4,227,0), (59899,1,4,359,0), (60001,2,4,127,0), (60010,2,4,191,0), (60321,5,4,607,0), (60384,6,4,179,0), (60393,11,2,223,379), (60456,14,4,43,0)],
   [(60630,19,3,67,227), (60770,3,1,751,239), (60780,9,1,367,307), (60865,6,4,163,0), (60961,14,4,139,0), (61178,18,4,127,0), (61207,8,4,43,0), (61477,14,2,251,167), (61619,2,4,263,0), (61695,6,2,439,743), (61803,2,4,971,0), (61877,1,4,131,0), (61946,3,4,647,0), (62131,3,4,139,0), (62135,1,3,227,139), (62205,10,3,1019,271), (62223,1,1,223,331), (62342,3,4,479,0), (62418,2,4,1151,0), (62444,2,1,131,691), (62630,3,4,307,0), (62653,2,1,271,523), (62729,4,4,499,0), (63048,4,4,191,0), (63279,2,4,163,0)],
   [(63499,13,3,127,683), (63716,9,1,367,179), (63758,8,2,971,191), (63806,5,4,131,0), (63857,2,4,383,0), (63980,4,4,1063,0), (64119,2,3,751,523), (64388,11,2,43,211), (64499,14,2,683,139), (64740,0,0,0,0), (64812,8,4,643,0), (65026,3,4,787,0), (65308,5,4,1019,0), (65380,7,3,859,439), (65393,3,3,307,1123), (65454,2,2,239,919), (65491,7,2,211,163), (65581,5,4,563,0), (65725,3,4,919,0), (65784,3,4,167,0), (65866,5,3,163,443), (65867,10,4,643,0), (65903,2,2,823,347), (65911,2,1,631,827), (66054,6,4,283,0)],
   [(66151,0,0,0,0), (66176,2,4,271,0), (66228,1,2,271,223), (66253,4,3,283,191), (66489,6,4,151,0), (66691,5,2,139,991), (66758,1,1,167,563), (66765,1,1,251,131), (66902,1,3,227,0), (67050,5,3,307,0), (67191,2,1,151,983), (67209,5,3,283,0), (67297,1,1,127,311), (67304,1,3,191,0), (67571,3,3,223,0), (67745,1,3,263,0), (67805,1,3,127,0), (67836,3,3,367,0), (67982,2,3,283,0), (68078,8,1,307,463), (68113,9,2,331,139), (68306,3,1,227,191), (68338,4,3,239,0), (68515,1,3,359,0), (68629,3,3,331,0)],
   [(68834,3,3,107,0), (68920,1,3,811,0), (68938,1,3,139,0), (69177,5,3,131,0), (69231,4,3,911,0), (69304,3,2,367,431), (69435,1,3,107,0), (69444,7,1,563,179), (69447,10,2,239,107), (69716,3,3,1063,0), (69757,3,1,199,1171), (69797,3,3,107,0), (69826,12,2,199,479), (69875,10,2,191,107), (69898,8,3,59,0), (69938,11,3,283,0), (70014,5,1,827,443), (70090,4,3,607,0), (70113,6,3,151,0), (70158,6,3,131,0), (70170,1,3,199,0), (70231,3,3,131,0), (70295,2,3,107,0), (70350,9,3,499,0), (70528,4,3,179,0)],
   [(70714,4,3,167,0), (70737,10,3,167,0), (70787,1,3,311,0), (71036,8,3,163,0), (71067,2,3,179,0), (71079,11,2,139,463), (71081,3,1,107,347), (71326,7,3,139,0), (71363,2,3,223,0), (71649,3,3,191,0), (71722,2,2,587,263), (72093,8,2,227,131), (72098,1,3,571,0), (72433,12,3,71,0), (72584,14,1,307,311), (72597,14,3,103,0), (72683,8,3,307,0), (72928,2,1,263,719), (72988,2,3,331,0), (73065,9,2,967,827), (73164,2,3,571,0), (73196,4,1,271,107), (73321,1,3,1039,0), (73366,1,3,659,0), (73432,2,3,383,0)],
   [(73825,3,3,127,0), (73978,6,3,283,0), (74159,6,1,239,107), (74445,4,3,347,0), (74918,2,3,139,0), (74972,7,3,359,0), (75185,7,3,331,0), (75369,4,3,131,0), (75465,4,3,311,0), (75473,1,3,331,0), (75498,4,1,151,199), (75614,3,3,139,0), (75643,1,3,151,0), (75970,2,3,239,0), (75979,2,3,311,0), (76155,2,3,463,0), (76196,6,3,751,0), (76282,5,3,139,0), (76421,5,3,139,0), (76491,3,3,223,0), (76686,9,3,443,0), (76799,1,1,179,1063), (76893,1,3,367,0)]].flatten)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part198_ok : Checked (Cleared 24 31 checks part198) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part204 : List Entry := [
  (59303, [(23555,3,1,139,179), (26923,1,8,179,0), (38771,12,6,983,0), (40962,2,5,107,0), (41762,8,1,571,919), (44032,5,2,599,463), (44736,4,1,1031,151), (68895,10,3,59,0)]),
  (59861, [(3022,1,1,1091,311), (18100,7,3,347,163), (73604,1,3,131,0)]),
  (59923, [(12507,1,3,827,283), (16827,4,13,127,0), (25618,6,1,251,383), (40015,3,3,139,227), (48458,2,3,191,107), (61683,4,4,263,0), (67825,7,1,643,311)]),
  (60419, [(14706,6,3,211,127), (29782,10,7,139,0), (31560,11,6,107,719), (32745,12,6,199,191), (33433,3,2,443,419), (52821,2,4,379,0), (55316,7,2,859,283), (67383,6,1,107,223)]),
  (60481, [(3136,1,5,811,139), (17382,14,11,71,167), (29057,8,8,271,0), (34309,13,2,347,107), (49784,2,5,1171,0), (71390,2,3,139,0)]),
  (61163, [(2525,2,5,331,239), (2585,4,2,127,883), (16856,3,7,739,283), (22707,15,3,163,179), (27965,7,8,311,0), (44364,2,1,571,487), (50183,7,5,191,0), (53489,4,4,131,0), (65236,5,4,107,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part204_ok : Checked (Cleared 24 31 checks part204) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part210 : List Entry := [
  (61349, [(12943,5,2,107,619), (17324,2,11,107,1051), (18894,3,1,919,419), (20931,5,7,367,431), (34614,2,4,479,131), (50584,2,3,491,179), (53329,1,5,283,0), (67845,6,1,167,743), (72852,12,1,139,1051)]),
  (61597, [(38315,8,5,571,811), (45493,2,3,431,463), (47177,4,1,503,563), (47963,4,2,199,239), (55942,4,3,547,283), (59344,2,1,227,491), (60200,4,4,631,0), (64670,2,2,379,467), (70735,10,4,647,0)]),
  (61783, [(5069,3,10,599,151), (16870,3,11,131,211), (17109,1,2,151,479), (23500,2,10,683,0), (45279,5,5,151,0), (46581,3,5,179,0), (53248,5,4,883,139), (60614,12,4,571,0), (72860,4,3,107,0)]),
  (61907, [(19192,3,7,199,1103), (25170,14,4,223,967), (36250,8,1,431,211), (69326,5,4,131,0), (71381,3,4,383,0)]),
  (61969, [(10375,8,5,107,383), (17256,5,5,179,443), (17933,10,5,683,223), (34351,3,7,379,0), (35015,7,7,107,0), (35511,1,3,463,599), (61655,7,3,239,823), (65495,6,1,199,347), (74113,10,3,787,0)]),
  (62093, [(16168,1,3,107,163), (18016,1,1,587,263), (19709,1,2,227,167), (24198,4,6,359,107), (27022,8,7,47,347), (38118,6,6,907,0), (41796,3,6,127,0), (61354,3,3,127,199), (63307,3,4,727,0), (65611,2,4,1039,0), (75653,4,1,191,127)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part210_ok : Checked (Cleared 24 31 checks part210) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part216 : List Entry := [
  (62341, [(18541,10,10,167,863), (27841,8,1,151,311), (36243,1,3,151,127), (69730,6,4,443,0)]),
  (62527, [(1402,15,3,167,131), (13693,8,1,43,691), (16260,10,1,83,239), (24398,2,1,883,359), (26394,10,5,151,251), (26506,5,6,107,127), (26918,5,2,167,359), (31804,5,6,131,107), (41123,2,6,1051,0), (45150,6,5,211,0), (75257,10,3,127,0)]),
  (62651, [
   [(816,3,5,887,347), (1281,2,1,239,127), (1977,2,2,443,607), (2448,1,3,887,431), (2711,1,5,107,1123), (3500,7,2,127,727), (3900,1,7,211,383), (4455,9,1,283,619), (4474,1,8,239,199), (5021,3,2,367,131), (5519,1,8,139,167), (5559,5,4,571,127), (5680,4,6,107,211), (5958,1,5,127,167), (6042,3,1,503,239), (6756,2,2,823,383), (7203,9,1,59,347), (7340,2,8,647,191), (7489,1,2,1151,619), (8715,11,13,151,127), (9235,7,2,443,239), (9262,14,3,59,167), (9930,2,1,479,431), (10217,3,3,691,223), (10357,5,6,271,227)],
   [(11761,2,3,307,311), (11804,4,4,263,383), (11835,1,1,131,439), (12001,1,1,751,823), (12983,1,3,107,163), (13348,0,0,0,0), (13983,4,1,379,947), (14060,3,2,179,131), (14160,1,13,107,71), (14951,13,4,463,283), (15610,1,3,127,107), (16202,6,13,227,139), (16628,3,3,239,227), (16862,2,4,191,127), (17253,3,1,463,839), (17789,9,7,463,263), (18318,0,0,0,0), (18392,2,3,751,107), (18581,2,3,191,1051), (18905,2,8,223,103), (19434,18,8,1187,751), (19796,3,12,131,0), (20434,2,6,1151,659), (21812,11,5,71,431), (21976,7,8,139,263)],
   [(22095,2,4,907,131), (22421,3,2,283,127), (23034,11,5,191,419), (25634,10,5,199,439), (25724,10,9,251,0), (25755,5,4,643,787), (26118,4,1,151,239), (26221,2,9,191,0), (26367,0,0,0,0), (26756,6,5,107,503), (27230,1,4,191,491), (28929,7,5,307,199), (29501,2,4,491,163), (31377,2,5,379,271), (31879,6,1,599,967), (31982,3,7,199,0), (33021,5,6,131,167), (33076,2,2,263,211), (33188,1,6,131,167), (33206,1,3,107,911), (35165,13,3,1051,179), (36111,9,1,67,131), (36223,4,5,167,107), (37493,9,3,479,307), (38360,12,2,163,359)],
   [(38980,3,3,491,139), (39229,3,6,563,0), (40956,3,2,1019,139), (41459,3,6,163,0), (41670,6,6,139,0), (42014,2,5,431,139), (42598,3,3,107,251), (42626,3,6,127,0), (45371,1,1,131,283), (46220,6,1,251,283), (46246,1,1,139,179), (46274,5,3,107,127), (46292,2,2,251,947), (47350,1,2,839,139), (47731,4,2,107,283), (47749,6,5,239,0), (47916,7,5,359,0), (48390,24,5,67,0), (49076,11,5,59,0), (49955,4,2,131,971), (49983,5,5,739,0), (50987,2,5,547,0), (52305,1,1,223,139), (53178,9,1,1031,467), (53346,2,5,199,0)],
   [(53512,3,5,107,0), (53671,5,1,691,167), (54747,2,5,907,0), (54793,1,5,151,0), (55666,1,5,631,0), (55845,5,4,199,107), (55877,15,5,283,0), (56316,31,4,59,0), (58313,3,4,359,0), (59082,0,0,0,0), (59445,2,4,499,0), (59535,13,2,83,907), (60103,1,2,263,599), (60529,4,1,479,887), (61568,8,4,179,0), (61770,9,1,251,383), (63193,5,4,127,0), (63926,1,4,311,0), (64287,5,4,503,0), (64928,4,4,467,0), (65309,12,1,863,419), (66329,4,1,467,983), (66531,16,4,443,0), (66720,8,4,659,0), (67349,1,4,491,0)],
   [(68102,5,2,107,211), (68464,2,1,163,127), (69577,5,4,647,0), (70523,1,3,131,659), (71007,9,2,131,167), (71747,2,2,179,359), (72067,2,4,127,0), (72216,6,3,191,251), (72390,6,4,211,0), (73085,0,0,0,0), (73259,2,1,347,107), (73788,0,0,0,0), (74997,2,3,643,0), (75524,5,2,347,107), (76055,1,2,311,359), (76110,0,0,0,0), (76582,8,3,251,0)]].flatten),
  (62837, [(22866,6,7,379,907), (25134,5,2,127,167), (28471,1,1,107,647), (30362,2,1,211,739), (32785,4,7,331,0), (38522,15,6,359,0), (43778,2,6,311,0), (45334,6,5,1123,0), (46909,11,1,919,263)]),
  (62899, [(4028,1,2,571,367), (6775,6,12,139,499), (38380,11,1,43,787), (65988,5,3,1019,863), (72025,4,2,547,491), (76006,2,3,223,0)]),
  (63209, [(11798,2,4,163,367), (12957,9,1,59,499), (15293,12,6,283,491), (25312,1,8,503,283), (43956,1,6,967,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part216_ok : Checked (Cleared 24 31 checks part216) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part222 : List Entry := [
  (63643, [(5913,5,15,179,359), (18268,3,13,179,0), (35048,2,2,167,659), (44697,7,1,719,163), (58056,4,1,139,127)]),
  (63953, [(1684,4,3,127,859), (22697,11,2,443,191), (24485,2,7,659,227), (25069,1,3,383,151), (40884,2,4,739,347), (47297,5,3,179,463), (54693,3,2,487,499)]),
  (64139, [(104,4,1,347,107), (21844,6,6,283,227), (41636,1,1,283,191), (43934,3,4,227,151), (58468,9,4,223,211), (67950,1,4,307,0)]),
  (64387, [(36,1,8,383,47), (5891,1,5,1171,383), (17931,15,6,331,107), (22715,1,1,139,239), (25282,4,9,163,239), (31175,5,5,379,263), (36998,6,4,631,1031), (42210,0,0,0,0), (49880,8,3,487,127), (52868,7,5,139,0), (57693,2,5,607,0), (61823,14,4,491,0), (68914,12,1,199,719), (69684,2,4,167,0), (70598,4,3,911,191), (72627,2,1,127,331), (76669,2,4,587,0)]),
  (64511, [(25101,15,9,1019,751), (27411,3,5,139,127), (48504,26,2,823,107), (53480,4,5,263,0), (71907,2,4,379,0)]),
  (64573, [(18514,1,1,719,467), (36371,7,4,907,251), (47613,2,5,563,0), (52108,11,1,1091,239), (63081,8,4,191,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part222_ok : Checked (Cleared 24 31 checks part222) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part228 : List Entry := [
  (64697, [(26649,1,6,127,271), (47940,1,1,739,887), (50181,6,4,811,499), (52445,10,5,239,0), (75055,7,2,263,659)]),
  (64759, [(14321,5,3,163,811), (37152,14,4,571,163), (40774,2,1,163,359), (55952,2,2,311,131), (56318,2,2,151,107), (58347,3,2,983,467), (65908,3,2,211,131)]),
  (65069, [(27108,3,9,491,0), (35500,6,7,311,0), (43606,2,6,359,0), (49560,1,1,107,431), (53071,2,5,443,0), (56803,5,1,367,439), (68275,4,2,199,787), (71449,9,4,199,0)]),
  (65441, [(9992,5,5,379,547), (15753,2,3,167,523), (25081,2,10,599,0), (46241,2,6,179,0), (53273,2,2,271,367)]),
  (65503, [(12661,3,20,239,0), (17845,6,4,167,191)]),
  (65999, [(6527,7,2,151,503), (26963,10,7,419,307), (40033,13,2,307,271), (44969,1,3,239,151), (48190,1,6,199,0), (55887,3,1,971,199), (61053,6,1,107,347)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part228_ok : Checked (Cleared 24 31 checks part228) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part234 : List Entry := [
  (66061, [(5557,2,5,367,151), (25982,1,4,139,967), (38083,1,1,307,179), (47079,5,3,919,499), (59772,1,5,131,0), (60630,15,1,1087,443), (66471,13,4,547,0)]),
  (66247, [(2453,7,5,599,479), (23908,1,5,619,211), (26729,8,8,43,131), (44484,12,2,251,151), (60918,10,5,107,0), (75035,2,1,127,863)]),
  (66371, [(5622,1,1,139,827), (14843,15,1,223,211), (39084,2,7,271,0), (43440,2,3,199,139), (68528,4,4,191,0)]),
  (66433, [(1171,1,2,587,743), (17118,1,10,251,223), (18458,9,14,179,0), (42259,5,4,719,467), (42537,2,6,751,0), (62517,1,2,107,587), (64497,4,4,163,0), (64576,1,4,859,0), (70829,9,2,59,271)]),
  (66743, [(12427,8,11,199,191), (17206,11,1,283,127), (21021,1,4,127,823), (27907,3,2,547,127), (28956,11,6,347,383), (37186,3,1,163,191), (39519,3,1,127,167), (58914,12,3,47,223), (71337,3,4,139,0)]),
  (66991, [(6635,5,3,463,223), (25556,7,2,383,151), (34934,10,8,151,0), (39655,4,7,227,0), (51277,6,1,911,163), (52930,5,5,431,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part234_ok : Checked (Cleared 24 31 checks part234) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part240 : List Entry := [
  (67549, [(262,2,3,271,163), (9080,1,2,587,179), (9804,8,5,163,239), (12361,1,2,199,491), (14565,1,13,227,263), (24957,5,5,139,127), (33424,6,2,499,179), (39809,14,7,163,0), (47363,9,6,107,0), (51045,2,6,647,0)]),
  (68231, [(1759,3,2,647,151), (4847,11,2,467,199), (10461,1,4,491,751), (16086,3,3,283,311), (17100,6,1,263,211), (27918,18,2,439,1103), (30439,11,1,263,191), (32712,9,4,1087,347), (36450,1,4,139,599), (40647,8,1,443,971), (43864,1,7,107,0), (46429,17,1,263,211), (47893,6,5,383,139), (49483,1,5,151,191), (51070,3,4,139,563), (51105,19,1,643,239), (61156,18,5,167,0), (64255,0,0,0,0), (67661,7,1,131,139), (70767,2,4,139,0), (73884,7,1,359,151)]),
  (68293, [(12459,2,1,167,263), (16724,13,4,43,503), (24693,11,4,503,211), (25430,3,6,223,131), (32250,9,4,239,131), (34589,1,8,223,0), (35524,7,8,191,0), (36312,1,2,463,307), (41554,7,2,1031,911), (43567,13,5,127,307), (45067,13,1,167,239), (54997,6,5,443,0), (65833,1,5,167,0), (76239,2,4,127,0)]),
  (68417, [(5870,5,5,383,863), (8942,11,4,47,179), (29539,3,4,151,107), (36893,5,2,383,139), (55408,19,5,151,0), (58889,13,5,107,0), (60530,1,2,479,659), (69554,3,4,139,0)]),
  (68479, [(3241,3,11,163,887), (4893,2,4,307,691), (6793,4,2,1151,163), (7009,4,4,127,167), (7181,3,1,911,151), (8685,11,6,179,983), (13004,6,12,683,163), (13158,10,2,191,223), (13292,3,2,227,139), (27133,5,5,151,983), (28262,10,1,43,419), (28633,2,4,211,199), (32548,2,8,107,43), (34830,2,5,239,919), (37838,22,1,139,107), (41712,3,1,1171,131), (42454,6,4,251,263), (50505,13,1,311,787), (52503,10,6,263,0), (54112,5,3,167,839), (54353,8,1,883,211), (71020,3,3,239,131), (72242,3,1,823,271), (72923,2,1,991,223), (76784,18,3,167,131)]),
  (68603, [(7097,4,7,191,443), (22302,15,5,127,587), (47604,10,6,179,0), (48977,2,3,239,787), (49190,1,1,823,563), (53100,12,4,103,151)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part240_ok : Checked (Cleared 24 31 checks part240) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part246 : List Entry := [
  (68851, [(26837,1,5,163,199), (31734,1,4,107,227), (34643,8,5,43,307), (40875,1,2,211,131), (52859,2,6,251,0), (55519,1,3,127,727), (58859,2,5,647,0), (60446,2,2,431,491), (67467,11,3,827,131), (68630,5,4,347,0), (73557,14,4,587,0), (76963,10,4,47,0)]),
  (69347, [(7395,1,4,419,919), (16530,8,3,227,967), (39960,4,7,467,0), (43053,1,7,547,0), (47092,4,2,311,383), (59656,8,1,907,643)]),
  (69409, [(4587,4,7,167,191), (4897,10,2,131,431), (9638,2,2,107,151), (20767,2,3,227,547), (23218,11,5,43,131), (34693,3,8,239,0), (42146,2,6,179,139), (43731,5,1,1123,163), (57603,6,1,283,1123)]),
  (69533, [(11008,3,3,167,199), (23811,4,1,223,499), (25493,7,9,271,199), (48674,9,1,307,443), (56782,6,5,107,0), (59598,2,4,167,107), (62516,1,3,499,479), (68027,8,1,239,599), (70345,4,2,163,223), (75121,9,3,251,191)]),
  (69781, [(7730,2,12,239,1187), (20980,6,3,199,443), (27090,2,7,139,127), (31214,1,9,151,0), (41926,3,1,443,223), (62729,6,5,227,0), (73325,2,1,227,131), (75852,3,4,1171,0)]),
  (70277, [(4443,15,16,947,59), (29779,9,7,43,499), (52795,9,4,127,251), (55331,2,5,263,211), (74694,7,4,167,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part246_ok : Checked (Cleared 24 31 checks part246) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part252 : List Entry := [
  (70339, [(3569,1,1,239,131), (13158,6,2,967,283), (18803,1,2,439,307), (30262,7,8,223,619)]),
  (70463, [(2283,3,8,947,311), (6334,4,3,479,271), (7399,2,7,479,271), (10218,4,1,307,179), (12529,1,6,131,307), (14915,2,1,1103,223), (15343,3,2,163,431), (34383,7,1,167,179), (37211,7,5,139,1187), (51835,18,6,431,0), (64534,2,2,547,823), (65944,1,5,887,0), (65951,1,5,263,0)]),
  (70711, [(55664,2,2,787,367), (65042,9,2,311,1103), (68316,2,1,139,1103), (70509,5,1,227,523), (75143,1,3,383,331), (76730,13,4,787,0)]),
  (70897, [(11608,5,12,863,127), (17437,7,1,107,619), (21165,2,7,547,223), (50235,3,2,131,487), (58210,2,5,683,0), (60286,9,2,163,739), (70946,10,1,1039,499), (71385,10,5,167,0), (74054,1,4,1051,0), (76411,1,2,167,131)]),
  (71083, [(12323,8,4,883,127), (15742,1,1,1123,251), (18549,14,12,587,619), (31302,5,10,727,0), (31584,13,2,599,163), (34600,2,1,971,151), (41518,1,3,563,107), (67877,1,4,191,263)]),
  (71207, [(9674,5,5,263,211), (22702,2,3,307,191), (28341,6,3,307,179), (37000,5,3,1087,1091), (51389,3,1,127,151), (52460,3,3,107,167), (60395,3,5,263,0), (65183,1,1,151,659)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part252_ok : Checked (Cleared 24 31 checks part252) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part258 : List Entry := [
  (71579, [(441,14,4,463,263), (6366,4,2,107,599), (26465,4,5,383,1019), (40778,5,6,311,1163), (57643,1,6,211,0), (69329,6,5,859,0)]),
  (71641, [(1445,2,14,199,191), (8780,1,19,131,151), (36077,1,4,887,643), (64222,4,4,751,131), (73247,1,1,443,283), (74442,4,3,271,163)]),
  (72323, [(6450,1,12,107,647), (14487,4,3,431,251), (33252,11,3,67,983), (35610,9,9,167,0), (55183,2,6,727,0), (63317,5,5,487,0), (72139,3,5,131,0)]),
  (72509, [(28030,6,11,107,0), (28601,2,4,223,331), (28659,8,4,307,431), (33045,9,3,347,1051), (34675,1,9,151,0), (39239,1,4,167,283), (41826,3,8,283,0), (45988,7,5,131,139), (49773,11,7,691,0), (54494,9,6,179,0), (65886,8,1,59,179)]),
  (72571, [(23872,1,1,383,239), (25787,1,5,383,1163), (30850,4,6,263,211), (41001,15,2,179,307), (47908,2,5,1091,263), (51380,2,5,139,167), (57728,1,5,167,331), (66257,4,5,127,0)]),
  (72757, [(12527,10,3,47,331), (41165,4,1,331,307), (43716,4,2,127,827)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part258_ok : Checked (Cleared 24 31 checks part258) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part264 : List Entry := [
  (72881, [(18211,2,6,1151,503), (19175,8,10,283,127), (25240,1,11,151,83), (28341,1,2,127,467), (33781,7,9,163,0), (35066,1,2,659,643), (43761,2,6,379,151), (44322,1,7,643,0), (47212,9,5,751,439), (52039,3,5,547,107)]),
  (73067, [(13884,1,10,491,419), (27337,1,2,383,331), (32295,8,3,191,199), (37917,10,2,1039,107), (39880,1,4,347,127), (57429,9,3,239,131), (75480,8,5,619,0)]),
  (73439, [
   [(67,9,4,359,239), (135,5,9,743,311), (256,7,3,131,419), (792,2,2,311,151), (1161,6,3,599,179), (1212,2,4,179,727), (1273,1,9,211,191), (1309,2,1,127,271), (1551,2,1,131,359), (1647,10,2,223,199), (1993,1,2,1031,127), (2006,6,3,191,127), (2082,3,25,131,43), (2099,15,12,151,251), (2149,1,1,479,691), (2416,12,2,439,271), (2820,3,1,127,751), (2840,1,1,131,691), (2982,3,3,139,163), (3029,3,8,1039,419), (3108,1,3,139,859), (3218,5,3,263,107), (3424,8,9,307,167), (3692,9,1,751,199), (3744,5,4,263,131)],
   [(3882,5,3,307,683), (4028,5,5,967,107), (4187,7,1,431,523), (4214,1,2,179,379), (4270,5,5,263,859), (4298,2,6,167,499), (4428,1,4,223,1019), (4613,1,2,919,107), (4684,1,11,107,167), (4700,3,6,107,251), (4731,9,4,367,271), (4818,2,4,163,307), (4976,2,3,251,743), (5074,3,4,271,491), (5190,9,7,1063,163), (5315,4,2,383,251), (5358,8,3,271,107), (5618,4,1,179,947), (5959,2,2,163,503), (6035,1,1,431,283), (6037,3,2,463,223), (6507,3,9,227,719), (6694,3,3,827,739), (6753,2,2,347,107), (6765,6,1,659,107)],
   [(7138,3,9,127,227), (7230,4,20,383,227), (7336,4,2,607,967), (7883,1,10,1103,307), (8178,4,11,211,191), (8262,1,2,167,919), (8582,9,1,151,283), (9086,2,17,1087,907), (9199,1,7,251,1163), (9445,3,8,379,1171), (9491,11,8,419,479), (9504,3,1,223,607), (9864,2,6,383,647), (9931,4,3,227,191), (10056,5,8,263,59), (10062,11,1,607,307), (10145,5,12,719,211), (10191,9,1,47,151), (10218,1,6,571,191), (10333,5,3,859,1031), (10361,8,4,67,191), (10519,4,11,499,787), (10527,1,2,607,439), (10715,5,2,983,311), (10744,2,8,311,67)],
   [(10844,7,1,199,127), (10914,1,4,311,331), (11140,5,2,619,107), (11207,1,7,251,347), (11317,6,1,367,499), (11364,3,3,499,179), (11421,19,2,199,431), (11508,1,9,127,1087), (11622,4,12,1103,211), (11800,4,19,271,547), (11930,5,24,251,211), (11954,17,9,79,151), (11989,9,13,127,239), (12083,2,5,379,139), (12154,0,0,0,0), (12193,3,3,967,547), (12590,3,3,331,131), (12649,14,9,491,43), (12929,2,1,491,431), (13073,1,8,571,359), (13115,6,2,743,827), (13158,5,6,179,883), (13160,3,10,967,43), (13204,3,1,271,331), (13414,7,4,239,307)],
   [(13475,3,6,271,1063), (13634,7,7,271,467), (13663,6,4,283,823), (13944,1,3,463,127), (14010,6,9,131,251), (14251,2,4,331,179), (14433,2,1,107,503), (14439,2,2,431,127), (14691,1,5,379,127), (14852,1,9,163,139), (14863,9,5,283,139), (14948,3,1,163,347), (15103,10,8,283,131), (15214,2,2,151,739), (15463,2,14,599,43), (15601,2,6,367,683), (15773,4,12,631,1063), (15912,4,4,151,691), (16183,13,1,43,331), (16209,10,2,71,163), (16214,4,1,151,271), (16322,1,8,283,271), (16340,1,1,307,547), (16401,4,4,619,227), (16472,4,3,107,643)],
   [(16563,2,2,739,383), (16827,8,6,283,691), (16907,4,8,647,311), (16969,1,19,127,0), (16971,1,10,163,347), (17116,2,3,823,547), (17170,11,3,491,383), (17775,9,4,887,211), (17912,4,4,523,151), (18029,6,6,467,359), (18293,6,10,107,211), (18303,1,1,283,499), (18464,1,1,1187,127), (18472,5,7,263,191), (19035,4,11,163,439), (19304,6,3,907,547), (19509,1,3,127,1063), (19653,3,6,263,199), (19707,1,8,151,127), (19891,2,3,131,463), (20007,2,3,179,151), (20035,1,12,263,139), (20153,1,1,983,347), (20191,8,6,631,439), (20210,8,2,67,239)],
   [(20224,3,3,919,619), (20254,4,5,379,1019), (20368,5,3,107,419), (20653,3,8,163,811), (20699,6,7,643,179), (20977,9,8,43,127), (21213,5,3,179,271), (21664,10,5,619,1039), (21808,4,9,599,43), (21949,3,12,283,311), (22203,8,4,127,191), (22277,1,6,419,131), (22290,1,6,139,827), (22305,10,1,863,647), (22447,10,1,163,271), (22519,8,10,223,503), (22735,7,4,239,431), (22849,4,8,131,199), (23365,7,4,1163,251), (23443,2,6,283,263), (23561,6,3,839,431), (23580,7,1,199,139), (23778,4,1,227,107), (23796,3,1,167,331), (23908,22,7,743,467)],
   [(24064,10,3,83,383), (24154,2,3,439,1123), (24191,7,3,251,631), (24195,4,13,823,0), (24252,16,3,839,179), (24271,8,6,43,379), (24295,12,4,79,107), (24582,5,1,1019,367), (24682,5,4,163,127), (24826,3,7,479,239), (25008,5,1,163,223), (25142,3,1,151,179), (25166,5,3,167,131), (25198,2,1,179,227), (25477,3,9,491,811), (25499,3,1,331,503), (25542,2,13,967,0), (25567,2,13,383,0), (25775,2,11,107,887), (25860,4,2,223,491), (25913,10,12,107,0), (25937,1,3,743,503), (26030,3,9,311,131), (26070,12,2,827,191), (26136,6,3,379,127)],
   [(26199,3,12,151,0), (26254,5,6,523,499), (26272,2,8,179,863), (26308,8,4,751,307), (26353,4,3,139,1151), (26606,3,2,971,1063), (26759,8,5,347,179), (26783,3,1,1031,271), (27113,7,9,167,263), (27259,4,12,647,0), (27275,6,1,223,239), (27279,2,3,983,127), (27434,4,5,131,887), (27517,6,2,599,199), (27532,1,2,367,211), (27587,14,5,443,467), (27593,9,12,227,0), (27949,1,1,199,251), (27974,4,3,607,167), (28012,1,3,151,367), (28180,4,1,1019,163), (28321,7,1,107,607), (28380,2,4,379,863), (28815,2,8,331,463), (29039,4,2,127,179)],
   [(29108,11,4,251,139), (29300,5,4,191,823), (29328,1,3,503,311), (29596,2,3,199,359), (29995,13,8,211,43), (30100,1,3,499,139), (30266,8,9,479,211), (30641,3,2,947,367), (30893,6,2,199,283), (31033,1,8,431,107), (31253,15,10,599,0), (31334,1,5,151,863), (31390,2,1,347,271), (31588,3,4,419,491), (31618,3,4,239,647), (31957,6,10,131,0), (31998,3,10,787,0), (32167,2,10,1091,0), (32182,8,2,479,191), (32490,3,3,479,383), (32534,7,4,239,107), (32562,8,3,47,211), (32749,1,3,223,311), (32796,5,2,827,311), (32806,6,4,859,379)],
   [(32850,2,10,367,0), (33041,3,6,163,827), (33155,12,4,379,719), (33209,1,5,947,311), (33714,1,3,491,139), (34030,10,2,71,139), (34220,4,1,227,359), (34311,6,2,383,239), (34424,12,8,283,43), (34483,8,4,859,239), (34531,1,6,547,127), (35063,7,3,359,239), (35203,2,9,691,0), (35484,5,6,751,691), (35569,5,2,547,479), (35579,6,4,487,151), (35847,3,3,919,271), (35948,6,7,107,127), (36028,2,5,167,307), (36048,4,2,179,479), (36062,3,1,1031,503), (36162,6,1,107,599), (36221,3,5,127,631), (36274,8,1,311,719), (36321,3,1,167,227)],
   [(36392,5,2,467,107), (36722,9,1,499,131), (36723,1,2,467,331), (36911,2,2,239,863), (36935,6,6,131,967), (37049,2,3,647,163), (37197,2,3,167,647), (37366,11,1,443,751), (37427,8,1,211,367), (37465,4,5,499,727), (37650,8,9,691,0), (37760,3,9,439,0), (37886,13,3,131,107), (37942,13,1,107,223), (37985,14,3,367,227), (38054,4,5,167,107), (38198,1,5,211,239), (38398,3,4,179,127), (38407,3,2,271,1019), (38430,3,8,151,0), (38642,8,8,199,0), (38685,4,5,619,607), (38743,4,8,443,0), (38901,2,4,127,151), (39117,4,2,839,491)],
   [(39389,1,1,131,859), (39390,4,7,167,659), (39407,2,8,331,0), (39566,1,3,107,863), (39837,1,5,311,127), (39904,3,7,127,331), (39930,1,4,827,211), (39960,4,8,499,0), (40025,3,3,311,967), (40336,3,2,311,307), (40466,6,8,263,0), (40746,2,8,227,0), (40876,5,8,139,0), (40921,11,4,307,191), (41367,11,6,263,487), (41535,10,8,107,0), (41831,4,1,107,131), (41870,9,8,107,0), (42166,3,2,167,151), (42371,12,6,331,283), (42957,4,3,547,307), (43037,9,1,487,211), (43589,3,8,179,0), (43905,11,1,131,743), (43944,2,4,619,839)],
   [(44261,2,3,443,487), (44489,1,5,179,271), (44506,1,4,191,1123), (44542,6,6,271,419), (44604,4,5,983,211), (44616,2,1,127,383), (45019,10,7,43,0), (45221,5,7,839,0), (45359,3,7,331,0), (45433,21,1,563,1031), (45486,7,2,883,907), (45524,6,1,827,223), (45543,6,5,419,223), (45610,10,1,131,487), (45980,3,1,151,1039), (46056,10,7,263,0), (46157,7,3,239,227), (46170,2,7,1019,0), (46240,4,7,199,0), (46269,5,4,127,191), (46338,1,2,167,347), (46421,2,7,227,0), (46480,1,2,491,311), (46545,2,2,307,151), (46581,6,2,823,179)],
   [(46585,1,5,151,1087), (46637,1,2,163,167), (46833,9,2,83,599), (46856,1,4,131,659), (46939,2,2,983,179), (47093,3,7,727,0), (47142,7,7,179,0), (47201,8,3,179,347), (47202,13,1,263,131), (47284,6,4,131,223), (47329,2,2,227,631), (47501,3,7,503,0), (47570,10,7,179,0), (47601,2,7,739,0), (47832,4,7,199,0), (47846,3,7,599,0), (47933,8,7,107,0), (48289,2,6,179,887), (48458,1,7,683,0), (48504,8,6,839,367), (48833,7,4,383,463), (48971,5,4,719,443), (49021,4,7,743,0), (49061,2,2,127,359), (49263,2,1,491,199)],
   [(49377,3,3,751,127), (49410,1,7,107,0), (49500,2,7,683,0), (49570,1,2,479,271), (49769,5,7,263,0), (49787,2,2,139,163), (49915,1,7,563,0), (49974,6,7,167,0), (50027,3,7,491,0), (50211,5,1,179,211), (50525,3,7,827,0), (50540,5,7,151,0), (50855,3,1,607,199), (50887,2,7,719,0), (50920,2,5,107,191), (51003,5,5,131,139), (51126,5,7,463,0), (51270,5,4,1091,199), (51874,3,6,223,0), (51907,1,2,1163,107), (51932,2,6,787,0), (52015,0,0,0,0), (52258,5,6,271,0), (52489,1,5,131,167), (52501,8,6,151,0)],
   [(52546,1,6,211,0), (52747,1,5,647,919), (53044,2,1,719,199), (53077,3,3,151,1039), (53136,8,6,463,0), (53164,1,1,127,503), (53494,4,1,107,1091), (53518,4,6,347,0), (53543,1,6,1031,0), (53821,2,6,887,0), (53828,7,3,199,223), (53928,3,5,283,131), (54154,4,1,599,271), (54411,1,5,443,283), (54524,3,6,167,0), (54607,17,2,47,463), (54612,7,6,307,0), (54985,7,3,991,379), (55027,5,3,883,199), (55286,4,1,331,967), (55570,14,6,199,0), (55669,7,6,131,0), (55943,1,4,307,359), (55992,4,2,131,139), (56071,9,6,359,0)],
   [(56086,7,3,331,251), (56252,4,1,563,1163), (56275,4,4,179,131), (56514,1,3,971,751), (56632,4,3,547,911), (56723,5,6,383,0), (56863,2,6,227,0), (56914,2,1,1087,419), (56967,3,3,463,811), (57021,4,2,487,251), (57058,2,6,199,0), (57104,7,2,107,139), (57289,8,1,227,131), (57560,4,6,107,0), (57890,3,1,283,647), (57941,4,2,563,887), (58136,8,2,191,347), (58566,4,6,467,0), (58898,6,6,139,0), (58938,8,6,439,0), (59354,2,2,571,647), (59412,11,1,107,199), (59784,3,6,191,0), (60130,2,6,1039,0), (60286,6,2,163,127)],
   [(60298,3,4,239,347), (60301,1,2,607,139), (60568,1,2,631,1091), (60585,1,4,199,283), (60627,3,3,151,431), (60710,2,6,479,0), (60818,1,6,163,0), (60980,4,6,587,0), (61354,6,4,127,659), (61422,17,6,47,0), (61490,4,2,479,751), (61632,4,1,683,431), (61892,3,2,163,823), (61902,5,5,283,0), (61914,4,2,227,479), (62042,8,3,59,167), (62132,3,5,223,0), (62135,3,1,251,151), (62219,3,4,571,331), (62455,2,2,251,967), (62506,13,5,179,0), (62523,2,1,127,331), (62706,2,5,251,0), (62712,8,3,367,127), (62823,6,5,1187,0)],
   [(62892,1,5,107,0), (62952,2,5,503,0), (63322,8,5,463,0), (63358,1,5,431,0), (63560,6,5,419,0), (63570,1,2,199,107), (63622,9,4,263,967), (63654,0,0,0,0), (63753,2,5,443,0), (63967,7,4,139,151), (64121,5,5,419,0), (64127,2,5,227,0), (64286,2,3,1039,991), (64389,5,2,251,827), (64700,1,5,1163,0), (64739,5,5,631,0), (64868,21,5,307,0), (65173,6,5,379,0), (65174,4,2,659,167), (65471,15,1,131,811), (65667,1,5,1123,0), (65675,2,2,547,167), (65739,5,1,227,503), (65945,9,5,107,0), (66348,12,1,131,479)],
   [(66558,11,5,379,0), (66667,3,4,151,107), (66738,9,2,179,307), (66754,1,5,199,0), (67072,5,4,223,359), (67106,11,5,331,0), (67116,3,2,227,863), (67123,2,5,967,0), (67418,1,1,227,467), (67676,6,5,167,0), (67711,2,5,191,0), (67742,2,4,239,151), (67794,4,1,1123,691), (67811,3,5,379,0), (67995,15,3,827,191), (68212,3,5,599,0), (68284,2,3,191,239), (68300,18,1,563,443), (68401,2,5,199,0), (68558,7,1,467,167), (68679,8,5,239,0), (68874,2,3,179,743), (68888,1,2,379,211), (68915,11,4,283,223), (69218,8,5,179,0)],
   [(69386,1,3,151,911), (69623,3,1,263,211), (69702,1,5,827,0), (69926,6,5,359,0), (70087,13,5,491,0), (70090,4,1,307,367), (70434,8,3,787,179), (70716,15,5,271,0), (70762,10,2,131,727), (70839,17,5,163,0), (71073,3,1,719,739), (71233,5,1,487,863), (71491,2,3,251,347), (71721,3,1,223,379), (72007,3,3,619,283), (72037,2,2,743,359), (72098,6,2,223,383), (72252,1,1,983,151), (72286,4,3,1123,467), (72567,6,4,131,523), (72581,3,4,191,1123), (72628,6,4,1063,907), (72755,11,2,127,359), (72756,6,1,107,179), (72975,10,5,479,0)],
   [(73404,5,2,131,347), (73481,2,1,379,139), (73616,1,1,467,379), (73834,2,2,139,947), (73984,3,5,383,0), (74058,2,3,263,271), (74317,3,4,307,743), (74576,8,5,107,0), (74636,2,5,1171,0), (74697,4,5,199,0), (74770,9,1,43,331), (74774,6,4,223,419), (74891,4,2,179,127), (75425,3,5,151,0), (75533,2,5,811,0), (75570,8,5,43,0), (75637,2,5,107,0), (75779,9,1,163,491), (75938,1,2,131,439), (76031,4,1,251,239), (76050,3,1,491,823), (76052,2,5,719,0), (76073,3,1,163,167), (76127,1,5,619,0), (76189,9,5,43,0)],
   [(76196,3,2,227,107), (76285,3,5,283,0), (76325,20,5,443,0), (76424,11,5,47,0), (76609,1,2,719,863), (76642,8,2,167,419), (76770,6,4,211,379), (76799,7,5,163,0), (76933,10,1,523,151), (76970,2,1,467,191)]].flatten),
  (73501, [(1974,7,2,839,239), (29554,1,11,383,0), (76421,1,1,631,647)]),
  (73687, [(11280,8,16,163,271), (17343,11,6,167,271), (25628,8,1,151,107), (42887,11,5,79,463), (49975,9,3,347,139), (63659,15,5,331,0)]),
  (73811, [(15120,4,2,1087,131), (15201,4,4,823,239), (28787,1,1,739,311), (38173,6,9,127,0), (63544,4,2,227,223), (66607,10,5,107,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part264_ok : Checked (Cleared 24 31 checks part264) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part270 : List Entry := [
  (73873, [(2762,1,1,359,151), (24451,4,3,151,887), (42418,5,7,199,1091), (54384,11,3,271,107), (66693,4,5,571,0)]),
  (74059, [(411,12,1,47,191), (5640,17,4,499,599), (32212,5,1,227,823), (32938,6,2,131,163), (38031,22,4,59,607), (45594,1,7,107,0), (63309,12,1,263,467), (74239,5,5,107,0)]),
  (74183, [(3759,4,4,379,383), (9452,11,2,719,151), (16539,6,1,367,827), (18819,1,14,179,347), (24793,1,1,1171,151), (50185,2,7,419,0), (58789,16,6,347,0), (61949,7,6,151,0)]),
  (74369, [(3870,1,5,563,883), (30508,2,11,607,0), (31561,4,5,131,347), (41830,1,3,859,1051), (43559,11,8,379,0), (44720,1,1,499,787), (48204,2,1,947,503), (61067,10,6,223,0), (66951,3,4,283,131)]),
  (74741, [(8868,1,5,163,727), (17845,3,13,479,859), (25145,10,5,307,1187), (25256,2,10,659,139), (25604,8,4,167,107), (39093,3,2,131,379), (49061,2,4,179,1051), (61237,1,4,1103,787)]),
  (74927, [(11720,1,4,151,179), (15399,3,6,487,263), (17845,3,5,907,211), (26327,2,3,239,263), (29469,5,1,751,887), (30012,3,6,647,131), (37600,9,9,263,0), (43052,9,8,223,0), (43132,9,8,479,0), (60777,14,6,463,0), (61487,2,6,563,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part270_ok : Checked (Cleared 24 31 checks part270) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part276 : List Entry := [
  (75113, [(5862,4,1,179,151), (15584,7,1,743,431), (28903,6,1,239,739), (44052,8,5,503,199), (48363,9,7,79,0), (76502,2,5,191,0)]),
  (75547, [(2021,6,10,419,467), (2150,5,7,883,107), (8430,9,5,139,1103), (9784,8,6,127,199), (22578,20,1,863,839), (46463,17,7,911,0), (53230,11,3,587,311), (75249,15,5,347,0)]),
  (75671, [(7012,6,2,787,107), (16638,2,2,607,127), (31875,1,9,127,739), (39614,2,1,811,691), (42455,6,2,331,199), (54426,9,2,151,131), (59231,8,4,439,587)]),
  (75857, [(7370,11,3,571,263), (39390,1,3,251,271), (47646,1,1,179,191), (56876,5,1,691,311), (59885,10,4,127,347), (62678,11,4,47,971), (68485,3,5,547,0), (71496,14,5,191,0)]),
  (75919, [(2720,1,10,683,503), (5350,8,3,227,151), (23904,8,1,307,239), (35872,1,5,1103,163), (39904,3,9,347,0), (42437,11,2,179,1051), (63450,3,2,227,131), (63597,8,3,523,127)]),
  (76229, [(7319,5,1,107,683), (15609,18,3,463,211), (29798,5,2,1171,659), (37914,3,9,107,0), (50448,3,7,163,0), (60299,8,4,683,179), (70424,4,5,787,0), (76909,10,5,59,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part276_ok : Checked (Cleared 24 31 checks part276) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part282 : List Entry := [
  (76291, [
   [(220,14,6,167,631), (538,2,5,139,151), (551,2,3,431,659), (1728,7,3,131,311), (1813,3,2,439,727), (2021,2,3,1087,127), (2031,3,14,479,683), (2173,2,20,331,151), (2330,4,15,227,383), (2408,10,3,179,491), (2473,8,10,179,227), (2532,6,3,263,199), (3259,2,9,919,659), (3669,3,5,563,1031), (3936,8,2,331,211), (3948,3,15,127,547), (4042,1,8,1087,79), (4131,9,11,199,967), (4157,9,5,83,131), (4532,3,4,827,127), (4618,3,4,571,263), (4709,1,1,151,163), (4750,1,3,167,419), (4848,9,6,439,199), (5088,7,4,307,863)],
   [(5444,7,3,331,271), (5568,2,5,227,563), (5942,2,5,463,191), (6094,4,11,431,139), (6212,1,1,163,1187), (6622,3,1,199,971), (6677,5,3,631,163), (6906,16,4,79,1031), (7078,11,9,131,1039), (7353,1,1,163,239), (7783,8,2,607,523), (7962,3,4,131,419), (8233,5,2,647,1051), (9044,1,4,179,139), (9202,0,0,0,0), (9365,9,1,431,127), (9437,2,9,263,47), (9440,3,2,139,179), (9864,9,8,283,547), (10016,1,4,223,887), (10031,3,5,607,503), (10177,8,2,367,911), (10191,5,7,367,347), (10227,3,6,151,1063), (10234,6,10,307,139)],
   [(10246,15,3,487,347), (10724,9,14,751,619), (10743,13,2,139,307), (11383,2,6,127,239), (11387,14,2,127,631), (11590,1,9,127,199), (11653,1,1,751,347), (11680,4,1,859,887), (11888,1,3,587,167), (11918,1,7,139,167), (12134,6,1,127,491), (12255,10,1,199,283), (12599,1,8,167,547), (12669,10,3,523,587), (13013,1,2,131,523), (13336,8,3,491,331), (13462,1,8,643,607), (13542,2,7,127,223), (13750,1,7,599,947), (13986,2,2,191,991), (14026,12,1,239,251), (14157,1,11,239,443), (14219,1,10,439,383), (14288,8,1,191,167), (14376,7,9,383,131)],
   [(14465,7,4,227,139), (14658,1,3,439,271), (14872,13,9,163,307), (14941,2,2,191,271), (15133,2,22,139,0), (15343,15,2,739,311), (15404,5,22,887,0), (15491,3,2,163,379), (15549,1,4,211,463), (16137,12,7,227,359), (16472,2,3,163,359), (16959,17,1,227,379), (16962,7,1,227,1091), (17040,8,6,283,419), (17667,10,8,727,1091), (18083,0,0,0,0), (18129,6,1,131,167), (18220,1,4,239,563), (18335,16,2,347,127), (18366,1,2,463,139), (18555,3,6,283,379), (18565,9,9,227,383), (18700,9,6,487,463), (18842,2,1,179,1063), (19118,15,8,383,463)],
   [(19201,2,18,283,0), (19467,6,8,179,283), (19674,7,3,211,127), (19771,6,4,271,167), (20362,5,8,659,1187), (20371,1,2,239,151), (20382,11,4,71,719), (20482,6,2,379,1091), (20633,3,10,947,227), (20763,1,14,491,311), (20852,2,2,151,631), (21097,3,5,691,503), (21172,8,1,59,163), (21962,1,2,367,347), (22453,1,2,199,619), (22479,3,9,691,43), (22742,6,10,211,787), (22952,4,3,1151,883), (23005,0,0,0,0), (23036,5,5,367,823), (23381,7,5,919,419), (24005,4,7,563,151), (24030,14,4,431,587), (24249,2,1,487,307), (24460,2,3,199,619)],
   [(24828,4,2,311,239), (25091,7,2,443,199), (25462,4,6,211,179), (25580,5,4,131,199), (25665,3,2,127,719), (26263,2,4,911,223), (26264,2,8,983,59), (26402,8,9,131,179), (26488,4,3,167,787), (27064,2,13,271,0), (27083,4,8,727,311), (27288,4,4,283,211), (27583,15,1,271,367), (27730,1,3,1039,191), (27741,15,12,43,0), (27977,2,5,223,367), (28079,1,4,223,151), (28552,1,12,463,0), (28691,6,3,163,127), (28767,4,3,191,919), (28882,6,3,1163,151), (28937,4,6,163,151), (29224,2,2,179,263), (29590,3,2,227,827), (29955,2,1,283,131)],
   [(30030,2,1,191,359), (30174,0,0,0,0), (30224,4,1,439,379), (30241,4,2,163,443), (30307,4,1,467,263), (30323,6,1,467,151), (30401,1,7,251,271), (30616,3,1,311,139), (30669,3,1,607,619), (30710,4,2,139,839), (30745,3,8,127,71), (30917,15,4,439,1051), (31017,10,10,311,719), (31098,2,2,239,463), (31126,1,1,239,499), (31385,3,2,251,467), (32175,4,6,467,131), (32204,1,2,199,131), (32425,3,4,971,283), (32833,5,4,151,919), (32981,12,1,379,211), (33271,3,5,283,499), (33467,1,6,307,151), (33664,1,1,251,479), (33686,3,7,199,479)],
   [(33722,2,1,463,1163), (33970,22,3,59,227), (34276,2,7,683,331), (34377,2,3,1103,251), (34448,16,5,67,863), (34780,4,9,311,227), (34835,13,4,907,131), (34902,7,1,239,347), (34980,6,8,211,43), (35725,4,5,571,431), (35842,3,1,383,163), (35856,6,5,139,479), (36174,1,2,251,547), (36342,1,2,563,1187), (36389,3,3,131,239), (36668,6,4,211,907), (36672,2,6,523,163), (36989,5,1,127,239), (37055,1,9,271,0), (37581,13,3,727,127), (37668,1,1,223,167), (37937,6,5,199,263), (37985,0,0,0,0), (38095,1,4,191,139), (38305,5,1,271,191)],
   [(38380,5,6,1163,383), (38402,1,9,283,0), (38408,6,6,251,283), (38435,3,6,479,347), (38437,15,9,379,0), (38593,4,1,991,367), (38861,1,6,911,547), (38970,1,9,199,0), (39151,4,2,571,227), (39411,6,8,211,139), (39641,8,9,151,0), (39867,7,2,359,1019), (40305,5,2,359,1171), (40635,7,1,131,1187), (40893,2,1,947,151), (41068,11,1,359,739), (41761,3,5,283,151), (41890,2,6,383,223), (41995,14,2,179,827), (42919,10,8,307,0), (42952,3,7,211,827), (43146,10,1,311,1091), (43158,7,1,491,151), (43359,2,6,719,383), (43416,1,1,911,199)],
   [(43569,9,5,43,191), (43722,9,1,379,431), (44220,2,2,359,139), (44502,6,8,163,0), (44752,3,8,1019,0), (44957,2,3,199,311), (45098,5,1,383,499), (45139,1,3,139,499), (45187,12,3,263,139), (45253,3,4,227,419), (45382,17,2,439,239), (45634,7,3,127,163), (45700,1,6,263,827), (45752,5,8,127,0), (46040,2,6,223,383), (46053,5,5,479,463), (46492,3,8,503,0), (46770,12,8,43,0), (46948,16,2,311,379), (46964,2,3,139,379), (47034,1,1,223,367), (47635,1,1,647,443), (47924,8,2,43,131), (47963,3,6,619,151), (47993,9,1,191,199)],
   [(48324,6,5,419,199), (48378,1,3,347,311), (48444,3,2,647,983), (48469,2,7,947,0), (49149,2,1,367,503), (49202,5,7,251,0), (49676,2,7,263,0), (49731,1,7,211,0), (50052,4,3,379,139), (50149,4,7,211,0), (50396,3,2,383,547), (50434,1,4,263,311), (50697,1,6,263,251), (50740,1,6,743,1051), (50797,6,2,659,311), (51540,1,7,571,0), (51586,4,7,463,0), (51904,14,7,139,0), (52552,1,2,283,239), (52788,5,7,179,0), (52863,11,4,43,271), (52919,2,4,1163,127), (53280,7,1,727,743), (53862,5,1,179,463), (53867,6,1,347,167)],
   [(53996,1,7,331,0), (54070,1,4,239,1019), (54263,1,3,739,131), (54266,1,6,227,431), (54338,2,4,823,307), (54342,1,2,487,983), (54447,1,7,467,0), (55347,15,1,43,211), (55438,1,6,163,0), (55549,5,6,347,0), (55581,3,6,179,0), (55701,2,2,443,947), (56050,5,2,499,263), (56341,2,2,127,431), (56548,1,1,127,131), (57692,8,6,47,0), (57884,4,3,167,659), (57909,13,6,191,0), (58319,9,2,251,1063), (58537,6,2,311,139), (58614,5,4,227,199), (58695,5,5,179,383), (58698,1,3,163,463), (59104,2,2,283,859), (59211,3,1,239,167)],
   [(59279,8,6,139,0), (59526,1,5,167,271), (60449,13,6,331,0), (60524,12,6,311,0), (60888,1,2,1019,283), (61033,1,3,1103,139), (61711,1,3,307,127), (62098,5,3,139,443), (62379,8,6,839,0), (62554,8,2,467,1171), (63001,11,6,47,0), (63081,4,6,311,0), (63196,11,6,587,0), (63293,4,2,367,127), (63344,0,0,0,0), (63359,1,2,863,907), (64119,2,6,479,0), (64136,14,4,139,163), (64277,2,1,499,131), (64669,6,3,787,151), (64672,11,6,1039,0), (64725,4,3,131,347), (64900,2,1,563,887), (65610,6,4,683,331), (65914,3,3,619,379)],
   [(65919,2,6,179,0), (66134,7,1,163,127), (66814,2,2,179,211), (66887,3,5,727,0), (66948,2,5,239,0), (66962,1,5,127,0), (67135,3,4,347,251), (67139,6,5,523,0), (67244,1,2,211,223), (67467,2,2,1103,223), (67653,1,1,587,263), (67774,13,3,79,271), (67908,7,5,167,0), (68115,2,5,151,0), (68364,10,1,163,271), (68407,3,5,227,0), (68410,1,4,239,223), (68694,0,0,0,0), (69187,5,5,139,0), (69886,13,5,643,0), (70121,8,2,139,179), (70312,3,5,383,0), (70743,4,1,167,719), (70907,6,5,827,0), (71278,1,3,239,191)],
   [(71294,3,5,251,0), (71615,7,2,751,647), (71979,3,5,311,0), (72025,5,5,431,0), (72584,7,3,167,499), (72763,1,5,307,0), (72885,3,5,983,0), (72957,2,4,139,1051), (73091,2,1,947,367), (73707,3,2,263,127), (73884,3,5,199,0), (75376,6,5,131,0), (75823,18,5,1151,0), (75905,6,5,191,0), (76218,4,5,1123,0), (76403,6,1,643,311), (76637,2,5,743,0), (76652,1,2,719,547), (76786,4,5,227,0), (76887,1,1,151,191)]].flatten),
  (76477, [(7380,3,3,691,107), (17679,2,4,647,199), (22403,3,8,139,907), (37083,2,9,307,0)]),
  (76663, [(23333,11,10,127,811), (37266,1,7,283,127), (61402,1,2,967,1163), (62116,2,6,179,0), (63206,14,6,467,0), (66411,3,1,179,107)]),
  (76787, [(2138,7,3,311,139), (6106,2,1,139,487), (10621,5,4,271,191), (14147,8,10,647,59), (25522,15,12,719,199), (53225,4,2,239,683)]),
  (77593, [(2,8,7,331,719), (13752,2,6,487,307), (20704,3,2,631,311), (20966,6,3,331,479), (21154,9,6,191,523), (26187,11,5,107,199), (46358,2,2,587,431), (47592,7,3,131,983), (49327,1,7,523,0), (52377,19,7,127,0), (66131,3,1,139,359), (72455,15,1,211,967), (74571,5,5,491,0)]),
  (78151, [(3232,1,2,251,239), (6090,6,8,167,127), (9489,1,14,811,67), (21960,8,8,139,467), (45365,9,8,47,0), (51254,12,2,971,163), (68985,2,2,127,739), (71299,2,4,139,223), (76447,7,5,563,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part282_ok : Checked (Cleared 24 31 checks part282) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part288 : List Entry := [
  (78461, [(1770,2,5,251,211), (14100,5,2,227,107), (20916,3,17,191,0), (59219,1,6,107,0), (70194,2,2,1123,139), (72717,6,5,499,0)]),
  (78647, [
   [(1137,1,4,311,107), (1453,9,2,1039,311), (2876,8,1,419,563), (3307,4,10,167,547), (3557,7,5,131,271), (5443,7,6,223,199), (6512,1,3,727,739), (12550,7,6,479,367), (14006,3,6,467,499), (14429,8,3,167,283), (15542,10,2,1039,107), (17694,1,10,131,211), (19197,4,19,127,0), (19208,2,4,443,1087), (19881,2,9,347,163), (20303,2,2,107,859), (23409,11,1,47,239), (24133,5,1,163,1123), (24699,1,8,491,311), (25258,1,4,367,431), (25593,1,8,683,131), (26249,7,2,983,127), (26286,3,1,179,211), (27132,9,6,67,163), (27355,4,4,167,211)],
   [(29162,2,3,887,163), (29296,8,8,131,347), (30600,1,5,883,439), (31409,2,3,127,283), (32142,5,10,151,647), (32348,2,1,571,131), (34087,1,1,223,571), (34184,6,1,151,1091), (34586,5,2,983,419), (35067,10,3,359,151), (35115,1,11,211,0), (35316,8,3,127,863), (35607,16,1,307,127), (35808,18,4,47,163), (36628,1,5,739,419), (36699,3,5,487,547), (37641,2,2,863,167), (37867,1,10,179,0), (38155,5,5,367,139), (38869,2,2,331,1019), (39067,8,7,47,163), (39228,7,1,251,691), (39608,1,1,151,283), (39839,5,3,1151,1019), (41657,11,9,107,0)],
   [(42089,2,3,347,523), (42557,8,2,379,331), (44071,5,6,151,419), (44283,2,2,659,127), (44503,6,8,107,0), (45293,2,3,467,439), (45825,8,4,167,239), (45896,11,8,163,0), (48272,7,5,331,271), (48801,5,6,211,107), (49051,1,6,479,127), (49115,4,8,163,0), (50102,8,1,239,383), (51440,2,7,107,0), (54091,4,3,211,983), (57353,3,4,1163,251), (57363,5,7,571,0), (57882,3,4,883,179), (59115,4,6,911,0), (60373,8,1,739,419), (60634,11,1,691,619), (60689,2,6,727,0), (62276,2,4,199,151), (63711,7,6,127,0), (63717,8,5,263,383)],
   [(63778,1,6,163,0), (63845,2,6,839,0), (64672,0,0,0,0), (65213,7,3,283,199), (67116,3,2,727,107), (67347,8,5,491,563), (69232,16,2,467,827), (69366,5,2,307,691), (69607,23,5,1063,463), (70965,11,1,523,179), (71549,12,2,191,139), (72145,10,2,191,107), (72242,8,2,103,131), (72875,19,1,431,971), (74984,6,5,919,0), (76507,1,2,563,271), (76559,3,1,367,107)]].flatten),
  (78709, [(29699,6,2,607,463), (66050,1,2,479,263), (69594,6,4,599,739)]),
  (78833, [(2058,9,1,239,131), (6819,5,3,491,547), (11580,1,1,211,271), (20602,5,8,107,211), (22309,5,3,631,587), (30525,9,9,43,587), (38233,6,2,307,131), (38489,1,10,107,0), (40321,5,6,487,787), (51906,3,3,307,151), (69924,3,6,167,0)]),
  (79019, [(13710,2,9,199,743), (17731,3,8,139,47), (27164,1,14,467,0), (32834,4,11,167,0), (61549,11,1,239,167), (69961,11,1,1171,139), (76140,9,5,967,0)]),
  (79081, [(517,6,3,239,863), (12642,4,2,571,127), (28982,2,13,367,0), (31021,4,5,251,199), (31649,2,1,683,883), (37993,4,1,491,107)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part288_ok : Checked (Cleared 24 31 checks part288) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part294 : List Entry := [
  (79267, [(301,8,3,271,139), (4903,13,1,347,379), (25424,13,9,379,107), (42817,6,7,211,571), (49633,6,2,271,211), (56448,3,7,271,0), (57005,6,7,479,0), (74776,4,2,419,151), (74817,2,3,139,619)]),
  (79763, [(9368,2,1,131,211), (15716,1,5,683,251), (25568,11,15,199,0), (30740,7,7,199,191), (31153,2,8,263,859), (33153,13,1,211,479), (51685,2,2,1087,839), (53275,6,3,1063,107), (56250,8,2,199,139), (56674,10,7,263,0), (58893,2,7,431,0), (75490,5,2,491,199)]),
  (79949, [(12427,1,18,859,563), (17466,3,1,547,223), (17717,9,10,83,151)]),
  (80321, [(46625,1,6,211,971), (54528,8,2,647,139), (75891,7,1,463,311)]),
  (80383, [(5354,7,7,211,163), (8756,5,3,1151,139), (12258,1,4,131,211), (34513,4,11,263,0), (54195,1,1,271,191), (57934,5,7,151,0), (60521,5,7,127,0)]),
  (80879, [(10426,8,20,239,631), (11610,1,4,163,227), (20781,13,11,991,419), (26886,2,14,239,0), (27258,1,7,163,479), (51919,21,6,311,479), (56824,2,1,163,1163)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part294_ok : Checked (Cleared 24 31 checks part294) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part300 : List Entry := [
  (81127, [(3612,2,4,1039,727), (22036,2,11,443,271), (23342,2,4,883,283), (28858,5,9,691,43), (38782,2,3,283,167), (42745,5,7,131,263), (46765,4,6,139,1087), (52261,3,2,571,331), (64963,5,6,307,0)]),
  (81251, [(11589,13,8,983,79), (30246,7,5,223,127), (50224,3,3,1019,131), (52682,12,5,131,191), (66260,16,6,43,0), (75504,5,1,131,271), (75523,9,5,383,0)]),
  (81623, []),
  (82057, [(12116,7,5,719,107), (35733,5,2,139,499)]),
  (82367, [(44027,9,4,139,1187), (50146,2,1,563,967), (61773,3,7,739,0), (61800,5,7,251,0), (63287,5,7,347,0), (66822,1,6,131,0)]),
  (82429, [(5166,4,1,547,131), (5805,4,1,607,139), (15432,9,1,179,263), (32342,4,6,367,179), (40295,3,3,859,659), (41005,4,2,311,1051), (57752,2,1,151,419), (71389,3,4,263,719)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part300_ok : Checked (Cleared 24 31 checks part300) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part306 : List Entry := [
  (82553, [(4333,2,7,1103,331), (8262,7,14,131,463), (49928,4,3,191,167), (52243,8,4,127,151), (57988,3,2,151,823), (63253,5,7,347,0), (73682,9,5,179,211), (75421,5,6,839,0)]),
  (82801, [(3845,3,3,191,199), (5892,4,2,191,1163), (12353,4,1,131,683), (16335,1,2,643,1031), (32082,5,11,1019,227), (34786,14,4,379,271), (55513,2,2,467,1031), (68428,3,6,179,0), (73312,1,3,151,503)]),
  (82987, [(5074,6,2,191,587), (23546,1,1,883,367), (32121,2,2,379,1171), (38328,2,1,347,811), (39934,5,4,151,643), (48765,2,4,383,107), (56941,7,2,179,503), (57391,11,7,107,0), (63491,2,7,787,0)]),
  (83173, [(10750,5,4,211,1039), (12060,4,5,151,587), (13287,9,6,523,479), (14500,2,5,167,223), (27612,4,4,1171,271), (27725,20,1,43,739), (31412,2,4,599,379), (33119,3,7,131,1187), (57113,1,1,907,223), (66203,9,6,439,0), (68822,3,6,503,0)]),
  (83297, [(27979,3,1,151,491), (34443,11,1,179,563), (40967,2,1,223,163), (43560,8,4,991,283), (45610,2,4,179,1187), (51262,2,5,167,283)]),
  (83359, [(8225,8,5,359,547), (26446,7,15,127,0), (28920,17,1,827,179), (29863,7,1,359,1163), (38633,10,2,311,619), (43149,2,3,983,283), (47085,18,9,199,0), (59781,10,7,311,0), (65059,1,1,487,431)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part306_ok : Checked (Cleared 24 31 checks part306) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part312 : List Entry := [
  (83483, [(29281,1,3,271,359), (37311,4,2,599,127), (38055,13,11,467,0), (43464,7,7,631,167), (62108,1,2,163,463), (67626,5,6,251,0)]),
  (83669, [(4133,5,7,659,199), (12655,1,13,223,271), (76024,11,4,47,1039)]),
  (83917, [(13254,7,2,211,563), (18390,2,3,331,107), (23076,1,10,863,571), (51935,1,8,167,0), (67770,1,2,163,263), (72101,2,6,367,0)]),
  (84041, [(3192,7,2,223,139), (11620,6,1,443,131), (16403,3,1,179,587), (19032,1,3,563,839), (29765,4,3,239,163), (35859,16,1,43,223), (44969,4,9,139,0), (49723,1,9,971,0), (66238,12,2,199,179), (75264,5,6,263,0)]),
  (84103, [(22273,4,2,1039,331), (67727,13,6,983,0), (75489,6,2,439,131)]),
  (84289, [(8975,13,8,127,739), (10363,4,4,367,223), (19600,6,1,179,167), (21908,3,3,239,487), (51286,16,8,227,0), (56092,2,8,191,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part312_ok : Checked (Cleared 24 31 checks part312) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part318 : List Entry := [
  (84599, [(11174,8,3,163,167), (27935,5,1,643,487), (31541,4,7,151,487), (43344,5,2,179,359), (44419,8,8,139,47), (56542,5,1,163,347), (72498,5,2,227,251)]),
  (84661, [(9777,4,13,191,691), (18574,8,1,1039,191), (20153,2,7,563,283), (51372,4,5,499,199), (59914,1,4,251,167), (60169,1,6,107,163)]),
  (84971, [(3075,2,1,223,379), (7439,4,2,383,587), (11682,1,5,107,191), (21623,3,4,619,587), (22880,12,3,307,251), (44921,1,1,191,107), (46982,1,9,199,0), (48734,15,7,43,151), (68056,1,6,383,691)]),
  (85219, [(13293,1,6,431,191), (23077,2,3,1051,311), (38929,4,3,467,331), (42252,18,3,163,167), (46569,2,6,467,647), (53627,6,3,151,523)]),
  (85343, [(2512,2,2,271,179), (26532,2,5,163,127), (33723,1,1,563,251), (36793,13,12,263,0), (39280,1,1,479,307), (42174,1,1,379,907), (46789,11,4,151,131), (56372,9,4,587,139), (59525,2,5,947,347), (61112,2,6,239,839), (72552,4,6,131,0)]),
  (85777, [(5903,6,3,331,367), (12058,1,2,467,503), (12906,4,3,263,347), (28286,1,5,547,347), (31294,10,4,239,563), (47221,7,1,1151,643)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part318_ok : Checked (Cleared 24 31 checks part318) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part324 : List Entry := [
  (85963, [
   [(3139,4,8,127,251), (6160,17,4,547,271), (6700,11,3,151,331), (6813,7,12,139,383), (7970,8,13,131,439), (8170,6,11,1039,251), (8875,3,1,211,739), (9874,4,2,211,107), (9875,2,13,1063,83), (9963,1,4,199,151), (10286,3,7,199,227), (12285,3,2,107,523), (13729,3,1,383,151), (14106,4,1,131,307), (14565,9,4,79,719), (15516,5,7,127,311), (15635,0,0,0,0), (16374,2,8,163,211), (18221,3,14,311,131), (18868,1,2,367,127), (19925,8,6,431,547), (20161,5,2,503,647), (21042,5,1,379,163), (21941,11,8,191,743), (28478,17,1,683,179)],
   [(30929,11,3,439,347), (33080,4,1,1051,479), (33503,2,5,983,107), (33515,1,11,311,1163), (33574,5,5,367,443), (35507,5,6,383,307), (36476,7,11,227,43), (36677,10,9,199,179), (37383,6,9,563,163), (37735,3,4,283,139), (38263,9,4,739,127), (38705,2,9,163,107), (39087,8,1,179,227), (39616,2,5,311,271), (40545,8,4,151,263), (43024,4,3,139,131), (43241,2,4,331,1019), (46198,4,5,727,131), (46906,0,0,0,0), (48478,1,2,787,263), (52307,1,6,127,283), (54734,2,8,167,0), (56099,2,8,311,0), (56326,4,2,151,619), (56691,13,5,83,523)],
   [(58002,17,1,223,1187), (61329,6,7,463,0), (61658,10,7,131,0), (61829,10,1,599,359), (61834,5,3,107,227), (62387,7,7,911,0), (64068,4,5,619,227), (66517,5,1,787,739), (68065,13,7,599,0), (68682,5,3,107,179), (69047,1,1,523,283), (70696,1,6,571,0), (73668,14,4,43,167), (74401,0,0,0,0), (75059,0,0,0,0), (75622,3,3,739,1063), (76895,5,3,179,463)]].flatten),
  (86087, [(16910,6,18,191,607), (25427,1,3,887,239), (43962,6,6,607,131), (54872,17,3,43,863), (76633,7,4,643,347)]),
  (86459, [(1819,12,2,467,659), (23134,11,1,499,379), (30385,2,6,271,239), (51726,2,9,379,0)]),
  (86521, [(17718,4,10,163,43), (19192,1,3,151,599), (30957,3,3,419,307), (31046,2,3,811,127), (34311,2,4,223,151), (47356,2,3,719,263), (69373,3,2,167,163), (71675,4,1,107,127)]),
  (86707, [(754,11,5,43,359), (1967,2,7,491,1187), (4001,4,8,619,643), (9899,9,5,43,167), (13100,6,2,347,179), (16168,5,1,307,1091), (16630,6,2,151,479), (17303,19,6,59,547), (25359,4,17,191,0), (29776,14,3,163,127), (37898,7,6,347,307), (45032,1,9,311,239), (46519,6,2,131,1039), (49649,4,1,199,179), (71878,3,3,239,1163)]),
  (86831, [(12986,3,3,107,607), (42676,7,4,191,127), (43954,9,6,719,431), (50767,18,9,787,0), (51023,1,2,839,479)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part324_ok : Checked (Cleared 24 31 checks part324) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part330 : List Entry := [
  (86893, [(710,1,5,379,599), (18103,1,10,431,463), (36540,1,4,503,859), (37236,3,1,311,191), (37754,1,2,251,499), (37921,2,4,647,751), (38631,1,1,131,479), (50138,6,2,139,503), (59712,5,2,107,419), (63597,3,7,607,0), (64603,1,1,151,139), (64900,3,3,383,271)]),
  (87389, [(4837,2,6,739,263), (30833,1,14,167,47), (32288,4,8,251,139), (67683,1,1,907,107)]),
  (87823, [(15449,2,6,919,587), (16856,3,2,227,643), (45858,2,1,751,211), (58136,1,8,107,0), (62854,5,1,599,563)]),
  (87947, [(4233,7,3,163,107), (24510,2,7,607,683), (39464,2,4,263,811), (61232,5,1,263,127), (61523,3,5,131,1051), (67975,2,4,359,167), (70356,8,3,263,571), (75978,5,6,131,0), (76179,4,4,199,131)]),
  (88133, [(5501,2,1,467,367), (5900,4,3,127,479), (6063,1,3,647,179), (12660,2,7,139,307), (22462,5,4,419,307), (56970,6,3,223,379), (72217,2,1,251,827)]),
  (88381, [(12768,6,4,179,263), (17222,6,4,523,499), (20021,8,14,43,683), (24416,2,10,107,179), (45332,5,1,139,503), (58647,5,2,619,367), (61947,4,5,139,131), (70195,2,2,211,743), (76094,3,6,131,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part330_ok : Checked (Cleared 24 31 checks part330) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part336 : List Entry := [
  (88567, [(987,10,4,491,167), (8335,4,2,347,1051), (11309,8,1,907,311), (31669,3,4,907,163), (65209,15,7,191,0)]),
  (88691, [(7885,13,14,523,47), (21634,2,11,227,487), (31733,14,4,947,683)]),
  (89249, [(9776,3,3,971,239), (14071,2,5,167,599), (15394,2,1,739,131), (17182,3,8,383,199), (27896,2,3,307,223), (28249,7,2,131,1187), (28291,10,17,179,0), (29412,8,1,179,659), (51407,3,5,211,571), (59671,7,3,179,131)]),
  (89311, [
   [(2006,1,9,191,1151), (3879,1,3,151,859), (4054,3,5,127,167), (4878,15,3,823,179), (5613,4,1,151,347), (6701,1,2,127,227), (6767,0,0,0,0), (7317,3,2,107,179), (7509,5,13,1187,131), (9412,13,3,751,223), (12607,13,2,607,1103), (12902,4,3,1039,139), (13145,11,1,811,107), (16048,10,8,227,107), (17558,5,1,499,547), (17635,2,13,839,179), (18604,4,9,1163,431), (19222,1,18,1171,191), (19600,16,11,383,271), (20022,4,7,439,107), (21057,6,10,643,103), (21867,3,2,263,283), (21895,4,5,211,479), (23688,3,3,107,487), (27398,4,10,179,883)],
   [(27957,8,9,1151,151), (29704,5,6,619,571), (30643,1,1,463,487), (31841,3,3,359,283), (32034,3,1,107,139), (32695,4,5,127,467), (33239,0,0,0,0), (34076,5,1,199,263), (34826,4,12,163,131), (35265,9,5,359,1103), (37119,4,2,503,227), (40772,13,4,227,211), (41223,12,1,59,379), (42100,4,5,359,619), (43172,0,0,0,0), (43592,1,11,151,0), (47961,16,4,131,179), (48359,5,10,311,0), (50887,5,5,263,419), (51732,15,1,107,163), (55104,1,6,191,223), (57308,12,8,191,0), (60541,23,8,727,0), (60615,5,8,1151,0), (62216,11,4,163,479)],
   [(62511,0,0,0,0), (64648,2,3,1171,523), (65516,2,7,167,0), (65774,3,3,311,383), (66830,6,7,971,0), (67361,8,7,359,0), (69593,5,7,167,0), (69867,2,4,199,107), (69931,2,7,251,0), (72384,5,7,127,0), (74677,4,7,311,0), (74824,3,2,587,191), (75998,2,1,947,251), (76794,8,4,191,167)]].flatten),
  (89497, [(1572,1,6,179,211), (4770,6,4,127,919), (9037,13,5,131,607), (10973,1,2,191,379), (33312,1,1,227,643), (48671,9,1,43,283)]),
  (89807, [(6278,5,2,631,463), (33047,15,1,47,107), (37086,8,2,563,683), (43448,1,11,751,0), (44111,1,11,167,0), (61404,6,1,307,439), (76246,3,7,1091,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part336_ok : Checked (Cleared 24 31 checks part336) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part342 : List Entry := [
  (89993, [(5282,4,6,107,719), (27329,2,7,151,127), (45844,10,7,631,439)]),
  (90179, [(5866,6,1,107,599), (9966,8,8,1091,163), (12476,1,5,263,271), (34818,2,12,131,251), (49918,13,1,251,199), (56218,2,5,367,971), (57757,4,9,131,0), (59637,1,3,163,107), (76320,1,4,151,179)]),
  (90427, [(1298,10,3,307,131), (2975,4,1,283,467), (3902,4,14,127,503), (5593,5,1,383,263), (32468,1,11,151,631), (38528,2,2,167,367), (38882,2,4,227,619), (43908,6,1,191,227), (51841,5,9,359,0), (70622,2,7,223,0), (75642,1,3,1063,883)]),
  (90551, [
   [(2,5,5,463,1171), (17,6,4,487,983), (86,10,1,131,547), (142,6,9,827,179), (411,8,6,467,811), (551,7,1,383,311), (564,4,5,619,271), (705,16,4,139,271), (826,1,8,307,47), (843,1,1,743,131), (903,8,16,311,163), (970,2,4,191,727), (1158,3,2,383,467), (1286,1,1,631,839), (1517,4,13,739,47), (1943,2,5,643,283), (2431,2,4,491,263), (2680,5,1,179,523), (2799,3,16,283,383), (3147,1,1,199,359), (3227,3,5,331,179), (3282,1,5,307,379), (3397,4,10,163,223), (3434,1,3,659,743), (3618,3,18,359,43)],
   [(3765,2,1,743,1051), (3837,10,16,199,163), (3882,9,7,151,131), (3971,1,9,163,379), (4037,2,3,251,887), (4052,1,3,139,107), (4213,2,5,211,479), (5172,1,1,643,619), (5546,2,1,167,463), (5760,1,13,191,311), (5825,3,10,199,211), (6297,7,3,479,487), (6315,6,6,947,383), (6909,18,7,883,239), (6968,3,5,743,107), (7005,3,12,719,67), (7032,5,4,223,179), (7103,2,11,563,131), (7311,8,13,283,1123), (7381,1,3,1031,491), (8040,7,9,199,383), (8089,4,4,107,331), (8580,2,1,887,163), (8787,2,1,859,463), (8930,3,6,167,283)],
   [(9398,0,0,0,0), (9459,3,4,139,107), (9497,8,7,503,211), (10222,2,28,167,967), (10303,1,6,619,311), (10797,4,8,223,467), (11137,3,5,739,1187), (11311,1,6,691,179), (11371,1,17,1039,43), (11552,7,3,251,367), (11582,8,13,47,571), (11639,5,7,367,787), (12447,1,3,163,467), (12550,4,9,139,107), (12718,1,9,491,199), (12931,4,3,487,1019), (13017,7,3,131,439), (13189,3,8,191,131), (13350,12,1,467,859), (13651,5,7,859,199), (13729,2,1,167,211), (13812,2,1,199,131), (14061,5,1,347,503), (14147,2,2,151,271), (14262,16,8,83,983)],
   [(14325,5,7,107,283), (14468,3,2,911,863), (14503,4,8,1019,47), (14529,6,4,139,263), (14571,18,13,43,431), (14618,2,7,163,307), (14622,4,10,283,331), (14750,4,14,331,991), (14759,2,2,383,367), (14878,17,5,47,787), (15265,10,2,251,191), (15480,2,4,967,739), (15757,2,5,131,179), (16029,2,2,211,107), (16082,1,3,199,379), (16589,4,6,523,163), (16994,13,2,251,487), (17014,2,8,191,463), (17219,2,1,571,163), (17521,3,4,139,839), (17630,2,2,1087,199), (17855,5,3,683,107), (18019,1,3,283,163), (18509,3,11,719,647), (19091,1,1,607,503)],
   [(19398,1,2,211,1091), (19792,10,8,307,463), (19828,5,2,1031,151), (19966,4,17,107,79), (20014,6,8,179,863), (20163,1,3,571,659), (20380,7,2,307,271), (20827,6,6,443,163), (20993,2,8,107,67), (21175,2,3,199,211), (21629,22,11,59,151), (21657,3,2,643,431), (22016,5,11,419,991), (22231,11,6,839,283), (22436,2,6,599,419), (23181,1,5,827,139), (23221,11,19,971,59), (23262,5,4,1039,107), (23783,10,8,307,367), (23900,5,6,863,547), (24226,4,6,139,151), (24286,3,2,263,599), (24358,7,2,199,151), (24487,3,5,503,659), (24590,3,10,283,563)],
   [(24723,1,10,839,307), (24734,4,9,251,419), (24848,1,2,347,167), (25628,6,7,163,131), (26073,2,8,139,1163), (26666,3,5,311,911), (26799,1,4,439,647), (26984,8,1,827,167), (27178,0,0,0,0), (27270,8,4,43,307), (27460,8,6,191,443), (27654,1,1,523,911), (27806,12,3,47,107), (27905,10,2,263,503), (27970,6,4,683,107), (28062,12,2,131,191), (28127,3,3,1187,107), (28542,19,13,151,47), (28624,4,14,839,991), (28867,8,4,151,131), (29015,10,10,47,487), (29130,3,5,251,1051), (29199,7,3,179,199), (29266,8,3,227,163), (29307,3,2,199,131)],
   [(29345,8,14,307,179), (29498,6,9,223,179), (29547,5,2,151,211), (29618,12,2,43,107), (29880,2,10,607,311), (29891,10,15,991,283), (29894,8,5,883,919), (30096,10,1,463,163), (30115,4,2,607,1123), (30332,4,3,431,151), (30621,11,7,839,887), (31029,1,1,163,311), (31302,3,4,643,199), (31366,8,1,283,131), (31367,4,8,307,463), (31384,3,6,563,131), (31443,3,7,887,151), (31539,6,6,283,379), (31575,3,12,211,239), (31600,7,2,487,647), (31634,2,11,359,919), (32160,9,7,659,419), (32374,1,8,179,311), (32393,2,10,227,239), (32514,3,3,283,107)],
   [(32754,1,1,307,347), (32811,3,1,139,659), (32944,7,1,1051,307), (32948,2,11,751,227), (33566,11,2,307,683), (33729,2,10,179,599), (34065,7,2,463,643), (34359,2,7,131,443), (34947,4,1,827,107), (35232,10,4,43,191), (35426,6,6,131,239), (35733,5,8,199,67), (35776,5,5,467,911), (35819,2,7,491,983), (35909,4,4,107,719), (35931,2,2,131,107), (36178,10,10,43,223), (36613,1,10,1019,67), (36860,9,3,683,547), (37449,4,1,211,199), (37620,8,10,463,283), (37888,2,8,139,307), (37931,7,10,487,139), (38104,4,2,151,607), (38633,1,2,239,251)],
   [(38758,5,2,151,191), (38886,2,11,199,307), (39104,11,12,347,0), (39138,5,10,311,367), (39245,2,4,739,347), (39326,1,2,1051,907), (39349,4,12,307,0), (39431,9,4,443,179), (39827,4,8,607,751), (39847,4,4,167,107), (40070,9,5,307,227), (40139,3,2,107,251), (40334,5,7,479,547), (40459,6,2,227,599), (40590,9,8,547,563), (40749,2,8,463,79), (41022,8,3,311,131), (41313,1,9,367,607), (41324,1,12,179,0), (41501,1,9,239,167), (41959,1,3,251,151), (42006,7,4,839,307), (42209,6,7,223,227), (42269,2,1,199,179), (42360,28,4,59,131)],
   [(42565,7,2,751,107), (42603,1,7,439,719), (42793,8,5,43,1051), (42945,8,1,59,191), (43129,7,1,859,151), (43213,3,10,523,139), (43533,5,2,131,191), (43684,7,1,839,167), (44038,3,4,971,199), (44073,8,1,859,131), (44170,9,2,167,107), (44591,8,4,1051,191), (45337,5,11,607,0), (45629,5,11,131,0), (45778,18,9,191,1063), (45877,3,3,139,283), (46154,8,4,131,151), (46231,1,1,271,1031), (46363,8,5,107,271), (46645,2,1,139,211), (46865,11,2,47,307), (46901,4,10,311,0), (47234,1,7,131,179), (47687,1,5,587,463), (48029,8,3,83,107)],
   [(48097,1,10,347,0), (48398,3,3,1171,179), (48590,5,3,683,907), (48928,3,1,283,571), (49206,2,1,347,787), (49398,6,3,547,383), (49517,11,3,359,919), (49820,1,1,503,107), (50008,3,2,271,227), (50038,0,0,0,0), (50050,5,2,439,479), (50115,3,10,163,0), (50384,5,1,107,199), (50755,3,6,151,743), (50797,11,1,863,163), (50883,12,6,47,503), (51131,2,1,719,139), (51619,2,10,163,0), (51815,8,5,271,139), (51896,12,8,227,647), (52323,1,1,367,719), (52370,8,2,307,179), (52529,1,3,1063,151), (52556,10,4,379,947), (52585,2,1,727,491)],
   [(52746,1,2,191,151), (53282,12,4,1031,431), (53400,3,7,467,131), (53588,4,9,263,0), (53762,15,5,571,967), (54146,8,1,263,283), (54396,10,2,347,467), (54481,2,3,1019,139), (54758,2,4,347,211), (54765,7,4,271,223), (54905,2,2,571,331), (55111,4,2,191,967), (55143,6,3,223,383), (55178,3,1,719,251), (55410,15,6,1031,503), (55519,5,3,151,107), (55599,11,9,743,0), (56029,1,9,419,0), (56598,2,6,643,179), (56977,5,2,443,211), (57032,7,2,547,199), (57190,1,9,131,0), (57870,11,2,439,463), (58007,1,5,331,107), (58054,1,1,743,223)],
   [(58081,4,1,859,139), (58288,7,9,223,0), (58463,2,2,131,223), (58478,3,2,1031,239), (58521,2,8,263,0), (58575,1,5,223,251), (59096,1,8,139,0), (59345,15,8,107,0), (59633,2,8,227,0), (60348,4,1,227,179), (60701,7,6,131,383), (60808,4,8,383,0), (60912,2,4,983,563), (61041,1,8,439,0), (61131,1,2,367,227), (61258,3,8,251,0), (61620,21,1,43,1187), (62129,9,1,1103,311), (62258,2,6,907,271), (62262,2,8,131,0), (62416,8,1,163,307), (62641,5,8,347,0), (62732,4,8,283,0), (62782,4,7,439,167), (63263,4,5,919,863)],
   [(63640,7,8,223,0), (63685,1,3,643,131), (63947,2,1,883,211), (64024,15,3,347,199), (64190,5,8,199,0), (64329,5,3,311,179), (64348,2,5,211,251), (64533,9,8,131,0), (64757,16,2,331,431), (65096,1,5,163,467), (65407,16,5,43,439), (65477,9,1,43,151), (65809,8,4,719,131), (65962,4,8,1039,0), (66607,8,5,347,251), (66863,2,7,223,0), (66931,4,7,227,0), (67166,2,2,283,131), (67343,2,1,199,1103), (67595,2,3,379,211), (67690,8,2,43,131), (67717,1,3,211,107), (68124,1,1,263,631), (69511,9,7,131,0), (69641,13,5,47,263)],
   [(69899,8,7,227,0), (70082,1,2,647,191), (70314,8,4,211,151), (70385,2,2,367,107), (70406,2,2,359,311), (70539,18,6,227,139), (70931,6,4,167,163), (71017,1,1,263,719), (71142,1,7,227,0), (71347,4,1,139,419), (72417,3,7,283,0), (72436,9,4,151,991), (72440,1,5,139,547), (72474,3,3,739,367), (72627,12,7,571,0), (72675,4,7,251,0), (72707,14,7,47,0), (72722,25,5,467,199), (72964,3,3,179,479), (73349,6,7,191,0), (73986,3,3,211,907), (74070,3,1,523,463), (74098,4,3,719,191), (74342,4,7,947,0), (74542,13,4,67,151)],
   [(74610,8,1,311,439), (74689,1,3,587,131), (74692,7,5,107,431), (74707,2,7,107,0), (74824,5,7,223,0), (74897,12,7,43,0), (75107,3,3,491,503), (75250,4,3,151,223), (75480,5,4,347,199), (75539,8,2,79,199), (75876,11,2,547,1039), (75896,11,1,107,151), (76110,2,3,1171,239), (76234,9,6,167,607), (76325,2,5,251,719), (76607,1,1,467,211), (76754,4,7,167,0), (76781,14,7,503,0)]].flatten),
  (90737, [(35200,4,8,1087,167), (46878,8,11,43,0), (51227,5,3,379,239), (58480,3,3,199,107), (70118,17,7,499,0)]),
  (91109, [(12243,2,12,107,163), (29548,8,2,1063,127), (40587,4,3,631,919), (60762,1,3,239,127)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part342_ok : Checked (Cleared 24 31 checks part342) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part348 : List Entry := [
  (91543, [(21800,2,4,167,139), (29369,19,3,71,107), (41410,7,9,563,367), (48780,3,4,659,163), (56654,3,3,131,107)]),
  (91667, [(12900,3,16,167,179), (18181,2,4,163,599), (39508,12,1,107,223)]),
  (91853, [(8883,8,8,359,367), (26529,1,19,751,0), (39292,1,11,719,59), (49434,2,1,311,967), (54509,17,3,431,151), (56445,5,2,151,523), (61735,3,5,883,347), (65888,8,1,419,479), (74905,17,7,107,0)]),
  (92039, [(13098,3,13,163,127), (37350,4,13,179,0), (39527,9,7,251,131), (50895,8,2,179,307), (54635,5,9,191,0), (71722,3,1,151,127)]),
  (92101, [(18361,1,2,263,631), (27808,3,3,223,787), (44186,1,5,571,691), (66212,13,8,823,0)]),
  (92969, [(20295,12,6,131,251), (32400,7,15,127,827), (36406,3,3,163,107), (37542,2,2,199,251), (50619,6,9,179,127)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part348_ok : Checked (Cleared 24 31 checks part348) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part354 : List Entry := [
  (93031, [(24542,4,5,523,479), (25710,1,19,139,223), (31003,4,5,199,311), (36169,4,3,571,419), (39172,2,6,367,787)]),
  (93341, [(12280,10,4,127,1019), (17759,1,1,479,311), (24940,3,7,227,131), (28982,3,6,239,571), (53415,6,9,139,523), (76187,3,1,271,443)]),
  (93403, [
   [(9,2,6,683,163), (364,1,2,743,151), (754,10,12,883,719), (915,1,1,479,1063), (1056,4,3,199,727), (1230,6,14,1039,563), (1264,3,5,211,887), (1468,10,8,179,263), (1542,6,6,127,223), (2063,5,10,191,331), (2073,3,2,167,239), (2184,8,4,599,587), (2217,3,4,811,211), (2351,2,3,467,379), (2479,3,1,359,283), (3039,1,10,647,211), (3163,3,1,179,659), (3337,1,2,1063,379), (3756,9,2,107,127), (3962,15,3,179,883), (4173,5,4,151,947), (4434,4,2,487,211), (5222,24,9,47,163), (5638,9,1,1103,167), (5676,2,1,151,311)],
   [(5733,3,12,139,463), (5969,4,8,191,43), (6032,2,9,167,43), (6304,1,2,191,1063), (6364,16,4,631,367), (7234,6,7,419,379), (7361,8,17,43,139), (7437,1,2,359,599), (7945,4,3,223,199), (8239,3,2,331,263), (8371,1,7,227,379), (8601,10,1,163,631), (8706,11,2,227,139), (8817,2,6,127,239), (8858,5,10,107,139), (8909,9,1,79,127), (8938,2,3,163,227), (9898,8,4,43,359), (9977,3,11,1163,127), (10091,3,1,107,823), (10224,2,11,311,419), (10905,6,1,331,439), (11096,4,1,307,179), (11118,1,2,311,607), (11147,7,1,167,151)],
   [(12079,5,12,431,59), (12212,9,5,179,283), (12296,4,11,1019,107), (12361,2,1,163,1039), (13145,3,7,911,983), (13442,6,5,431,163), (13461,7,3,331,967), (13855,5,12,179,43), (14579,2,1,419,251), (14606,8,1,271,587), (14740,3,2,271,239), (15265,16,3,503,311), (15297,2,2,107,367), (15370,10,15,503,151), (16174,9,2,367,239), (16364,1,10,127,139), (16511,3,14,107,151), (16689,6,13,599,43), (17022,6,5,199,251), (17030,0,0,0,0), (17052,2,1,431,239), (17146,1,3,839,283), (17337,5,2,443,223), (17530,18,1,647,239), (17808,7,11,563,139)],
   [(17812,3,4,463,283), (17902,1,4,179,311), (18048,8,1,139,347), (18237,8,8,1123,487), (18320,1,1,239,659), (18516,1,3,887,503), (18527,4,4,179,167), (18839,4,3,1087,739), (18894,4,4,971,331), (18957,4,9,191,59), (19227,13,1,811,643), (19417,2,2,151,599), (19422,4,5,179,311), (19470,2,3,107,151), (19731,18,9,43,1103), (19889,3,1,239,587), (20296,5,2,1103,151), (20420,2,4,199,127), (20440,12,1,659,743), (20477,29,1,127,347), (20507,5,11,499,167), (20511,2,3,163,107), (20649,4,12,107,43), (20652,1,3,1019,1187), (20821,14,4,719,347)],
   [(21003,6,14,179,67), (21156,1,1,547,383), (21438,1,15,359,211), (22090,6,5,227,443), (22546,4,10,811,239), (22864,8,3,103,307), (23024,4,10,251,239), (23254,8,1,263,367), (23263,3,5,151,431), (23350,5,1,151,379), (23430,9,11,67,151), (23814,6,7,331,139), (24294,3,1,463,347), (24295,1,5,239,191), (24487,6,1,307,379), (24773,1,2,239,271), (24882,2,3,179,563), (24892,1,5,211,743), (25288,3,6,199,151), (25405,4,8,587,43), (25568,1,20,563,0), (26101,3,6,863,167), (26182,12,3,67,107), (26403,4,9,179,479), (26564,5,3,179,503)],
   [(27532,3,2,107,719), (27604,4,6,107,167), (28071,8,6,71,107), (28231,1,15,271,1123), (28581,2,15,263,223), (28628,1,2,631,739), (28661,1,18,751,0), (28726,6,5,263,367), (28872,2,1,811,643), (29035,2,1,919,379), (30434,1,2,167,1019), (30592,2,8,211,463), (30644,3,3,239,151), (30739,14,4,107,163), (31321,1,14,467,67), (31424,1,6,739,223), (31476,16,3,163,619), (31515,13,1,107,127), (31772,2,2,467,151), (31911,2,1,547,283), (32434,4,9,151,43), (32596,1,4,1171,631), (32768,7,2,463,419), (32834,7,16,179,0), (32857,4,1,443,107)],
   [(33093,4,2,431,127), (33366,5,11,179,167), (33569,6,5,163,383), (33970,3,4,167,263), (34128,8,12,587,227), (34136,6,1,199,659), (34309,3,1,179,127), (34371,6,4,463,499), (34396,12,2,191,211), (34553,1,15,107,0), (34869,20,7,283,743), (34890,3,1,151,107), (34949,3,1,547,419), (34987,4,4,107,647), (35097,3,3,263,739), (35174,1,1,307,751), (35485,11,11,79,359), (36011,7,2,271,239), (36096,4,2,139,199), (36278,3,14,179,0), (36298,5,1,727,211), (36588,4,1,839,643), (36648,1,8,263,191), (36852,2,5,223,491), (37172,5,6,359,179)],
   [(37195,6,7,751,163), (37228,1,3,107,263), (37238,4,4,127,107), (37318,4,4,1087,947), (37709,6,1,647,311), (37774,9,3,223,139), (38207,2,1,883,107), (38434,6,5,151,127), (38776,0,0,0,0), (38855,7,5,191,571), (38952,3,2,431,107), (39059,3,2,691,107), (39469,5,1,499,1019), (39689,1,9,107,443), (40091,7,2,1039,523), (40406,1,3,571,691), (40612,2,13,307,0), (40812,4,4,1103,463), (40880,6,2,659,463), (41070,3,13,223,0), (41358,20,3,227,211), (41365,6,1,1151,823), (41366,12,3,331,127), (41548,1,1,571,127), (41876,6,1,263,139)],
   [(42009,4,1,683,811), (42059,11,1,359,107), (42451,11,3,83,347), (42651,8,8,139,307), (42784,14,9,739,599), (42805,1,2,383,971), (42828,1,3,443,587), (42962,1,11,179,79), (43162,13,5,139,683), (43320,1,9,179,1087), (43335,7,12,883,0), (44119,1,2,151,619), (44316,13,1,307,211), (44461,4,1,503,887), (45355,8,3,911,167), (45455,2,1,347,331), (45574,1,1,107,487), (45777,13,1,347,919), (45947,7,4,199,127), (46091,2,4,199,739), (46817,16,1,227,383), (46860,6,10,139,199), (47061,14,6,251,283), (47076,2,2,107,179), (47367,9,1,199,191)],
   [(47729,10,7,647,367), (48197,4,5,619,1151), (48312,12,1,443,199), (48331,2,3,179,107), (48341,4,5,311,643), (48465,15,1,47,163), (48547,2,5,163,199), (48770,3,9,199,151), (48781,13,9,479,107), (48786,6,2,127,631), (48819,2,2,523,227), (48848,5,4,503,191), (48885,3,9,907,547), (49245,2,2,227,167), (49408,5,3,743,283), (49487,15,3,103,271), (49540,7,6,331,271), (49546,3,1,491,271), (49857,1,2,151,127), (49966,2,2,347,599), (50510,5,3,223,127), (50516,10,10,71,0), (50635,11,2,167,227), (51617,1,10,163,0), (51686,3,5,563,827)],
   [(51860,3,5,751,271), (51884,15,1,167,139), (52030,3,4,179,139), (52107,4,10,107,0), (52245,6,4,199,431), (52327,1,2,907,107), (52400,0,0,0,0), (52703,3,1,251,163), (52756,4,1,1039,211), (52782,4,8,167,307), (53116,4,10,167,0), (53139,7,8,263,331), (53173,10,6,127,211), (53683,2,6,619,743), (54232,8,7,719,271), (54276,5,7,127,463), (54333,1,1,739,151), (54555,11,1,379,523), (55100,6,4,223,167), (55135,9,3,839,191), (55442,9,7,47,991), (55585,3,9,283,0), (56132,2,1,167,211), (56248,8,1,199,239), (56602,8,5,107,1019)],
   [(57191,4,6,179,547), (57281,1,5,607,239), (57299,11,1,607,191), (57309,6,9,151,0), (57792,4,9,167,0), (57904,9,5,1031,971), (58707,19,2,167,163), (58764,5,2,331,167), (59177,1,5,139,179), (59360,12,8,859,863), (59596,9,2,139,859), (59701,3,7,479,191), (59940,4,9,499,0), (60028,4,8,211,107), (60064,1,6,283,107), (60070,2,4,191,223), (60206,3,5,331,227), (60343,2,1,211,631), (60644,3,6,1039,419), (60673,7,2,199,107), (60945,12,2,191,379), (61280,14,6,211,311), (61445,2,4,283,547), (61706,21,3,43,107), (62135,11,1,379,499)],
   [(62281,14,4,487,167), (62438,2,2,487,167), (62650,8,7,307,127), (62858,4,7,479,523), (63105,7,7,367,199), (63219,13,2,167,379), (63314,2,4,1019,727), (63391,5,3,367,167), (63468,5,7,167,179), (63684,21,4,43,503), (63770,4,8,107,0), (64671,3,2,823,359), (64672,7,1,647,139), (64775,3,6,211,599), (65460,1,6,751,239), (65526,4,8,271,0), (65996,3,7,151,503), (66003,4,2,239,587), (66251,2,2,211,379), (66326,3,8,619,0), (66483,1,5,227,883), (66738,7,2,439,599), (66798,1,3,439,751), (67033,24,7,83,631), (67553,17,5,67,983)],
   [(67594,5,1,283,359), (67672,1,2,127,163), (68584,1,6,431,263), (68618,14,2,751,907), (69091,7,2,431,643), (69139,3,2,563,163), (69273,2,2,139,739), (69358,1,8,487,0), (69699,1,4,503,379), (69785,1,3,1151,251), (69994,4,8,1163,0), (70354,6,1,199,223), (70458,10,4,227,127), (70589,1,3,1031,419), (70606,2,2,151,163), (70672,2,1,359,787), (70833,5,2,991,263), (70954,3,8,743,0), (71044,2,7,107,0), (71603,8,1,43,167), (71624,10,1,263,191), (71767,2,7,383,0), (71769,15,7,223,0), (71773,2,7,331,0), (72051,12,7,463,0)],
   [(72134,14,3,43,191), (72193,17,3,499,359), (72422,6,5,1031,587), (72615,2,7,739,0), (72713,5,3,359,491), (73016,5,6,983,487), (73467,7,7,179,0), (73512,7,1,463,283), (73874,1,4,199,983), (74084,8,7,347,0), (74209,1,4,647,263), (74724,1,7,239,0), (74777,1,7,251,0), (74912,2,4,311,163), (75335,12,1,443,1123), (75373,3,1,1103,599), (75534,1,7,107,0), (75723,2,2,1087,599), (75805,8,7,587,0), (76087,11,7,263,0), (76139,18,3,103,163), (76192,1,1,167,107), (76643,3,4,751,167), (76798,1,5,211,499), (76929,2,7,107,0)]].flatten),
  (93589, [(4515,6,2,127,167), (5192,6,1,883,151), (8833,3,10,223,107), (13768,6,6,359,139), (14523,2,4,167,919), (23290,10,1,239,191), (40979,4,1,911,151), (43258,2,3,523,919), (63691,2,3,107,151), (67592,3,5,967,863), (76712,13,7,1091,0)]),
  (93713, [(428,2,2,419,227), (36291,1,3,463,223), (37649,1,2,643,131), (39574,2,13,523,0), (47171,2,3,1091,167), (56161,3,2,883,907), (59989,8,3,307,131), (66755,1,1,1031,919)]),
  (94147, [(30286,7,1,167,367), (33727,5,4,227,107), (37319,6,13,131,239), (48200,6,4,863,163), (50008,7,1,307,271), (58569,2,8,463,131), (62669,2,1,127,563)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part354_ok : Checked (Cleared 24 31 checks part354) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part360 : List Entry := [
  (94271, [(34547,1,9,251,47), (47286,4,11,151,0), (50399,2,1,139,107), (53526,14,3,131,227), (57602,10,4,43,311), (60716,6,2,571,179), (64903,3,4,571,307)]),
  (94519, [(1290,10,8,367,683), (7242,4,7,331,163), (18962,3,4,163,439), (32914,8,5,43,431), (36747,7,13,571,131), (47446,2,3,127,271), (57698,2,8,719,311), (69052,2,1,499,191), (70059,1,4,151,239), (72799,3,6,223,107)]),
  (94643, [
   [(130,7,3,647,139), (1652,7,4,139,163), (2710,8,6,311,167), (3572,8,5,79,179), (3714,4,2,107,131), (4102,2,2,907,1171), (5949,1,1,347,863), (7275,3,11,499,199), (8982,4,1,631,199), (9058,2,14,911,107), (9400,14,12,431,211), (10184,10,2,47,547), (10444,1,2,503,127), (11174,1,11,131,47), (11502,0,0,0,0), (13875,7,5,839,367), (16268,14,5,631,127), (18719,6,6,1039,367), (20733,11,8,239,967), (21291,5,4,467,179), (21553,3,6,179,443), (22696,4,3,587,887), (23242,9,11,367,67), (23794,11,2,47,199), (25871,5,3,251,359)],
   [(26314,5,4,331,359), (26461,6,9,907,1019), (28973,5,8,139,379), (29044,2,4,331,211), (30438,3,2,199,131), (30648,1,2,307,271), (31007,1,7,179,1039), (31870,5,8,179,683), (32668,1,4,347,271), (32733,9,4,191,251), (33867,0,0,0,0), (39016,2,10,947,563), (40136,1,1,179,1123), (40682,2,13,199,0), (41689,1,5,167,1171), (41740,7,3,827,283), (44843,11,5,151,127), (45544,1,7,199,919), (45627,1,3,131,1103), (46673,2,3,887,211), (48538,1,11,139,0), (48790,5,5,839,271), (49163,2,6,227,487), (51364,6,5,811,191), (51444,4,1,643,131)],
   [(54162,2,1,239,127), (58179,0,0,0,0), (59316,8,2,107,739), (60170,5,9,463,0), (62456,1,6,1019,967), (62829,3,9,479,0), (63429,4,2,223,227), (63873,2,4,263,1039), (70032,1,8,443,0), (72066,7,3,179,499), (72340,7,4,587,151), (74009,2,7,467,0), (74010,8,1,1151,1103), (74190,9,3,179,263), (76380,3,1,563,167)]].flatten),
  (94891, [(4085,3,4,163,443), (4463,1,1,131,863), (15867,1,9,599,947), (32526,4,8,163,179), (37177,1,2,463,383), (58986,3,9,743,0), (66801,11,1,47,131)]),
  (95077, [(6388,1,2,179,227), (37236,1,5,683,971), (46978,7,2,571,907), (60551,4,2,727,571), (69938,3,8,251,0)]),
  (95449, [(30431,5,7,283,347), (40343,3,12,1031,131), (46794,6,1,347,283), (54819,5,2,139,107), (61770,11,1,443,151), (76110,2,7,491,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part360_ok : Checked (Cleared 24 31 checks part360) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part366 : List Entry := [
  (95573, [(11221,2,4,607,379), (12645,2,2,151,251), (16501,2,4,211,739), (16877,5,3,191,887), (23500,8,4,271,151), (32073,6,15,431,127), (38950,1,11,271,191), (67379,16,5,139,227)]),
  (95759, [(7611,1,5,271,263), (9471,4,3,139,107), (31330,3,2,439,631), (47559,1,1,431,379), (56317,1,1,1031,311)]),
  (96379, [(86,4,8,971,467), (15421,10,4,307,151), (29581,1,1,239,823), (54387,2,5,307,163), (72759,3,8,379,0), (73960,5,3,1151,1019)]),
  (96689, [(20060,8,2,131,163), (28524,2,1,263,139), (36224,2,2,131,139), (41120,1,1,199,463), (50381,1,1,919,283), (53492,1,3,251,971), (64543,5,4,1151,383), (74757,5,2,167,1019)]),
  (96751, [(5834,3,6,331,211), (19271,2,2,823,751), (25241,5,7,1187,239), (28350,2,8,1151,43), (32484,13,7,163,1103), (38587,5,8,563,307), (39891,1,3,199,947), (50557,1,5,1019,383), (67964,1,4,211,191)]),
  (97247, [(4045,4,11,859,251), (30014,22,1,47,263), (42719,3,1,239,1051), (48919,8,12,127,0), (54097,2,4,983,199)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part366_ok : Checked (Cleared 24 31 checks part366) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part372 : List Entry := [
  (97619, [
   [(612,5,3,659,251), (4730,4,10,263,107), (6653,9,5,179,463), (9854,2,3,347,787), (9885,11,16,691,71), (11880,5,2,443,107), (13512,2,1,163,503), (13978,8,1,563,239), (18318,15,3,107,271), (24780,5,1,107,211), (26118,4,2,487,439), (26252,7,15,1031,503), (26896,3,3,1019,307), (27059,9,6,139,547), (29873,11,11,127,107), (31982,12,1,491,163), (32686,2,1,227,359), (32881,5,17,359,0), (34136,5,2,283,107), (34636,6,3,331,179), (35026,21,11,983,787), (36335,5,4,1091,523), (38366,4,2,1103,431), (38700,2,1,491,367), (40173,2,3,151,607)],
   [(41345,6,14,563,0), (43602,12,2,107,751), (44548,10,2,191,139), (46085,2,1,199,227), (47050,4,2,691,139), (47999,3,11,439,431), (48808,6,5,607,127), (50317,0,0,0,0), (51147,2,6,347,107), (51780,3,1,131,739), (52288,3,5,167,467), (54856,4,9,479,107), (55099,1,5,107,139), (55303,5,1,131,359), (55379,14,7,367,331), (55823,5,10,139,0), (56232,1,7,619,1103), (58024,4,4,251,739), (58522,1,1,139,523), (59217,1,10,139,0), (60337,4,3,587,503), (62453,10,1,139,199), (63013,2,2,1087,359), (64296,0,0,0,0), (64314,10,9,439,0)],
   [(64787,4,9,107,0), (65736,1,5,131,347), (71191,3,2,983,331), (74218,11,4,103,127), (74347,1,8,307,0), (75889,1,8,523,0)]].flatten),
  (98053, [(1323,2,2,191,263), (8342,5,11,1123,47), (21424,3,3,127,131), (37083,7,1,863,151), (42915,3,4,719,1123), (45626,1,9,107,487), (65644,3,9,179,0), (75599,6,7,163,283)]),
  (98177, [(11280,1,11,251,499), (16741,1,14,743,151), (19646,8,4,743,107), (20040,2,3,127,151), (20257,1,4,307,967), (29686,2,7,659,439), (34453,22,10,139,347), (43752,6,4,587,1163), (44368,4,4,167,251), (60903,8,1,563,179)]),
  (98239, [(13863,7,3,211,199), (13972,4,5,467,211), (15402,2,3,139,883), (19436,6,6,199,191), (22981,8,7,563,643), (26606,2,1,419,431), (35920,2,15,163,1087), (45338,5,4,163,223), (50901,4,2,443,139), (54980,8,6,43,127), (65119,2,8,107,43)]),
  (98611, [(10319,2,5,191,499), (20760,1,7,499,179), (21233,13,13,131,43), (21347,6,2,127,131), (35785,7,3,523,859), (45094,4,2,139,179), (58567,1,3,167,199)]),
  (98797, [(4582,1,7,127,239), (10466,15,6,151,811), (46055,6,4,263,463), (47252,10,5,283,563), (74593,6,4,127,283), (76634,6,4,179,271)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part372_ok : Checked (Cleared 24 31 checks part372) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part378 : List Entry := [
  (98921, [(14978,4,5,331,107), (28721,1,1,199,179), (32103,2,2,191,647), (52729,2,6,131,179), (65467,9,4,43,311)]),
  (98983, [(9005,11,3,439,131), (19965,1,6,263,283), (28484,3,3,263,151), (35920,3,16,827,0), (38950,4,4,359,107), (44514,3,2,251,239), (47558,7,1,607,547), (53441,26,6,127,191), (57354,1,3,499,347), (61756,1,5,251,211), (67209,1,2,151,227), (76927,3,8,179,0)]),
  (99107, [
   [(16,4,7,811,251), (43,1,15,283,179), (162,6,9,127,151), (176,1,10,107,151), (244,4,7,571,599), (327,9,4,191,571), (444,11,5,107,967), (448,3,5,131,367), (1010,6,9,131,191), (1077,4,6,379,167), (1226,1,1,127,359), (1368,13,3,331,107), (1386,2,3,719,131), (2243,3,6,503,271), (2350,6,12,239,443), (2725,6,1,1087,463), (2779,17,12,307,79), (2801,3,2,367,107), (2940,8,5,179,587), (3008,10,8,379,223), (3221,14,2,307,659), (3256,10,7,43,367), (3303,3,11,1091,263), (3305,5,8,499,587), (3371,6,6,379,443)],
   [(3465,2,8,239,163), (3530,2,5,419,179), (3540,10,9,503,751), (3589,2,7,647,743), (3594,14,4,383,107), (4178,1,11,563,43), (4497,1,10,523,883), (4691,2,5,283,251), (5334,3,1,179,283), (5462,2,5,151,883), (5504,6,5,223,347), (5522,4,2,179,487), (5533,8,5,331,307), (5803,1,5,419,547), (5833,7,1,911,1151), (5909,16,10,883,199), (6144,1,3,631,379), (6230,1,3,167,1103), (6587,2,15,227,43), (6700,2,1,223,347), (6702,2,1,379,211), (6751,4,1,499,383), (7435,1,8,211,127), (7483,8,1,47,227), (7783,5,2,883,419)],
   [(8045,10,1,47,127), (8137,4,6,191,887), (8201,0,0,0,0), (8571,11,13,367,127), (8627,8,3,227,683), (8909,6,2,163,167), (9401,21,3,199,239), (9607,1,3,163,107), (9958,3,7,191,659), (10158,3,2,619,239), (10536,8,10,59,179), (10566,7,10,1103,167), (10578,8,3,71,827), (10669,4,1,523,151), (11044,2,1,179,487), (11092,7,8,107,151), (11261,15,3,107,271), (11444,1,6,211,223), (11473,6,1,191,239), (11725,2,9,367,1163), (12169,5,3,107,251), (12257,2,8,151,47), (12463,9,11,487,163), (12470,4,7,647,167), (12508,1,3,223,167)],
   [(12528,10,1,599,191), (12609,5,12,131,43), (12656,1,7,127,347), (12727,3,4,811,239), (13199,10,1,619,107), (13226,6,2,107,1019), (13408,11,3,631,683), (13459,5,1,839,131), (13716,1,8,631,431), (13889,5,12,547,127), (13934,4,14,163,1163), (14147,3,3,107,227), (14358,3,1,863,727), (14442,5,2,743,499), (14608,5,21,191,131), (14748,5,3,151,131), (14788,6,3,167,199), (14899,5,10,151,311), (15055,6,3,727,227), (15222,2,5,271,431), (15636,4,1,827,683), (15892,2,11,191,179), (15946,2,9,607,659), (16356,12,3,131,983), (16412,2,3,439,163)],
   [(16780,2,12,107,43), (17287,2,1,839,367), (17626,4,2,239,251), (18053,3,1,167,379), (18231,3,9,127,43), (18403,6,2,1151,947), (18519,1,3,359,1039), (18613,2,8,199,227), (18730,5,10,479,223), (18922,1,2,167,359), (18963,6,1,167,659), (19186,3,8,263,887), (19229,1,7,151,227), (19317,3,4,191,463), (19862,11,11,359,251), (19904,3,5,271,571), (20188,12,4,151,523), (20710,1,4,523,331), (20817,2,10,167,239), (21243,9,2,43,491), (21389,17,8,1123,971), (21668,11,2,419,1187), (21887,22,1,71,191), (21955,1,13,967,131), (22184,8,4,383,151)],
   [(22913,7,20,263,127), (23562,8,12,107,223), (24016,1,1,379,787), (24166,9,8,131,163), (24256,7,14,439,227), (24259,12,1,163,151), (24418,8,3,107,283), (24795,3,14,331,43), (24901,8,1,307,311), (25192,2,4,439,263), (25365,8,6,191,127), (25471,5,4,227,131), (25815,7,8,199,43), (25929,4,19,599,883), (26017,11,2,107,883), (26315,8,6,967,907), (26461,1,2,467,359), (26728,6,3,239,199), (26790,1,17,967,107), (27029,2,2,127,379), (27119,14,7,151,199), (27377,5,12,907,151), (27584,4,4,131,167), (27639,6,6,443,599), (27846,2,1,883,859)],
   [(27974,5,1,179,283), (28132,8,5,971,131), (28158,9,9,79,911), (28170,7,5,191,107), (28235,9,3,479,883), (28253,2,5,263,1087), (28476,13,1,827,563), (28695,3,2,523,107), (28702,14,7,307,691), (29197,4,3,587,191), (29257,7,15,331,79), (29508,2,1,419,127), (29526,1,3,571,647), (29794,3,4,383,131), (29944,1,3,167,131), (29973,23,17,1051,43), (30014,3,4,743,631), (30110,3,4,727,127), (30193,4,2,227,107), (30356,4,6,643,191), (30444,1,9,271,167), (30770,6,5,179,223), (30836,2,19,307,0), (30911,21,3,107,239), (30916,5,3,359,191)],
   [(31180,13,2,127,251), (32214,1,2,127,839), (32342,8,3,211,283), (32579,8,1,43,431), (32584,12,3,43,239), (32642,2,5,151,379), (32932,16,17,619,0), (32989,5,5,887,167), (33233,3,4,647,107), (33423,1,2,151,127), (33507,9,6,647,523), (34058,1,2,227,127), (34146,9,17,223,0), (34959,2,2,499,179), (35088,1,6,431,211), (35553,11,5,307,107), (35647,1,1,227,307), (35690,2,1,223,359), (35977,2,9,607,499), (36134,5,11,311,211), (36175,14,1,211,1123), (36545,25,4,79,227), (36741,4,1,439,839), (36829,23,2,47,887), (36910,13,1,887,1151)],
   [(36942,6,6,443,359), (37224,4,2,239,227), (37295,7,1,271,859), (38694,9,10,167,131), (38780,16,15,47,0), (39527,3,12,463,43), (39531,11,9,547,251), (40068,15,9,43,263), (40200,1,2,263,131), (40284,3,9,151,251), (40377,5,1,431,107), (40843,11,13,43,619), (40938,1,1,467,127), (40961,6,7,223,163), (41066,1,1,163,1051), (41567,11,3,179,263), (41639,9,8,239,43), (41659,2,7,419,107), (41751,6,1,131,191), (41966,1,5,491,443), (41984,1,1,431,691), (42046,3,9,191,919), (42298,3,2,251,179), (42416,4,3,107,1039), (42436,2,6,211,163)],
   [(42577,12,10,251,179), (42582,24,5,307,479), (42785,1,11,151,271), (42979,14,1,491,919), (42984,2,9,727,367), (43457,4,4,311,659), (43917,3,6,199,191), (43960,13,1,619,263), (44196,1,5,967,283), (44673,3,5,571,751), (44898,6,7,107,239), (45069,6,11,431,179), (45145,4,4,643,499), (45406,13,1,79,107), (45458,12,4,1151,211), (45544,1,6,107,479), (45800,9,4,647,311), (46176,3,2,431,263), (46256,4,5,311,151), (46369,8,1,727,107), (47144,5,5,463,347), (47257,5,1,1063,131), (47408,4,2,179,631), (47615,9,1,131,379), (47675,4,9,163,883)],
   [(47959,3,1,107,659), (47996,1,9,443,191), (48578,5,1,563,443), (48588,2,11,1039,491), (48955,5,6,887,227), (50027,4,7,127,571), (50312,2,1,547,251), (50461,5,12,127,0), (50896,7,11,107,0), (51126,3,5,1103,251), (51225,9,1,107,127), (51390,11,5,619,151), (51930,3,2,311,347), (52014,5,6,167,991), (52392,1,7,107,199), (52418,9,11,43,0), (52568,8,7,131,263), (52756,2,8,911,131), (52804,4,11,347,0), (52922,17,1,431,359), (53056,2,7,599,127), (53492,16,11,683,0), (53621,1,1,431,971), (53872,7,3,883,227), (54573,1,5,1171,1151)],
   [(54780,3,1,151,443), (55054,1,3,131,311), (55409,5,9,839,199), (55506,6,3,131,263), (55605,2,6,263,571), (55888,6,2,199,727), (56047,2,8,151,911), (56213,3,1,211,107), (56459,7,9,251,47), (56883,5,1,631,239), (56911,8,4,1031,131), (57104,2,10,151,0), (57237,12,10,47,0), (57261,8,2,43,191), (57532,1,3,503,499), (57552,10,4,127,443), (57599,8,1,271,467), (57641,4,9,503,311), (57954,5,2,127,1123), (58114,4,10,227,0), (58161,2,5,151,571), (58614,2,4,151,131), (58703,4,4,347,863), (58754,6,10,239,0), (59297,7,2,887,107)],
   [(59361,10,7,347,479), (59367,8,8,127,367), (59451,4,3,239,263), (59555,14,3,311,463), (59684,5,8,191,107), (59788,1,6,947,383), (60182,8,2,727,547), (60296,4,1,179,211), (61005,10,1,43,787), (61078,1,4,479,911), (61150,11,6,47,307), (61344,7,5,167,743), (61404,5,1,503,647), (61538,3,1,127,359), (61712,5,2,659,907), (61758,15,2,271,107), (62151,1,4,271,131), (62356,11,1,443,307), (62421,8,2,43,227), (62557,1,3,107,983), (62575,5,6,1019,227), (62980,1,1,487,331), (63249,14,2,967,163), (63441,4,4,691,347), (63516,3,9,571,0)],
   [(63634,8,4,487,239), (63747,2,9,211,0), (63843,4,2,863,499), (63943,5,7,211,691), (64140,15,3,491,199), (64629,12,7,263,227), (64826,4,6,787,487), (65215,7,9,227,0), (65618,5,9,647,0), (65697,3,6,823,251), (65759,7,9,239,0), (65864,8,9,619,0), (66285,6,9,163,0), (66689,4,9,271,0), (66840,3,1,239,163), (67035,5,6,379,503), (67188,1,2,463,227), (67334,2,9,211,0), (67479,1,2,107,263), (67539,4,6,131,331), (67565,13,5,1091,223), (67975,7,2,127,271), (68118,19,9,727,0), (68504,5,4,151,1151), (68714,5,7,167,131)],
   [(69015,5,2,271,367), (69283,6,2,383,151), (69353,9,3,463,863), (69635,4,8,131,107), (69748,2,7,167,883), (69953,1,7,491,1103), (70237,4,3,359,1151), (70371,3,8,419,0), (70477,4,6,571,199), (70594,4,4,191,499), (70713,8,8,739,0), (71108,7,4,223,151), (71126,5,1,107,479), (71158,3,7,383,523), (71423,1,2,251,619), (71521,2,4,503,239), (71910,9,8,919,0), (71966,3,8,487,0), (72254,3,5,491,107), (72675,8,1,107,743), (72976,2,5,739,431), (73395,1,2,907,271), (73417,10,1,431,311), (73628,1,5,467,283), (73737,4,1,503,811)],
   [(73975,5,1,1051,107), (74282,5,7,211,199), (74310,5,8,131,0), (74375,1,4,859,191), (74640,8,7,863,887), (74965,3,6,179,307), (75035,2,6,127,283), (75053,3,2,431,1039), (75200,2,8,659,0), (75336,8,3,491,983), (75533,1,3,751,151), (75584,4,4,991,239), (75673,4,6,199,1187), (76159,2,8,1051,0), (76370,1,2,167,659), (76554,6,7,163,443)]].flatten),
  (99293, [(3538,3,10,139,79), (11118,1,13,523,263), (37229,1,7,439,827), (47102,5,7,571,167), (61110,3,1,107,139)]),
  (99479, [(486,6,16,107,71), (4515,19,6,331,547), (6004,5,6,383,743), (14197,6,2,311,283), (41348,4,8,179,443)]),
  (99727, [(9091,3,14,487,43), (25098,1,7,1031,263), (30917,7,19,131,0), (33905,17,3,127,1031), (49773,2,1,163,131), (57563,5,4,167,647), (57577,1,4,463,139), (65547,1,6,631,467), (66083,9,3,59,431), (68428,3,9,131,0), (73573,2,1,547,167), (76092,14,3,43,239)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part378_ok : Checked (Cleared 24 31 checks part378) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part384 : List Entry := [
  (99851, [(156,8,2,59,139), (903,3,6,167,251), (21411,3,10,659,587), (36510,13,5,1063,631), (67868,10,1,199,211)]),
  (100099, [(3640,5,3,107,131), (29011,16,4,107,179), (33800,5,8,211,139), (34842,8,2,263,139), (50433,6,8,367,103), (53916,9,2,419,211), (57174,9,1,787,139)]),
  (100781, [(20924,5,2,571,167), (21449,10,1,283,131), (54364,10,8,347,139), (54610,5,5,839,151), (57052,4,10,487,151), (73901,1,8,431,0), (74011,1,2,883,151), (74638,3,8,131,0)]),
  (100843, [(11006,1,6,1019,619), (29711,26,1,251,331), (31385,7,4,991,1019), (33675,10,2,251,223), (40849,1,2,563,919), (47262,3,8,811,863)]),
  (100967, [(4984,3,9,127,131), (25901,3,6,463,139), (33225,11,1,467,139), (42097,1,4,283,199), (45835,2,13,587,0), (55685,2,5,1187,787), (76246,2,4,647,1087), (76316,2,4,227,383)]),
  (101029, [(17241,13,1,43,163), (17673,5,12,179,47), (30315,2,1,139,191), (31383,2,6,367,619), (44846,3,2,131,251), (59993,9,3,199,139), (66900,1,3,419,631), (72756,2,5,971,547)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part384_ok : Checked (Cleared 24 31 checks part384) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part390 : List Entry := [
  (101401, [(6966,1,8,211,151), (23234,8,12,151,571), (25900,12,1,563,107), (26779,1,1,283,379), (40745,3,6,167,127), (42404,4,5,919,739), (60285,10,1,163,383), (64900,2,2,787,419), (67162,14,1,151,131)]),
  (102269, [(47363,7,8,199,71), (51094,2,12,127,0), (53726,6,2,151,271), (56640,2,2,179,131)]),
  (102331, [(9514,5,2,1103,223), (22972,2,1,619,283), (34175,13,6,443,947), (35984,2,5,107,251), (45486,4,6,199,151), (50247,1,5,107,419), (52799,3,4,239,167)]),
  (102517, [(14121,6,1,227,191), (20512,2,9,739,379), (32582,3,1,383,607), (36535,8,11,727,71), (57823,18,1,107,359), (60630,3,8,179,439), (69137,5,2,971,199)]),
  (102703, [(9227,7,2,223,179), (28154,2,2,239,491), (29017,2,1,563,131), (42359,19,3,1171,839), (60100,4,5,127,359), (64641,1,9,271,643)]),
  (102827, [(15401,3,2,211,1187), (51797,4,5,463,127)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part390_ok : Checked (Cleared 24 31 checks part390) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part396 : List Entry := [
  (102889, [(17974,7,12,139,307), (48665,2,12,607,587), (68245,9,6,463,191), (70464,4,9,127,0)]),
  (103013, [(8873,1,4,127,131), (10688,5,1,523,499), (14992,5,2,491,379), (19551,8,2,991,271), (46372,9,1,307,127), (65461,6,9,251,59), (67640,2,8,163,43), (72980,2,7,211,191)]),
  (103199, [(2694,4,14,571,127), (15101,6,1,911,359), (40635,3,10,223,107), (57759,3,1,467,971), (66068,3,6,383,1051), (76112,1,2,443,1151)]),
  (103261, [(536,9,3,179,523), (44408,1,7,311,547), (44603,2,13,163,43), (49494,4,5,1051,331), (51327,3,3,1123,659)]),
  (103447, [
   [(945,11,1,127,263), (2138,6,2,139,1091), (4386,3,11,131,191), (7519,6,14,443,131), (8010,6,2,163,443), (9597,15,1,271,827), (13148,8,20,211,839), (16827,0,0,0,0), (18490,1,12,223,743), (21083,21,2,43,223), (28982,5,3,179,263), (29897,2,4,131,827), (29927,3,4,151,331), (31110,2,6,967,163), (33024,1,12,367,151), (33452,9,1,227,607), (34460,11,2,43,151), (37861,6,8,139,1051), (37862,3,3,163,283), (39562,4,1,163,211), (39829,1,5,379,311), (41637,1,1,127,167), (43160,2,2,571,223), (44561,6,4,659,151), (47283,1,7,431,127)],
   [(47632,3,1,647,1103), (47685,5,10,139,191), (50269,14,4,227,743), (53202,1,4,571,239), (53631,4,2,239,271), (54903,4,7,991,127), (55093,13,1,167,131), (55444,11,5,43,883), (55531,8,3,43,643), (55856,6,10,359,179), (56347,6,5,283,499), (57435,2,6,571,463), (57686,5,7,1187,383), (61037,8,2,127,607), (63028,1,4,311,179), (63896,1,9,523,1063), (64336,14,10,547,0), (65521,5,3,163,823), (66452,4,8,139,563), (68318,10,5,419,467), (68988,3,6,691,179), (72019,2,1,487,659), (72901,1,4,211,827), (73553,1,4,499,151), (74845,8,8,547,43)],
   [(75748,4,2,163,499)]].flatten),
  (103633, [(49844,14,5,239,359), (67908,5,2,151,239)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part396_ok : Checked (Cleared 24 31 checks part396) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part402 : List Entry := [
  (103757, [(16082,7,3,719,107), (32850,6,8,167,283), (45919,2,1,619,467), (64750,9,2,43,263), (67157,1,4,839,131), (69724,3,7,1091,283)]),
  (104129, [(6791,4,2,1019,311), (11865,8,10,127,107), (13026,2,4,179,227), (18477,14,2,383,283), (19950,9,1,727,239), (22021,9,7,599,151), (22633,13,12,131,163), (35516,13,11,379,859), (39345,4,1,139,859), (41878,3,2,419,439), (45380,2,4,347,367), (46080,1,10,1123,311), (73894,9,3,863,887), (76119,19,9,163,0)]),
  (104191, [(7203,2,4,587,719), (16439,1,6,739,239), (20022,9,2,439,727), (37319,3,6,383,211), (55663,2,2,263,127)]),
  (104501, [(19893,1,9,751,43), (23214,4,4,107,263), (38980,4,2,271,523), (44187,5,9,107,47), (45525,1,3,139,179)]),
  (104563, [(36679,6,1,499,263), (62861,2,1,127,199), (64159,2,1,491,367), (64763,7,2,643,199), (74747,3,7,599,263)]),
  (105059, [(12668,9,7,883,127), (31623,9,4,191,491), (32355,1,5,127,743)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part402_ok : Checked (Cleared 24 31 checks part402) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part408 : List Entry := [
  (105121, [(875,2,2,199,179), (12218,2,5,199,139), (23968,10,1,43,151), (59981,12,1,607,307), (65902,1,10,331,0)]),
  (105307, [
   [(811,2,7,719,151), (1680,2,1,367,983), (5029,6,1,631,311), (9275,3,2,347,131), (10392,2,1,311,563), (10674,1,9,139,383), (11920,3,7,283,307), (13230,11,12,199,571), (14142,6,4,419,167), (15580,11,1,127,599), (17190,1,10,827,383), (17631,8,5,71,139), (17892,1,7,191,563), (18174,4,11,199,271), (18754,19,3,1123,151), (18777,4,3,151,127), (20196,10,10,223,283), (20892,3,4,251,139), (24193,5,1,131,911), (24369,8,4,643,271), (25051,6,7,151,131), (25427,4,1,131,239), (25674,4,5,191,271), (25733,3,1,167,487), (26403,4,12,751,251)],
   [(28559,1,7,311,647), (30188,2,8,379,107), (33574,4,1,127,179), (33763,5,1,431,151), (35631,4,18,431,0), (36595,3,5,127,107), (37365,1,2,619,227), (38282,5,1,271,907), (38370,9,3,347,563), (42814,2,2,571,863), (43131,1,2,167,599), (43945,1,8,571,139), (45003,7,1,223,251), (46819,1,1,131,619), (47516,8,3,151,191), (48663,1,5,239,827), (49023,2,2,367,199), (49192,0,0,0,0), (49444,16,7,811,179), (49532,9,3,179,223), (49633,5,5,251,1031), (50443,5,7,167,359), (50690,2,7,787,167), (51804,1,7,367,107), (52132,12,10,59,271)],
   [(54299,11,1,419,127), (55510,1,1,211,163), (56215,12,1,1031,283), (59295,1,4,599,1039), (59422,5,1,127,131), (60038,2,11,211,0), (60882,2,9,211,431), (61103,0,0,0,0), (61552,1,11,199,0), (65328,7,10,643,0), (65790,0,0,0,0), (67445,1,10,251,0), (67900,2,5,1187,131), (68100,7,10,523,0), (69640,1,1,571,131), (69969,2,5,431,991), (70392,8,9,107,0), (72379,16,9,47,0), (72808,1,1,439,727), (74584,9,1,151,107), (75506,15,1,47,139), (76129,1,1,467,1051)]].flatten),
  (105617, [(7298,2,7,227,379), (20390,2,3,331,223), (24169,3,11,367,47), (29028,4,4,347,167), (29954,5,1,479,631), (32336,6,7,587,971), (33964,1,1,919,223), (36080,3,4,911,379), (44771,8,14,167,419), (53566,12,7,47,167), (58406,7,3,463,367), (60943,6,10,487,167), (76904,16,5,467,223)]),
  (105803, [(158,8,2,331,487), (25913,2,4,151,1031), (34337,3,2,227,131), (41238,6,2,1163,1151), (45478,7,4,239,211), (60914,13,1,179,127), (64740,1,6,367,199), (67696,11,4,419,167), (75110,18,9,263,0)]),
  (106423, [(5246,8,7,587,347), (14931,2,9,743,127), (23838,3,1,223,167), (41510,10,2,107,863), (54782,3,2,479,383), (55883,2,12,167,0), (57099,2,1,887,163), (68748,18,2,643,151), (75766,11,6,71,107)]),
  (106919, [(1462,2,1,523,211), (6360,1,6,359,1163), (13321,2,4,163,127), (13412,3,3,1063,139), (29111,2,7,127,619), (36068,12,2,1103,163), (51858,19,1,719,907), (70341,6,2,743,251)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part408_ok : Checked (Cleared 24 31 checks part408) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part414 : List Entry := [
  (107167, [(774,13,8,863,179), (49236,2,5,359,151), (69067,7,10,251,0)]),
  (107291, [(11682,10,5,283,563), (24854,3,12,743,563), (29355,3,2,1163,607), (31781,2,4,691,883), (35050,1,5,787,503), (36232,5,1,199,863), (56600,8,2,251,379)]),
  (107353, [(1309,1,5,619,983), (10750,4,1,283,127), (23043,7,2,139,631), (32380,3,7,227,419), (33073,6,2,211,263), (62673,1,1,683,439), (64242,1,3,211,887), (71910,3,2,311,1163), (76324,1,2,191,1123)]),
  (107477, [(2544,1,7,1187,107), (7729,3,6,463,743), (8883,13,1,43,151), (31534,1,7,163,271), (32379,2,4,883,107), (36852,6,2,1051,839), (57235,8,3,419,911), (69916,4,8,607,59)]),
  (107539, [(34173,4,3,131,127), (45369,5,1,659,127), (53157,2,4,179,127), (57389,2,6,127,167), (58317,3,1,163,107), (64961,3,4,347,223), (76430,4,9,179,0)]),
  (107663, [
   [(229,1,1,419,107), (387,13,7,127,331), (694,2,2,263,163), (962,5,6,563,191), (1128,1,13,587,487), (1166,10,15,347,211), (1441,8,3,43,599), (1494,2,4,571,263), (1795,9,13,911,947), (2190,2,2,239,419), (3259,10,1,127,131), (3406,4,5,547,1187), (3440,1,8,311,251), (3698,1,6,227,1091), (3709,3,1,127,199), (4095,2,5,347,631), (4353,9,3,43,211), (4892,5,3,167,223), (5082,5,20,743,79), (5640,2,3,139,1031), (5641,2,5,131,383), (5837,7,7,107,691), (5927,24,3,47,971), (6063,1,1,223,227), (6203,1,9,1123,863)],
   [(6246,3,5,587,547), (6267,7,2,443,107), (6823,1,1,367,311), (6868,8,11,443,199), (7002,5,1,487,659), (7307,3,2,163,719), (7571,1,6,127,263), (7575,2,6,251,223), (8001,2,6,191,163), (8055,2,3,167,139), (8612,10,4,107,751), (8852,1,8,479,499), (9050,5,1,467,211), (9104,9,8,439,823), (9164,2,6,223,271), (9202,7,2,983,179), (9400,10,13,199,331), (9443,3,3,787,307), (9480,5,1,239,199), (9625,3,7,107,523), (10062,3,2,311,983), (10148,11,2,131,163), (10618,6,4,367,347), (10734,6,1,347,1031), (10949,6,1,431,211)],
   [(11059,6,12,251,587), (11266,2,1,911,479), (11642,8,15,227,491), (11949,8,1,199,443), (12422,5,4,131,167), (12447,4,1,251,167), (12978,4,8,347,251), (13601,5,1,131,139), (13806,10,4,887,587), (13964,4,2,167,191), (14216,1,14,107,439), (14984,3,8,499,1063), (15126,6,6,127,271), (15313,1,6,419,307), (15316,3,1,331,107), (15374,1,7,239,127), (15453,18,1,863,167), (15712,11,2,211,131), (15745,3,5,199,463), (15835,1,1,283,131), (15932,2,8,163,863), (15980,2,8,607,131), (15989,2,4,107,479), (16046,14,3,1019,727), (16163,4,8,179,379)],
   [(16168,2,3,127,383), (16374,1,1,1051,643), (16710,16,1,211,163), (16985,3,5,191,167), (16995,1,2,479,167), (17203,12,3,139,379), (17412,6,17,127,419), (18287,8,11,347,167), (18415,2,19,1171,131), (18650,8,5,211,191), (18800,5,19,199,211), (19049,3,5,619,107), (19207,2,15,463,163), (19275,2,1,479,107), (19312,3,2,431,191), (19350,9,3,191,263), (19548,2,3,823,251), (19754,2,1,479,271), (20006,5,1,107,1091), (20116,21,5,43,659), (20147,5,6,283,439), (20546,8,6,691,271), (20755,4,9,331,139), (20858,14,4,163,431), (21326,10,2,491,139)],
   [(21479,2,11,571,127), (21569,3,4,167,211), (21980,1,3,271,263), (22039,1,1,1163,787), (22047,17,1,491,379), (22059,3,2,563,127), (22524,3,2,191,131), (22985,9,1,131,439), (23404,1,6,691,383), (23627,1,4,523,619), (23640,9,5,131,467), (23729,3,4,379,139), (23741,1,2,827,1171), (24021,1,11,587,43), (24048,3,8,1039,1091), (24097,4,4,199,863), (25069,4,3,263,239), (25274,4,4,619,967), (25625,7,2,359,211), (25651,1,12,239,751), (25831,5,13,211,139), (25893,4,11,619,191), (26170,8,5,227,167), (26591,7,1,199,191), (26643,9,7,1123,211)],
   [(26789,8,5,599,919), (26812,2,2,967,251), (27171,1,6,491,139), (27213,6,3,223,587), (27658,4,3,167,383), (28397,1,3,823,607), (28413,5,9,491,43), (28910,2,3,251,631), (29068,3,2,439,367), (29235,2,4,211,199), (29559,1,1,419,571), (29945,1,5,107,811), (30154,12,5,59,199), (30315,3,1,823,743), (30716,4,7,311,139), (30775,4,9,227,167), (30831,4,1,167,107), (31261,4,8,199,167), (32307,6,1,283,127), (32759,7,17,127,523), (33000,5,21,367,0), (33102,6,1,131,1123), (33180,8,1,263,367), (33265,6,5,1031,227), (33611,4,9,127,839)],
   [(33887,8,9,127,179), (34277,0,0,0,0), (34549,10,9,787,859), (34690,7,5,419,547), (34835,4,1,503,1187), (35162,1,2,311,631), (35195,6,2,383,911), (35254,6,11,107,439), (35360,21,10,167,227), (35532,4,1,719,347), (35610,2,3,167,179), (35611,3,7,919,131), (35897,2,7,1019,223), (36582,6,3,587,463), (36834,5,5,419,131), (36937,16,2,223,331), (36974,4,8,331,479), (37319,1,1,167,131), (37437,5,11,307,43), (37496,2,8,107,271), (37561,8,7,43,263), (38023,4,3,643,191), (38319,5,1,311,419), (38797,7,5,131,359), (38804,13,9,139,607)],
   [(38938,5,7,467,379), (38948,8,2,463,631), (39006,1,1,359,191), (39093,2,12,859,631), (39385,8,17,239,0), (39474,1,2,199,487), (39809,5,3,563,107), (39895,10,9,739,131), (39978,1,5,647,131), (40254,4,13,211,1019), (40589,9,3,683,523), (40653,6,3,127,263), (41355,6,3,131,1123), (41359,10,11,127,443), (41918,2,7,347,223), (42692,6,1,163,571), (42809,3,3,199,827), (42856,1,6,211,107), (42952,3,1,127,131), (43287,7,8,107,163), (43403,7,16,503,0), (43494,8,5,131,947), (43573,4,6,487,139), (43694,13,3,127,223), (43851,7,2,347,443)],
   [(43929,7,5,107,163), (44075,5,1,467,787), (44231,12,6,347,971), (44276,4,8,223,131), (44343,2,12,683,163), (44688,2,7,383,607), (44904,1,3,163,647), (45225,1,10,191,683), (45272,2,10,163,131), (45293,4,1,163,139), (45343,3,4,751,1039), (45457,15,7,43,359), (45631,6,3,443,911), (45841,11,4,167,307), (46311,4,1,127,1171), (46454,5,9,607,47), (46478,3,1,547,263), (46687,1,5,127,983), (47125,7,1,263,271), (47245,2,2,263,971), (47432,23,6,251,227), (47501,1,1,587,523), (48023,1,4,431,419), (48106,13,4,571,163), (48117,1,14,239,0)],
   [(48418,11,6,83,547), (48800,1,12,503,331), (48925,15,7,1091,139), (48988,1,4,599,811), (49106,7,1,211,251), (49595,4,2,251,311), (49670,6,9,127,163), (50178,1,3,167,991), (50431,3,4,863,131), (50522,11,2,599,283), (50581,17,3,331,307), (50638,3,3,379,383), (50858,2,10,311,139), (51479,1,4,379,127), (51600,14,8,467,163), (51606,5,2,347,131), (51939,1,5,787,251), (51976,2,12,167,239), (52503,1,2,227,283), (52594,9,2,887,383), (52759,3,6,199,167), (53059,4,1,131,163), (53298,10,4,599,887), (53846,6,1,479,179), (54035,5,5,347,163)],
   [(54097,7,3,719,1031), (54390,5,13,283,0), (54412,2,6,499,107), (54484,1,1,523,647), (54718,1,6,439,239), (55051,3,1,139,199), (55073,4,5,163,911), (55192,5,6,263,131), (55422,7,3,359,239), (55595,8,3,1091,191), (55778,10,1,283,379), (55822,1,2,131,419), (55991,1,5,199,163), (56063,1,5,251,167), (56187,2,7,263,1187), (56307,5,9,131,439), (56337,8,8,439,379), (56447,10,3,83,739), (56495,5,1,167,983), (56647,4,6,499,1019), (57104,11,8,179,199), (57115,12,2,47,859), (57198,2,3,359,131), (58045,1,12,443,0), (58222,10,9,419,251)],
   [(58410,11,1,43,131), (58526,1,2,331,307), (58702,1,9,811,139), (58738,2,11,139,263), (58933,4,7,239,139), (59116,2,8,223,359), (59372,6,1,631,563), (59539,8,10,191,79), (59590,16,4,479,251), (60114,4,6,467,139), (60206,11,6,487,787), (60320,9,8,131,59), (60393,1,1,967,571), (60447,2,2,1163,347), (61091,6,3,467,631), (61611,6,6,331,131), (61754,1,1,1039,107), (62009,8,6,347,107), (62661,3,3,179,199), (62792,4,11,331,0), (62886,8,9,307,911), (63052,11,4,223,491), (63575,5,2,199,823), (64251,6,1,107,439), (64275,6,1,127,331)],
   [(64348,12,2,827,271), (64473,1,4,179,191), (64484,1,7,331,359), (64578,5,3,283,311), (64701,3,6,827,139), (65128,7,4,131,719), (65195,1,4,719,127), (65393,3,1,503,479), (65518,4,11,503,0), (65675,3,3,467,691), (65871,6,11,211,0), (65903,6,5,271,643), (65936,15,1,491,163), (66223,6,2,487,139), (66318,5,10,691,0), (66736,4,3,167,251), (66833,1,4,347,743), (67057,10,2,967,139), (67346,0,0,0,0), (67470,7,5,163,331), (67521,5,10,971,0), (67537,4,4,239,1087), (67773,1,2,607,443), (67940,3,3,107,131), (68062,11,5,443,811)],
   [(68612,2,3,479,431), (68620,1,7,227,911), (68773,7,5,683,139), (68886,15,2,211,223), (69081,4,10,331,0), (69247,1,7,743,523), (69325,2,1,211,419), (69558,2,7,179,491), (69601,6,4,107,883), (69837,9,2,467,139), (69891,5,10,127,0), (69958,2,1,211,439), (69972,9,10,163,0), (70165,3,6,227,263), (70176,2,3,227,311), (70273,4,3,227,563), (70387,1,10,647,0), (70589,7,7,907,643), (70784,11,2,59,163), (70923,3,3,491,523), (71050,1,2,139,587), (71087,5,10,283,0), (71122,1,6,479,419), (71194,3,1,727,251), (71650,8,8,239,127)],
   [(71730,7,10,379,0), (72207,6,2,311,271), (72211,6,10,443,0), (72275,19,10,47,0), (72697,7,3,367,719), (73178,3,1,127,179), (73369,8,2,563,379), (73392,16,2,271,163), (73398,13,2,43,587), (73678,4,2,227,331), (73823,1,7,719,487), (74144,3,2,647,547), (74155,16,1,71,199), (74315,11,9,107,0), (74476,2,5,983,727), (74697,1,1,199,523), (74744,4,5,347,503), (75339,4,8,191,419), (76030,2,2,271,311), (76357,6,1,1087,131), (76571,13,5,491,263)]].flatten)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part414_ok : Checked (Cleared 24 31 checks part414) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part420 : List Entry := [
  (107911, [(3093,5,6,151,647), (7609,6,16,251,211), (14758,2,1,499,131), (17619,5,5,331,443), (27560,11,2,479,1171), (29817,4,1,179,727), (33001,1,11,439,43), (44628,2,10,131,827), (45451,11,1,127,739), (50112,3,2,991,499), (50203,3,1,223,127), (55788,12,2,191,431), (57498,4,8,691,467), (59831,4,1,191,383), (60103,4,3,107,419), (65260,2,6,383,1187)]),
  (108221, [(5690,7,1,239,1019), (12309,2,2,191,127), (17315,1,1,991,563), (42884,8,1,547,131), (51184,3,3,347,443), (55803,12,4,367,919), (63640,6,1,599,199), (67996,6,5,331,1051)]),
  (108469, [(10085,14,1,139,619), (32859,3,2,131,251), (33182,8,1,139,643), (45238,8,6,103,1103), (48907,1,1,739,503), (53463,3,1,479,467), (76739,8,2,491,523)]),
  (108841, [(925,1,3,587,491), (41897,3,8,131,43), (53695,3,13,463,0), (67184,4,1,503,347), (71679,9,10,1063,0)]),
  (109027, [(13292,1,1,139,167), (16770,1,2,431,859), (17390,1,4,571,499), (25763,5,2,239,503), (32001,7,2,487,211), (47768,2,9,359,47), (57795,9,3,1031,139), (59161,11,12,431,0), (64751,7,2,163,151), (68028,7,10,983,0), (74914,11,3,307,599)]),
  (109337, [(18643,1,7,307,431), (28940,2,1,1171,1087), (39000,1,4,179,347), (46431,8,3,467,619), (62805,5,1,479,107), (67304,4,7,107,151)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part420_ok : Checked (Cleared 24 31 checks part420) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part426 : List Entry := [
  (109399, [(7028,1,3,199,179), (13716,7,14,431,647), (17759,1,2,179,887), (35767,4,5,283,419), (37926,6,1,167,223), (42830,14,4,131,127), (59059,10,3,263,311), (71091,5,2,107,167)]),
  (109523, [(23990,5,6,727,487), (26622,4,17,151,283), (43219,1,4,151,647), (43821,1,2,263,1039), (46499,1,5,631,787), (60015,2,3,443,283)]),
  (109709, [(2910,2,4,307,227), (18251,4,4,1087,179), (20816,7,15,127,947), (32981,2,4,151,607), (36765,7,4,227,211), (42505,4,1,827,199), (68400,4,2,467,1103)]),
  (109771, [(128,4,2,199,167), (27090,5,8,631,263), (45740,10,1,311,239), (66442,3,2,751,223), (70923,6,2,163,139), (73568,2,1,283,163), (76304,7,9,131,0), (76385,1,6,271,367)]),
  (109957, [(4522,4,1,191,163), (18696,4,14,523,43), (21399,4,11,139,263), (29451,6,8,839,227), (34931,14,7,79,127), (43559,6,7,223,727), (44812,11,14,311,419), (53777,5,6,463,367), (54842,5,13,131,0), (69146,6,7,911,887)]),
  (110267, [(46078,6,1,487,127), (51609,2,5,211,163), (59285,2,4,883,859), (62274,14,2,151,163)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part426_ok : Checked (Cleared 24 31 checks part426) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part432 : List Entry := [
  (110329, [(7290,14,1,107,911), (38175,4,1,1019,283), (44084,8,2,47,439), (57842,16,12,67,0), (59690,2,12,167,0)]),
  (110639, [
   [(999,5,10,151,223), (1823,7,11,491,139), (3527,3,2,239,191), (3852,8,3,151,883), (6527,3,1,647,127), (6728,4,1,727,739), (7910,3,5,263,151), (11461,10,2,887,271), (12049,3,9,227,239), (12871,1,9,439,359), (13804,3,7,239,151), (16144,2,5,227,607), (21434,5,4,563,239), (22090,1,8,439,67), (25243,3,8,1019,47), (26176,8,4,263,139), (26332,3,5,739,151), (29070,4,4,479,431), (29350,3,10,283,47), (37677,6,6,919,487), (37736,1,11,227,787), (38687,4,7,463,139), (39850,19,4,59,223), (40988,10,6,163,139), (41756,4,3,419,167)],
   [(42065,2,4,1103,263), (42084,14,1,487,659), (43957,3,2,359,107), (44086,9,2,167,151), (45376,4,10,607,223), (45768,6,1,991,139), (47011,3,6,271,1103), (47234,3,3,227,211), (48493,5,3,631,751), (48843,4,2,163,239), (50078,7,10,419,367), (50854,9,2,227,439), (50959,4,5,439,487), (51383,2,6,283,163), (51587,8,2,827,127), (51877,3,6,199,251), (53488,2,2,467,439), (54537,2,11,191,227), (56752,1,4,271,883), (57482,1,3,211,1031), (58260,9,12,107,0), (58684,12,1,227,131), (60658,7,3,191,919), (61775,5,2,379,263), (63128,1,8,179,139)],
   [(63410,5,3,523,1019), (66890,18,1,859,503), (68949,5,6,151,131), (70534,7,6,107,239), (71063,3,4,139,167), (71465,2,5,271,907), (73884,9,7,443,199), (74110,6,10,647,0), (75622,10,7,151,419), (75997,4,6,127,263)]].flatten),
  (110701, [(13766,21,2,107,439), (17951,2,5,607,199), (18371,7,2,503,599), (30042,26,1,467,151), (33216,18,11,107,43), (41151,2,12,151,79), (50290,1,3,151,191), (66672,15,10,151,43)]),
  (111011, [(36719,2,6,211,191), (46635,1,1,107,1151), (53009,3,2,167,431), (55965,1,1,199,1063), (57781,2,2,139,179), (61510,1,6,523,107), (75865,1,5,199,127)]),
  (111073, [(2444,13,2,607,107), (3912,4,3,631,107), (40128,2,5,131,139), (51768,3,8,179,127)]),
  (111383, [(3149,1,6,223,151), (10387,4,8,139,239), (33337,5,3,151,419), (42281,2,9,619,47), (49390,8,1,307,463), (58752,2,4,787,727), (62036,3,1,139,251)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part432_ok : Checked (Cleared 24 31 checks part432) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part438 : List Entry := [
  (111817, [(5117,7,1,563,211), (6533,4,7,1039,223), (10150,11,12,239,211), (14984,1,3,191,127), (27376,4,2,431,139), (40389,2,3,127,211), (46486,2,4,167,211), (48496,6,5,151,227), (61827,8,4,683,347), (66521,1,1,163,347), (69263,11,4,107,131), (74334,13,3,139,191)]),
  (112003, [(180,4,5,167,163), (1298,9,13,1103,163), (2296,6,5,487,107), (4322,2,3,131,947), (4841,9,8,311,151), (15630,15,1,199,383), (29015,10,3,151,1063), (44462,8,7,263,191), (58888,2,2,107,179), (59849,7,12,1063,0), (72184,11,4,1171,227), (72713,4,3,211,227)]),
  (112127, [(7269,2,5,139,823), (9933,8,6,599,419), (10136,4,8,367,283), (59718,2,2,1039,227), (62481,5,2,127,419), (66501,8,11,439,0), (74001,2,4,743,263)]),
  (112313, [(3971,5,2,487,107), (12964,2,3,131,479), (23530,2,1,283,743), (61639,2,2,727,827), (75975,2,1,131,1039)]),
  (112561, [(6627,1,11,283,1103), (7348,1,2,131,827), (9964,2,1,283,307), (18815,1,2,191,127), (28124,4,2,107,191), (28409,5,4,167,1163), (61864,7,2,223,379), (66375,3,5,1091,107), (67536,2,6,163,727), (67641,4,4,719,107)]),
  (112747, [(2633,4,4,991,139), (12427,2,5,191,431), (15858,1,1,659,347), (30080,8,2,199,367), (45607,5,13,443,643), (52754,4,4,179,223)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part438_ok : Checked (Cleared 24 31 checks part438) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part444 : List Entry := [
  (112933, [(29175,2,8,347,479), (44468,5,5,331,991), (66635,2,11,431,0)]),
  (113429, [(57497,1,13,283,0), (73474,5,10,179,0)]),
  (113801, [(3196,1,3,251,919), (8460,7,10,383,43), (18811,5,12,307,383), (35346,13,1,47,359), (37026,7,6,131,179), (41769,3,12,983,431), (51324,4,8,179,163), (55642,6,1,131,151), (58708,4,1,331,199), (60066,1,2,167,127), (62735,4,2,211,743), (68197,10,5,199,127), (74071,4,7,479,311)]),
  (113863, [(3687,9,3,139,919), (10061,1,19,131,227), (22131,5,11,251,43), (23256,7,9,383,751), (55708,1,11,647,59), (72127,8,11,419,0), (76005,8,10,59,0)]),
  (113987, [(8789,6,7,251,911), (23960,3,4,211,131), (56042,2,2,823,131), (56696,1,10,491,179), (59452,1,4,163,367), (62608,3,4,719,983), (72615,4,4,223,571)]),
  (114421, [(8800,2,9,503,107), (19237,3,2,139,167), (20421,2,5,127,1151), (20751,12,5,283,487), (22000,3,7,443,659), (28902,10,2,199,1187), (46260,2,8,163,227), (55965,1,1,523,919), (57754,3,11,823,211), (60113,9,11,739,59), (65430,3,1,127,811)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part444_ok : Checked (Cleared 24 31 checks part444) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part450 : List Entry := [
  (114607, [(8019,6,5,563,191), (15401,9,1,167,379), (28079,2,1,211,251), (30573,1,7,431,283), (46096,3,7,479,151), (51103,1,1,883,167), (72582,4,9,643,139)]),
  (114731, [(8891,3,8,599,619), (12269,5,3,191,439), (20812,1,3,1091,347), (41485,7,8,719,211), (54111,9,2,463,751), (71638,1,4,691,503)]),
  (114979, [(6986,4,8,659,523), (21479,8,1,131,587), (38829,9,8,83,151), (55436,8,14,179,0), (56179,2,3,131,479), (70970,7,5,487,139), (75787,3,6,563,239)]),
  (115103, [
   [(1804,5,2,367,211), (1882,1,11,191,127), (2055,4,2,911,139), (4687,9,1,191,227), (5762,3,13,199,419), (7699,6,11,191,571), (9994,5,4,479,107), (10865,14,11,211,271), (11231,2,22,487,139), (11577,2,2,107,167), (13039,8,3,571,127), (17021,9,3,151,523), (17967,8,1,239,263), (20848,4,9,167,379), (25206,7,12,523,1019), (27072,0,0,0,0), (28471,1,12,367,607), (33032,6,2,491,211), (34728,9,10,347,107), (34840,3,1,127,107), (37186,1,2,199,467), (43285,11,13,139,71), (43595,1,4,239,163), (44280,4,5,443,131), (46344,1,2,431,311)],
   [(51191,3,10,887,503), (53977,3,2,227,307), (54032,2,5,991,419), (55077,2,12,151,467), (55789,0,0,0,0), (57539,7,4,179,347), (58483,2,12,127,67), (59305,2,6,151,283), (66333,2,1,139,947), (66975,0,0,0,0), (70045,3,7,211,263), (70149,2,8,683,151), (71659,6,3,359,499), (74663,3,4,139,227), (76081,11,2,311,307), (76913,8,2,367,227)]].flatten),
  (115289, [(14704,1,1,1051,107), (18847,3,3,151,107), (47807,1,1,163,379)]),
  (115537, [(1685,3,2,263,191), (30806,15,11,131,379), (44125,4,18,251,0), (58812,6,5,331,271), (64476,8,3,491,151)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part450_ok : Checked (Cleared 24 31 checks part450) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part456 : List Entry := [
  (115723, [(3194,6,5,443,139), (26370,6,12,179,211), (43052,3,1,347,463), (44973,2,6,211,191)]),
  (115909, [(11412,2,2,863,223), (41570,4,1,223,367), (48696,4,5,683,379), (51864,13,7,827,271), (55771,1,10,479,991), (65142,2,3,739,223), (67433,1,2,163,271), (68863,3,4,743,719), (72194,6,5,331,379)]),
  (116219, [
   [(29,4,3,211,239), (678,8,5,43,467), (829,2,16,263,107), (957,13,2,263,563), (1193,5,9,283,647), (1451,2,2,131,547), (1462,5,1,191,499), (2133,11,3,991,131), (2548,7,2,131,311), (2589,12,1,367,691), (2628,10,10,211,643), (2770,1,14,151,43), (2820,15,1,683,523), (3063,2,1,179,127), (3290,5,2,443,1039), (3362,16,10,283,43), (3491,1,4,167,751), (3531,1,13,827,71), (3724,10,5,107,347), (3763,7,2,283,431), (4483,3,14,251,211), (4870,4,1,563,359), (5064,7,6,643,107), (5250,2,4,131,863), (5278,9,2,199,127)],
   [(5311,1,3,1171,499), (5347,2,2,1103,311), (5422,6,6,107,263), (5473,1,18,1163,47), (5762,10,10,47,131), (6028,2,1,983,167), (6067,11,2,379,643), (6508,1,3,199,383), (6862,10,1,71,487), (7083,1,1,239,1031), (7303,2,1,271,743), (7500,5,4,151,359), (7886,4,1,179,251), (7984,7,9,179,523), (8161,10,1,223,191), (8195,5,1,467,1151), (8496,1,6,263,271), (8764,4,6,443,563), (8883,2,2,107,151), (8974,12,2,347,811), (9159,9,1,647,127), (9234,1,1,239,607), (9378,7,5,563,863), (9494,2,5,139,367), (9686,1,12,467,499)],
   [(10011,3,2,1031,331), (10148,4,6,643,383), (10500,1,2,131,863), (10673,8,2,367,331), (10776,1,11,283,47), (10815,1,31,419,43), (11001,4,4,211,751), (11455,9,15,1019,443), (11714,3,4,211,643), (11968,3,12,227,383), (12073,3,17,1031,503), (12096,3,6,307,643), (12148,7,1,1151,139), (12284,2,16,359,227), (12324,2,3,131,127), (12449,3,1,107,719), (12537,7,3,1087,683), (12676,1,15,167,43), (12784,6,4,223,191), (13084,16,1,1151,859), (13656,7,4,811,263), (13735,5,1,911,131), (13988,5,11,239,227), (14061,6,12,499,47), (14251,7,9,263,331)],
   [(14414,4,2,1187,139), (14827,7,10,151,283), (15074,2,1,307,439), (15187,19,9,211,67), (15369,3,3,151,283), (15458,7,4,1091,191), (15665,16,2,179,139), (15825,1,3,223,607), (16569,3,4,139,487), (16930,2,3,419,139), (17196,2,8,1151,199), (17582,1,11,179,167), (17638,1,2,127,347), (17746,4,5,199,1163), (17770,8,1,487,199), (18181,9,3,83,139), (18289,2,3,311,547), (18821,3,10,631,419), (18924,6,2,167,599), (19202,1,3,883,463), (19382,7,1,587,263), (19411,1,6,739,367), (19461,13,6,467,563), (19557,5,2,251,139), (19620,2,3,223,443)],
   [(20113,5,1,223,1163), (20232,8,5,179,379), (20277,3,3,487,467), (20526,9,8,43,191), (20545,4,1,107,179), (20915,7,14,199,463), (21082,17,1,211,179), (21155,6,6,823,359), (21385,3,4,983,139), (21639,2,1,619,223), (21641,5,6,631,823), (21830,1,2,227,311), (21844,2,8,811,227), (21939,1,2,107,191), (21971,3,2,131,491), (22460,3,5,419,307), (22919,3,1,151,499), (23435,2,9,107,487), (23765,3,8,191,607), (23865,1,2,107,223), (23876,1,1,863,271), (23923,3,6,599,199), (23936,3,6,131,383), (24011,6,6,191,223), (24700,1,2,167,139)],
   [(24734,2,3,619,967), (24842,7,8,463,907), (25021,4,20,947,223), (25370,2,9,479,599), (25422,1,3,523,211), (25636,1,4,503,199), (25689,1,5,227,463), (25705,7,1,179,1103), (25786,2,3,523,127), (25793,6,3,311,1051), (25869,1,8,167,223), (25886,3,2,751,443), (27133,3,6,139,223), (27434,7,4,787,491), (27524,6,17,719,199), (27615,2,7,127,691), (27658,8,2,479,443), (27664,6,6,347,863), (28006,3,2,587,283), (28012,2,17,367,719), (28053,3,8,151,127), (28399,14,1,439,1039), (28864,17,8,647,479), (28972,7,13,127,107), (28982,1,6,223,431)],
   [(29040,5,4,139,359), (29261,3,8,151,467), (29369,10,5,71,1039), (30217,2,4,439,379), (30936,1,11,131,43), (30948,2,7,367,331), (31179,5,2,491,271), (31650,4,2,947,139), (31782,13,2,967,311), (31794,6,9,283,127), (31892,3,1,283,127), (32024,13,3,839,443), (32242,2,6,719,107), (32404,4,2,307,311), (32654,1,1,491,127), (32657,12,6,47,439), (32732,14,1,47,823), (32951,8,3,311,151), (33014,2,7,823,199), (33208,3,2,919,191), (33678,3,16,643,107), (33725,1,3,151,263), (33826,20,6,443,263), (34112,8,2,631,487), (34142,3,13,199,607)],
   [(34147,3,3,751,331), (34335,5,2,307,211), (34468,3,8,743,367), (34480,1,3,151,643), (34572,4,2,127,971), (34863,8,10,43,127), (34927,6,2,467,191), (34987,2,1,131,271), (34997,1,4,131,211), (35334,1,4,311,239), (35471,6,3,191,331), (35977,7,3,211,587), (36002,1,11,239,379), (36044,6,4,191,499), (36135,9,2,43,947), (36292,1,1,151,523), (36381,3,10,131,907), (36468,2,1,251,659), (36868,6,19,223,311), (36946,2,3,919,139), (37031,12,6,131,571), (37062,7,2,743,283), (37130,4,12,107,43), (37141,1,2,647,271), (37492,1,1,359,739)],
   [(37741,6,4,919,367), (37792,2,1,307,263), (38399,5,1,223,347), (38605,5,6,127,443), (38794,0,0,0,0), (39079,3,1,983,1091), (39293,10,3,367,151), (39366,3,9,347,283), (39480,2,3,251,307), (39588,2,2,151,107), (39658,7,1,463,439), (40231,1,4,167,107), (40323,13,9,983,167), (40473,16,2,107,419), (40759,2,14,379,127), (40778,18,3,139,131), (40782,1,1,239,127), (41484,8,2,359,379), (41495,5,6,691,379), (41686,17,2,191,599), (42123,6,7,107,131), (42433,4,1,179,127), (42484,10,6,463,127), (42599,9,5,431,331), (42651,4,8,211,151)],
   [(42858,2,2,311,151), (43025,3,4,167,127), (43077,2,5,571,227), (43129,8,3,431,659), (43297,4,1,239,1063), (43663,7,2,811,347), (44014,3,2,107,179), (44021,4,2,131,139), (44046,5,15,439,67), (44129,23,9,479,179), (44333,10,6,919,107), (44433,3,1,311,491), (44653,9,4,359,307), (45117,13,3,419,107), (45197,1,2,127,859), (45451,1,10,127,907), (45518,3,2,683,211), (45692,1,4,211,127), (45843,5,7,839,331), (45872,5,5,751,547), (45932,2,10,571,43), (46325,1,16,211,647), (46383,2,2,151,887), (46870,1,7,107,719), (46902,3,5,251,331)],
   [(47010,2,4,251,439), (47075,8,8,43,191), (47113,5,3,1019,479), (47386,3,1,379,127), (47423,3,6,367,191), (47661,8,11,191,127), (48413,5,1,383,479), (48469,5,1,743,179), (48533,6,3,479,523), (48604,4,1,823,239), (48781,24,8,211,79), (48862,12,2,127,467), (49067,3,10,199,211), (49157,1,3,331,1063), (49274,3,11,571,251), (49364,3,1,107,179), (49884,11,7,659,587), (50121,2,10,271,47), (50434,1,1,499,127), (50495,15,3,1103,167), (50615,1,3,107,691), (50893,2,2,331,367), (51162,6,2,619,191), (51324,6,2,191,587), (51407,6,4,479,127)],
   [(51415,1,5,631,431), (51657,1,4,1151,359), (51931,1,2,139,683), (52145,1,1,1019,647), (52499,2,2,311,191), (53178,2,3,151,919), (53345,9,3,743,127), (53460,1,2,139,239), (53621,5,3,863,991), (53746,1,5,1031,227), (53776,4,4,499,211), (53821,3,1,139,131), (53896,6,4,631,479), (54025,3,13,151,127), (54644,1,10,239,167), (54879,7,1,191,127), (55164,13,9,1087,107), (55251,1,8,191,971), (55329,1,8,823,307), (55703,4,5,503,859), (55742,1,5,223,683), (55943,8,8,167,307), (56077,9,1,827,479), (56274,4,4,479,139), (56584,2,5,179,139)],
   [(56592,3,7,151,947), (56610,9,9,83,139), (56904,9,2,43,251), (56989,5,5,107,211), (57218,1,1,463,439), (57994,3,14,1187,0), (58338,1,2,151,139), (58480,4,1,823,367), (58515,7,4,599,1123), (58588,3,1,263,251), (58686,3,4,139,479), (58750,1,8,607,571), (58891,6,7,331,131), (59364,1,5,587,139), (59990,15,1,503,1151), (60339,8,8,127,43), (60544,3,8,683,83), (60622,8,1,1187,719), (60683,6,3,191,1171), (60800,3,10,719,739), (61117,4,2,683,283), (61296,11,3,967,883), (61357,7,1,127,179), (61392,3,6,191,131), (61567,9,4,251,127)],
   [(61631,1,1,199,967), (61642,5,7,619,131), (61668,11,13,251,0), (61963,9,4,619,367), (61996,3,4,439,223), (62044,13,4,283,839), (62467,1,1,619,131), (62797,4,6,307,227), (62939,7,3,131,139), (63047,5,6,1187,863), (63129,2,2,271,571), (63235,14,2,43,107), (63540,3,1,503,199), (63544,3,5,563,631), (63782,4,2,127,223), (63903,7,9,239,947), (64296,10,5,907,827), (64605,3,1,739,419), (64691,3,10,571,47), (64988,5,10,251,139), (65145,2,9,631,787), (65249,4,3,971,443), (65350,3,3,151,311), (65562,1,12,619,0), (65575,4,3,271,307)],
   [(65736,4,3,359,751), (65756,1,2,191,443), (65779,1,3,599,911), (66276,20,1,107,487), (66546,13,4,71,443), (66814,5,7,131,1087), (66877,2,2,107,379), (67136,3,6,311,151), (67308,8,2,691,523), (67409,9,4,131,107), (67674,1,9,823,443), (68912,1,11,107,523), (69090,6,1,227,191), (69393,3,3,131,311), (69433,6,10,283,271), (69570,9,6,739,1171), (69727,1,3,227,107), (69906,2,6,127,107), (69944,12,2,127,131), (70124,1,2,167,227), (70594,7,11,431,0), (70658,3,11,859,0), (70713,1,3,563,467), (70735,8,4,103,131), (71286,1,4,307,139)],
   [(71294,7,1,383,283), (71342,8,6,599,647), (71366,13,7,907,347), (71581,1,2,199,107), (71755,5,1,107,607), (72068,3,3,1019,523), (72466,4,2,431,251), (72799,3,2,131,359), (72854,7,6,199,503), (72860,17,8,647,191), (72894,16,1,107,311), (72927,1,1,1163,271), (73475,7,11,491,0), (73487,5,5,151,131), (73659,5,3,139,131), (73743,3,2,199,131), (73756,5,2,179,227), (73974,3,10,107,283), (74015,11,2,223,947), (74192,8,4,659,199), (74274,1,1,1187,463), (74465,5,11,1031,0), (74935,6,3,139,127), (75265,3,4,251,919), (75396,9,3,463,647)],
   [(75401,1,1,151,263), (75496,5,3,1031,743), (76209,1,8,367,1091), (76315,4,1,167,311), (76464,3,8,523,43), (76687,11,8,331,443), (76828,2,2,107,167), (76888,4,4,139,307), (76896,6,3,127,107)]].flatten),
  (116591, [(16666,8,11,127,547), (20066,3,3,107,163), (41304,8,4,127,1091), (46468,3,3,547,499), (48696,5,2,691,907), (52343,11,2,179,151), (58588,12,1,367,631), (66887,4,7,199,419), (71813,1,2,811,347)]),
  (116777, [(18706,1,2,211,223), (31916,16,6,523,419), (38044,10,17,263,43), (54575,10,12,131,311), (56587,4,1,139,947), (59755,4,5,167,823), (64150,2,9,439,139), (68304,2,6,743,523), (71922,19,2,163,191)]),
  (116839, [(12690,15,8,71,191), (14271,1,1,139,199), (24330,5,21,251,239), (44448,1,2,311,199), (44509,3,12,211,167), (47341,5,2,467,283), (53994,7,15,199,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part456_ok : Checked (Cleared 24 31 checks part456) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part462 : List Entry := [
  (117149, [(15124,2,15,827,71), (16512,3,4,199,431), (38305,4,9,467,223), (39526,6,3,179,131), (64158,6,3,283,863), (72574,1,1,571,1039), (74098,5,3,523,151), (74843,3,1,367,227), (76325,4,3,151,167)]),
  (117583, [(16759,6,1,659,139), (40373,5,6,131,1171), (50075,7,2,163,239), (57492,1,2,439,107)]),
  (117707, [(14271,10,5,43,191), (16387,2,15,383,163), (27289,6,9,167,367), (40828,2,2,131,563), (58665,2,1,587,271), (60727,7,8,167,1123), (75898,8,3,199,151)]),
  (117893, [(3579,2,2,163,523), (4238,5,6,191,719), (21365,14,3,151,443), (29455,13,2,151,1063), (32145,5,8,523,167), (42314,13,3,139,1063), (55551,3,6,283,191), (71977,6,6,491,191)]),
  (118451, [(20,3,6,631,503), (6403,6,3,491,907), (15483,1,5,127,107), (26063,3,3,491,179), (58080,2,1,131,227), (66761,1,4,647,719), (70993,4,8,563,907)]),
  (118513, [(18771,2,6,127,443), (22821,3,1,163,643), (29931,6,5,743,263), (38945,1,5,1163,311), (57058,7,9,487,463), (63554,4,8,787,743)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part462_ok : Checked (Cleared 24 31 checks part462) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part468 : List Entry := [
  (118823, [(2103,4,5,739,599), (3994,1,14,863,139), (12357,7,4,163,127), (23263,9,1,251,167), (25601,8,1,107,167), (36464,1,1,271,883), (61740,1,6,167,571)]),
  (119071, [
   [(301,3,6,503,331), (735,1,5,971,239), (1155,3,6,227,211), (1250,3,9,151,59), (1281,4,6,179,907), (1392,2,1,223,127), (1962,9,8,127,503), (2151,8,17,271,151), (2167,11,18,139,71), (2233,1,1,1039,307), (2280,6,3,227,251), (2397,2,9,139,43), (2485,8,4,131,139), (2620,7,4,199,283), (3366,5,4,607,151), (3660,1,6,347,163), (3808,6,1,107,607), (4218,7,13,719,107), (4688,8,1,479,691), (4954,5,2,127,307), (5357,13,2,83,199), (5376,3,10,643,431), (5484,2,13,307,347), (5504,11,2,743,439), (5546,14,2,263,607)],
   [(5564,13,3,367,983), (5775,4,5,647,283), (6043,19,6,211,599), (6122,11,10,211,263), (6148,8,1,1151,839), (6301,5,2,631,271), (6365,9,12,367,547), (6372,3,2,163,283), (6407,7,3,827,587), (6489,11,2,127,307), (6702,9,7,223,139), (6715,8,5,43,1103), (6763,3,4,211,523), (6880,3,11,139,571), (6983,4,8,191,163), (6984,2,1,139,379), (6991,1,5,439,359), (7278,5,6,983,1051), (7313,4,9,263,1087), (7561,2,3,467,191), (7697,1,1,131,223), (8084,7,3,499,127), (8104,18,5,47,139), (8171,1,1,347,967), (8319,9,5,151,179)],
   [(8416,3,1,523,131), (8420,2,2,991,223), (8557,7,7,239,131), (8643,5,2,199,223), (8927,1,2,443,347), (9042,3,7,379,151), (9449,9,3,191,739), (9826,8,5,823,211), (9993,2,4,239,251), (10234,7,2,571,131), (10445,1,3,971,223), (10561,3,2,211,239), (10704,1,10,271,379), (11748,4,12,643,683), (12209,8,2,151,379), (12640,4,5,151,839), (12845,3,7,1087,191), (13189,7,1,131,787), (13219,1,9,523,211), (13287,3,2,107,571), (13400,1,2,947,107), (13490,12,5,367,491), (13741,2,12,827,43), (14181,1,11,107,43), (14412,8,2,43,127)],
   [(14900,6,8,487,307), (14964,14,5,83,223), (15222,4,1,467,139), (15369,15,6,107,223), (15375,2,9,491,223), (15417,11,3,367,1087), (15435,6,2,683,719), (15460,8,5,251,1051), (15524,11,15,227,419), (15567,6,29,463,227), (15762,2,7,523,131), (15883,6,1,967,131), (15957,5,1,643,947), (16402,12,2,43,883), (16413,9,9,107,59), (16632,21,1,347,127), (16863,1,6,727,163), (16940,8,3,347,683), (17028,5,3,631,139), (17221,2,9,1039,199), (17537,1,1,283,239), (17673,7,9,271,191), (18033,1,1,107,727), (18130,4,2,631,227), (18209,3,2,107,239)],
   [(18452,6,11,139,1019), (18833,1,3,139,151), (18936,1,3,743,619), (19081,5,11,211,367), (19176,14,3,67,883), (19350,10,8,239,151), (19526,8,20,223,127), (19567,2,2,179,151), (20017,1,17,251,43), (20122,7,1,647,1187), (20236,1,1,1187,359), (20303,4,7,283,479), (20421,1,9,887,727), (20448,2,8,151,739), (20598,7,15,107,223), (20614,1,5,863,139), (20636,3,3,971,419), (20662,1,1,151,487), (20744,5,2,131,1187), (20824,7,1,251,227), (20856,7,1,151,211), (21197,3,1,139,443), (21292,5,3,887,127), (21414,15,7,431,419), (21647,3,1,1031,131)],
   [(21691,12,5,43,307), (21844,6,3,211,131), (21930,3,4,503,523), (22028,6,7,199,151), (22231,2,2,107,587), (22523,3,1,127,379), (22895,12,8,43,743), (23067,3,2,739,307), (23189,12,8,151,307), (23263,3,6,463,107), (23264,4,1,787,163), (23326,2,4,179,131), (23565,3,2,467,107), (23733,5,12,311,643), (23843,1,3,163,503), (24252,6,1,1051,127), (24600,3,2,367,499), (24658,1,7,163,487), (24746,4,6,191,1031), (24830,2,9,619,367), (24933,2,8,379,67), (25058,11,2,227,199), (26049,5,10,179,47), (26153,6,3,311,211), (26348,9,2,251,311)],
   [(26488,2,18,151,47), (26549,9,4,223,479), (26978,4,1,131,463), (27116,1,9,911,179), (27199,4,10,787,823), (27400,4,7,139,331), (27460,8,1,151,283), (27716,11,1,263,571), (27736,5,10,307,1063), (27824,9,6,331,443), (27891,4,2,151,227), (27966,3,7,503,839), (28002,1,4,131,211), (28416,7,5,227,347), (28509,2,2,307,127), (28574,1,2,283,131), (29128,3,9,239,263), (29459,2,1,131,127), (29620,4,3,659,107), (29783,5,5,131,271), (29812,4,4,211,127), (29861,8,2,71,283), (30032,1,24,347,83), (30639,2,6,419,367), (30718,14,6,223,163)],
   [(30724,3,8,563,251), (31072,9,4,107,1063), (31367,7,4,227,587), (31410,3,1,283,199), (31442,4,4,587,1151), (31509,4,13,263,271), (31731,6,4,151,331), (32606,4,4,179,127), (33041,3,5,367,811), (33047,6,9,139,271), (33154,5,13,227,199), (33192,7,6,211,131), (33778,5,12,191,163), (34669,7,1,211,643), (34851,13,7,727,971), (35326,17,1,739,163), (35561,4,9,599,139), (35820,2,8,107,467), (35861,10,3,1039,131), (35893,1,11,1163,563), (35952,2,16,563,223), (35969,5,14,1087,439), (36249,7,10,139,223), (36462,2,3,107,383), (36701,7,1,739,463)],
   [(36833,4,2,691,107), (37037,3,7,151,179), (38107,8,2,347,523), (38117,1,2,379,107), (38144,3,2,127,491), (38188,14,10,43,503), (38200,5,4,443,199), (38804,7,16,599,43), (38978,10,12,1039,127), (39433,1,8,107,151), (39508,5,2,191,107), (39714,2,5,379,199), (39763,8,4,991,107), (40049,3,2,127,283), (40076,1,6,359,631), (40203,2,6,367,967), (40403,1,20,367,0), (40658,19,3,163,139), (40934,1,3,139,251), (40939,1,8,563,47), (41226,1,3,311,739), (41536,6,5,811,439), (41712,15,7,251,347), (42156,7,1,659,199), (42299,3,4,787,379)],
   [(43025,1,1,491,283), (43129,12,7,47,503), (43423,1,3,379,107), (43442,18,4,163,607), (43476,2,1,131,163), (43480,3,17,499,163), (43682,1,18,691,331), (43754,0,0,0,0), (43977,5,2,619,211), (44134,3,1,151,107), (44228,2,9,607,67), (44840,3,5,163,659), (44917,2,1,131,967), (44999,5,13,1091,191), (45369,6,3,479,179), (46096,2,1,131,127), (46249,7,1,283,179), (46576,5,1,1063,367), (46676,1,7,503,307), (47129,1,14,859,1091), (47377,11,9,107,67), (47694,4,6,139,563), (47879,17,1,983,107), (48119,3,1,211,283), (48616,2,2,967,139)],
   [(48707,2,4,127,1151), (48899,1,6,151,827), (48913,9,6,743,971), (49022,2,6,347,227), (49063,1,16,107,599), (49086,5,5,379,419), (49161,4,3,199,491), (49168,1,17,223,0), (49204,3,1,239,307), (49557,5,1,479,991), (49622,1,7,239,587), (49803,1,6,823,179), (49825,5,7,151,163), (49880,1,1,463,227), (49896,7,6,347,211), (50055,7,6,887,307), (50202,3,3,107,179), (50349,8,7,251,431), (50693,2,14,107,43), (50719,8,1,163,967), (51194,6,3,619,1091), (51389,7,6,179,479), (51618,1,2,547,307), (51690,5,7,127,311), (51775,2,7,163,151)],
   [(51811,6,1,431,127), (51858,3,10,907,83), (52009,2,9,127,263), (52365,3,2,179,251), (52444,1,9,523,199), (52811,4,4,211,443), (52907,8,8,727,619), (52932,4,4,599,131), (53062,5,9,107,223), (54206,7,15,239,0), (54458,2,4,191,1063), (54523,3,6,571,139), (54676,2,6,127,131), (54722,4,13,227,107), (54743,1,4,223,107), (54972,12,13,283,919), (55023,10,2,139,107), (55356,2,6,139,251), (55725,2,8,179,311), (55789,9,11,107,179), (55848,6,3,463,431), (55876,4,4,179,887), (56224,1,7,139,127), (56448,6,3,211,827), (56717,7,1,251,1031)],
   [(56959,2,3,443,211), (57091,3,13,239,127), (57903,2,2,719,211), (57965,3,12,727,239), (57981,2,1,307,439), (58136,2,14,139,0), (58826,3,2,787,379), (58867,2,3,127,139), (58891,4,2,107,251), (59218,8,10,43,223), (59381,11,3,599,839), (59749,3,3,1151,1051), (60277,29,3,127,191), (60298,1,1,107,271), (60360,2,14,139,0), (60392,3,6,311,107), (60475,8,3,359,811), (60847,3,1,607,1091), (61599,4,3,1163,163), (61788,2,13,127,211), (62275,2,7,151,499), (62463,2,1,107,1151), (62760,6,1,127,139), (63704,4,3,1051,487), (63791,2,1,739,179)],
   [(63918,3,13,1031,0), (64109,1,7,223,139), (64371,6,4,251,1103), (64504,3,1,563,491), (64531,15,4,179,631), (65767,19,6,47,223), (66005,7,10,151,191), (66177,3,2,443,223), (66413,8,13,131,0), (66810,9,5,107,967), (67163,7,3,211,271), (67190,5,4,151,491), (67233,6,10,883,163), (67380,5,1,131,1039), (67435,6,2,379,107), (67904,4,4,419,107), (67972,1,5,311,199), (67992,3,4,151,179), (68050,3,3,659,1031), (68229,5,1,823,367), (68497,2,9,131,331), (68605,2,12,1063,0), (68694,10,4,587,263), (68801,2,3,347,491), (69164,4,6,163,1171)],
   [(69208,12,3,251,1051), (69348,7,6,619,131), (69377,4,1,107,991), (69477,3,9,1063,43), (70089,9,1,307,151), (70194,2,2,163,839), (70327,4,6,251,163), (70876,1,11,199,383), (70974,10,4,239,443), (71061,4,4,1051,263), (71063,2,9,139,127), (71140,1,7,211,947), (71487,11,12,163,0), (71939,2,3,151,227), (72130,1,3,907,263), (72286,19,9,307,59), (72304,1,12,151,0), (72395,1,5,127,619), (72949,2,6,107,571), (73080,6,2,263,139), (73104,1,1,359,251), (73135,2,4,251,163), (73142,8,1,211,163), (73275,2,8,263,47), (73983,1,6,131,139)],
   [(74048,1,6,443,967), (74134,4,8,179,223), (74259,1,11,199,0), (74472,14,3,59,211), (74992,3,1,283,139), (75100,3,4,199,647), (75327,4,11,719,0), (75549,3,3,211,263), (75576,12,4,127,227), (75595,2,4,743,131), (75703,7,8,107,179), (76048,4,8,643,47), (76122,6,4,307,911), (76583,7,1,587,199), (76603,1,1,131,431)]].flatten),
  (119257, [(81,2,3,179,263), (8365,2,6,151,947), (17702,2,1,1039,743), (19399,4,2,163,991), (24247,9,5,863,283), (25218,3,3,211,359), (37088,2,6,991,251), (46453,6,4,443,163), (52733,6,4,223,227)]),
  (119381, [(7370,1,11,419,223), (20210,10,3,563,587), (59875,2,5,1019,179), (61328,14,4,43,883), (68752,6,3,107,443), (69371,2,4,367,163)]),
  (119443, [(2703,2,1,163,151), (5505,1,2,571,1019), (10302,8,4,479,151), (12051,1,2,139,971), (20760,4,3,127,1123), (40849,19,15,191,43), (44250,8,5,67,283), (58469,6,6,599,179), (68476,1,5,191,1187), (72430,1,3,347,107)]),
  (119753, [(5777,6,2,607,151), (50258,8,1,43,347), (73256,1,9,307,1087)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part468_ok : Checked (Cleared 24 31 checks part468) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part474 : List Entry := [
  (120187, [(20223,1,6,163,211), (28324,1,8,107,499), (51389,2,16,167,619), (68997,14,1,127,439), (75798,4,3,1091,227)]),
  (120311, [(20684,3,7,659,127), (22059,2,2,131,919), (36871,2,7,379,211), (48028,7,10,659,211), (74232,5,4,167,263)]),
  (120559, [(13912,4,3,167,823), (32856,5,1,179,359), (44964,2,4,107,199), (49659,6,4,1063,131), (54700,7,6,163,1087), (64143,5,13,383,0), (69607,3,6,127,151), (75331,8,1,127,967)]),
  (120931, [
   [(224,4,1,151,167), (896,1,2,151,227), (1792,16,1,59,227), (1892,2,1,167,431), (3133,7,6,743,223), (3385,12,2,331,163), (4802,4,9,251,1031), (5657,12,13,163,283), (6604,3,3,359,131), (8191,4,22,199,163), (9746,1,3,223,179), (10375,0,0,0,0), (11320,2,4,151,1031), (16155,5,3,151,191), (16623,6,6,563,859), (17839,1,1,179,431), (21962,32,1,43,263), (22474,3,1,179,379), (24539,6,2,431,839), (26723,5,1,283,859), (27006,5,2,131,127), (27832,1,3,167,139), (29909,2,4,331,139), (31455,3,3,151,271), (35497,27,2,43,283)],
   [(37783,10,6,71,659), (38047,2,5,151,419), (41601,5,4,431,211), (42957,4,4,151,907), (46471,9,18,587,0), (46606,10,2,1151,107), (47366,5,1,263,467), (50703,1,9,107,1091), (50931,7,6,659,251), (51618,5,7,191,223), (55221,1,6,379,523), (55750,8,5,167,107), (59356,2,5,719,199), (59982,5,5,439,239), (61059,2,2,251,307), (62897,2,1,971,739), (66618,3,5,419,1103), (70832,3,4,227,631), (73477,12,2,127,251), (74907,11,3,479,659), (75971,11,11,263,0)]].flatten),
  (121117, [(8037,2,4,839,167), (13164,5,1,307,1163), (17312,1,8,251,47), (46255,8,7,107,647), (47115,9,4,199,167), (53156,4,3,211,139), (65562,4,6,199,131), (70852,1,2,163,367)]),
  (121241, [(47741,1,2,359,223), (61554,6,6,191,251), (66790,13,3,347,107)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part474_ok : Checked (Cleared 24 31 checks part474) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part480 : List Entry := [
  (121427, [(10491,13,2,211,283), (44260,2,1,439,151), (68887,5,3,719,463)]),
  (121489, [(22215,2,1,191,359), (34335,1,6,251,223), (45444,8,4,947,251), (54755,1,6,467,491), (61036,3,1,607,839), (76437,1,2,571,163)]),
  (121613, [(5047,4,2,491,547), (5452,8,3,499,283), (7326,3,13,131,439), (14892,1,2,263,347), (15910,3,3,823,743), (33713,2,13,431,107), (35287,8,4,467,139), (53715,1,1,419,631)]),
  (121799, [(1467,7,8,239,127), (20236,6,1,827,683), (33339,1,4,367,211), (47141,6,2,331,311), (48302,5,2,107,887), (63465,7,8,751,43)]),
  (121861, [(645,9,4,347,971), (18881,4,9,107,131), (22501,3,1,127,359), (29469,11,3,43,211), (46878,1,1,311,191), (64335,6,8,331,1151), (72628,1,7,367,251)]),
  (122047, [(1493,3,26,251,43), (7353,3,1,379,859), (7697,4,2,227,107), (15050,2,11,131,59), (38031,9,7,163,167), (46956,2,1,719,223), (61228,1,1,307,223), (73055,4,2,1019,467)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part480_ok : Checked (Cleared 24 31 checks part480) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part486 : List Entry := [
  (122233, [(23970,1,2,199,127), (48919,5,6,1087,751), (56529,1,10,379,47), (60869,4,2,907,163)]),
  (122357, [(1867,6,6,179,499), (14874,1,2,271,811), (39818,4,2,127,151), (58097,3,4,131,647), (68290,1,4,859,167)]),
  (122543, [
   [(2399,9,4,71,227), (3044,12,3,43,167), (8538,3,9,191,163), (9230,2,3,823,139), (11786,1,11,139,199), (12040,5,3,199,239), (12659,3,4,283,499), (14056,6,4,239,223), (15475,5,12,191,1103), (16626,3,1,227,431), (19118,2,18,163,127), (19975,5,3,367,271), (21615,9,11,107,367), (22710,3,2,607,127), (23406,4,2,607,151), (26320,4,3,659,1051), (27262,12,5,83,251), (27855,2,11,139,127), (28418,7,7,467,307), (30518,7,3,383,499), (31777,4,3,307,127), (33163,3,12,643,263), (34476,12,1,167,359), (39220,1,2,223,127), (39429,5,4,691,503)],
   [(42775,0,0,0,0), (45346,2,7,347,191), (56201,3,3,1039,467), (57534,5,1,1171,547), (61930,4,1,251,127), (62604,1,1,107,571), (65522,2,5,199,131), (65670,8,4,223,971), (69364,14,4,211,227), (69582,1,2,131,263), (71810,11,1,839,443), (74984,7,5,191,283), (75811,2,3,367,139)]].flatten),
  (122977, [(2866,14,1,991,499), (10965,4,2,431,311), (42011,6,7,947,467), (45340,30,1,107,127), (48203,6,6,139,163), (57589,5,2,239,283), (59692,8,4,311,839), (64923,3,7,907,487), (73112,7,4,1019,491), (74132,9,4,251,139)]),
  (123659, [(10030,7,5,211,367), (24672,1,4,379,271), (31020,6,4,191,967), (33158,2,8,163,139), (42670,1,7,1039,1163), (49028,21,1,71,751)]),
  (124031, [(441,1,4,107,211), (5246,3,2,167,263), (17263,11,1,47,443), (27459,4,2,199,443), (27596,4,3,631,211), (30731,3,5,907,467), (33807,7,1,383,503), (37224,2,2,619,127), (39686,9,3,571,239), (56750,3,11,107,139), (57710,9,5,223,367), (59057,7,10,647,599), (63098,11,11,811,179), (72991,20,1,359,547), (73010,3,1,1123,587), (75181,2,3,467,107)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part486_ok : Checked (Cleared 24 31 checks part486) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part492 : List Entry := [
  (124093, [(8399,16,3,487,271), (10877,1,10,227,431), (22648,4,4,739,227), (35561,6,14,1019,347), (41004,7,22,131,0), (48733,7,4,131,139), (56345,1,11,811,107), (63951,1,4,419,251), (70292,3,8,683,107)]),
  (124217, [(8243,8,6,263,347), (16861,1,1,167,131), (18815,4,4,191,127), (20073,2,7,283,263), (33558,7,10,107,139), (49428,4,12,983,43), (49558,2,8,307,167), (71348,3,5,239,179)]),
  (124403, [(819,8,1,1103,307), (2756,9,10,107,467), (4343,1,9,239,787), (5591,2,2,127,1163), (9138,5,1,239,127), (10107,7,12,131,47), (12752,5,4,127,983), (16544,11,2,139,199), (43476,9,4,239,191), (59581,4,1,239,311)]),
  (124589, [(10804,20,19,607,47), (26684,8,4,983,463), (37754,7,5,347,151), (58414,2,1,211,379), (58953,9,4,71,227), (61140,6,2,107,347), (71146,5,10,199,503), (76510,1,5,379,563)]),
  (124651, [(3545,15,11,719,211), (4445,6,5,179,379), (20313,10,2,983,571), (23876,4,12,163,43), (39833,5,3,1103,251), (52393,10,10,919,743), (59138,4,7,983,743), (69088,1,6,271,191), (74005,8,5,223,191)]),
  (124837, [(5499,6,6,131,691), (17494,11,2,43,223), (17679,3,2,131,211), (18097,1,2,179,191), (32950,4,2,491,227), (58079,8,8,887,251), (76024,3,5,743,127)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part492_ok : Checked (Cleared 24 31 checks part492) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part498 : List Entry := [
  (125519, [(13964,6,6,151,139), (14157,2,9,283,127), (14711,1,23,367,43), (24602,1,7,107,251), (48243,1,13,227,919), (50444,4,7,251,107), (55848,1,10,127,647), (56502,9,1,131,739)]),
  (125581, [(7783,1,3,163,659), (12212,8,10,647,463), (16478,4,2,383,467), (17155,15,5,83,127), (17936,3,21,139,199), (21041,1,3,151,263), (21916,8,10,43,107), (53667,7,1,467,271), (66733,3,14,599,0), (70509,6,10,107,443)]),
  (125767, [(20665,2,1,239,263), (22567,6,2,107,167), (47390,9,3,71,191), (58814,1,2,887,271), (59560,1,1,727,563), (66522,8,14,743,0)]),
  (125891, [(36963,2,4,383,311), (46003,6,2,859,443), (47580,3,4,419,107), (70826,3,2,547,127), (71184,4,7,151,331)]),
  (126263, [(17305,6,6,439,823), (22446,2,1,383,431), (33479,8,3,683,151), (34200,6,8,1051,127), (67031,5,9,419,131)]),
  (126449, [(866,14,6,43,167), (14946,8,1,211,307), (16654,1,4,107,239), (16819,12,1,47,223), (30791,4,3,887,359), (48571,7,3,139,223), (50925,3,3,607,499), (56268,1,4,211,1151), (71221,4,13,443,0), (73194,3,3,211,383)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part498_ok : Checked (Cleared 24 31 checks part498) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part504 : List Entry := [
  (126821, [(4136,1,2,859,131), (25697,4,4,151,811), (26114,3,1,523,499), (35998,4,3,1039,107), (39034,7,4,191,163), (60280,22,11,271,59), (64619,5,8,983,379)]),
  (126883, [(5609,11,2,179,199), (45377,4,4,163,139)]),
  (127069, [(45109,5,6,1087,659), (52781,14,1,443,491), (61150,9,5,251,367), (61578,7,2,331,191), (63950,6,3,239,131)]),
  (127441, [(12288,3,1,739,367), (64660,9,2,163,947), (71842,3,2,127,223), (72594,1,5,131,191)]),
  (127627, [
   [(254,16,2,47,139), (295,8,8,379,491), (309,3,4,727,163), (752,2,2,263,967), (1130,1,6,211,499), (1914,1,4,811,127), (2257,2,15,491,607), (2309,13,1,619,383), (2552,4,3,227,127), (2711,12,2,367,107), (2729,12,3,199,787), (2774,4,3,311,463), (2835,11,7,43,983), (2894,1,7,251,239), (3297,8,9,131,479), (3311,8,4,251,127), (3462,7,2,139,911), (3494,2,8,131,263), (3793,3,10,167,1151), (4008,1,5,911,283), (4042,3,3,107,347), (4260,5,8,127,59), (4328,8,2,163,347), (4337,3,3,383,659), (4358,4,3,419,743)],
   [(4576,7,5,283,131), (4938,2,18,167,463), (5634,3,4,443,347), (6100,1,3,659,139), (6540,3,1,431,607), (6548,13,2,443,1091), (6566,3,9,211,283), (6995,7,5,983,823), (7188,8,9,647,419), (7313,1,5,151,191), (7460,1,5,211,199), (7522,3,3,139,863), (8098,7,4,431,743), (8365,16,1,199,211), (8821,4,5,131,127), (8843,3,1,659,199), (9098,3,2,211,199), (9222,1,20,139,127), (9313,11,7,151,331), (9437,7,3,439,467), (9675,1,10,283,431), (10071,7,3,167,607), (10232,2,6,251,151), (10742,4,1,787,223), (10797,9,1,947,643)],
   [(11387,9,12,191,43), (11402,5,7,683,151), (11610,6,2,251,271), (11688,4,9,139,127), (11912,1,4,107,199), (12148,7,2,499,227), (12500,7,11,283,47), (12570,10,2,47,331), (12885,3,4,1019,887), (12979,3,10,467,71), (13022,2,1,347,199), (13198,8,14,47,683), (13388,7,7,439,367), (13422,6,1,911,719), (13429,6,1,463,211), (13557,4,5,1031,619), (13803,2,5,1123,227), (14004,6,10,167,643), (14175,4,7,239,263), (14241,1,23,191,503), (14843,3,19,359,107), (14986,9,1,311,547), (15038,14,1,331,607), (15161,1,19,619,263), (15256,13,7,151,379)],
   [(15459,2,13,167,911), (15858,4,11,139,271), (15936,7,3,199,251), (16061,3,1,211,1151), (16125,9,6,127,431), (16161,2,5,239,167), (16196,9,2,571,743), (16635,4,10,211,107), (16947,3,1,227,887), (17107,3,12,331,367), (17170,2,6,199,359), (17171,2,8,151,239), (17406,2,1,307,107), (17578,5,1,271,359), (17581,1,1,151,491), (17970,10,12,223,383), (18139,12,8,1051,479), (18225,1,14,107,223), (18332,1,3,107,139), (18468,2,4,367,1103), (18734,4,1,199,487), (18763,2,5,547,1019), (18942,2,1,163,659), (19316,14,3,107,127), (19349,4,1,107,167)],
   [(19350,4,5,227,431), (19457,11,16,191,139), (19552,3,3,883,523), (19630,11,10,467,463), (20018,3,1,1019,151), (20224,2,3,239,499), (20260,12,1,239,131), (20433,4,9,211,283), (20492,1,5,347,191), (20676,4,3,307,547), (20726,9,3,271,419), (20901,6,2,907,107), (21023,5,8,307,127), (21294,8,3,211,463), (21375,8,15,131,139), (21479,8,5,227,311), (21488,4,1,211,991), (21671,5,9,419,71), (21836,4,7,1051,139), (22017,0,0,0,0), (22137,3,8,379,59), (22231,11,6,379,127), (22423,8,13,131,223), (22445,4,4,131,151), (22597,4,1,127,307)],
   [(22833,5,3,379,223), (22869,7,4,383,127), (22893,3,7,571,107), (22899,4,8,191,631), (23116,4,18,599,107), (23249,8,4,271,167), (23263,10,2,599,271), (23507,3,3,139,127), (23587,5,3,491,827), (23672,7,19,191,47), (24309,1,3,347,139), (24485,4,8,107,431), (24872,1,2,751,191), (24962,5,1,599,199), (25019,3,2,383,283), (25271,4,5,151,359), (25421,12,3,43,139), (25528,2,1,199,139), (25662,4,2,107,359), (26535,6,1,131,311), (26776,9,11,331,107), (26786,6,2,587,107), (27335,22,1,347,139), (27535,3,2,347,107), (27614,6,2,239,571)],
   [(28597,8,1,563,631), (28638,7,15,191,107), (28856,1,5,263,719), (28972,2,4,919,379), (29025,3,5,199,787), (29188,2,14,683,211), (29365,1,1,199,491), (29470,7,1,571,863), (29490,3,3,131,251), (29839,5,5,139,263), (30064,1,11,467,1063), (30082,4,1,283,439), (30308,2,2,151,227), (30753,8,1,83,419), (30960,1,1,263,439), (31236,6,6,127,131), (31440,4,2,107,643), (31442,5,4,347,163), (31584,12,3,199,283), (31835,2,11,307,211), (31863,2,6,523,347), (32142,1,9,499,331), (32332,6,2,347,499), (32414,2,5,367,107), (32416,2,7,463,107)],
   [(32443,6,1,251,131), (32551,6,1,331,151), (32762,2,3,223,919), (32809,11,8,199,811), (33257,5,3,311,547), (33407,5,1,491,1031), (34264,2,1,163,263), (34284,2,1,199,227), (35002,2,7,271,431), (35063,6,1,547,131), (35162,21,1,199,211), (35337,15,2,139,163), (35532,2,7,419,131), (35533,15,5,43,167), (35983,8,2,283,227), (36142,1,5,643,331), (36694,2,3,563,887), (36744,1,6,139,1039), (36980,1,11,223,163), (37073,1,13,659,59), (37096,3,1,419,163), (37459,1,3,787,1091), (37741,4,11,347,971), (37828,2,8,127,359), (38120,23,7,47,211)],
   [(38392,5,4,131,331), (38685,20,9,239,647), (38727,9,3,823,547), (38914,6,8,163,139), (38982,3,12,787,751), (39150,2,1,263,139), (39607,1,2,131,467), (40076,9,6,1171,263), (40219,1,1,139,311), (40708,1,5,199,211), (40906,2,3,571,127), (41138,5,8,887,139), (41159,1,9,619,163), (41266,2,2,107,151), (41723,8,5,191,107), (41873,1,8,307,223), (42143,3,10,263,191), (42303,14,3,251,127), (43015,15,4,43,163), (43139,0,0,0,0), (43443,1,4,167,127), (43538,4,3,163,383), (43804,1,1,227,367), (43942,4,1,467,107), (43952,1,4,691,383)],
   [(43955,7,5,127,719), (44133,8,3,1039,523), (44594,3,1,691,163), (44663,2,1,439,199), (45386,1,1,463,151), (45670,4,2,383,331), (46204,11,11,479,827), (46389,3,2,131,311), (46890,12,1,431,443), (47028,2,2,347,191), (47087,5,4,107,211), (47234,3,1,683,571), (47282,6,5,107,131), (48414,7,9,619,991), (48426,2,1,239,379), (48498,4,3,347,239), (48598,1,1,379,191), (48977,1,3,379,367), (49364,15,5,47,151), (49377,1,1,439,643), (49401,5,2,359,1163), (49406,4,8,163,47), (49443,8,8,787,107), (49499,12,1,691,599), (49673,1,6,919,311)],
   [(49742,1,14,563,199), (50095,2,14,1151,127), (50521,7,1,859,131), (50758,2,8,503,103), (50776,1,1,307,211), (51608,3,10,719,263), (51901,2,7,151,1091), (52061,4,3,127,227), (52151,3,3,271,419), (52217,1,1,643,227), (52464,5,1,1171,211), (52546,3,4,131,191), (52574,2,2,607,131), (52975,1,4,647,167), (53022,9,6,883,691), (53277,7,10,191,47), (53553,1,9,607,191), (53825,7,8,167,307), (53929,2,5,131,223), (54091,1,9,211,907), (54098,1,6,251,547), (54352,2,3,523,271), (54472,18,1,43,523), (54567,12,6,59,223), (54818,7,3,1051,919)],
   [(55799,1,1,379,571), (56244,1,4,131,443), (56329,1,8,443,127), (56541,2,10,167,983), (56998,3,2,547,283), (57013,2,1,1031,151), (57233,3,1,167,727), (57353,3,2,227,167), (57371,11,2,463,263), (57471,1,1,167,163), (57706,5,4,239,359), (57757,1,11,911,839), (57941,1,10,331,127), (57978,11,8,127,383), (58041,14,10,223,659), (58538,2,8,811,107), (58643,5,1,107,131), (59051,4,2,307,139), (59229,9,9,211,43), (59254,3,1,107,227), (59564,3,1,191,107), (59750,4,5,167,439), (59884,2,3,107,283), (59919,2,6,331,223), (59986,1,1,307,199)],
   [(60022,3,7,367,107), (60567,1,16,131,0), (60590,4,6,271,263), (60634,21,1,199,107), (60922,4,8,199,227), (61241,1,1,239,151), (61868,3,7,263,139), (62131,2,9,107,743), (62359,11,7,983,971), (62557,2,2,263,151), (62688,1,3,547,383), (63124,9,3,547,251), (63542,1,4,1123,1063), (63718,1,7,127,911), (63927,4,11,151,67), (64384,3,8,251,1103), (64719,3,15,1103,0), (64767,9,2,563,499), (64779,1,1,163,647), (64933,2,1,131,127), (65139,3,5,107,479), (65262,9,8,107,43), (65331,17,7,67,503), (65552,11,9,263,251), (65611,8,7,691,151)],
   [(65612,12,3,139,163), (66415,6,7,127,167), (66478,2,10,887,131), (66556,3,1,827,479), (66558,1,1,283,367), (66636,2,3,131,331), (66865,3,10,263,347), (67255,1,8,683,71), (67438,4,5,283,1151), (67632,2,4,659,199), (67707,2,2,1123,167), (67790,5,1,983,571), (67911,3,8,1019,191), (67962,1,4,1151,1187), (68178,3,2,211,331), (68377,3,9,947,131), (68941,1,1,359,199), (69165,1,14,199,0), (69517,4,2,227,443), (69733,1,2,271,283), (69860,14,5,223,1039), (69992,1,1,727,359), (70109,5,3,331,107), (70111,11,6,163,191), (70443,7,7,659,151)],
   [(70775,2,1,139,127), (71395,5,2,691,227), (71453,11,1,367,167), (71478,2,4,743,571), (71574,1,5,983,563), (71608,13,3,47,683), (71644,5,6,967,599), (71802,6,4,191,1163), (72003,3,6,1187,683), (72065,3,5,131,163), (72211,11,5,199,283), (72842,5,6,163,599), (72957,2,13,499,0), (73336,1,8,167,239), (74157,8,4,47,223), (74212,19,7,1151,1103), (74300,4,1,643,359), (74476,6,13,191,0), (74817,3,3,151,107), (74949,2,3,683,691), (75221,7,4,719,503), (75253,4,9,223,839), (75263,1,13,151,0), (75442,3,2,839,887), (75522,5,4,167,911)],
   [(75657,10,1,131,479), (75818,7,1,131,263), (75937,2,8,131,271), (76046,4,3,199,191), (76584,2,9,643,479)]].flatten),
  (127937, [(3419,4,2,479,467), (20061,2,8,463,43), (62282,5,1,191,439)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part504_ok : Checked (Cleared 24 31 checks part504) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part510 : List Entry := [
  (127999, [(13592,21,1,419,191), (18356,6,2,151,239)]),
  (128123, [(468,7,16,227,643), (15838,4,1,683,751), (22562,4,3,643,491), (24083,1,14,967,43), (33388,3,7,239,107), (52027,9,1,523,283), (58692,5,7,151,727), (58751,5,4,131,907), (70825,1,4,223,131)]),
  (128309, [(8772,4,13,383,443), (24729,8,6,1051,127), (28116,2,3,139,107), (46501,28,2,727,127), (47476,1,10,107,727), (52217,1,1,431,263), (58058,3,2,967,127), (69597,4,6,659,1063), (70607,10,10,43,1091)]),
  (128743, [(213,3,5,691,431), (7527,10,9,271,43), (13406,1,1,907,283), (28882,12,2,487,179), (50926,8,3,83,743), (64531,10,1,107,239)]),
  (128867, [(7571,3,2,1123,151), (31046,4,1,107,263), (36283,17,4,491,571), (64476,6,4,631,223)]),
  (128929, [(2719,5,4,359,227), (49603,6,15,127,331), (74552,8,3,863,283)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part510_ok : Checked (Cleared 24 31 checks part510) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part516 : List Entry := [
  (129487, [(23538,9,2,47,107), (25560,16,5,47,1103), (29151,1,2,211,227), (48055,5,12,883,367), (58457,1,3,571,251), (62350,18,3,139,827), (71343,2,2,151,1123), (73526,5,9,839,127), (76730,7,6,139,179)]),
  (129859, [
   [(47,11,6,191,683), (6157,1,4,151,227), (6442,1,20,127,131), (10149,5,4,823,107), (11591,3,8,223,227), (12118,13,3,43,131), (14999,3,2,131,947), (15230,16,9,151,139), (19155,12,3,43,211), (20444,4,6,743,211), (22560,6,2,307,127), (24542,1,8,167,547), (25827,2,14,127,823), (27126,7,3,107,227), (28997,5,5,239,1031), (34444,4,1,347,283), (39001,3,2,263,239), (40817,6,3,139,107), (43809,12,2,47,691), (44387,1,11,419,587), (47130,1,1,887,271), (48330,4,8,163,191), (48374,5,8,227,139), (48903,1,1,883,619), (50196,15,10,467,283)],
   [(56790,8,1,43,131), (56936,13,6,151,251), (60353,10,2,43,503), (61834,3,16,887,0), (63335,4,5,479,223), (70739,3,7,271,719), (73437,7,6,463,271)]].flatten),
  (130231, [(12336,10,2,43,179), (18717,5,2,211,239), (25594,4,5,127,167), (44763,2,3,199,227), (57770,2,1,331,887), (65621,8,5,67,491), (67521,15,6,43,271)]),
  (130541, [(3786,3,3,1063,191), (10964,6,16,659,211), (13129,19,3,47,383), (13946,3,1,131,331), (17922,4,3,139,347), (48203,8,2,1171,503), (60114,8,2,739,107), (76657,1,10,647,587)]),
  (130727, [(4054,4,5,223,167), (4607,8,5,251,419), (8647,2,6,227,751), (15351,1,2,263,563), (17888,13,2,311,647), (22396,1,1,347,131), (32274,1,2,907,251), (39999,1,8,883,47), (66649,4,1,503,991), (71939,14,3,919,439), (74528,1,4,107,607), (74609,2,4,263,163)]),
  (130789, [(3632,1,4,107,967), (7477,7,2,499,683), (29111,3,11,227,199), (37144,2,3,191,619), (40318,2,3,311,239), (56717,8,5,47,227), (64227,20,1,151,139), (66483,2,5,811,619)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part516_ok : Checked (Cleared 24 31 checks part516) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part522 : List Entry := [
  (131099, [(3817,8,1,47,107), (11653,2,2,127,131), (31793,1,1,139,823), (52336,8,4,131,151), (59498,4,1,227,127), (74777,3,1,271,167)]),
  (131161, [(4730,4,12,859,67), (9710,6,6,191,239), (10836,8,1,271,587), (23852,2,6,263,367), (26834,5,1,151,499), (41450,7,6,983,139), (46364,8,1,283,859), (56347,3,4,1151,463), (75459,2,1,467,179)]),
  (131471, [(7831,1,4,131,139), (24759,12,7,971,571), (42983,1,5,487,127), (51448,1,5,191,347), (51729,9,3,347,379), (69110,3,9,167,607), (70779,9,14,163,0)]),
  (131533, [(21737,3,2,107,467), (38573,7,2,139,683), (38723,1,8,659,863), (60354,4,8,523,431)]),
  (131843, [(5883,1,1,983,431), (6493,1,3,227,107), (13129,2,21,491,727), (30050,8,3,331,127), (36036,5,10,211,43), (45013,7,3,163,107), (58969,8,12,919,43), (67760,2,1,523,367), (69491,3,9,191,163), (76368,1,2,211,167)]),
  (132029, [(3364,5,3,263,587), (10621,10,4,499,179), (16251,5,6,263,439), (18629,12,4,1163,787), (49612,1,3,463,191), (61242,1,10,683,179), (69258,3,1,643,163)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part522_ok : Checked (Cleared 24 31 checks part522) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part528 : List Entry := [
  (132091, [(3957,3,5,223,107), (5812,11,6,127,107), (10381,5,2,107,211), (40670,1,10,107,223), (52392,4,1,419,167), (53133,12,9,139,379), (55799,7,1,139,563), (56201,4,4,431,479), (72600,2,4,191,311), (72928,3,2,379,431)]),
  (132401, [(8409,4,11,827,139), (30605,3,3,139,223), (48956,7,1,547,151), (58695,11,2,71,131), (70247,1,1,211,151), (75615,1,4,227,743)]),
  (132463, [(281,3,8,443,571), (4859,4,7,691,947), (4918,9,8,883,139), (9117,5,1,139,163), (15684,3,8,587,107), (24048,2,7,163,139), (30401,2,3,811,331), (38960,7,7,751,167), (40474,7,2,179,307), (41003,7,2,443,167), (51935,3,10,311,547), (58283,1,8,491,751), (72845,6,14,659,0)]),
  (132773, [(1462,7,9,271,223), (8743,3,5,967,131), (17409,8,3,359,283), (23613,2,4,191,107), (24209,8,3,1091,419), (35062,2,4,131,107), (40156,1,9,487,367), (46397,7,4,331,131), (51505,1,1,463,199), (71819,9,7,239,587), (73579,5,7,107,131)]),
  (132959, [(13932,1,21,251,227), (20806,4,3,127,463), (41852,2,3,491,311), (45316,1,15,211,983), (58065,9,7,227,163), (60633,14,5,131,239)]),
  (133207, [(20290,18,4,43,947), (44036,9,2,563,307), (44276,5,6,211,167), (51642,15,19,199,107)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part528_ok : Checked (Cleared 24 31 checks part528) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part534 : List Entry := [
  (133579, [(11013,4,16,263,199), (17890,7,1,383,167), (35436,4,5,991,739), (40044,3,1,811,379), (41001,2,4,727,151), (51682,5,7,659,307), (52420,3,6,523,131), (54607,2,7,1091,283), (69560,8,11,43,131), (70646,5,6,107,179), (71993,1,1,383,331)]),
  (134137, [(6998,4,2,151,1051), (28324,7,6,191,283), (31453,1,1,911,331), (39798,6,1,151,227), (40936,8,1,227,127), (44633,5,11,751,1151), (46220,1,1,719,631), (62171,9,10,443,751), (72276,2,9,487,199), (74317,8,7,107,167)]),
  (134447, [(1169,8,5,223,347), (3690,1,3,151,179), (23547,4,10,139,43), (27312,10,2,571,643), (28370,6,6,107,563), (53540,4,3,971,547), (57739,10,1,127,139), (66084,24,2,167,131), (67854,7,14,563,59), (67897,2,1,1039,127), (74729,9,6,43,991)]),
  (134509, [(27618,15,1,211,163), (30785,2,9,751,331), (37281,4,1,439,571), (42526,3,3,251,211), (53484,4,1,1039,127), (67957,10,6,139,191), (71635,6,3,359,163)]),
  (134819, [(30801,1,1,1123,1091), (36619,4,8,311,139), (42156,11,6,307,683), (56290,4,1,179,263), (75852,4,7,127,307)]),
  (135067, [(28529,5,2,683,379), (28812,3,3,191,823), (32921,3,7,331,127), (33819,5,17,127,199), (35069,11,10,347,811), (46589,2,1,631,467), (50009,5,2,271,127), (71862,8,1,659,151), (72510,10,3,167,163)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part534_ok : Checked (Cleared 24 31 checks part534) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part540 : List Entry := [
  (135253, [(1800,2,5,619,131), (12025,5,4,907,263), (28408,4,1,1031,191), (39991,9,5,251,991), (61576,3,2,167,379), (62613,4,6,191,863), (66338,4,5,499,239), (67499,2,6,331,383), (68370,5,8,127,367)]),
  (135563, [(834,5,8,127,599), (8178,1,9,607,131), (8769,1,3,251,167), (9136,6,12,443,223), (34099,1,3,383,487), (51815,3,8,463,619), (59553,3,6,151,839), (61486,5,4,379,107)]),
  (136121, [(185,2,20,227,263), (7783,3,2,827,1171), (15206,8,4,43,619), (58547,1,6,647,827), (64921,4,17,239,0), (68620,3,1,131,359)]),
  (136183, [
   [(298,4,3,131,367), (687,14,5,887,439), (796,7,7,443,263), (1419,5,3,163,263), (1445,18,1,107,383), (1763,4,8,263,811), (2626,1,2,823,167), (3126,3,5,599,251), (3316,5,3,179,199), (3478,2,13,131,271), (3644,12,5,491,467), (3769,3,4,331,283), (4310,5,1,151,131), (4865,3,11,227,167), (4868,3,3,151,167), (5004,3,3,587,503), (5340,1,8,347,431), (5380,4,11,443,227), (5546,3,2,227,419), (5593,1,2,463,1123), (5899,4,6,967,419), (6050,2,6,107,347), (6149,1,2,283,223), (6406,7,1,107,131), (6493,16,1,347,239)],
   [(6668,5,1,971,131), (6674,16,8,223,43), (6838,3,1,239,151), (6889,2,2,163,271), (7186,6,4,751,331), (7207,7,10,271,151), (8110,6,4,163,907), (8549,1,3,139,607), (8756,7,8,223,167), (8815,5,5,523,107), (8861,9,2,859,139), (8961,9,2,967,439), (9040,1,3,647,691), (9095,2,7,367,127), (9159,2,2,283,863), (9249,4,9,283,167), (9266,15,4,43,383), (9346,5,7,419,859), (9551,8,2,211,199), (9662,1,9,383,47), (9762,8,2,211,311), (10185,2,11,1031,199), (10213,10,2,983,643), (10272,8,5,239,139), (10548,2,1,199,283)],
   [(10647,4,5,131,547), (10832,9,1,179,263), (10965,2,14,431,47), (11116,13,1,251,547), (11352,4,10,151,251), (11368,3,1,751,151), (11445,3,1,131,787), (11552,6,8,131,683), (11865,4,1,127,251), (11976,3,1,1063,127), (12147,15,1,43,263), (12399,11,7,683,163), (12901,1,8,223,271), (13012,8,9,983,223), (13107,2,17,743,383), (13308,6,8,1019,127), (13327,11,5,739,463), (13505,4,2,811,883), (13598,1,6,107,199), (13945,3,1,227,359), (13965,6,6,107,383), (14018,2,14,179,479), (14265,4,13,139,43), (14297,4,4,1063,127), (14561,1,3,107,503)],
   [(15055,1,3,739,167), (15308,1,6,311,359), (15313,1,2,787,907), (15625,3,6,107,283), (15723,1,3,199,167), (16409,10,11,139,179), (16511,3,2,887,239), (16566,1,1,599,659), (16684,8,5,47,263), (16861,10,6,131,863), (16904,4,7,431,547), (17414,2,6,167,251), (17688,2,3,139,431), (17694,4,5,151,239), (17759,6,3,239,107), (18064,23,1,47,479), (18634,5,1,239,419), (18705,6,2,127,199), (19122,1,3,727,211), (19511,4,1,1171,263), (19523,9,2,1103,107), (19637,20,1,467,131), (20053,9,3,283,499), (20269,2,7,211,251), (20295,1,10,587,739)],
   [(20866,6,1,239,127), (20889,3,1,947,787), (21075,2,2,919,307), (21150,4,2,179,131), (21164,7,7,211,131), (21269,3,2,643,311), (21277,5,3,131,1019), (21548,1,5,211,107), (21761,9,6,163,307), (22334,6,4,179,107), (22433,4,4,227,263), (22854,3,1,167,479), (23392,3,1,163,523), (23430,5,2,587,787), (23456,5,1,367,263), (24050,2,7,443,839), (24085,1,12,431,283), (24268,1,14,151,227), (24388,11,4,47,239), (24525,4,11,659,719), (25246,1,6,271,499), (25311,8,1,839,127), (25340,3,4,199,463), (25370,2,15,991,67), (25430,2,8,167,151)],
   [(25447,7,4,139,1091), (26085,8,1,227,863), (26097,2,2,887,139), (26193,1,2,311,263), (26577,11,5,251,107), (26650,5,4,827,439), (26718,19,3,1187,211), (26972,3,1,223,163), (27062,6,1,227,107), (27307,1,2,163,131), (27438,4,2,683,131), (27563,6,14,263,311), (27872,8,1,367,383), (28027,8,1,43,467), (28173,1,9,439,43), (28242,1,1,347,239), (28326,4,4,263,107), (28379,3,3,179,131), (28837,14,15,419,443), (28905,1,5,659,643), (29025,8,4,139,727), (29116,7,4,431,151), (29212,5,5,523,151), (29329,1,2,719,283), (29454,1,2,199,599)],
   [(29530,5,8,131,227), (29666,18,2,43,311), (29707,7,1,379,347), (29735,2,6,311,919), (30012,1,6,131,107), (30447,4,12,307,587), (30491,13,3,167,347), (30744,19,2,347,283), (31158,1,2,499,251), (31382,1,2,163,811), (31476,4,1,131,223), (31525,8,12,787,43), (31831,7,6,571,107), (31871,1,8,163,271), (32120,1,5,151,643), (32164,2,2,419,179), (32242,9,1,43,1019), (32512,2,5,347,139), (32756,5,7,283,107), (32882,10,3,107,151), (33471,6,1,167,283), (33997,1,4,211,107), (34120,3,12,463,179), (34319,1,5,251,139), (34341,3,1,271,491)],
   [(34442,5,3,523,479), (34451,11,3,499,107), (34568,3,5,487,263), (34624,7,1,223,199), (34745,3,4,347,271), (35275,4,1,131,571), (35329,1,3,167,139), (35379,1,4,547,127), (35813,8,1,47,167), (36167,1,16,967,47), (36253,1,1,971,227), (36636,1,4,919,223), (37097,4,13,167,971), (37163,9,4,223,283), (37436,0,0,0,0), (37438,6,3,659,719), (37454,2,4,167,503), (38056,2,1,227,163), (38138,18,1,1063,127), (38291,7,2,719,263), (38672,8,6,167,199), (39157,2,10,283,683), (39216,1,2,691,239), (39229,4,3,179,683), (39315,3,10,127,599)],
   [(39594,8,5,43,167), (39737,20,5,43,863), (39812,6,6,139,163), (39887,4,7,547,311), (39903,4,6,239,227), (40235,1,2,859,379), (40472,1,3,1123,139), (41172,3,9,331,743), (41228,2,10,599,127), (42088,7,4,1031,199), (42230,3,6,131,239), (42344,13,13,883,43), (42608,4,6,167,479), (43200,3,12,739,139), (43296,8,10,107,151), (44080,3,4,263,367), (44204,1,9,347,67), (44274,11,7,211,127), (44280,2,1,383,179), (44651,7,4,163,643), (44841,8,3,67,431), (44927,8,5,239,1039), (44957,4,2,179,479), (45073,4,4,619,199), (45145,2,1,607,107)],
   [(45221,3,2,659,367), (45380,1,20,659,139), (45381,5,13,131,127), (45392,10,2,379,263), (45916,4,13,251,443), (46342,10,6,599,547), (46504,3,7,1087,811), (47209,15,2,107,151), (47799,2,3,863,227), (48321,5,5,283,991), (48340,6,5,263,307), (48525,2,5,151,239), (48589,10,7,307,587), (48605,10,3,439,907), (48687,6,7,691,283), (49157,5,6,151,727), (49262,3,4,151,211), (49785,5,3,919,139), (49890,6,6,467,751), (50052,6,4,607,751), (50112,11,14,199,179), (50399,5,4,823,131), (50473,4,9,127,211), (50907,5,17,263,47), (51095,1,6,647,787)],
   [(51261,8,1,971,179), (51344,1,1,199,167), (51552,6,5,347,659), (51972,12,5,787,139), (52006,1,5,311,887), (52017,10,1,647,491), (52499,2,7,439,1019), (52696,11,2,683,307), (53073,4,1,211,271), (53148,10,5,131,331), (53366,7,7,659,139), (53809,6,1,487,1187), (54412,3,1,331,211), (54773,4,1,347,743), (54905,1,7,503,107), (55119,3,1,367,443), (55132,1,8,751,47), (55513,17,1,59,719), (55627,4,15,1019,199), (55980,2,5,983,271), (56200,13,14,131,43), (56508,4,2,347,179), (56755,3,5,167,1031), (56769,6,9,311,1123), (57318,1,5,307,439)],
   [(57345,8,2,251,311), (57448,7,1,359,467), (57581,2,8,131,463), (57910,2,1,199,523), (57925,4,4,283,163), (58104,1,7,499,271), (58226,1,8,311,1063), (58820,1,1,827,359), (58938,6,12,367,131), (59345,3,4,227,1031), (59404,12,2,167,599), (59443,2,2,107,347), (59668,2,15,431,151), (59690,6,1,167,463), (59697,1,1,811,107), (60287,1,17,127,271), (60389,1,3,751,919), (60662,12,2,199,383), (60706,14,5,479,823), (61131,6,3,1031,359), (61308,5,2,127,283), (61351,6,4,283,139), (61360,2,2,151,107), (61523,7,3,571,127), (61733,13,5,443,223)],
   [(62028,4,9,439,503), (62033,10,6,167,311), (62075,0,0,0,0), (62134,5,8,251,739), (62275,6,10,967,523), (62645,12,8,43,379), (62823,13,3,127,811), (64270,1,1,271,431), (64363,2,5,443,947), (64440,6,4,523,659), (64500,5,3,163,683), (64886,4,6,487,439), (64981,11,7,151,523), (65476,1,6,1163,131), (65962,4,15,467,131), (66009,6,5,523,919), (66021,2,17,127,0), (66075,7,4,251,163), (66085,4,9,823,547), (66364,7,2,967,227), (66703,4,5,1039,683), (66850,0,0,0,0), (66875,9,1,59,167), (67624,1,13,139,751), (67760,4,10,107,311)],
   [(68467,7,9,619,991), (68764,4,15,179,563), (69257,2,7,139,179), (69450,2,2,127,199), (69617,4,2,263,211), (69961,1,3,251,727), (70009,5,5,131,647), (70176,1,2,163,379), (70321,12,4,307,739), (70392,2,10,359,1063), (70571,1,9,863,43), (70681,2,1,131,139), (70945,4,6,271,163), (71166,4,1,479,431), (71578,14,4,167,719), (71638,6,1,107,199), (71653,8,4,647,883), (71757,9,9,1163,83), (71838,11,2,179,199), (71863,2,2,127,727), (72025,1,1,1103,179), (72029,4,8,271,347), (72462,3,1,127,359), (72539,1,4,263,223), (72546,2,7,359,163)],
   [(72740,8,3,167,659), (72756,2,3,251,179), (72794,9,5,151,359), (73170,2,7,131,911), (73199,4,3,683,151), (73364,8,3,347,199), (73541,1,4,631,179), (73672,11,3,43,167), (73954,5,3,163,151), (74172,1,11,631,163), (74385,4,1,863,307), (74434,7,1,419,139), (74510,1,6,307,599), (74874,6,7,1123,131), (75075,1,3,167,911), (75388,6,1,167,727), (75513,5,1,1087,1031), (75885,1,6,227,199), (75994,4,2,563,271), (76075,3,4,271,131), (76948,4,5,239,683)]].flatten),
  (136307, [(4156,6,2,167,439), (25966,3,5,199,283), (27918,4,3,151,359), (38768,1,6,127,131), (58309,1,1,139,239), (67864,7,16,1031,0), (72944,9,1,127,199)]),
  (136679, [(36484,12,6,139,151), (47576,2,18,307,283), (52999,2,1,167,347), (60801,2,8,907,107)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part540_ok : Checked (Cleared 24 31 checks part540) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part546 : List Entry := [
  (137051, [(5537,8,8,43,199), (29412,6,2,131,151), (29906,5,9,199,47), (35126,5,15,491,991), (36734,4,1,263,199), (37083,1,2,139,379)]),
  (137113, [(3533,1,8,907,223), (10489,1,8,107,823), (43571,3,9,431,139), (55427,1,13,379,131), (57387,1,2,139,163)]),
  (137299, [
   [(834,3,3,919,883), (1836,2,1,271,839), (2583,8,4,107,727), (3748,6,12,163,311), (6815,7,2,223,151), (7802,3,13,191,71), (8329,17,11,523,599), (14893,4,6,467,631), (17592,1,2,823,691), (18048,10,2,587,919), (18681,2,5,239,163), (21129,1,16,331,139), (21938,3,4,331,823), (22427,4,2,127,239), (23027,2,4,911,419), (23052,3,2,307,107), (23141,4,3,919,127), (23409,10,3,919,331), (27477,0,0,0,0), (28203,5,9,647,127), (28962,7,7,431,199), (29593,7,4,331,311), (32589,6,1,359,199), (32665,4,1,107,239), (34545,12,4,223,191)],
   [(34833,20,9,431,107), (37243,2,6,1103,1051), (38536,17,6,127,419), (39884,10,2,47,151), (40417,3,5,239,367), (41397,5,4,131,251), (41818,0,0,0,0), (42071,3,11,199,59), (44073,4,4,367,179), (46085,9,14,191,211), (47112,12,3,379,599), (47214,0,0,0,0), (47915,8,4,223,191), (48077,7,11,151,443), (48917,9,1,271,239), (50058,0,0,0,0), (50317,12,1,127,727), (52402,8,8,823,151), (52687,1,6,487,587), (55047,2,2,199,211), (55518,3,2,227,263), (56155,8,4,167,163), (59383,0,0,0,0), (59986,1,3,439,163), (60351,7,7,311,347)],
   [(62742,3,4,107,607), (63356,3,10,1171,223), (63399,7,1,419,131), (64175,4,1,499,379), (70312,1,1,107,127), (72276,4,6,139,251), (72753,14,3,751,167), (73691,2,1,599,587), (73998,6,5,191,151), (76674,5,1,163,883)]].flatten),
  (137671, [(541,6,5,151,367), (3258,4,6,283,599), (22260,5,4,131,127), (42236,4,3,191,107), (46913,3,1,227,163), (55002,1,2,419,151), (56032,1,4,379,491)]),
  (137857, [(38200,2,14,379,839), (44949,1,4,839,499), (46669,1,8,823,211), (51870,1,3,787,127), (57104,3,1,419,967), (62292,2,1,139,1103), (76120,6,1,107,151)]),
  (137981, [(3558,3,1,163,863), (6120,7,9,311,827), (9761,1,1,191,131), (22525,5,6,107,643), (34070,1,13,587,127), (34970,2,7,691,127), (36445,4,4,227,107)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part546_ok : Checked (Cleared 24 31 checks part546) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part552 : List Entry := [
  (138167, [(14946,1,4,571,907), (15702,2,1,311,379), (32932,8,2,599,107), (42588,2,11,467,983), (50523,1,17,211,127), (54751,1,6,167,947), (68083,5,16,107,0)]),
  (138353, [(5628,7,7,467,283), (16546,7,6,163,223), (18471,3,1,191,863), (22938,4,1,107,523), (23120,8,9,43,523), (33158,8,11,179,1019), (58141,2,1,379,499), (59630,3,8,563,487)]),
  (138911, [(180,7,10,199,811), (17562,2,4,691,1091), (28746,4,5,811,887), (41581,5,2,179,599), (43277,4,3,139,127), (44296,5,10,139,307), (47436,9,4,191,131), (53748,1,14,239,587)]),
  (138973, [(13847,2,6,283,107), (37854,1,20,223,131), (45401,2,1,191,127), (47393,16,3,199,479), (72369,2,4,271,967)]),
  (139159, [(3085,15,2,307,487), (12565,6,1,383,607), (16598,5,2,211,127), (19270,6,1,251,491), (29625,3,2,883,139), (39259,4,8,227,283), (41526,3,6,283,223), (44174,5,10,907,479), (50789,3,7,587,179), (52769,5,10,151,347), (58185,7,3,151,271), (59426,1,1,227,383), (61233,3,3,263,967), (62621,1,18,179,0), (65370,8,10,227,167), (67423,1,12,359,227), (71949,11,11,151,463)]),
  (139283, [(21889,3,4,647,151), (29453,3,2,151,271), (34739,10,1,379,607), (36781,4,1,683,107), (40383,6,5,647,283), (42387,1,8,131,331), (44419,4,5,223,751), (65845,8,2,199,107)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part552_ok : Checked (Cleared 24 31 checks part552) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part558 : List Entry := [
  (139717, [(5723,2,6,647,439), (9041,1,1,283,487), (10067,14,3,787,139), (24350,7,1,151,727), (25488,4,22,131,79), (32293,5,4,167,659), (72040,3,1,367,139)]),
  (139903, [(10249,2,2,683,499), (28674,9,5,199,107), (42957,8,4,719,139), (44204,3,6,503,439), (61307,2,1,223,151), (65002,7,3,191,131)]),
  (140027, [(7357,13,1,167,139), (29281,5,1,1091,151), (49633,1,4,139,307), (58047,3,17,107,547), (64206,8,3,179,787), (68055,3,3,151,1063), (70935,10,3,47,367), (75504,1,1,227,347)]),
  (140089, [(5774,6,2,131,151), (7013,4,5,307,383), (9401,5,12,479,127), (15386,10,6,271,191), (21242,2,3,599,167), (24945,4,5,223,739), (44232,2,1,647,127), (46295,5,4,491,419), (47601,8,2,199,151), (48683,7,2,967,163), (54366,3,2,503,199), (58477,15,9,107,631), (63471,5,2,1051,739), (67455,2,2,439,127)]),
  (140213, [(11245,7,1,179,379), (14147,1,1,107,283), (31848,13,5,59,223), (36687,5,8,439,83), (58039,7,2,359,227), (67334,3,17,359,0)]),
  (140957, [(15710,4,4,239,751), (26684,1,2,607,971), (31387,2,2,311,823), (31942,3,5,131,499), (35223,2,1,1063,107), (58268,2,8,919,59), (75235,1,1,223,911)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part558_ok : Checked (Cleared 24 31 checks part558) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part564 : List Entry := [
  (141019, [(10296,4,1,239,463), (39604,12,2,151,227), (44681,4,2,107,1039)]),
  (141391, [(14768,15,1,271,131), (16252,11,5,43,227), (22936,2,1,347,331), (35707,3,2,1187,347), (74007,3,2,191,251)]),
  (141577, [(3619,2,7,271,127), (29234,5,1,443,191), (29648,1,4,251,719), (32293,8,2,631,211), (36679,2,14,383,67), (36759,2,4,443,131), (40065,17,1,59,127), (42578,4,5,107,223), (53790,5,5,179,139), (65680,2,2,1091,431)]),
  (141887, [
   [(128,19,7,311,967), (304,3,15,467,439), (510,1,4,179,563), (581,2,8,811,227), (924,4,4,463,167), (959,10,18,151,79), (1070,4,4,211,359), (1381,1,8,379,563), (1770,9,18,907,503), (1947,3,13,239,947), (2187,9,9,131,43), (2893,3,1,131,811), (2950,8,1,1187,139), (2993,1,18,163,331), (3520,1,8,659,151), (3525,7,9,179,103), (3570,1,3,131,167), (3791,7,18,1123,163), (4221,1,2,719,127), (4260,3,7,1039,1051), (4405,2,3,131,167), (5078,11,8,283,43), (5516,2,3,211,107), (5537,1,4,439,251), (5714,2,9,659,307)],
   [(5788,10,4,47,251), (5939,2,11,127,571), (6573,1,9,739,43), (7331,13,2,487,367), (7384,2,10,1063,139), (7554,8,6,167,607), (7693,8,2,43,167), (8428,4,1,167,467), (8442,7,1,307,127), (8900,2,6,1171,127), (9069,1,1,983,163), (9137,1,1,151,131), (9258,1,8,191,151), (9378,2,3,479,719), (9558,8,1,167,163), (9785,1,10,467,127), (10221,8,7,151,367), (10320,3,2,107,383), (10387,2,2,263,331), (10611,3,5,743,887), (10797,2,1,331,191), (10876,3,2,271,1123), (11097,3,1,491,151), (11254,4,6,619,191), (12510,7,16,127,107)],
   [(12783,2,2,331,223), (12850,8,4,727,179), (12998,9,2,191,991), (13034,2,4,311,479), (13077,6,6,163,571), (13084,6,10,139,151), (13231,4,1,239,107), (13929,1,2,271,151), (14026,2,13,251,163), (14028,3,2,131,331), (14189,4,8,131,251), (14221,7,3,107,311), (14333,6,4,263,211), (14498,1,3,251,127), (14888,8,9,571,191), (15045,4,3,251,179), (15123,1,1,631,863), (15301,3,3,167,547), (15411,2,3,431,163), (15678,11,1,223,647), (15886,8,9,503,167), (15891,3,7,659,439), (16104,17,3,283,223), (16298,1,3,331,179), (16517,0,0,0,0)],
   [(16705,9,10,163,751), (17154,10,17,587,179), (17164,4,17,919,83), (17219,4,1,283,163), (17231,1,1,691,367), (17643,6,8,127,239), (17759,4,2,179,1019), (17912,7,2,439,223), (18330,3,6,163,139), (18535,6,6,107,151), (18638,9,2,139,431), (18659,5,8,163,191), (18688,2,1,647,107), (18758,13,8,59,163), (18829,9,7,227,139), (18896,7,2,239,1091), (18925,2,15,1019,43), (19161,5,16,367,619), (19243,7,5,131,523), (20382,6,2,263,239), (20485,3,2,107,131), (20831,1,3,547,271), (20940,4,8,127,79), (21331,3,7,211,139), (21531,5,8,239,271)],
   [(21543,4,3,107,827), (21696,2,2,263,523), (22404,11,6,43,631), (22487,0,0,0,0), (22648,16,4,167,107), (22766,6,13,743,43), (22790,2,7,479,151), (22812,7,12,151,571), (23019,1,5,547,107), (23182,1,1,139,107), (23349,2,3,359,383), (23521,1,5,499,131), (23949,1,13,659,127), (24042,11,5,1163,211), (24252,6,1,743,107), (24402,9,10,271,131), (24534,5,6,347,227), (24553,2,1,347,271), (24601,6,10,167,439), (25120,7,1,331,223), (25281,10,7,139,191), (25559,5,4,107,179), (25597,2,4,227,307), (25745,2,3,239,151), (26260,19,2,43,1031)],
   [(26745,5,1,439,1031), (27202,1,4,643,547), (27451,12,1,643,1163), (27506,5,4,239,1163), (27568,24,13,167,79), (27903,1,3,659,139), (28108,6,2,167,587), (28222,10,5,43,283), (28538,2,2,479,347), (29167,4,10,463,263), (29323,2,10,263,211), (29443,3,1,947,467), (29751,1,2,839,191), (29881,4,2,839,163), (30243,10,1,43,307), (30306,5,7,151,179), (30485,7,5,107,227), (30571,7,4,431,179), (30661,2,1,383,191), (30786,4,1,491,271), (31624,6,3,379,107), (31634,2,3,563,151), (31691,6,3,263,131), (31777,2,2,911,139), (31928,9,3,283,1063)],
   [(32336,5,6,659,523), (32759,20,2,67,919), (32978,15,1,139,619), (33260,7,7,131,167), (33686,3,7,379,163), (33894,4,7,127,467), (34014,3,1,227,331), (34142,2,3,131,239), (34517,3,4,223,491), (34706,6,4,271,659), (34748,1,4,131,431), (34854,8,10,127,179), (34973,1,6,1103,307), (35176,3,2,787,271), (35345,4,1,163,787), (35439,7,2,271,239), (35746,1,2,491,283), (36173,5,9,271,419), (36306,4,24,139,151), (36519,7,1,263,379), (37274,11,7,263,127), (37297,1,1,307,347), (37460,6,4,167,379), (37568,6,8,211,191), (37658,5,4,1103,487)],
   [(37669,2,5,439,131), (37816,2,3,127,479), (38604,7,4,1123,131), (38748,3,2,487,727), (39646,3,1,223,139), (39667,1,14,1087,191), (39828,1,4,739,647), (39840,2,3,619,379), (39948,1,7,107,367), (40044,7,12,823,967), (40279,1,3,139,127), (40542,2,1,211,151), (40543,3,1,347,967), (40580,1,4,127,487), (40764,3,1,263,239), (40807,2,2,743,151), (41108,4,1,431,311), (41250,2,4,643,379), (41371,4,7,211,311), (41711,4,4,587,191), (41727,4,3,139,499), (42850,3,8,359,467), (43133,6,3,839,263), (43229,8,3,307,523), (43409,1,10,467,379)],
   [(43473,5,8,139,787), (43495,4,5,163,439), (44203,6,4,719,419), (44323,3,6,431,139), (44726,9,5,43,383), (44819,5,3,107,167), (44837,5,2,1123,599), (45427,11,3,263,107), (45769,7,2,179,167), (45888,6,2,139,347), (46120,9,14,47,179), (46201,4,2,883,619), (46364,1,9,439,179), (46468,2,4,787,839), (46926,3,3,859,419), (47448,2,13,503,43), (47774,7,4,599,131), (47888,4,3,947,107), (48319,2,6,223,487), (48504,3,4,743,523), (48551,1,8,487,43), (48578,4,1,223,331), (48807,4,1,271,1187), (48932,8,3,983,211), (48955,4,1,139,127)],
   [(49137,3,14,163,227), (49402,2,4,751,431), (49536,3,2,167,367), (49558,15,9,983,131), (49751,18,16,827,47), (50664,1,1,367,131), (50683,2,5,107,751), (50697,12,3,251,419), (51230,3,3,727,311), (51493,3,21,227,43), (51794,1,2,523,131), (51852,2,3,463,311), (51900,2,10,1087,211), (52047,2,9,523,131), (52219,1,1,163,331), (52430,2,11,739,191), (52593,7,4,331,127), (52704,5,10,271,43), (52760,2,1,163,131), (52895,1,5,107,151), (52929,2,4,127,107), (53119,6,6,983,347), (53280,1,10,127,191), (53867,5,22,163,0), (53896,3,2,443,919)],
   [(54691,12,5,79,107), (54709,1,1,211,163), (55057,3,2,563,827), (55066,7,8,647,263), (55575,1,3,283,223), (55632,5,5,223,947), (56227,5,1,271,379), (56277,4,1,311,211), (56449,9,1,151,659), (56589,5,6,107,347), (56590,17,2,419,911), (56852,3,2,151,107), (57116,2,1,659,1187), (57221,6,3,331,1163), (57510,3,3,331,139), (57651,3,1,131,859), (57701,11,6,47,239), (58087,1,5,163,167), (58365,20,2,107,827), (58891,9,5,631,131), (59192,12,2,691,827), (59213,7,2,331,599), (59722,1,5,151,983), (59975,3,1,347,167), (60470,7,4,643,1103)],
   [(60593,6,6,131,1163), (60660,8,5,167,643), (61073,2,6,163,107), (61270,4,19,239,0), (61540,1,2,1063,647), (61615,8,1,43,647), (61700,1,1,487,839), (61863,1,5,227,163), (61994,3,10,431,271), (62056,16,2,251,911), (62059,14,10,43,719), (62288,3,5,151,107), (62505,2,9,487,67), (62546,4,14,563,367), (62621,3,6,743,127), (63382,3,3,263,191), (63607,3,5,127,131), (63700,3,2,619,107), (63942,9,3,71,443), (63960,2,10,227,47), (64242,3,1,127,443), (64361,10,2,211,463), (64502,8,2,283,587), (64619,10,5,1063,971), (64672,13,3,107,523)],
   [(64777,2,13,1163,43), (64880,9,11,883,443), (65018,2,12,211,479), (65023,2,18,719,0), (65121,2,7,127,131), (65210,1,6,827,823), (65795,1,9,131,647), (65842,1,7,107,419), (65930,8,2,107,307), (65959,7,4,547,991), (66296,11,8,151,787), (66344,5,8,383,1019), (66832,4,2,419,127), (66925,8,4,47,331), (67166,3,8,431,47), (67445,4,1,443,331), (67617,7,3,1171,223), (67744,1,13,283,43), (67897,3,3,307,107), (68098,4,2,659,379), (68449,8,15,547,107), (68502,7,3,179,131), (68504,2,13,787,179), (68542,5,17,727,0), (68573,5,6,107,131)],
   [(68730,2,3,1039,191), (68779,22,1,43,151), (69022,13,10,463,107), (69447,4,2,331,439), (69915,10,1,191,347), (70180,7,4,503,239), (70431,3,10,719,947), (70549,4,10,107,43), (70800,13,6,223,131), (71447,10,7,47,863), (71628,6,12,383,103), (71848,11,6,47,131), (71925,1,6,479,167), (72694,2,2,331,227), (72803,5,1,223,131), (72886,2,8,1039,487), (73119,7,7,167,239), (73286,7,13,167,839), (73732,3,1,1087,347), (74144,4,1,179,307), (74261,9,1,239,811), (74798,8,1,971,379), (74827,8,2,1171,167), (74987,15,7,43,479), (75152,12,11,263,167)],
   [(75303,1,15,443,139), (75735,8,2,419,359), (75742,1,4,251,359), (75869,1,4,179,991), (75874,2,2,263,967), (75943,5,8,523,419), (76000,13,5,127,191), (76108,1,1,191,1187), (76299,1,4,191,227), (76693,4,1,127,379), (76891,2,12,239,307), (76892,3,6,379,727)]].flatten),
  (142073, [(3432,4,1,443,163), (4010,1,4,967,139), (11105,7,2,523,251), (12438,4,1,751,107), (29147,2,3,179,883), (31100,2,25,359,503), (63369,6,3,719,607), (74366,4,4,311,811)]),
  (142321, [(12934,1,17,719,67), (13929,4,25,947,283), (48086,4,7,263,167), (57964,10,10,439,971), (65931,6,2,239,151), (66892,1,4,431,163), (72288,1,3,191,107)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part564_ok : Checked (Cleared 24 31 checks part564) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part570 : List Entry := [
  (142507, [(44524,7,2,1103,863), (50388,4,3,659,607), (52828,2,1,163,491), (67811,8,3,419,1103)]),
  (142631, [(2906,5,7,367,239), (4359,14,6,263,751), (5015,4,21,419,439), (5777,10,6,419,271), (6898,2,10,367,463), (7929,3,17,983,283), (9302,1,3,131,223), (9625,3,5,167,163), (19566,5,6,311,331), (20906,1,4,139,263), (27856,1,5,139,127), (36153,3,1,491,587), (37740,6,7,479,683), (37907,8,7,167,151), (39668,5,2,907,127), (40101,1,4,283,151), (42668,4,2,503,347), (42870,3,2,151,199), (43726,1,9,571,127), (46827,0,0,0,0), (47568,6,5,127,467), (49599,2,3,487,419), (50248,2,7,127,367), (51319,2,3,139,191), (52903,4,1,383,139), (55648,11,3,331,1187), (56422,3,5,227,151), (71429,1,7,227,151), (72459,2,12,151,223)]),
  (142693, [(19580,1,1,263,107), (29151,5,8,739,367), (64655,4,9,107,751), (74770,1,3,823,283)]),
  (143251, [(7194,1,2,443,239), (15448,3,8,787,283), (23518,2,1,251,607), (24842,1,16,191,311), (25413,5,9,199,67), (42479,3,11,283,431), (48094,4,5,523,131), (51472,1,10,947,523), (51736,2,4,467,227)]),
  (143747, [(15440,10,2,811,307), (24834,10,2,59,311), (31240,4,10,131,127), (34443,2,3,199,263), (61635,1,3,107,331), (61834,1,1,307,163)]),
  (143809, [(11218,6,3,439,587), (13684,5,6,131,239), (24779,8,8,139,211), (27624,1,6,251,331), (38399,16,2,823,467), (40803,1,4,1163,631), (42765,5,6,547,271), (54848,3,9,239,211), (57023,1,3,131,439)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part570_ok : Checked (Cleared 24 31 checks part570) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part576 : List Entry := [
  (143933, [(1642,10,3,947,191), (7990,3,6,139,263), (8780,5,5,167,331), (13991,2,12,163,1103), (25414,11,2,151,911), (30895,5,10,227,1039), (31191,1,7,223,331), (37701,2,12,151,47), (40248,2,1,599,139), (46130,1,6,107,739), (50740,9,10,467,311), (55648,3,4,199,827), (58381,19,1,211,887), (59204,5,5,383,419), (62378,2,6,199,167), (69079,7,5,199,211)]),
  (144119, [(31691,2,3,367,499), (49375,12,5,107,919), (54309,19,2,383,151), (60840,3,2,379,251), (75474,1,4,163,1091), (75637,1,1,163,683), (76087,8,5,503,1063)]),
  (144181, [(53261,10,1,643,547), (71079,10,1,199,1171)]),
  (144367, [(19683,5,3,151,271), (27047,3,4,107,163), (41172,1,1,599,307), (41609,1,1,163,223)]),
  (144491, [
   [(4644,6,6,107,283), (7340,5,2,347,499), (8824,3,9,283,163), (10062,2,11,463,223), (19567,3,2,331,211), (25359,0,0,0,0), (30460,6,6,251,467), (35238,2,2,131,191), (44447,10,15,811,163), (46618,4,5,227,151), (47114,4,4,1187,751), (47198,4,5,107,311), (49759,1,6,419,383), (50525,2,3,443,107), (54082,7,8,467,491), (54163,9,3,271,107), (55662,2,3,107,659), (57866,3,12,107,43), (59417,10,3,283,223), (60058,7,5,607,127), (62444,1,1,167,107), (66242,2,6,163,523), (66687,6,9,599,211), (67172,8,3,163,563), (67734,10,17,331,1051)],
   [(69709,5,1,1031,271), (70188,4,2,503,151), (70627,1,4,167,419), (72991,3,7,1063,463), (72996,0,0,0,0), (73412,5,3,131,503)]].flatten),
  (144553, [(6191,1,1,131,167), (18876,17,2,127,211), (29070,2,1,223,167), (34360,1,3,151,239), (35141,3,6,163,479), (38428,6,4,283,139), (51086,4,3,439,163), (60281,2,2,167,431), (72548,2,1,587,107)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part576_ok : Checked (Cleared 24 31 checks part576) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part582 : List Entry := [
  (144863, [(12395,2,2,139,163), (18917,1,7,211,139), (28224,8,6,431,1123), (31708,3,1,139,1171), (34369,6,8,883,199), (37961,7,3,859,1031), (50113,5,1,479,443), (67081,7,3,131,683), (74605,12,3,1123,263)]),
  (145049, [(1273,15,2,439,139), (28368,3,8,719,1063), (45064,2,5,331,251), (57289,3,2,439,467)]),
  (145111, [(25946,10,10,43,199), (31685,6,3,163,211), (35607,2,8,191,307), (41925,1,11,271,107), (60569,9,3,139,991), (67578,2,2,503,131), (69961,8,4,503,139), (70096,6,13,487,179)]),
  (145421, [(25154,9,1,59,263), (26397,10,12,131,227), (28974,5,10,107,571), (39993,4,2,167,827), (45673,5,3,719,151), (62052,1,17,107,211), (74181,5,2,619,859), (74441,1,1,1151,811)]),
  (145793, [(987,13,2,191,631), (8024,2,4,239,167), (9460,1,5,1187,251), (33411,9,4,727,251)]),
  (146351, [(1289,1,2,839,991), (21201,1,5,431,131), (30528,11,19,163,419), (55478,4,3,947,523), (62091,3,6,179,223)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part582_ok : Checked (Cleared 24 31 checks part582) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part588 : List Entry := [
  (146413, [(4917,3,1,283,151), (11265,14,3,151,167), (21472,10,1,223,487), (42745,1,11,751,971), (57723,2,7,211,947), (71896,3,3,107,179), (75099,3,12,887,743)]),
  (146599, [(13394,4,1,1151,587), (15045,1,16,751,107), (22769,2,1,131,647), (30449,4,5,107,547), (34169,1,4,947,439), (35454,4,4,839,359), (47970,5,3,683,1039), (62163,5,1,431,199)]),
  (146723, [(8574,6,7,139,263), (16465,3,1,311,127), (25708,6,2,131,139), (45676,2,11,179,647)]),
  (147281, [(11343,4,1,347,151), (11959,8,1,43,1087), (76800,6,3,607,1039)]),
  (147467, [(1179,3,5,307,191), (14449,1,1,467,127), (17610,2,4,271,1087), (21884,1,6,839,107), (26246,1,6,239,503), (28203,2,11,199,331), (31638,1,6,643,191), (33703,2,3,487,151), (36864,1,6,739,107), (41927,2,2,379,787), (44761,5,4,179,383), (46635,5,10,647,1187), (48547,11,5,367,191), (49420,7,12,887,227), (51706,3,14,191,47), (63081,8,3,191,487), (72799,3,6,367,131), (73132,6,9,107,263)]),
  (147529, [(3805,3,7,739,139), (4455,3,8,751,239), (23310,4,3,431,647), (32747,4,4,271,367), (34419,2,1,131,107), (62017,3,2,127,331), (64355,4,2,683,131), (69466,2,8,383,839)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part588_ok : Checked (Cleared 24 31 checks part588) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part594 : List Entry := [
  (148273, [(48786,5,1,167,127), (55017,6,5,167,227), (60839,2,2,211,983), (64274,21,2,307,719), (66729,7,8,439,467), (70020,1,14,107,439)]),
  (148397, [(5226,3,2,139,227), (21999,4,7,223,127), (31007,2,1,859,167), (35315,10,1,503,131), (39920,3,2,1151,107), (44837,15,17,503,271), (45290,4,8,127,107), (61706,2,5,263,163), (62454,5,5,347,239)]),
  (148459, [(5342,5,17,139,127), (14842,1,2,283,107), (16069,2,8,719,107), (24533,3,7,443,191), (37741,7,6,739,839), (43287,1,10,163,103), (56126,2,3,1051,227)]),
  (148583, [(12793,1,2,239,211), (17716,4,3,1031,131), (25133,1,2,223,131), (27821,1,1,199,179), (37008,9,1,151,107), (41453,1,6,607,311), (42860,10,9,727,167), (48646,1,1,251,463), (50352,11,1,1163,271)]),
  (148769, [(1332,11,2,859,127), (21316,2,5,419,523), (27135,1,11,107,331), (39165,2,8,139,863), (39250,7,9,751,107), (49556,5,9,127,47), (57084,10,1,43,191)]),
  (148831, [(7532,1,2,223,467), (15215,3,2,751,211), (36665,16,7,163,463), (38242,3,8,619,43), (58518,3,3,163,563), (63863,2,2,887,311), (69746,5,5,907,239), (71214,6,4,251,383), (73043,8,5,131,599)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part594_ok : Checked (Cleared 24 31 checks part594) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part600 : List Entry := [
  (149203, [(9480,7,3,271,919), (17499,8,2,163,1091), (18437,13,14,107,59), (27444,5,1,379,167), (38873,3,7,691,191), (45312,2,7,263,443), (68084,8,1,647,307), (73066,6,12,563,43)]),
  (149327, [(8067,6,1,227,151), (11373,7,19,167,43), (14396,3,7,619,139), (30064,6,8,163,547), (35766,1,15,479,127), (44745,1,1,179,503), (47816,8,1,347,163)]),
  (149761, [(12855,7,2,659,631), (14442,12,13,271,223), (19694,3,4,131,947), (22888,1,1,139,211), (34279,1,6,347,947), (44198,1,6,647,607), (49303,1,1,223,199), (50396,1,6,199,467), (55953,6,1,311,223)]),
  (150071, [
   [(1259,5,9,199,379), (2091,1,1,631,191), (2779,4,1,499,647), (4816,6,16,223,467), (4925,6,7,1163,463), (6073,3,1,359,523), (7279,7,1,131,419), (8172,2,9,467,43), (8531,3,6,163,139), (13620,2,2,107,599), (14017,8,2,419,163), (15207,3,3,223,743), (15408,4,5,751,139), (16136,7,2,727,163), (16557,23,1,131,167), (18314,1,9,139,379), (18776,2,7,1151,179), (19069,1,1,283,163), (19307,1,2,223,619), (21215,6,3,139,719), (21324,2,1,107,331), (24600,6,3,367,967), (25479,9,2,359,919), (25757,4,7,311,179), (27143,2,6,251,863)],
   [(28767,5,2,467,659), (28829,6,3,107,1039), (31874,4,7,811,523), (32336,0,0,0,0), (33990,0,0,0,0), (35510,13,4,43,311), (37322,2,14,127,271), (38356,7,4,503,547), (39474,5,7,107,751), (41925,5,3,479,167), (43050,3,4,359,659), (45166,4,1,631,151), (48832,20,15,607,43), (51186,7,1,1091,139), (51976,2,18,263,307), (55813,1,5,691,151), (59576,5,2,359,419), (60671,9,3,43,191), (64275,4,10,1123,311), (65333,3,6,739,211), (65850,2,1,491,107), (65864,12,6,191,151), (71681,5,3,107,127), (72212,16,1,43,347), (73057,5,1,163,127)]].flatten),
  (150443, [
   [(163,6,4,359,887), (264,3,3,379,131), (562,5,7,151,127), (1561,3,9,251,191), (1707,2,2,151,139), (1905,1,6,167,487), (2071,1,5,239,131), (2366,5,5,307,227), (2408,9,9,47,251), (2961,1,6,151,239), (3102,5,4,587,607), (3146,12,3,43,131), (3251,10,10,367,43), (3261,15,7,239,887), (3509,2,10,883,43), (3631,3,6,263,199), (3764,3,2,691,1151), (3890,5,2,647,263), (4136,11,1,739,151), (4238,2,5,271,379), (4535,7,3,163,1031), (4571,7,3,491,127), (4704,4,10,151,107), (4935,8,4,167,331), (4985,1,2,367,643)],
   [(5167,4,4,347,251), (5209,3,3,263,1187), (5455,7,8,331,547), (5695,4,5,163,487), (5809,3,7,383,911), (5977,4,3,463,547), (6036,10,5,431,1171), (6235,3,6,163,107), (6313,3,12,167,947), (6553,1,2,311,131), (6884,5,11,127,131), (7115,1,3,127,139), (7257,9,7,283,367), (7310,2,7,359,619), (7740,10,8,719,1187), (8299,14,8,367,727), (8908,3,3,223,311), (8949,10,4,331,1087), (8987,5,1,1063,419), (9068,4,2,647,367), (9281,1,3,227,151), (9291,9,12,523,571), (9840,10,3,499,191), (9987,2,4,347,359), (10062,8,1,191,367)],
   [(10105,25,3,227,827), (10363,1,4,179,547), (10650,7,5,167,571), (11309,4,5,139,167), (11352,4,3,107,523), (11430,11,1,43,487), (11721,20,3,347,107), (12099,5,6,107,683), (12120,3,1,659,271), (12341,3,4,499,167), (12549,20,1,163,179), (12734,1,2,263,163), (12925,4,4,223,431), (13505,2,5,179,571), (13564,3,4,283,179), (14050,3,5,683,367), (14504,5,2,127,331), (14626,7,7,883,139), (14852,9,2,167,251), (14961,8,2,383,307), (15619,7,4,163,223), (15636,9,10,271,911), (15933,1,1,167,263), (16125,1,12,839,439), (16197,1,4,107,619)],
   [(16265,8,6,283,743), (16383,4,5,167,491), (16499,7,2,107,167), (16579,4,4,359,1123), (16697,5,18,199,563), (16991,1,15,419,139), (17519,2,5,191,331), (18463,8,6,127,487), (18536,2,1,523,587), (18969,4,3,431,1031), (19146,2,4,439,971), (19314,7,7,863,131), (19853,3,3,463,107), (19975,6,12,1103,179), (20359,1,6,547,107), (20382,9,2,107,127), (20442,1,1,167,131), (20468,8,9,131,59), (20519,2,4,1031,467), (20621,2,1,631,911), (21394,3,5,163,271), (21523,1,4,887,283), (22231,9,4,83,311), (22579,1,6,139,571), (22618,2,15,139,659)],
   [(22750,1,5,347,479), (22833,5,2,743,199), (23149,2,12,151,439), (23159,1,5,491,1163), (23214,9,3,163,311), (23263,4,1,139,239), (23287,10,2,307,1171), (23773,12,1,919,271), (23811,5,2,619,127), (23905,4,4,347,307), (24019,2,2,743,347), (24338,2,6,239,139), (24361,10,8,191,827), (24659,2,5,151,991), (24703,1,1,983,307), (24750,2,2,167,1091), (25301,3,2,107,271), (25419,12,2,223,431), (25565,2,1,151,947), (25964,10,20,751,307), (26376,1,11,547,419), (26389,4,1,859,107), (26637,9,13,163,43), (26696,2,10,359,863), (26727,4,2,431,131)],
   [(26980,1,10,131,919), (27028,4,2,347,467), (27069,2,9,191,239), (27100,7,1,919,1087), (27109,2,2,179,859), (27139,5,2,191,751), (27337,1,10,991,659), (27358,3,1,487,199), (27366,4,2,479,191), (27394,8,4,347,163), (28455,8,3,43,263), (28631,1,12,151,43), (29149,5,1,251,199), (29234,5,1,199,743), (29518,4,1,139,419), (29904,2,6,571,691), (30401,3,2,1187,491), (30472,3,3,751,467), (30530,5,2,263,479), (30917,5,2,307,563), (30950,2,5,163,659), (31866,1,2,479,107), (32655,2,2,107,1171), (32710,20,11,43,139), (32919,5,5,127,571)],
   [(33060,4,3,199,331), (33286,2,8,691,811), (33765,1,2,151,827), (33867,3,2,659,167), (34365,1,11,359,43), (34475,5,4,263,431), (34509,3,2,151,587), (34959,6,11,607,47), (35664,2,8,191,367), (35908,1,15,967,43), (36209,4,3,283,971), (36226,2,1,499,163), (36368,6,2,199,239), (36378,10,5,59,139), (36671,1,1,443,523), (36857,3,2,107,587), (36999,8,7,139,131), (37083,9,3,887,127), (37205,1,1,223,151), (37575,23,4,347,227), (37926,4,4,167,131), (37972,8,3,139,127), (38055,3,10,743,67), (38528,2,8,1091,479), (38673,1,2,359,479)],
   [(38994,1,2,283,523), (39061,9,1,71,223), (39593,4,9,127,619), (39826,4,3,199,131), (40113,1,3,463,167), (40234,1,2,787,971), (40439,2,7,191,199), (40685,6,5,379,463), (41505,13,2,47,467), (41651,1,2,167,383), (41671,10,9,439,191), (42130,15,6,571,139), (42175,2,4,151,463), (42398,2,5,263,383), (42500,6,6,827,263), (42578,31,2,71,131), (42874,1,3,1019,571), (42973,1,4,839,263), (43008,29,4,107,379), (43046,2,2,367,283), (43477,6,1,811,199), (43510,1,12,499,107), (43737,8,1,499,307), (43742,8,1,271,619), (43843,7,10,443,43)],
   [(44015,1,1,179,991), (44111,17,1,479,719), (44161,9,5,1187,683), (44462,13,2,859,311), (45045,1,3,719,347), (45217,11,9,503,563), (45709,2,12,107,263), (45813,7,2,463,503), (46279,8,3,463,383), (46350,2,3,311,467), (46464,9,6,823,271), (46981,5,1,107,487), (47002,10,2,139,227), (47093,4,8,131,239), (47121,7,3,199,307), (47190,1,3,227,659), (47231,2,2,283,251), (47468,6,1,239,107), (47583,9,11,127,139), (47902,2,6,163,151), (48140,2,2,271,283), (48529,2,1,379,167), (48694,9,1,239,619), (49035,10,2,127,239), (49284,1,1,307,139)],
   [(49303,6,7,199,167), (49460,1,16,227,523), (49536,15,2,67,419), (49969,2,1,1019,659), (50075,7,3,919,487), (50168,1,13,127,251), (50697,2,3,499,367), (51046,16,2,971,271), (51071,4,5,419,1163), (51594,1,4,367,587), (51596,2,2,491,151), (51625,12,5,179,227), (51891,1,2,179,739), (52068,2,9,607,151), (52096,3,6,599,991), (52350,1,21,863,547), (52951,6,2,179,283), (53006,6,3,167,191), (53135,1,13,907,491), (53720,8,2,179,359), (53985,11,7,239,683), (54162,2,7,107,239), (54371,9,1,503,131), (54716,9,4,947,139), (54886,2,2,131,331)],
   [(54972,2,1,379,179), (55509,1,1,151,179), (55523,8,3,251,499), (56196,2,2,131,127), (56362,5,2,191,439), (56853,2,3,283,523), (57177,6,6,263,307), (57284,12,6,107,227), (57358,4,5,1087,503), (57509,6,1,487,283), (57640,5,4,151,347), (57667,3,3,347,1123), (57786,3,7,127,491), (57875,9,3,647,479), (58261,4,2,487,1187), (58706,1,8,719,43), (58957,4,3,367,179), (59036,2,3,139,547), (59206,1,5,131,971), (59578,11,1,59,1123), (59618,1,3,163,379), (59645,3,2,271,191), (60160,10,4,179,607), (60347,18,10,131,167), (60426,2,5,139,127)],
   [(60727,7,3,131,107), (61037,1,1,227,751), (61096,1,11,151,499), (61258,2,4,191,751), (61285,6,13,587,283), (61474,1,12,499,751), (61484,3,4,347,1051), (61560,1,3,727,223), (61881,4,3,239,139), (62105,11,11,431,107), (62196,2,6,1171,107), (62733,1,13,191,163), (62933,2,6,587,199), (63099,1,2,307,383), (63106,12,8,223,239), (63428,15,5,59,547), (63487,4,3,571,463), (63750,4,4,827,263), (63873,8,12,463,331), (64105,3,3,151,139), (64123,2,4,191,479), (64353,6,9,643,239), (64379,11,9,311,47), (64680,9,2,107,647), (64943,15,16,499,79)],
   [(64986,1,12,887,163), (65048,7,2,227,239), (65077,7,1,107,163), (65310,1,1,107,1171), (65342,5,1,463,599), (65463,10,7,43,107), (65538,12,3,47,263), (65710,4,7,227,331), (66120,2,7,199,503), (66233,3,7,499,463), (66336,8,4,163,619), (66345,8,10,107,163), (66575,3,8,523,43), (67126,1,7,191,503), (67148,5,16,163,47), (67222,9,6,151,263), (67355,5,4,487,223), (67401,1,4,547,131), (67406,1,5,523,191), (67645,2,1,1063,607), (67655,6,4,359,163), (67692,3,7,127,307), (67775,3,1,179,839), (68244,4,5,971,307), (68373,1,10,571,947)],
   [(68576,15,1,379,179), (69071,14,2,227,463), (69228,1,3,479,151), (69531,20,2,859,127), (69580,5,9,499,223), (69697,1,3,107,179), (69918,3,13,607,227), (70143,6,1,191,199), (70287,7,2,607,271), (70312,12,5,43,359), (70356,12,10,79,199), (70596,6,17,199,43), (71040,16,3,443,151), (71150,3,2,547,647), (71296,3,1,283,919), (71302,1,1,107,239), (71498,8,1,43,127), (71644,9,3,431,151), (71704,5,8,1063,271), (71804,16,9,131,311), (72118,1,3,179,331), (72380,2,4,139,1091), (72709,2,7,127,379), (72729,2,4,571,1123), (72787,3,6,179,599)],
   [(72869,6,5,1051,163), (73010,4,1,263,691), (73034,8,1,227,659), (73203,3,1,359,467), (73275,4,2,431,107), (73884,9,18,191,0), (73921,1,3,971,1051), (73976,1,2,227,127), (74123,1,1,911,199), (74929,2,1,131,311), (74973,1,1,311,827), (75078,1,2,1087,883), (75482,1,16,1019,347), (75680,13,14,223,179), (75802,2,2,223,443), (75870,2,17,1187,0), (76031,3,4,223,347), (76540,10,3,47,547)]].flatten),
  (150691, [(4199,1,3,199,311), (5031,3,3,191,107), (15093,1,1,191,107), (18482,1,17,131,863), (30704,9,3,383,991), (33242,4,4,139,487), (38741,5,10,223,283)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part600_ok : Checked (Cleared 24 31 checks part600) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part606 : List Entry := [
  (151001, [(22361,4,11,727,239), (41539,12,1,431,227), (43388,6,3,199,179)]),
  (151187, [(781,2,3,179,503), (36476,3,4,223,383), (37433,3,5,823,263), (54203,5,2,191,547), (55041,12,1,683,631), (59802,2,7,367,463)]),
  (151559, [(13343,6,6,599,107), (24569,1,6,139,491), (25367,16,2,431,887), (25427,18,2,103,439), (52194,1,1,107,1151), (61501,4,1,163,499), (70911,5,1,139,947), (71074,5,1,491,1039)]),
  (151807, [(1786,4,1,479,127), (4128,1,3,811,887), (8354,7,3,571,1019), (11837,6,6,131,547), (17665,1,1,419,131), (19176,3,1,239,271), (21215,10,1,107,743), (22615,2,6,107,883), (23336,4,10,587,43), (27829,7,4,863,271), (28097,1,8,463,131), (29205,0,0,0,0), (31003,5,4,167,191), (42789,8,2,139,907), (54972,4,5,383,367), (57242,10,1,359,167), (59144,1,8,619,71), (61017,8,2,47,467), (67052,2,1,127,131), (67365,4,2,1031,167), (67652,5,1,811,263), (68021,1,4,107,787), (71355,5,1,311,599), (73641,4,11,227,47)]),
  (151993, [(11430,3,2,199,139), (14552,2,1,839,499), (16700,3,16,163,719), (21680,2,2,1187,307), (42922,3,1,191,199), (46812,1,10,131,383), (53432,3,2,107,743), (55753,2,3,947,719), (58639,5,1,167,367), (64458,2,5,467,1087)]),
  (152179, [(1551,1,9,211,131), (5263,3,2,631,263), (34169,6,7,571,107), (41289,3,5,263,283), (59926,1,1,139,751), (69864,4,13,1039,43), (74132,2,12,107,1051)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part606_ok : Checked (Cleared 24 31 checks part606) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part612 : List Entry := [
  (152489, [(16993,1,1,467,691), (25197,7,1,131,1123), (27504,13,9,131,43), (30348,15,9,151,127), (50138,10,1,251,659), (52538,10,3,499,1091), (57087,1,4,1103,907), (60423,1,8,863,311), (62886,6,7,1087,211)]),
  (152861, [(5409,14,6,163,1039), (17219,12,5,43,463), (31285,5,8,883,587), (38802,4,9,383,179), (43341,1,7,823,251), (46995,5,12,1091,223), (56111,4,2,1171,179)]),
  (152923, [(5705,1,24,347,43), (18190,2,8,283,43), (21103,5,1,599,191), (29401,3,11,311,43), (29971,6,5,631,487), (49809,7,4,107,139), (66597,3,6,163,443), (67065,7,1,631,487), (72492,7,4,599,1163), (76516,4,6,479,359)]),
  (153047, [(25702,4,14,239,271), (51156,16,7,47,139), (60771,12,1,1163,139), (63106,1,1,107,523), (69642,1,7,127,179)]),
  (153233, [(22199,15,10,911,167), (31485,9,4,43,419), (36331,3,2,199,947), (54649,1,5,419,151), (64264,5,2,643,479), (75723,3,5,151,383)]),
  (153481, [(26477,5,10,131,163), (27176,10,4,463,179), (31605,5,3,223,631), (40241,1,4,587,383), (43408,6,8,283,211), (61100,6,5,419,643)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part612_ok : Checked (Cleared 24 31 checks part612) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part618 : List Entry := [
  (153667, [(7708,3,9,107,59), (9976,3,2,547,127), (45829,2,6,1087,379), (71715,4,7,839,227)]),
  (153977, [(23686,1,1,359,127), (32474,2,5,499,127), (40221,11,2,139,491)]),
  (154039, [(14555,3,6,263,127), (18658,8,1,43,227), (24727,6,1,347,283), (33196,10,7,211,191), (52282,3,6,151,167), (58279,8,1,683,991), (71678,6,10,127,131)]),
  (154163, [(7477,14,8,167,359), (9682,5,3,367,599), (12943,1,2,131,191), (16857,2,5,139,503), (68155,1,7,467,991)]),
  (154597, [(3337,3,14,271,103), (40271,7,7,691,167), (48273,1,10,439,43), (52391,4,10,211,199), (61834,1,1,283,1063), (76765,7,1,479,523)]),
  (154783, [(13779,8,9,643,43), (28118,7,6,227,239), (67646,1,4,463,1163), (71863,3,12,467,227), (71984,10,2,739,359)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part618_ok : Checked (Cleared 24 31 checks part618) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part624 : List Entry := [
  (154969, [(19875,8,6,859,271), (20990,5,9,311,131), (28294,3,1,211,127), (39621,1,5,1019,739), (39783,1,1,1103,647), (44562,5,7,587,1019), (59693,5,3,251,211), (66916,8,1,67,907)]),
  (155093, [(8911,8,9,223,47), (51721,3,3,127,251), (57743,7,1,107,311)]),
  (155279, [(2017,4,9,491,59), (14218,7,5,167,347), (17358,4,6,739,127), (29681,1,2,499,359), (32334,1,11,383,139), (32996,11,5,139,131), (40436,8,1,719,383), (44039,1,7,443,191), (45378,6,10,271,739), (53455,7,8,827,599), (55201,1,2,1123,199), (62292,3,6,367,167)]),
  (155341, [(17605,4,2,263,491), (54868,3,5,607,223), (58320,2,2,419,163), (67429,1,7,139,107)]),
  (155651, [(2142,2,9,167,199), (2168,1,5,223,523), (13436,11,4,619,1087), (37781,5,6,359,139), (41366,5,1,659,787), (54169,1,3,907,127), (57872,5,6,1031,383), (58216,2,12,107,67)]),
  (155713, [(14244,3,5,251,263), (36089,1,9,227,347), (40213,6,1,1103,163), (40836,4,2,1051,683), (51629,1,5,467,151), (69416,5,1,479,839), (76382,2,6,367,127)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part624_ok : Checked (Cleared 24 31 checks part624) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part630 : List Entry := [
  (155899, [
   [(2365,1,6,383,167), (5041,4,2,691,151), (5054,6,8,383,311), (5461,5,1,239,491), (6519,12,8,307,251), (10191,1,3,263,383), (11176,5,9,827,659), (17400,1,3,151,503), (19293,11,1,127,151), (21672,10,2,151,307), (23089,2,5,199,163), (23162,11,1,631,131), (23919,2,2,227,1163), (28426,2,2,467,307), (28549,3,10,251,127), (32627,1,8,751,167), (32781,13,17,191,331), (33127,6,2,263,151), (33894,2,4,263,491), (34525,8,2,227,179), (34621,9,2,263,139), (38438,10,2,271,1063), (40166,2,3,167,163), (40271,5,2,223,347), (41319,7,10,787,383)],
   [(41677,2,2,419,523), (47543,2,2,419,191), (48318,8,12,263,103), (48997,10,7,919,443), (50006,8,1,223,347), (51199,2,12,359,163), (51593,7,8,419,127), (56932,2,1,131,631), (60664,3,2,383,751), (61006,0,0,0,0), (61189,6,12,191,503), (61543,12,5,503,127), (63822,1,6,131,727), (67826,1,21,251,0), (68884,3,3,263,643), (69714,3,1,739,331), (71590,4,2,719,223), (72862,6,6,131,263), (75476,2,7,379,727), (76138,4,1,127,727)]].flatten),
  (156209, [(27625,5,2,479,139), (36090,3,2,619,167), (40308,2,9,463,271), (44553,1,1,131,359), (66532,1,2,523,491)]),
  (156271, [(1407,1,1,947,223), (3523,8,11,643,719), (13405,6,3,491,199), (16823,2,5,167,691), (22008,1,13,223,911), (33113,5,9,107,331), (36287,2,1,491,179), (46342,3,24,1091,127), (48559,1,10,179,127), (49092,10,2,47,439), (54739,8,4,599,487), (64645,2,14,271,379), (75787,1,2,563,191), (75866,5,2,239,739)]),
  (156581, [(19472,11,4,131,167), (28000,7,2,127,307), (30159,2,9,1087,487), (40210,3,1,251,131), (47586,1,1,967,127), (51471,24,2,191,659), (59285,2,1,107,179), (73515,1,2,311,199)]),
  (156643, [(26196,4,11,479,139), (31758,4,3,199,367), (71017,1,5,1187,587), (76405,6,1,379,179), (76642,2,11,347,179)]),
  (156829, [(16039,6,1,487,107), (25913,14,5,331,883), (32078,3,2,487,563), (64020,9,2,59,499), (65618,7,7,139,431), (66062,5,5,127,223), (74971,1,4,659,827), (76713,2,3,239,1091)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part630_ok : Checked (Cleared 24 31 checks part630) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part636 : List Entry := [
  (157387, [(6460,2,1,227,139), (34942,4,12,139,199), (55962,8,6,563,1123), (56046,3,1,107,191), (70830,5,3,383,1031)]),
  (157511, [(9344,3,2,251,311), (12251,9,16,127,239), (17818,1,3,139,719), (40598,2,4,283,107), (51271,1,1,499,727), (52315,9,7,443,359)]),
  (157697, [(1675,6,3,131,239), (10503,3,3,787,283), (28124,6,4,151,311), (31519,20,1,263,251), (43099,3,13,1051,307), (59277,11,17,199,83)]),
  (158069, [(1880,5,4,179,307), (14576,2,1,107,151), (20867,1,11,139,523), (29186,22,1,307,131), (34857,3,12,563,331), (56979,2,14,739,503), (61912,2,9,631,107), (71079,5,2,107,863), (73257,2,1,179,419), (73276,5,1,311,487)]),
  (158131, [(16641,1,3,479,179), (17286,16,9,199,151), (19954,6,1,263,367), (22901,2,1,163,787), (55920,7,1,631,367), (56418,2,9,463,443), (57554,10,1,419,107), (60031,1,16,131,179), (68056,3,1,107,167)]),
  (158317, [(48026,3,5,163,307), (56175,1,11,487,727)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part636_ok : Checked (Cleared 24 31 checks part636) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part642 : List Entry := [
  (158503, [(33411,4,5,1019,787), (42155,11,11,127,139), (48238,7,2,227,263), (51229,1,1,179,239), (62377,12,5,43,383), (68085,6,2,443,587)]),
  (158689, [(39156,8,1,131,563), (42555,5,5,139,263), (57147,3,10,163,607), (60220,1,3,503,151), (64534,3,2,271,167)]),
  (158999, [
   [(14,4,11,139,131), (1050,6,2,491,163), (1319,9,3,139,439), (1728,3,3,691,1163), (1941,1,5,467,883), (1981,20,2,947,199), (2055,4,7,167,311), (2106,2,14,107,163), (2255,2,1,227,727), (2307,5,1,127,139), (2394,3,11,131,307), (2537,11,2,443,151), (2590,3,2,1187,379), (2871,2,19,727,383), (2891,12,2,131,139), (3215,2,8,263,307), (3554,1,16,239,103), (4223,3,5,719,307), (4343,6,1,647,227), (4671,2,6,179,151), (4754,2,3,139,571), (4770,2,7,131,251), (5025,2,5,1039,331), (5095,7,4,127,443), (5424,8,3,331,467)],
   [(5977,3,3,487,827), (6431,4,1,431,359), (6473,2,3,131,151), (6585,1,15,199,227), (6606,7,2,1171,179), (6720,2,1,127,263), (6791,1,8,491,347), (6834,4,7,367,131), (7116,1,7,839,983), (7147,3,1,127,839), (7267,5,1,139,419), (7282,1,2,491,131), (8256,3,4,283,107), (8290,3,1,127,251), (8429,10,1,139,227), (8858,1,5,443,619), (8911,5,11,127,239), (8930,7,6,499,431), (9048,4,5,179,151), (9173,1,6,347,283), (9426,4,10,647,271), (9461,8,2,107,271), (9466,4,7,139,167), (9638,7,1,647,191), (9823,3,14,359,43)],
   [(10148,3,7,211,1031), (10207,14,1,131,1031), (10254,2,9,1051,43), (10289,2,4,167,107), (10341,9,2,127,163), (10434,4,3,151,499), (10437,4,8,283,211), (11415,2,2,107,991), (11515,14,14,863,107), (11610,10,10,379,127), (12105,11,11,379,1063), (12243,1,1,271,263), (12553,1,2,131,107), (12946,1,2,131,311), (13105,2,15,487,379), (13131,2,6,163,199), (13591,17,11,1031,127), (13963,2,2,167,131), (14147,1,5,199,719), (14285,18,1,131,151), (15188,4,2,271,863), (15289,6,3,491,1103), (15907,3,10,263,107), (15972,8,7,199,607), (16082,12,3,647,283)],
   [(16168,3,14,631,547), (16402,4,3,131,1187), (16497,9,5,571,179), (16530,8,10,727,43), (16589,7,17,239,107), (16669,8,6,47,307), (17726,8,9,251,127), (17822,6,7,107,251), (17950,1,2,911,251), (18447,14,17,59,239), (18620,1,3,967,191), (18772,3,6,167,107), (18809,2,3,211,263), (19409,1,12,127,139), (19479,6,4,331,467), (19670,9,6,227,739), (19970,5,1,227,107), (20140,2,13,163,139), (20583,1,7,107,251), (20886,4,2,127,199), (21012,9,1,107,907), (21084,2,2,563,1031), (21497,2,1,179,163), (21533,6,1,547,151), (21571,1,5,359,227)],
   [(21706,2,19,127,271), (21954,6,2,211,131), (22151,2,2,263,443), (22309,8,14,47,263), (22513,1,19,163,107), (22646,12,5,43,271), (22886,11,7,251,419), (22959,5,13,563,151), (23220,5,5,379,127), (23518,10,10,251,271), (23693,5,6,251,131), (23779,14,1,571,163), (23907,6,2,467,487), (25045,2,9,367,251), (25098,6,2,107,131), (25127,20,12,167,43), (25915,1,9,131,151), (25994,3,9,311,419), (26530,8,6,43,331), (26558,2,6,571,827), (26866,2,4,463,127), (26973,5,1,499,383), (27213,3,2,127,479), (27422,6,1,167,151), (27578,1,6,139,359)],
   [(27848,3,10,127,491), (27873,2,17,523,47), (28740,8,9,367,811), (28758,1,8,887,151), (28783,6,5,127,307), (28992,12,12,1103,827), (29234,11,1,107,151), (29978,6,12,467,307), (30069,3,4,151,271), (30172,4,1,487,787), (30229,1,7,859,271), (30378,4,1,863,251), (30647,2,10,271,151), (31169,8,4,307,163), (31504,8,2,191,251), (31667,16,2,199,739), (31706,4,2,139,107), (31721,3,8,727,127), (31873,5,3,151,107), (31968,6,1,311,263), (31978,3,11,647,131), (32422,1,5,347,311), (32451,3,2,227,1019), (32575,7,5,503,439), (32751,1,4,751,359)],
   [(32991,1,3,947,479), (33070,6,1,263,163), (33210,8,6,1123,151), (33500,11,3,151,131), (33688,4,9,107,179), (33864,9,1,43,167), (34787,2,1,127,479), (34843,1,1,199,107), (35017,6,3,367,127), (35026,3,1,743,163), (35252,4,1,211,739), (35355,7,1,419,1087), (35398,3,1,659,251), (35525,2,3,271,127), (35659,3,10,463,199), (35790,4,4,131,347), (35856,3,9,227,67), (35859,3,6,719,191), (36092,5,1,163,743), (36218,8,12,359,127), (36498,12,2,883,263), (36582,7,2,487,311), (36824,2,3,199,151), (36895,4,2,359,211), (37213,2,2,227,443)],
   [(37252,12,5,251,467), (37271,8,5,691,107), (37318,7,2,107,439), (37367,1,7,359,1019), (37877,5,3,479,179), (38284,6,5,307,199), (38872,1,1,487,491), (38888,10,5,887,163), (39108,2,6,683,331), (39216,1,2,1171,211), (39259,4,21,631,199), (39351,4,1,139,151), (39382,4,9,491,383), (39489,9,3,491,331), (39528,8,1,71,227), (39665,11,1,307,251), (39713,9,13,167,947), (39855,3,7,859,631), (39919,9,3,163,131), (40044,2,6,359,263), (40053,11,5,167,107), (40090,5,4,107,1087), (40134,6,1,139,643), (40173,1,1,1163,599), (40186,3,1,151,919)],
   [(40535,19,1,43,127), (40879,15,1,139,823), (41072,2,4,227,179), (41357,20,3,43,139), (41430,7,4,139,179), (41713,3,1,743,167), (42012,6,1,263,107), (42398,7,5,691,587), (42533,1,2,431,571), (42870,8,4,43,991), (43186,6,1,199,691), (44043,4,3,131,419), (44109,6,6,211,619), (44177,9,7,179,251), (44407,6,7,1051,151), (44935,1,4,463,599), (45171,13,4,67,107), (45181,11,7,47,251), (45207,5,7,263,307), (45263,8,12,271,139), (45332,18,5,131,251), (45503,7,10,163,139), (45546,1,1,563,191), (45881,9,5,311,499), (45961,7,3,631,743)],
   [(46056,2,1,967,1039), (46096,1,2,239,227), (46619,14,1,571,919), (46793,9,2,383,107), (47048,4,3,127,1031), (47190,12,7,887,479), (47383,9,4,463,419), (47613,4,13,239,311), (47705,1,4,431,263), (47882,2,2,227,587), (48060,9,3,127,983), (48142,10,13,43,863), (48151,5,6,131,431), (48194,11,3,131,607), (48805,3,8,107,383), (49298,1,1,419,127), (49491,3,4,571,131), (49708,6,2,107,863), (50319,3,16,163,67), (50335,2,4,883,263), (50396,5,9,439,251), (51277,7,4,419,139), (51340,6,6,239,283), (51410,5,9,167,191), (52203,2,3,367,107)],
   [(52236,18,2,47,139), (52476,9,2,463,239), (52540,2,10,167,47), (52552,2,5,487,283), (52708,10,6,479,359), (52730,9,2,263,631), (53171,8,1,227,487), (53463,19,8,443,311), (53467,4,7,947,151), (53710,1,2,139,743), (53740,14,6,83,167), (53869,5,10,127,443), (53984,1,4,331,691), (54115,7,3,211,523), (54138,17,1,107,367), (54853,2,3,127,131), (54896,6,1,331,359), (54943,1,9,487,79), (54982,2,5,991,179), (55218,13,4,43,199), (55318,3,8,131,59), (55363,4,3,647,919), (55458,2,5,331,787), (55507,2,1,179,271), (55553,1,2,211,311)],
   [(55902,5,1,311,127), (55916,2,4,503,347), (55932,9,5,191,467), (55968,6,11,1051,367), (56121,2,4,271,263), (57340,2,2,311,383), (57384,8,10,251,179), (57666,2,11,983,911), (57755,7,14,107,307), (57777,11,13,47,107), (57902,5,15,571,167), (58183,7,9,107,563), (59076,3,5,631,739), (59147,17,3,251,127), (59384,11,3,547,167), (59447,3,2,163,127), (59621,1,19,563,211), (59687,1,13,139,179), (59828,2,2,311,127), (60178,1,2,179,463), (60396,8,1,167,911), (60550,11,8,47,127), (60673,24,3,0,331), (60782,2,2,971,191), (60867,4,9,719,359)],
   [(61059,8,2,43,307), (61103,14,5,887,131), (61189,5,9,179,251), (61265,2,6,1151,947), (61573,1,4,127,463), (61920,3,1,139,167), (62178,1,16,191,67), (62224,5,7,151,191), (62322,7,3,311,127), (62355,2,1,307,139), (62565,5,12,263,107), (62794,4,1,479,359), (62927,4,1,179,191), (62983,9,7,1187,1051), (63048,3,1,859,479), (63269,3,12,1031,127), (63367,3,3,307,1163), (63640,2,6,1063,307), (63772,2,3,227,359), (64241,1,5,163,127), (64296,11,2,43,151), (64361,3,14,347,199), (64390,16,10,599,751), (64617,5,2,163,383), (64619,3,7,131,367)],
   [(64902,3,1,307,1019), (64949,8,4,563,131), (65127,5,10,179,107), (65579,7,8,263,367), (65793,5,10,199,467), (65891,1,2,127,251), (65942,1,5,139,827), (66014,7,7,463,251), (66509,6,2,691,599), (66552,7,2,827,647), (66927,9,13,139,47), (67449,1,1,107,179), (67496,2,5,907,347), (67562,5,6,263,251), (67575,5,2,479,127), (67709,1,4,263,251), (67777,1,1,443,251), (67822,5,1,239,1091), (67829,2,2,151,127), (68432,13,5,283,127), (68622,5,1,251,283), (68714,2,8,163,479), (69390,3,7,163,367), (70046,17,1,443,107), (70458,4,11,439,463)],
   [(70550,4,7,199,383), (70710,4,3,107,547), (71016,8,1,67,1019), (71018,3,1,271,383), (71046,6,2,199,179), (71196,1,5,331,811), (71531,1,4,587,347), (71652,4,3,719,983), (71777,2,1,463,127), (71959,1,7,523,367), (72937,4,2,1019,563), (73034,1,8,251,67), (73219,9,16,283,107), (73430,16,8,67,1103), (73454,4,8,311,151), (73502,9,7,283,439), (73552,4,2,151,179), (73555,9,1,59,127), (73834,14,2,643,719), (73860,6,5,211,907), (73907,12,1,443,131), (73927,9,12,211,199), (73978,6,5,163,151), (74415,5,8,331,179), (74639,6,4,107,547)],
   [(74660,2,9,179,467), (74664,19,2,0,211), (74892,14,15,467,151), (75196,5,11,463,43), (75294,2,8,107,43), (75579,6,4,139,379), (75709,5,8,239,167), (75723,2,5,163,743), (76515,3,1,139,467), (76558,2,8,131,59)]].flatten),
  (159557, [(5891,8,2,419,163), (8509,7,14,167,151), (20571,2,3,607,643), (28638,1,8,823,239), (34372,9,2,199,107), (39635,3,1,199,167), (55193,1,3,307,107), (69312,5,3,131,311), (70706,8,6,479,167)]),
  (159743, [(10280,4,1,419,107), (20252,1,8,191,587), (29237,1,13,479,271), (44294,1,6,151,223), (57003,5,1,331,599), (60635,6,1,151,139), (62704,3,3,263,163)]),
  (160177, [(21515,20,2,47,163), (28595,8,1,139,251), (46436,9,2,151,131), (48552,12,5,463,223), (49020,4,2,199,211), (51137,1,3,211,367), (68456,9,9,751,379)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part642_ok : Checked (Cleared 24 31 checks part642) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part648 : List Entry := [
  (160301, [(869,2,18,163,43), (3555,19,4,467,251), (3618,2,2,191,743), (12194,3,1,907,263), (19129,5,9,463,971), (20864,5,12,887,107), (31232,6,1,311,107), (53879,1,5,683,1123)]),
  (160487, [(18813,4,1,359,107), (23103,6,14,647,107), (29093,8,8,107,43), (30939,2,2,151,631), (39673,1,8,383,139), (41655,1,6,127,227), (59395,6,2,1163,251), (76186,1,1,739,379), (76323,3,12,547,223)]),
  (160549, [(3367,8,10,691,251), (25837,9,9,191,43), (27759,3,1,1051,107), (29540,1,3,911,443), (36974,21,9,199,43), (63384,3,2,439,739)]),
  (160859, [(707,3,25,131,107), (2534,4,1,139,167), (26806,4,8,503,107), (30503,3,4,907,631), (40377,22,5,59,191), (75830,7,2,271,139)]),
  (161107, [(7009,2,5,251,131), (8166,4,5,179,419), (13146,4,1,383,743), (14891,3,2,331,1019), (21997,5,7,859,107), (23497,2,9,1051,239), (32865,4,2,367,283), (33276,4,1,151,823), (37708,1,4,223,571), (52675,4,2,191,283), (59469,5,1,739,239)]),
  (161479, [(18189,2,3,1087,191), (19942,12,2,163,379), (44599,17,1,311,547), (51668,17,10,839,607), (54661,2,13,107,463), (58703,13,2,631,191), (59408,3,5,167,311)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part648_ok : Checked (Cleared 24 31 checks part648) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part654 : List Entry := [
  (161851, [
   [(66,7,8,1019,59), (172,2,2,1123,131), (204,2,1,151,283), (515,4,17,283,307), (578,4,6,499,239), (938,4,14,587,1123), (1129,5,17,919,307), (1175,3,1,307,467), (1603,8,7,163,107), (1761,1,4,463,751), (1810,3,2,547,127), (1974,14,6,443,139), (2229,1,6,163,683), (2428,2,9,379,139), (2451,2,2,223,239), (2521,6,1,271,887), (2590,1,2,1123,911), (2646,10,1,167,719), (2842,17,10,43,331), (2948,7,1,191,139), (3599,19,10,199,599), (3733,6,7,827,499), (3837,9,2,239,139), (4233,1,2,223,131), (4257,16,1,71,331)],
   [(4441,5,6,311,167), (4686,16,6,47,131), (5288,14,3,223,163), (5527,25,3,587,271), (5729,2,2,179,383), (5804,4,5,331,127), (6009,5,5,419,163), (6604,12,1,1087,547), (6672,3,2,379,251), (6909,1,5,223,179), (6919,3,13,659,47), (7016,7,3,239,743), (7354,1,9,151,991), (7468,6,4,719,419), (7480,9,8,43,911), (7584,9,2,1039,223), (8045,16,1,383,503), (8233,1,2,487,179), (8341,8,5,131,179), (8491,6,14,107,139), (8662,5,7,271,571), (8728,1,1,139,131), (8782,2,2,239,191), (9173,3,4,331,307), (9446,2,10,463,103)],
   [(9495,1,5,787,271), (9514,1,1,419,131), (9539,9,13,223,167), (9682,8,1,271,239), (10576,7,10,223,239), (10620,14,3,83,139), (10770,5,4,727,151), (11172,2,9,239,307), (11323,3,10,1039,827), (12915,5,2,827,439), (12990,4,1,191,383), (13257,5,4,191,163), (13346,15,13,43,223), (13428,3,2,631,139), (13522,3,2,367,911), (13676,3,2,223,359), (14092,12,4,691,151), (14243,10,4,127,151), (14335,4,6,127,503), (14343,4,5,359,199), (14704,2,2,443,251), (15523,1,10,523,47), (15656,3,7,347,607), (15941,2,7,131,107), (16032,3,6,547,199)],
   [(16504,4,1,491,151), (16734,4,2,727,163), (16751,8,6,47,379), (16868,2,6,383,107), (17110,5,3,251,1051), (17157,6,4,863,571), (18189,7,6,311,487), (18361,2,6,503,223), (18393,3,11,251,107), (18402,3,7,499,107), (18424,7,10,127,107), (18461,4,10,107,311), (18604,5,1,163,107), (18705,10,4,107,179), (18861,1,2,347,503), (19038,7,2,859,491), (19575,1,10,331,263), (19770,8,13,107,1151), (19787,12,5,239,251), (19811,6,1,131,751), (19905,10,6,179,139), (20022,8,9,163,463), (20136,2,4,151,367), (20237,1,3,107,379), (20253,9,17,47,523)],
   [(20468,3,3,127,107), (21017,1,2,479,587), (21242,3,7,179,359), (21429,4,1,631,283), (21664,1,4,131,107), (21813,10,11,191,131), (22339,4,1,983,191), (22512,1,2,983,1051), (22748,2,2,199,151), (23032,3,4,179,263), (23310,1,4,191,719), (23364,2,10,163,331), (23705,2,16,811,331), (23779,8,4,71,167), (23834,1,6,1151,163), (23937,3,1,107,139), (23967,3,5,607,379), (24017,1,1,239,1087), (24612,6,1,331,607), (24885,1,9,643,127), (24920,2,3,167,307), (25084,12,9,163,107), (25682,1,1,431,419), (25773,7,1,431,107), (26072,8,8,331,151)],
   [(26327,2,1,151,563), (26856,3,1,167,139), (27005,1,1,163,599), (27122,6,4,167,211), (27537,1,1,263,199), (27562,3,1,787,883), (27780,5,7,107,223), (27923,4,2,839,179), (28016,3,1,191,563), (28052,2,12,311,151), (28137,8,21,151,179), (28240,1,7,211,983), (29627,6,7,167,163), (29848,4,8,211,179), (30214,11,5,263,107), (30276,11,5,251,499), (30596,12,1,487,467), (30730,4,2,907,367), (30745,2,9,283,443), (30792,7,3,131,239), (30859,13,1,971,307), (31302,1,1,419,151), (31523,1,3,191,383), (31582,6,1,991,139), (31758,1,8,367,127)],
   [(32336,2,4,467,223), (32410,8,2,163,1063), (32673,6,17,107,359), (32839,2,5,1019,251), (33137,2,12,139,443), (33183,16,26,79,83), (33229,15,1,59,587), (33533,6,6,179,1087), (33679,3,1,607,743), (34119,1,1,383,107), (34263,10,17,211,503), (34279,4,13,179,43), (34303,2,1,1031,199), (34444,3,13,491,571), (34568,2,3,107,251), (34572,5,3,479,919), (34904,1,2,911,179), (34923,5,8,1151,263), (35111,3,12,139,43), (35142,13,4,131,191), (35678,2,5,223,311), (36027,14,2,379,571), (36378,17,3,127,487), (36923,1,7,239,223), (37288,3,1,283,199)],
   [(37382,1,5,443,347), (37884,5,1,127,239), (37980,9,9,127,47), (38127,7,10,1163,887), (38234,8,5,743,179), (38282,5,2,547,347), (38708,3,6,619,191), (38759,2,5,251,139), (39064,1,15,151,347), (39106,6,10,271,43), (39903,7,17,199,607), (39906,10,1,787,131), (40271,5,2,239,883), (40378,6,4,131,739), (40685,4,8,139,107), (41280,3,3,331,167), (41282,9,9,127,43), (41335,13,4,359,691), (41553,7,6,983,223), (41656,3,5,163,719), (41666,4,1,263,199), (42042,1,1,463,863), (42105,9,13,179,43), (42362,1,1,131,571), (42558,6,1,743,347)],
   [(42817,6,4,331,167), (42859,2,3,967,811), (43035,1,2,223,139), (43301,6,3,743,131), (44086,7,10,107,199), (44105,3,4,1103,139), (44197,10,1,251,619), (44282,2,7,307,223), (44290,3,6,823,199), (44305,2,15,107,439), (44475,2,9,1163,71), (44558,3,9,167,107), (44650,13,3,311,107), (44948,3,8,439,43), (45169,7,8,367,863), (45247,5,1,271,107), (45809,2,5,131,127), (46181,14,2,131,179), (46409,5,2,523,191), (46688,17,1,67,379), (47544,2,3,251,983), (47672,4,5,107,191), (47851,5,1,131,947), (47891,2,5,383,367), (48223,4,5,683,379)],
   [(48355,1,2,1019,1063), (48621,1,8,139,863), (48708,4,10,463,523), (48809,17,1,43,467), (48861,15,6,379,107), (48977,2,8,151,59), (49131,16,14,163,47), (49536,3,1,839,439), (49867,2,10,359,163), (50016,7,13,139,199), (50085,1,2,271,431), (50200,3,1,467,307), (50447,12,4,271,107), (50451,4,2,1103,127), (50579,7,2,887,659), (50783,1,1,751,1103), (50790,2,1,139,239), (50996,3,7,263,167), (51169,1,3,271,1123), (51193,4,2,467,179), (51255,6,5,127,379), (51335,4,9,1087,167), (51376,3,2,643,887), (51395,22,8,47,131), (51585,1,3,283,239)],
   [(51839,5,27,191,107), (52084,3,8,887,383), (52139,9,2,1163,191), (52261,9,1,1039,127), (52589,5,15,883,751), (53032,5,1,107,167), (53555,3,3,163,283), (53932,4,13,839,163), (54017,4,8,131,67), (54448,2,2,971,463), (54982,9,7,199,127), (55064,2,8,887,151), (55208,3,12,523,127), (55279,1,11,571,443), (55558,4,8,139,67), (55584,7,5,359,419), (55728,12,3,163,179), (55816,1,6,127,107), (56044,12,6,127,167), (56822,1,6,139,127), (56922,2,7,191,107), (57147,1,13,211,379), (57154,1,2,823,367), (57373,5,2,1087,263), (57729,10,8,727,71)],
   [(57785,4,1,683,199), (57867,10,1,107,359), (58018,2,1,139,479), (58050,5,9,163,199), (58106,2,8,607,43), (58233,12,2,571,151), (58401,7,8,239,139), (58562,3,12,1051,199), (58777,3,3,571,367), (58813,4,13,283,83), (58904,2,7,487,211), (59212,4,19,191,47), (59512,17,7,571,863), (59911,10,22,311,251), (59927,2,5,107,263), (60027,1,10,167,151), (60279,6,22,107,43), (60395,5,5,179,211), (60403,10,8,967,167), (60426,3,7,307,263), (60591,9,1,547,211), (60673,9,5,47,167), (60757,2,1,199,547), (60810,8,3,199,491), (61189,7,1,991,139)],
   [(61736,5,8,419,947), (61819,5,4,967,251), (62380,6,1,211,271), (62612,1,2,647,151), (62792,5,1,251,1091), (62885,2,1,547,167), (62916,5,1,131,1103), (63002,2,7,911,607), (63163,2,1,167,151), (63196,9,3,563,683), (63229,1,2,191,883), (63261,15,7,499,919), (63323,21,15,419,43), (63596,3,1,167,283), (63792,4,3,347,271), (63870,2,19,263,491), (63897,7,2,631,379), (64128,1,9,619,127), (64605,6,3,311,271), (65061,2,9,311,43), (65350,14,11,167,599), (65532,1,9,271,383), (65629,1,6,359,811), (65748,14,4,499,107), (65886,11,7,223,131)],
   [(66193,5,1,107,139), (66359,3,3,443,139), (66413,1,3,139,163), (66525,2,9,367,439), (66630,3,1,107,131), (66666,11,7,79,127), (66952,5,10,311,983), (67338,2,8,167,1171), (67420,9,4,307,131), (67564,7,7,199,1087), (67925,2,3,211,499), (68049,3,10,131,83), (68123,4,10,479,163), (68307,2,10,443,127), (68446,11,9,131,127), (68457,1,1,223,907), (68611,1,2,911,139), (69043,15,6,419,827), (69144,4,12,191,563), (69441,3,7,167,107), (69470,11,2,271,467), (69641,10,6,43,499), (69696,1,16,983,163), (70434,6,8,151,47), (70735,6,10,191,71)],
   [(70819,3,5,199,487), (70864,3,1,307,151), (71213,1,6,967,359), (71689,9,4,271,179), (71732,0,0,0,0), (71846,11,6,1031,547), (71894,5,5,191,439), (72924,4,2,107,271), (73084,5,9,467,359), (73272,11,1,463,311), (73342,1,4,127,191), (73354,10,10,47,179), (73371,3,1,107,223), (73471,18,6,251,107), (74099,1,12,523,211), (74362,5,12,811,191), (74641,8,1,743,179), (74978,4,4,859,983), (75238,10,8,991,727), (75906,5,6,1019,643), (76073,5,1,331,179), (76188,9,2,67,211), (76702,1,10,563,743), (76771,1,1,127,983)]].flatten),
  (162037, [(6610,16,8,47,1171), (17598,9,8,587,571), (17845,3,2,347,331), (26834,10,1,139,1103), (29758,1,6,211,823), (38356,10,3,263,107), (40492,4,2,719,463), (43184,7,7,647,443), (72031,3,1,223,251)]),
  (162161, [(23349,3,6,599,263), (38854,3,5,227,127), (58179,5,1,223,163), (61523,9,10,379,1151), (67982,2,4,179,383)]),
  (162223, [(5499,7,11,643,211), (12852,1,3,311,1019), (13646,8,3,71,347), (37677,2,3,883,179), (59187,2,16,271,179), (62578,7,2,659,283)]),
  (162347, [(4382,1,2,151,127), (14661,2,4,227,547), (35518,10,3,839,127), (67727,3,3,139,439)]),
  (163091, [(19035,12,3,239,163), (56529,1,1,311,347), (59784,9,2,139,251), (60581,1,2,163,283), (69030,2,5,523,139)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part654_ok : Checked (Cleared 24 31 checks part654) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part660 : List Entry := [
  (163463, [(8430,6,2,383,223), (16365,13,2,43,283), (20382,2,8,311,739), (23881,3,3,743,127), (45339,4,1,491,347), (66820,2,12,199,43), (72294,1,14,347,251)]),
  (163649, [(8992,11,8,127,347), (18409,1,1,163,199), (23699,8,2,367,107), (37031,17,1,587,139), (37506,2,1,983,359), (45560,7,5,439,107), (56250,1,4,263,719)]),
  (163711, [(11503,5,12,167,151), (21796,8,7,827,727), (22643,2,7,131,239), (53563,1,9,911,43), (66767,8,2,379,691)]),
  (164083, [(5572,2,7,647,131), (12220,5,5,163,211), (15855,3,2,211,179), (17845,7,1,179,211), (18762,11,6,619,251), (19319,9,7,131,151), (19997,9,6,359,139), (20843,2,13,367,199), (25868,1,4,311,967), (30576,1,5,331,167), (38670,12,7,227,599), (39287,3,11,491,103), (45306,2,6,107,263), (46137,2,2,503,127), (46364,0,0,0,0), (56588,3,1,167,947), (62369,7,5,1171,179), (68884,8,3,251,971), (69246,1,1,179,107), (75612,5,5,859,727)]),
  (164207, [(14502,6,2,443,619), (17286,11,1,839,563), (22446,1,1,587,191), (23608,2,1,151,167), (38927,5,5,907,139), (45236,10,9,79,163), (52303,1,14,107,131), (62080,5,1,239,107), (64848,9,1,967,191)]),
  (164393, [(6948,1,7,167,127), (30511,6,3,131,251), (44856,1,4,211,167), (45510,3,13,127,967), (55358,13,7,683,167), (61250,7,2,439,631), (73702,3,14,107,131), (74480,1,1,431,131), (74768,1,3,491,1039)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part660_ok : Checked (Cleared 24 31 checks part660) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part666 : List Entry := [
  (164579, [(10424,13,10,131,743), (13029,5,4,211,163), (25641,5,11,107,1039), (45481,3,11,191,139), (51365,4,1,211,1031), (52848,12,5,199,227), (54203,4,9,359,859), (68254,8,6,1039,139), (76228,11,2,331,107)]),
  (165013, [(1454,4,4,631,547), (6082,7,1,647,251), (10148,9,2,479,131), (26398,3,12,139,479), (39081,11,3,139,419), (41366,4,2,443,487), (48937,1,3,263,1087), (49830,10,3,227,127), (55811,2,4,127,887), (55814,4,6,199,463), (60721,12,5,43,271), (60834,7,4,199,379), (64539,1,4,571,167)]),
  (165323, [(6442,5,3,619,191), (9480,2,19,163,251), (9581,2,19,499,47), (12549,2,12,587,1103), (14906,3,1,107,523), (36310,3,6,503,107), (40263,4,11,479,911), (49150,3,6,307,107)]),
  (165757, [(1469,2,1,283,107), (16053,3,9,887,479), (17368,4,13,107,43), (22452,3,1,223,827), (30336,4,5,163,151), (36292,1,4,719,1187), (45962,2,9,227,659), (46379,3,2,523,223), (46906,2,7,719,139), (48373,11,13,271,911), (54083,1,2,443,139)]),
  (165881, [(11708,7,3,719,1123), (32551,7,1,499,883), (36078,2,1,383,911), (36289,1,5,139,107), (58437,3,4,967,163), (60849,1,8,827,43), (62393,5,5,739,211), (75859,5,1,163,179), (76282,3,3,163,107)]),
  (166811, [(6518,6,4,107,139), (8037,16,7,163,383), (11058,7,1,1103,443), (25955,15,10,863,43), (32320,2,2,151,907), (45067,1,9,659,199), (46328,8,5,607,887), (59267,1,15,563,751), (71023,3,3,683,179), (72240,13,11,59,163)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part666_ok : Checked (Cleared 24 31 checks part666) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part672 : List Entry := [
  (166997, [(7921,4,1,1103,167), (10594,2,13,743,263), (11438,5,7,499,151), (22726,12,9,467,439), (26812,6,2,743,419), (35485,7,11,107,191), (39158,8,8,911,331), (40754,5,6,227,443), (41220,12,3,151,1051), (49733,2,8,211,743), (75097,10,7,139,179)]),
  (167183, [(19017,12,11,431,239), (19940,2,1,751,463), (56725,6,10,491,67), (64137,1,3,227,523), (74562,1,2,151,419)]),
  (167369, [(3486,7,6,491,131), (6972,14,3,727,131), (57151,1,4,179,251), (66975,9,11,131,239), (74173,4,1,127,619)]),
  (167617, [(7524,1,10,523,43), (15222,6,4,907,167), (35015,12,4,59,331), (53191,11,3,127,223), (55836,5,5,463,107), (61946,1,1,227,163)]),
  (167803, [(4051,5,11,271,139), (14147,31,5,71,607), (35088,5,4,239,1151), (39856,1,1,191,131), (47924,1,4,179,563)]),
  (167927, [(5831,5,9,599,683), (11640,4,9,127,43), (11953,3,2,227,311), (15566,4,3,947,971), (60485,14,3,599,163), (76626,6,2,467,107)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part672_ok : Checked (Cleared 24 31 checks part672) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part678 : List Entry := [
  (167989, [(22112,1,1,907,911), (24158,2,5,359,271), (27860,1,2,107,151), (31967,3,5,131,167), (46493,2,8,479,467), (65898,5,2,467,787)]),
  (168361, [(9400,8,5,43,431), (10387,8,1,163,911), (61557,2,10,311,127), (64457,7,2,307,167)]),
  (168547, [(7178,16,2,127,1019), (23048,1,4,271,463), (29331,4,6,719,647), (45451,2,1,191,911), (65010,9,2,683,179)]),
  (168671, [(2206,10,5,359,167), (21790,4,7,263,743), (22848,3,10,107,307), (22852,1,1,179,191), (40628,4,2,271,107), (43693,7,6,179,727), (45052,6,8,127,199), (55759,2,5,443,347), (58401,5,5,739,467), (60728,1,1,163,139), (68140,2,2,787,167), (70568,4,5,419,971), (73489,6,1,823,587)]),
  (168733, [(216,16,2,191,419), (14062,1,32,199,47), (15028,9,1,163,739), (27316,6,4,191,379), (32336,5,15,751,131), (35490,8,8,107,251), (56208,1,5,223,107), (70819,3,2,883,167)]),
  (168919, [(7707,3,14,587,271), (14204,5,2,743,167), (24064,5,3,139,211), (33142,3,2,983,127), (34652,4,1,179,107), (41077,4,4,131,547), (43528,1,1,683,367), (49576,2,19,619,367), (61060,4,12,307,107), (72169,5,1,991,227)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part678_ok : Checked (Cleared 24 31 checks part678) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part684 : List Entry := [
  (169291, [
   [(12686,3,5,227,151), (16384,4,4,503,463), (16995,1,4,211,751), (18527,7,3,347,167), (18984,1,5,547,331), (20616,6,1,107,283), (21227,8,5,883,311), (29028,3,1,223,167), (29080,14,2,439,383), (29090,9,5,239,131), (29620,6,10,163,47), (31191,1,3,331,307), (31735,5,1,967,163), (32731,9,4,131,467), (38323,1,1,251,179), (39151,6,9,907,563), (39687,1,5,659,599), (40800,1,2,163,307), (40819,3,1,1091,211), (41731,4,16,107,139), (42260,3,8,691,239), (44969,6,2,971,251), (45482,4,6,563,467), (46008,8,2,223,107), (50285,1,5,379,151)],
   [(52880,1,1,139,691), (54502,16,13,47,547), (56346,21,7,47,139), (57631,5,2,107,431), (57656,3,7,811,563), (58123,10,1,919,587), (59236,5,4,107,563), (60825,10,10,263,191), (61908,1,3,443,1163), (66660,1,1,227,139), (67779,6,2,647,211), (68235,7,1,991,1103), (69813,5,10,883,1087)]].flatten),
  (169601, [(6272,3,5,271,131), (6378,1,2,223,643), (9068,5,1,331,383), (49501,3,2,131,211), (51403,2,1,1171,131), (60790,1,5,223,163), (66881,5,1,127,167), (75766,3,3,443,523)]),
  (169787, [(18010,15,2,43,131), (24983,2,16,1163,443), (41322,4,7,1039,811), (45005,14,2,199,139), (49846,2,5,1091,1031), (61404,2,7,1063,467), (70377,10,3,47,739), (74178,3,7,271,179)]),
  (169849, [(1820,11,3,43,379), (22536,1,8,1019,163), (44806,3,5,751,191), (44859,3,6,199,127), (54200,8,3,331,787), (66442,5,8,223,127), (72098,3,1,599,1163)]),
  (169973, [(18433,1,1,863,743), (33417,3,1,1039,971), (36062,5,8,727,827), (38607,9,2,179,271), (50091,1,3,131,107), (56089,6,5,971,563)]),
  (170407, [
   [(817,8,8,383,359), (1024,6,6,691,211), (1091,17,22,43,83), (1269,5,4,439,179), (1296,3,2,827,1051), (1376,3,5,1039,907), (1846,2,3,251,139), (2081,1,1,347,251), (2133,4,3,107,227), (2150,4,4,491,863), (2301,4,15,199,43), (2767,6,1,547,227), (3160,4,6,1103,127), (3599,4,8,443,79), (3827,4,1,1087,191), (4266,2,4,107,199), (4690,1,3,131,659), (4778,14,6,127,487), (4906,4,18,131,43), (4956,4,8,1151,1019), (5031,2,1,347,1063), (5034,6,10,491,607), (5183,2,10,383,271), (5440,2,7,191,691), (5590,4,2,367,271)],
   [(6110,3,6,499,599), (6321,4,3,307,163), (6962,6,4,383,107), (7524,1,3,683,383), (7594,14,1,199,991), (7646,6,1,283,223), (7718,1,2,743,107), (7917,1,16,727,439), (8105,5,1,107,251), (8179,3,1,383,139), (8429,11,4,467,179), (8570,1,7,739,467), (8585,11,1,811,491), (8595,3,7,491,139), (8664,7,8,503,167), (8881,13,4,743,151), (8917,9,5,563,311), (9400,2,2,911,163), (9825,13,1,127,271), (9877,2,2,331,179), (9896,2,2,311,227), (10078,1,3,151,167), (10452,10,11,647,127), (11901,1,3,127,727), (12008,4,2,359,163)],
   [(12053,10,6,67,167), (12220,11,3,163,599), (12255,7,3,139,199), (12272,9,12,331,151), (12475,9,4,367,619), (12669,1,7,227,127), (12937,4,11,479,1087), (13446,3,5,251,571), (13551,1,10,151,47), (13614,1,2,283,167), (13659,3,11,131,683), (13972,3,19,107,43), (14228,2,1,503,347), (14474,5,7,227,503), (14534,1,5,211,151), (14604,18,1,607,499), (14715,10,8,811,43), (14889,3,2,127,179), (15102,2,8,491,43), (15722,1,10,359,211), (15854,1,1,1171,307), (16056,2,7,683,379), (16074,1,1,227,727), (16194,6,9,223,331), (16413,2,3,139,599)],
   [(16421,5,7,151,787), (16774,6,3,571,151), (17110,1,9,487,139), (17316,5,3,263,983), (17414,5,2,107,383), (17466,14,3,211,347), (17590,4,8,683,131), (17598,6,1,563,499), (18146,15,1,1039,787), (18754,1,2,211,139), (18914,2,1,251,151), (19135,1,4,683,719), (19181,4,1,643,107), (19512,5,1,199,739), (19646,1,4,599,263), (19673,8,15,563,43), (20167,9,4,499,167), (20356,12,2,647,263), (20592,2,1,151,499), (20703,2,1,563,211), (20726,9,1,47,151), (21278,2,5,139,179), (21513,1,1,251,263), (21755,6,11,1087,127), (21904,1,6,619,107)],
   [(22605,14,1,131,107), (22618,3,1,139,179), (22741,3,4,271,419), (22962,8,13,307,47), (23145,2,8,647,379), (23573,2,7,643,163), (23747,4,1,107,139), (24215,13,7,647,463), (24821,10,4,43,1051), (25194,3,11,431,1151), (25280,12,1,1039,107), (25290,7,5,787,263), (25471,1,2,443,167), (25572,2,1,127,823), (25682,5,14,523,107), (25746,8,1,379,487), (25971,2,1,163,139), (26320,3,18,547,43), (26385,5,7,1039,127), (26590,3,2,179,991), (26661,3,6,359,311), (26913,6,2,163,443), (27007,0,0,0,0), (27284,18,8,179,131), (27475,1,2,619,167)],
   [(27593,5,4,367,503), (27726,8,8,43,431), (27924,3,15,1171,211), (28190,9,1,223,967), (28907,6,3,839,191), (28986,3,3,127,563), (29197,2,4,107,251), (29283,4,2,499,619), (29373,6,3,439,227), (29567,11,2,947,179), (29610,3,14,719,607), (29755,4,1,347,127), (29767,2,3,727,199), (29810,11,4,47,139), (30092,5,1,167,439), (30242,11,5,43,139), (30320,4,21,131,283), (30357,2,3,419,131), (30461,2,1,191,227), (30573,17,11,103,131), (30960,8,11,751,191), (30963,5,1,1091,271), (30975,2,1,167,139), (31040,1,15,1051,131), (31218,1,2,151,199)],
   [(31356,8,4,659,167), (31615,2,5,151,823), (31633,9,5,127,163), (32233,5,1,223,971), (32340,3,2,167,127), (32379,6,7,199,263), (32443,14,1,59,751), (33368,10,1,811,587), (33513,17,6,43,127), (33586,7,11,523,131), (33609,1,11,191,179), (33740,14,13,131,283), (33969,5,3,619,463), (34012,1,12,163,311), (34346,6,9,151,139), (34394,2,4,523,131), (34475,1,13,691,43), (34666,3,4,211,1091), (34779,4,1,503,283), (34922,10,1,107,503), (35077,5,1,487,167), (35102,3,2,283,599), (35313,3,26,311,59), (35642,1,2,163,127), (35644,1,8,383,127)],
   [(35680,3,6,167,131), (35684,3,1,139,211), (35787,2,4,719,139), (36167,6,7,271,223), (36468,2,1,907,251), (36477,4,1,131,283), (36490,23,1,47,631), (36680,3,11,151,163), (36965,8,3,107,163), (37277,7,7,199,1031), (37846,1,8,223,59), (37894,3,6,131,487), (38013,1,1,151,107), (38300,4,6,139,131), (38715,3,5,379,359), (38770,2,2,223,139), (38964,3,4,479,383), (39157,7,3,263,307), (39305,1,4,787,211), (39334,1,10,251,283), (39480,2,1,547,251), (39824,13,6,307,367), (39903,14,1,1051,151), (39952,15,1,151,503), (40441,8,20,587,131)],
   [(40463,12,5,727,283), (40522,1,6,223,107), (40577,16,1,283,743), (41449,2,2,211,227), (42118,5,1,887,983), (42368,7,9,107,163), (42863,2,1,643,131), (42884,3,9,379,467), (43005,1,4,907,163), (43187,15,5,739,1019), (43512,2,4,251,631), (43575,2,6,163,491), (43636,8,2,43,131), (44092,2,5,887,227), (44285,1,9,211,223), (44311,3,6,179,1019), (44415,1,16,167,827), (44839,4,4,503,191), (45067,4,1,311,683), (45262,5,6,151,379), (45365,6,10,1039,179), (45438,3,2,151,1051), (45537,3,1,107,839), (45608,1,6,887,419), (46520,7,3,131,859)],
   [(46526,2,11,491,1091), (46534,22,7,107,487), (46697,8,3,563,107), (46857,6,2,743,563), (47063,2,1,607,691), (47358,4,2,251,151), (47762,2,7,227,383), (47814,4,1,467,163), (47899,4,5,443,439), (48160,6,3,131,599), (48188,9,7,167,431), (48259,2,2,907,227), (49207,3,6,167,727), (49274,6,5,179,331), (49777,4,3,491,263), (50294,8,7,211,107), (50488,2,4,347,211), (50541,12,5,823,163), (50725,11,1,347,439), (50950,3,12,283,827), (50993,2,3,751,167), (51093,6,1,211,199), (51408,2,1,587,139), (51508,5,22,823,131), (51762,6,7,379,191)],
   [(51979,4,6,691,163), (52078,5,3,283,311), (52154,2,3,743,107), (52230,4,1,1187,907), (52757,1,6,163,331), (52976,8,8,179,47), (53126,8,9,167,163), (53157,11,8,107,43), (53294,8,2,863,487), (53308,2,1,1087,307), (54129,8,1,479,131), (54180,9,2,251,503), (54191,9,6,983,743), (54446,1,3,127,647), (54460,6,9,163,887), (54739,3,1,107,491), (55202,1,1,163,863), (55313,6,2,211,571), (55342,1,3,947,127), (55675,4,10,139,43), (55744,9,8,443,359), (56100,5,7,1171,571), (56150,3,12,311,631), (56376,6,1,311,331), (56395,3,15,139,43)],
   [(56659,9,1,787,383), (56864,6,1,463,199), (57233,17,8,199,283), (57517,1,8,907,151), (57669,3,1,151,823), (57996,2,4,619,199), (58096,1,5,151,251), (58567,10,9,79,211), (58646,8,6,103,167), (58716,2,13,487,359), (58738,1,7,271,503), (58923,4,2,503,179), (59169,6,6,983,571), (59288,1,6,919,1051), (59630,3,5,251,727), (59647,5,7,163,443), (59667,4,12,751,59), (59808,3,4,719,131), (59988,5,5,179,139), (60070,1,4,139,131), (60093,1,1,271,683), (60173,11,8,691,439), (60248,2,4,1039,107), (60328,5,3,227,683), (60501,3,4,499,191)],
   [(60562,2,5,499,211), (60758,1,5,131,223), (60928,1,2,431,131), (61135,5,11,971,47), (61477,3,3,479,139), (61688,1,5,383,283), (62302,3,1,163,107), (62437,4,9,1019,487), (62630,8,9,907,619), (63211,12,5,911,223), (63661,2,10,367,191), (63957,9,26,971,0), (64114,14,1,43,163), (64229,2,9,139,1187), (64521,8,1,359,811), (64565,1,1,367,191), (64833,15,9,107,307), (64897,13,5,59,311), (65001,13,1,167,563), (65578,4,1,811,179), (65800,8,8,599,347), (66317,1,3,199,919), (66730,3,8,223,379), (66946,18,4,0,211), (67009,1,5,587,107)],
   [(67192,3,1,163,523), (67289,2,7,107,503), (67408,14,12,107,1151), (68029,5,6,683,191), (68370,8,1,79,227), (68619,1,24,311,467), (69352,5,5,911,827), (69570,4,3,191,383), (70216,10,3,439,443), (70724,2,6,151,127), (70888,2,4,167,479), (71160,1,1,599,151), (71427,1,9,191,131), (71567,2,3,491,271), (71909,9,2,47,607), (72304,1,4,107,127), (73058,2,5,199,919), (73070,2,1,127,683), (73293,5,7,359,463), (73702,5,6,307,463), (73961,2,3,1087,827), (74532,2,15,859,131), (74565,2,1,107,131), (74735,8,11,347,263), (74824,6,6,107,379)],
   [(74996,4,1,139,599), (75482,7,1,359,131), (75815,3,3,179,151), (75824,1,11,683,907), (75934,10,3,151,863), (76119,11,8,719,43), (76250,2,4,859,1171), (76261,3,1,167,563), (76417,1,6,127,971)]].flatten)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part684_ok : Checked (Cleared 24 31 checks part684) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part690 : List Entry := [
  (170531, [(987,2,9,191,727), (6403,3,7,107,191), (10635,5,13,151,223), (41736,18,2,151,271), (43220,3,4,167,199), (53439,3,6,211,179), (63999,4,2,839,367), (65585,8,12,227,787), (66891,3,3,499,311)]),
  (170593, [(11137,5,2,127,211), (16900,1,5,107,307), (23500,16,3,223,131), (36223,7,7,191,251), (47049,1,3,127,991), (61348,4,4,659,599), (71354,2,13,967,331)]),
  (170717, [(17123,14,4,199,919), (27610,8,5,127,163), (36135,4,1,107,607), (42568,1,1,311,331), (49794,8,10,311,127), (57508,21,4,0,283), (60389,3,10,283,227), (60903,5,3,271,211), (69216,7,6,239,131)]),
  (171089, [(2881,1,11,479,683), (3645,1,15,199,307), (17655,1,12,347,191), (51371,5,1,227,179)]),
  (171151, [(40880,1,3,227,139), (46001,9,4,131,251), (60824,20,10,0,79), (63142,4,4,743,1039)]),
  (171337, [(1189,4,10,107,167), (2899,4,5,271,163), (45113,4,6,127,283), (46827,2,12,167,139)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part690_ok : Checked (Cleared 24 31 checks part690) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part696 : List Entry := [
  (171461, [(14361,13,1,107,331), (18648,12,2,263,443), (22357,14,5,331,167), (26051,3,9,163,107), (34061,3,8,751,83), (71337,8,6,151,107)]),
  (172019, [(17974,7,1,239,367), (19529,30,1,43,751), (20869,4,6,163,107), (22466,6,6,107,131), (42611,3,19,983,43), (43144,3,2,223,839), (67374,4,8,139,467)]),
  (172267, [(6674,9,4,107,419), (32127,11,2,379,1163), (37346,6,3,199,331), (42636,2,7,859,443), (61325,3,6,443,467), (63715,5,10,643,191), (66980,4,2,151,263)]),
  (172391, [
   [(7785,3,2,107,439), (8643,0,0,0,0), (9872,6,13,367,283), (10049,1,9,227,659), (19997,4,2,463,419), (20808,2,14,367,43), (21899,7,6,619,379), (22597,7,1,167,211), (22745,1,2,839,359), (27500,8,7,1087,739), (28916,7,2,599,431), (29091,1,1,139,151), (29542,9,2,47,179), (29801,11,2,479,883), (30532,11,5,607,107), (30686,0,0,0,0), (33148,2,1,431,191), (37112,4,2,199,131), (37382,2,2,467,107), (39677,11,1,563,743), (39854,7,9,107,167), (40523,11,15,167,227), (43168,6,6,347,607), (49407,3,5,491,563), (49871,12,8,911,379)],
   [(54040,2,5,127,131), (55897,1,9,283,811), (56498,7,1,167,1039), (63484,2,2,163,199), (70536,4,1,163,227), (76623,2,1,271,167)]].flatten),
  (172453, [(21670,5,4,131,211), (24404,3,6,647,139), (62658,12,1,1051,647), (63309,4,2,131,271), (72862,11,3,491,307)]),
  (172639, [(4459,14,4,491,107), (9981,8,7,43,463), (19647,10,2,359,139), (46954,2,3,1187,227), (54396,4,5,503,139), (60004,7,12,167,67)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part696_ok : Checked (Cleared 24 31 checks part696) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part702 : List Entry := [
  (172763, [(3290,7,10,419,467), (3419,4,2,167,151), (7208,15,1,283,599), (11341,6,8,499,131), (11573,8,2,419,127), (11988,5,5,887,431), (16993,1,1,487,211), (23984,1,5,163,127), (34733,3,3,139,647), (40088,2,6,191,311), (54835,2,7,307,827), (55191,4,4,239,883), (58352,4,2,359,239)]),
  (173011, [(23384,14,1,43,127), (24596,3,6,479,683), (26727,5,12,107,239)]),
  (173321, [(8619,10,2,1123,1151), (11279,4,5,479,683), (22095,2,6,547,439), (23153,8,21,139,43), (48552,6,2,131,311), (54300,2,10,107,47), (75948,1,2,131,467)]),
  (173879, [(2925,5,6,887,107), (6452,1,13,179,103), (8516,4,4,271,139), (10717,7,2,1063,211), (13480,1,5,107,191), (13499,11,2,163,443), (17084,2,3,359,199), (20239,3,1,223,491), (25757,6,4,127,479), (26875,3,1,191,419), (29413,4,3,983,179), (29761,1,4,151,131), (41713,4,5,199,859), (41815,2,6,431,283), (41947,2,1,307,311), (44710,1,4,151,211), (47133,1,3,1039,199), (49173,9,2,103,131), (57576,7,5,239,1171), (59753,2,9,307,443), (61919,3,2,199,367), (66177,1,1,491,199), (66706,4,4,571,919), (70045,5,4,419,367)]),
  (174313, [(5676,6,5,331,503), (20296,9,3,547,131), (30757,1,1,367,163), (36801,2,3,631,439), (43043,1,1,607,311), (43764,9,1,307,631), (51507,11,2,367,523), (76932,3,2,467,439)]),
  (174623, [
   [(616,18,4,331,167), (2045,1,4,167,647), (3175,3,8,139,227), (3241,6,1,1031,1187), (9051,7,1,227,127), (14070,9,3,523,167), (17299,3,2,619,251), (18783,4,3,467,107), (22689,3,5,431,127), (29008,3,5,179,983), (29153,3,9,107,1103), (32327,7,6,199,379), (34756,1,4,179,283), (38352,8,3,631,359), (39280,3,3,967,719), (40146,4,13,239,647), (43836,7,4,239,307), (44898,12,5,463,283), (47082,1,9,379,139), (50977,1,3,419,167), (54092,12,3,683,311), (54416,1,8,631,167), (59643,6,7,1151,443), (62421,1,2,107,151), (64317,2,2,223,491)],
   [(64539,3,7,151,127), (65000,3,4,239,1171), (66196,6,2,443,151), (67396,2,6,691,191), (69031,9,6,487,311), (70819,16,3,0,587), (71416,6,5,419,151), (75576,3,5,379,167), (76310,2,4,127,199)]].flatten)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part702_ok : Checked (Cleared 24 31 checks part702) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part708 : List Entry := [
  (174809, [(14524,14,14,271,47), (16228,7,7,911,647), (20422,12,28,751,43), (29918,14,1,127,107), (34338,3,7,199,311), (35652,1,6,227,347), (53811,5,2,179,359)]),
  (174871, [(23964,6,4,199,383), (25207,13,1,227,307), (55323,4,2,131,227)]),
  (175057, [(17110,1,11,383,103), (44847,4,4,211,947), (58738,10,3,103,619), (58955,1,13,227,1163), (61478,4,4,251,167), (63855,5,6,503,107)]),
  (175181, [(7610,1,4,1091,191), (17253,3,1,907,683), (31332,3,16,331,43), (46794,13,2,571,131), (56473,1,9,599,107)]),
  (175243, [(8324,13,1,383,307), (28454,4,5,131,383), (35303,8,15,347,271), (36402,3,2,223,1151), (46718,3,5,347,191), (52402,6,2,211,691), (54599,8,2,211,151), (64089,4,7,499,199), (75341,10,2,991,107)]),
  (175367, [(23387,1,9,151,283), (31047,1,4,463,631), (56972,18,10,659,251), (62004,15,3,911,167), (63015,1,12,991,199), (70950,7,1,443,271)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part708_ok : Checked (Cleared 24 31 checks part708) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part714 : List Entry := [
  (175429, [(181,4,1,151,283), (19050,5,10,151,971), (20589,1,2,239,859), (22232,7,1,239,1063), (26457,6,1,127,347), (29524,3,3,587,191), (36755,3,3,1051,367), (72981,5,3,631,431), (75018,6,7,919,599)]),
  (175739, [(28979,4,1,271,223), (31955,15,10,127,347), (41076,12,9,47,107), (41576,11,3,227,251), (49883,6,1,163,211), (52500,2,4,443,151), (67654,2,4,251,179), (75366,10,5,647,139)]),
  (176173, [(1161,3,16,607,727), (2176,1,1,107,263), (4122,3,4,163,251), (23701,8,2,191,131), (38825,7,7,223,283), (45597,10,6,263,227), (47445,1,1,167,139), (51445,4,7,199,127), (54669,3,2,311,463), (58653,9,5,311,523)]),
  (176359, [(37817,1,3,1103,167), (45838,4,5,239,199), (64624,3,5,911,739), (66680,1,7,251,107), (71192,1,2,631,619)]),
  (176483, [(51,3,1,167,163), (376,5,2,211,191), (6928,3,3,127,727), (24348,1,9,199,307), (74777,1,6,239,643)]),
  (176731, [(6403,1,1,1063,179), (44458,7,5,211,563), (66992,1,3,127,179)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part714_ok : Checked (Cleared 24 31 checks part714) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part720 : List Entry := [
  (177041, [(13975,9,5,479,863)]),
  (177227, [(14749,5,4,1091,227), (61956,2,2,151,107), (64067,5,1,659,907), (68514,3,3,131,311)]),
  (177847, [(8307,5,1,107,487), (25749,5,2,151,199), (57575,2,1,163,127)]),
  (177971, [(2866,8,2,811,179), (11734,5,4,151,127), (42071,9,3,151,787), (54708,2,4,467,283), (62710,6,11,107,127), (76080,7,14,431,739)]),
  (178033, [(6538,14,2,643,163), (8613,4,13,307,211), (19347,6,1,139,191), (42171,1,3,691,503)]),
  (178219, [(984,8,4,67,107), (4550,1,8,643,467), (10401,4,5,151,251), (16743,4,7,151,727), (32390,7,2,151,223), (32613,9,1,683,1051), (43304,3,2,563,1031), (44118,1,9,647,503), (49025,2,3,571,431), (74351,6,6,107,127)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part720_ok : Checked (Cleared 24 31 checks part720) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part726 : List Entry := [
  (178963, [
   [(314,1,8,131,239), (315,1,18,211,463), (799,2,5,331,199), (1061,1,5,859,127), (1598,1,15,331,367), (1821,11,4,227,131), (2365,3,2,107,751), (2538,2,3,263,787), (2746,1,2,239,919), (2933,9,4,431,167), (2982,5,7,199,139), (3610,4,5,439,107), (3798,7,11,179,571), (4138,1,3,311,191), (4566,2,4,271,107), (4721,12,2,211,151), (4846,5,6,359,163), (4902,4,1,619,239), (4989,2,7,167,523), (5289,2,2,523,863), (5309,9,2,127,443), (5375,1,4,239,743), (5613,8,2,271,463), (5783,5,10,271,227), (6242,5,4,647,727)],
   [(6633,1,11,127,547), (6678,10,2,211,503), (6729,11,10,367,271), (6806,3,3,967,127), (6935,8,7,43,107), (7118,5,4,971,199), (7575,5,9,127,463), (7614,1,1,643,787), (7741,3,1,263,599), (7761,14,4,1039,227), (7847,1,3,619,311), (7962,7,4,983,127), (8493,3,6,227,211), (8958,9,5,59,199), (9033,12,6,139,227), (9267,3,1,787,283), (9313,2,17,907,179), (9494,10,5,331,167), (9550,2,1,859,283), (9596,6,6,571,443), (9782,1,6,503,659), (9797,2,2,347,271), (9870,1,7,359,263), (9979,5,8,107,311), (10019,1,3,431,727)],
   [(10231,4,1,131,223), (10333,1,8,199,1031), (10464,3,14,347,191), (10507,2,3,283,163), (10535,1,3,331,167), (10578,1,1,523,863), (10684,3,5,487,659), (11603,3,3,479,887), (11662,2,13,419,431), (11805,4,8,107,1171), (12047,7,2,151,199), (12261,1,4,1019,523), (12284,3,13,499,43), (12904,1,5,991,139), (12986,2,10,859,179), (13031,8,7,227,307), (13119,1,1,199,907), (13258,1,9,823,211), (13833,2,6,463,199), (13932,14,2,227,151), (14196,10,4,743,107), (14420,2,2,199,191), (14494,4,7,359,239), (14506,1,8,1091,151), (14590,3,5,179,727)],
   [(15201,3,3,491,1151), (15425,2,5,263,227), (15741,5,8,1151,71), (15898,8,7,179,479), (15931,2,2,499,223), (16497,5,12,439,127), (16739,8,3,43,271), (16831,21,2,331,139), (17003,2,2,263,499), (17129,15,1,43,199), (17264,4,2,1091,107), (17378,1,4,467,911), (17587,1,3,151,659), (17739,11,8,367,191), (18054,8,3,443,223), (18091,4,6,131,823), (18146,1,2,191,311), (18180,11,2,199,743), (18338,12,7,467,1163), (18610,4,4,167,863), (18639,1,2,431,563), (19122,6,1,563,599), (19473,16,4,271,863), (19537,2,6,239,719), (19644,2,10,839,127)],
   [(19819,7,12,223,107), (19832,3,2,311,107), (20003,1,4,151,379), (20038,16,4,1051,1063), (20131,1,13,139,283), (20296,9,6,223,859), (20299,9,7,67,683), (20425,3,2,139,151), (20626,3,2,127,211), (21109,14,1,331,199), (21535,5,4,107,191), (21872,7,9,859,139), (22024,8,16,67,523), (22130,4,1,179,967), (22182,1,9,107,631), (22411,1,2,271,827), (22511,10,7,131,983), (22539,1,1,191,263), (22769,4,3,347,971), (23198,20,9,127,283), (23306,6,5,1051,311), (23494,1,7,191,983), (23610,2,4,107,1171), (23632,1,6,131,463), (23637,17,1,131,839)],
   [(23931,2,12,107,199), (24092,15,6,47,787), (24243,4,6,439,163), (24331,3,4,571,139), (24532,4,4,859,1163), (24642,15,3,479,499), (25063,8,5,223,131), (25493,1,1,347,131), (25628,12,5,59,599), (25842,2,4,139,179), (25850,6,12,139,419), (25914,4,5,883,1171), (25952,1,4,883,1171), (25959,8,1,727,1031), (25996,10,4,947,127), (26429,6,3,239,463), (26442,3,5,983,263), (26553,2,6,1171,139), (26946,2,12,239,83), (26975,2,1,439,863), (27017,14,5,43,491), (27055,8,12,59,1187), (27072,6,20,419,367), (27162,9,5,491,1123), (27258,1,3,811,883)],
   [(27769,1,8,991,167), (27825,4,1,683,359), (28042,3,9,167,419), (28684,1,3,1031,311), (28687,2,2,179,659), (28990,4,11,691,139), (29055,1,4,463,787), (29626,3,9,179,47), (29694,4,7,227,947), (29759,10,11,127,43), (30254,9,9,43,431), (30347,6,4,743,1163), (30731,4,2,719,139), (30918,4,5,491,739), (31584,4,2,131,167), (31647,3,9,227,47), (31663,8,4,211,823), (31838,3,4,659,127), (31986,10,3,443,479), (32015,2,6,283,619), (32156,3,5,131,163), (32250,1,6,659,283), (32264,10,6,59,179), (32327,3,4,379,1103), (32861,11,3,127,379)],
   [(32874,3,2,727,467), (33504,19,7,107,211), (33520,2,2,179,191), (33657,3,8,467,43), (33681,6,9,127,739), (33930,2,10,479,503), (34114,2,5,127,431), (34259,6,2,683,859), (34729,1,1,587,307), (34966,7,2,967,347), (35057,7,8,383,571), (35175,3,3,179,139), (35220,5,1,199,547), (35634,1,3,607,283), (35678,10,7,571,467), (35703,14,4,43,107), (36277,4,7,227,199), (36940,1,4,619,179), (36980,4,4,167,139), (37327,6,1,523,727), (37855,5,13,331,131), (38137,13,5,167,307), (38785,7,6,263,139), (39203,1,5,167,271), (39754,3,4,131,199)],
   [(39865,13,11,283,683), (39922,3,8,107,127), (39946,2,10,911,43), (40294,8,2,163,419), (40298,2,9,139,863), (40643,9,23,239,223), (40721,2,3,379,179), (40722,1,5,1151,311), (40758,7,12,443,491), (40770,1,1,443,331), (40788,2,8,283,263), (41037,15,11,43,631), (41252,7,1,599,211), (41439,9,3,179,839), (41595,9,5,79,107), (41710,1,6,131,311), (41766,5,8,743,107), (41839,2,2,787,179), (41997,12,3,167,467), (42233,5,5,227,139), (42312,2,10,587,59), (42582,13,3,59,227), (42742,8,3,283,239), (43129,5,4,419,163), (43195,6,1,131,107)],
   [(43602,10,6,127,151), (43845,10,6,367,487), (44511,2,10,379,607), (44588,4,3,331,991), (44697,2,9,131,211), (45619,1,2,347,107), (45705,1,6,307,263), (46060,10,1,659,131), (46111,11,2,47,271), (46397,4,1,587,331), (46609,1,12,563,631), (46685,1,13,107,59), (46892,1,3,127,367), (47121,4,5,491,631), (47125,6,4,131,1039), (47621,4,9,479,163), (47664,4,5,127,443), (47743,10,2,71,691), (47767,9,12,139,131), (47787,1,1,151,263), (47838,4,2,379,359), (47854,1,10,307,631), (48204,4,6,199,163), (48318,10,2,131,367), (48676,6,3,271,331)],
   [(48698,1,5,271,479), (48931,1,2,331,163), (49029,4,3,691,1051), (49054,8,5,487,587), (49075,2,3,659,139), (49378,1,21,1103,191), (49613,6,1,739,643), (49699,7,4,139,151), (49852,1,6,191,199), (49914,11,3,167,347), (49978,11,3,467,191), (50037,8,4,139,683), (50340,4,4,167,239), (50396,2,9,347,59), (51027,3,2,971,787), (51354,8,5,43,431), (51425,5,4,743,839), (51472,7,10,227,659), (51812,10,1,179,167), (51827,7,12,491,211), (52136,2,6,179,271), (52473,3,1,359,787), (52847,1,3,547,107), (53078,1,3,179,151), (53298,5,6,167,227)],
   [(53328,5,2,739,887), (53362,3,2,1063,439), (53446,5,7,211,167), (53486,2,10,227,107), (53566,4,4,1031,131), (53621,7,3,239,167), (53713,2,13,227,167), (54140,4,9,223,263), (54528,6,5,223,127), (54609,1,10,239,43), (54775,13,1,563,727), (55230,1,1,967,131), (55319,5,1,199,163), (55492,3,1,283,131), (55900,15,2,967,547), (56090,8,3,127,191), (56280,4,2,727,631), (56381,5,4,503,751), (56388,2,10,439,383), (56804,7,6,211,887), (56896,1,5,491,107), (56962,3,3,347,163), (57989,3,1,223,463), (58010,3,1,607,127), (58231,7,4,811,739)],
   [(58372,3,7,139,347), (58625,2,1,127,1039), (58658,2,12,467,163), (58825,4,10,179,307), (58859,14,2,463,1031), (58882,2,7,487,983), (59346,1,4,823,331), (59408,1,8,467,1039), (59641,2,1,127,283), (59843,1,1,619,967), (59931,3,3,107,487), (60089,9,6,439,239), (60110,4,3,127,1019), (60286,2,4,131,127), (60867,3,3,263,631), (60907,2,3,179,379), (61053,4,8,223,271), (61060,2,9,107,919), (61140,6,1,283,719), (61183,5,3,139,271), (61558,1,2,107,271), (61726,7,1,151,263), (62338,2,3,499,419), (62428,8,1,131,479), (62479,5,1,619,467)],
   [(62980,3,1,643,163), (63293,9,15,47,271), (63340,1,3,151,487), (63717,1,3,1103,659), (63993,7,2,983,359), (64428,1,8,571,331), (64543,2,12,911,47), (64711,5,2,191,359), (64822,3,6,127,491), (64841,1,8,643,163), (65001,1,11,151,179), (65281,3,1,107,467), (65426,3,8,179,467), (65621,5,4,919,739), (65847,5,1,563,239), (65962,4,2,719,127), (65982,2,8,107,163), (66137,3,11,107,43), (66423,1,8,479,43), (66431,10,12,307,179), (66476,10,8,643,47), (66520,3,1,1151,151), (66614,5,14,467,463), (66772,1,2,947,199), (67001,7,3,887,1103)],
   [(67016,6,11,223,587), (67189,7,9,263,827), (67292,5,3,131,107), (67356,2,8,383,151), (67502,1,12,307,43), (67686,4,7,691,211), (67768,10,2,811,107), (67789,8,1,151,127), (67851,11,12,43,919), (69073,2,10,1087,787), (69359,3,2,283,199), (69365,6,6,191,139), (69366,4,6,727,739), (69468,5,6,271,383), (69603,1,5,223,131), (69647,2,3,331,139), (69774,1,1,263,1151), (69903,2,9,419,107), (69918,2,9,1051,547), (70069,10,4,167,547), (70249,10,1,179,971), (70306,2,3,431,127), (70473,7,13,307,127), (70860,5,1,163,191), (71025,6,9,139,283)],
   [(71143,8,3,227,163), (71568,3,5,1171,131), (71927,5,5,571,127), (72072,11,3,223,1063), (72562,3,5,523,127), (72842,1,2,619,887), (72977,2,8,311,271), (72999,3,1,419,139), (73006,9,4,991,643), (73645,2,1,163,199), (73701,4,1,239,131), (73723,1,13,599,199), (73917,7,7,919,107), (73995,1,2,443,263), (74157,6,5,383,151), (74728,2,1,1063,179), (75429,3,1,631,151), (75676,5,20,131,719), (75896,1,3,107,443), (76122,2,2,179,127), (76146,2,6,1039,131), (76328,1,2,991,107), (76463,10,2,919,271), (76699,9,3,131,211), (76798,12,1,191,479)]].flatten),
  (179149, [(26296,4,5,263,239), (28864,3,2,251,211), (45032,14,11,563,199), (53627,9,2,211,311), (58760,5,2,1163,163), (58920,9,2,467,263), (59330,18,1,0,1103), (59695,7,26,151,43), (71790,13,8,47,127), (72432,5,1,347,151)]),
  (179273, [(9272,2,7,107,431), (18565,3,12,479,647), (24132,1,1,811,151), (32119,7,13,139,191), (40640,4,3,383,491), (52294,5,6,563,127), (73152,3,3,367,167)]),
  (179521, [(8530,2,2,263,191), (9309,8,7,947,131), (17490,3,7,739,907), (43851,1,5,839,499), (51751,7,4,463,127), (54396,1,3,743,163), (59942,1,3,131,127), (68533,5,3,379,823), (72710,1,13,191,431), (75482,8,1,151,1187)]),
  (179831, [(1474,8,6,1151,719), (35764,2,10,107,167), (44663,1,3,167,503), (49399,1,3,131,739), (53328,2,1,307,1187), (58291,9,3,1123,131), (65144,4,3,191,307)]),
  (180017, [(16036,4,12,179,383), (20841,3,15,883,43), (36335,3,7,251,487), (63673,7,7,367,151), (75815,2,5,131,311)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part726_ok : Checked (Cleared 24 31 checks part726) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part732 : List Entry := [
  (180203, [(6313,1,8,367,659), (12556,1,12,179,659), (44496,3,9,443,563), (45035,1,1,131,107), (51807,10,5,43,107), (58050,2,2,167,467), (70466,5,16,271,151)]),
  (180451, [(1281,10,2,127,359), (2065,15,2,883,179), (11805,3,5,491,499), (16433,5,3,199,643), (30501,2,12,587,431), (30855,2,4,211,383), (35341,5,11,211,571), (41109,2,2,727,751), (44074,5,4,367,163), (49030,4,3,239,151), (54640,2,5,163,191)]),
  (180637, [(1043,4,9,223,919), (12893,1,8,587,1187), (19694,1,5,359,167), (55137,3,1,379,743), (55139,3,2,251,271), (66627,2,6,647,443)]),
  (181009, [(23572,8,14,283,43), (46118,14,6,991,107)]),
  (181133, [(3579,1,6,127,307), (7811,1,13,139,263), (12074,3,4,503,991), (12566,9,2,199,107), (13511,4,4,491,139), (21067,5,5,431,139), (33887,2,6,239,727), (34013,2,1,523,107), (47517,13,5,251,383)]),
  (181319, [(1349,2,7,251,971), (6837,1,10,163,107), (11119,1,2,179,431), (16848,20,8,499,487), (20834,5,4,827,883), (20875,8,1,43,139), (25529,2,1,239,643), (40214,1,4,787,911), (51922,12,4,107,751), (54567,5,1,487,107), (64049,6,5,607,823), (64247,2,1,167,751), (67468,5,8,191,211), (68762,9,6,263,631)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part732_ok : Checked (Cleared 24 31 checks part732) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part738 : List Entry := [
  (181381, [(2285,5,4,467,659), (16547,2,4,227,199), (20462,3,1,107,491), (24143,3,9,167,227), (31736,2,2,139,163), (36268,2,6,827,131), (36598,4,4,1171,379), (39135,4,1,383,379), (39386,1,11,271,503), (50525,1,5,619,487), (59766,15,9,439,239), (61131,7,9,347,659)]),
  (181567, [(6622,6,11,307,79), (11047,10,9,227,263), (24768,2,18,947,1091), (31003,17,3,59,191), (37993,2,14,239,307), (45961,2,4,307,107), (51946,5,4,467,227), (54954,1,6,131,127), (56681,1,2,619,263), (66975,3,5,311,283)]),
  (181691, [(3408,8,2,1171,151), (8127,8,8,379,919), (10814,12,4,163,1163), (11423,1,5,743,607), (27798,1,11,467,191), (28020,5,8,107,211), (34443,8,6,683,239), (34619,4,4,139,167), (51608,3,10,131,127), (51660,1,6,619,1031), (60562,16,7,0,131), (62567,5,3,211,743), (65835,13,5,139,227), (66846,14,1,499,443), (70101,5,2,179,419), (71466,7,4,107,151)]),
  (181877, [(12448,12,3,127,643), (15352,2,2,443,227), (21788,6,8,107,139), (22499,4,5,487,359), (48805,6,2,1103,107), (52123,2,1,431,139)]),
  (181939, [(31492,2,2,211,1087), (36238,5,5,307,331), (38728,6,17,263,43), (42239,4,5,643,151), (55912,8,9,131,491)]),
  (182249, [(4558,5,9,167,503), (8913,1,14,223,163), (12007,8,11,743,283), (22298,1,14,727,131), (48171,1,4,263,239), (70517,1,2,379,599)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part738_ok : Checked (Cleared 24 31 checks part738) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part744 : List Entry := [
  (182311, [(16056,2,4,283,251), (30740,5,3,523,443), (42791,2,1,691,347), (53371,8,2,487,191)]),
  (182683, [
   [(1336,9,5,139,431), (1370,6,2,167,151), (4472,2,1,163,167), (15368,6,1,127,191), (16159,2,9,139,43), (16688,13,4,331,107), (17891,5,7,199,499), (17992,1,3,107,239), (20941,4,2,967,223), (22765,2,6,523,131), (23536,2,3,131,827), (29677,1,3,139,1091), (29902,2,11,199,571), (30126,2,11,223,379), (30465,8,2,307,347), (40109,3,1,751,107), (40231,8,1,487,1019), (40786,1,10,191,43), (41123,1,7,599,179), (41235,19,7,739,199), (42459,6,17,647,43), (44531,2,13,487,1123), (50036,5,1,263,1087), (51747,8,3,431,107), (52510,6,3,251,431)],
   [(52640,1,3,199,811), (57340,5,7,307,151), (57973,2,4,151,331), (61899,2,4,151,1171), (62368,5,5,631,163), (63792,2,9,467,307), (65377,8,3,359,263), (69518,9,1,479,131), (71675,2,9,179,883), (72455,1,5,107,199), (73809,2,7,431,631)]].flatten),
  (182807, [(3270,3,4,463,367), (14138,5,4,379,227), (15629,2,2,859,691), (45583,3,4,311,647), (46458,4,6,199,167), (60746,4,2,919,151)]),
  (182993, [(19508,1,3,191,131), (44146,2,3,151,503), (55815,1,3,607,211)]),
  (183551, [(8319,2,7,643,131), (16811,16,2,283,127), (19210,1,2,127,347), (33583,5,7,167,727), (34551,1,11,223,107), (40332,3,13,439,467), (54615,1,10,383,43)]),
  (183613, [(37923,1,6,163,491)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part744_ok : Checked (Cleared 24 31 checks part744) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part750 : List Entry := [
  (183737, [(827,10,3,43,127), (15803,4,6,827,191), (16691,5,2,859,811), (16727,2,5,179,251), (24252,3,10,139,443), (41554,5,7,131,383), (59469,3,6,211,443), (59540,8,3,131,167), (64903,3,3,751,967), (71810,1,6,107,479)]),
  (184109, [(2719,1,4,491,163), (14923,1,1,239,331), (18242,9,12,691,631), (22378,7,5,191,487), (28529,4,3,151,367), (47777,6,3,167,131), (55705,2,5,463,311), (58463,7,4,571,131), (59211,3,3,227,263), (75194,3,1,563,199)]),
  (184543, [(8943,4,8,647,311), (16527,2,8,607,251), (22065,8,6,47,827), (31161,1,2,127,419), (56485,4,10,167,127), (68829,14,1,0,227), (69124,10,9,739,619), (70181,3,3,659,211), (76329,3,5,587,271)]),
  (185039, [(215,10,8,1163,1019), (11309,12,1,163,227), (15591,9,15,79,1063), (20515,2,4,151,163), (20760,2,4,947,743), (21939,5,20,131,983), (22876,8,1,443,947), (23061,1,2,151,191), (24020,1,5,107,419), (26636,13,8,271,59), (29824,4,5,631,271), (33656,11,1,383,251), (36658,9,6,1051,347), (40439,5,7,1087,563), (45451,9,8,163,131), (51958,6,3,163,151), (58132,14,2,151,263), (58588,10,1,131,163), (63351,3,1,571,691), (69671,7,8,359,163), (70142,5,6,311,479), (72589,1,1,151,199)]),
  (185287, [
   [(7,1,2,479,163), (4826,3,6,727,211), (8979,8,1,251,163), (10413,1,2,199,227), (11694,16,1,47,727), (12490,5,11,419,263), (13698,9,2,503,179), (14290,7,25,523,47), (15915,3,1,163,311), (20603,8,6,1171,239), (23861,4,5,1091,127), (26951,1,2,151,271), (27185,1,8,659,59), (31250,5,4,223,107), (32273,3,5,571,191), (38561,4,2,151,227), (41783,2,9,971,67), (42385,10,3,59,1019), (43701,4,4,827,127), (43740,10,1,67,127), (44024,1,1,443,163), (46524,14,4,151,751), (49698,4,15,479,47), (50728,13,15,367,823), (51132,5,5,227,647)],
   [(57299,3,5,227,199), (64950,2,4,307,683), (69104,11,11,1163,607), (69292,5,10,227,271), (71423,0,0,0,0), (76148,1,5,127,967)]].flatten),
  (185411, [(7898,2,10,499,367), (14876,3,6,1031,367), (44842,1,2,139,347), (51559,2,10,167,43), (57196,1,1,211,479)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part750_ok : Checked (Cleared 24 31 checks part750) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part756 : List Entry := [
  (185597, [(12037,3,3,227,163), (23406,2,12,139,43), (39044,1,3,587,107), (41221,11,10,911,103), (52859,1,14,179,43), (54880,11,1,739,467)]),
  (186217, [(8084,1,8,863,151), (16351,1,4,179,163), (17770,1,3,727,107), (19188,3,1,571,167), (31283,1,3,307,883), (39603,5,2,991,131), (42801,1,1,311,967), (53049,4,8,223,599), (55473,3,10,131,163), (62879,6,1,859,719), (71564,5,3,1039,127)]),
  (186341, [(6613,3,1,619,431), (12168,1,3,983,359), (34917,17,2,43,503), (35367,7,4,463,491), (40467,5,22,151,347), (45230,2,10,199,43), (53044,10,3,271,587)]),
  (186899, [(29369,2,2,971,991), (37951,10,5,67,131), (42810,5,3,443,347), (45631,13,11,1123,179), (63735,8,3,283,947), (70606,13,3,0,139)]),
  (187147, [(2740,4,10,839,151), (7427,5,2,491,239), (8880,2,8,107,163), (12547,1,4,619,503), (15436,2,1,439,179), (16168,4,2,131,739), (46778,9,1,683,283), (61066,3,1,139,359)]),
  (187333, [(14405,8,2,103,331), (23845,14,1,751,331), (31231,3,1,499,503), (38421,6,8,383,167), (47976,12,1,211,1163), (53439,12,8,467,839), (61018,2,5,163,127), (61168,2,11,107,43), (66129,13,14,0,139), (66649,6,4,107,347), (76184,8,5,211,199)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part756_ok : Checked (Cleared 24 31 checks part756) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part762 : List Entry := [
  (187457, [(645,11,2,67,443), (7707,1,5,631,811), (9768,1,2,1019,547), (9807,3,1,727,283), (34572,10,1,47,307), (37410,12,1,163,167), (46707,3,8,179,127), (58835,5,7,151,719)]),
  (187519, [
   [(246,2,3,223,383), (576,5,16,839,167), (626,21,2,991,547), (1076,5,2,191,127), (1375,15,15,199,739), (1415,5,3,839,151), (1494,2,4,499,571), (1591,1,9,811,863), (1808,1,4,271,127), (1923,7,8,199,251), (1994,3,6,499,227), (2224,9,4,479,311), (2340,3,4,647,251), (2382,4,4,307,163), (2419,8,9,307,691), (2736,7,7,271,367), (2950,9,16,127,547), (2987,3,1,647,311), (3824,8,8,191,167), (4129,6,9,1163,227), (4194,1,4,251,191), (4234,1,13,191,251), (4360,2,2,431,211), (4465,3,6,503,127), (4582,3,2,587,383)],
   [(4584,1,10,107,127), (4930,3,10,607,163), (5225,10,3,643,383), (6352,8,7,311,239), (6410,5,2,719,127), (6719,2,1,571,311), (7139,1,3,491,107), (7212,3,1,131,167), (7290,1,3,191,907), (7546,7,1,331,167), (7718,10,1,131,151), (7885,2,5,283,223), (7895,1,10,139,271), (7923,9,11,43,419), (7932,13,3,151,887), (8017,6,1,503,751), (8166,13,5,823,283), (8213,4,5,163,199), (8435,8,5,43,107), (8709,15,8,523,47), (8978,1,3,283,311), (9003,2,5,571,151), (9139,8,2,883,619), (9327,1,1,607,191), (9656,13,4,563,131)],
   [(9736,5,3,863,431), (9808,2,17,587,827), (10297,9,10,163,647), (10319,11,4,811,431), (10762,8,1,199,311), (10963,1,15,227,199), (11543,2,14,151,563), (11586,3,3,107,1031), (12193,7,5,127,199), (12454,10,8,359,379), (12591,1,1,211,179), (12633,2,2,947,127), (12738,18,5,107,139), (12749,5,2,331,907), (12789,5,3,599,179), (12932,17,5,127,167), (13362,4,1,547,211), (13399,9,1,359,571), (13560,3,5,1103,211), (13629,1,3,599,127), (13844,7,1,127,179), (13995,5,1,131,211), (14011,1,6,139,643), (14065,11,2,823,199), (14100,3,12,751,83)],
   [(14343,7,9,227,79), (14381,10,1,59,179), (14665,1,2,167,127), (14921,1,13,283,991), (14924,6,5,643,251), (15007,13,8,631,47), (15394,11,1,331,199), (15437,3,1,971,131), (15614,7,1,367,127), (15772,5,5,239,127), (16356,5,5,191,463), (16443,3,2,223,127), (16544,4,9,131,43), (16711,12,2,607,271), (16838,4,2,523,383), (16874,8,1,1187,307), (17040,3,1,503,619), (17115,4,1,127,547), (17154,8,3,179,131), (17175,27,4,43,127), (17436,2,9,167,683), (17463,2,4,523,311), (17586,8,2,107,127), (17613,3,12,127,491), (17698,13,2,71,503)],
   [(17889,9,5,79,311), (17931,5,2,307,107), (17955,11,3,107,1091), (18091,10,11,1151,863), (18177,1,3,191,379), (18388,7,11,383,167), (18714,6,4,139,499), (18919,3,2,599,131), (19253,18,7,1063,227), (19353,1,5,359,571), (19411,6,13,127,307), (19588,1,3,239,911), (19589,1,12,227,43), (19802,1,3,131,163), (20236,1,6,271,131), (20418,9,4,467,503), (20576,4,2,439,967), (21397,2,7,439,311), (21622,3,8,131,43), (21688,3,7,151,139), (22042,2,2,271,163), (22231,3,11,251,443), (22362,17,2,107,431), (22794,3,1,619,179), (22872,6,10,179,47)],
   [(23070,2,11,211,523), (23223,1,4,1151,463), (23370,4,1,383,1063), (23673,2,4,419,131), (24393,2,6,463,311), (24404,4,4,131,179), (24463,4,3,179,479), (24511,2,8,419,211), (24617,2,2,167,139), (24878,1,8,307,983), (24992,1,6,139,271), (25124,11,6,107,619), (25133,2,8,151,131), (25388,8,9,179,379), (25567,2,3,467,127), (25568,2,16,239,971), (25698,3,5,631,131), (25763,3,5,523,379), (25983,1,1,631,811), (25991,4,1,223,163), (25996,3,3,251,163), (26058,2,11,383,751), (26061,17,1,347,239), (26355,1,4,167,947), (26503,3,3,127,811)],
   [(27145,7,4,107,467), (27306,7,3,127,631), (27509,7,5,227,223), (27966,4,5,383,439), (28142,18,3,67,151), (28361,8,3,283,127), (28403,2,3,307,683), (28832,11,6,223,1039), (28964,3,5,199,167), (29281,7,4,547,311), (29537,4,6,251,131), (29606,3,8,911,127), (29892,4,4,163,139), (30392,12,1,239,163), (30842,2,13,347,107), (30957,10,11,43,283), (31089,1,4,151,911), (31259,2,1,163,227), (31485,11,7,43,419), (31585,2,5,163,191), (31866,1,2,167,223), (31980,1,15,179,47), (31983,3,1,887,643), (32155,7,5,167,127), (33474,1,10,107,139)],
   [(33861,18,8,71,179), (33866,9,4,523,151), (34196,9,4,43,199), (34397,2,25,739,991), (34703,6,11,167,71), (34864,1,5,151,107), (34942,10,12,227,787), (35178,4,7,499,127), (35355,2,8,107,151), (35430,1,4,1051,967), (35459,2,2,379,139), (35640,6,4,1123,739), (36382,11,1,503,907), (36507,2,3,647,199), (36559,10,1,103,151), (36628,8,2,439,823), (36660,3,5,919,467), (36697,5,7,383,827), (36916,10,2,827,607), (37088,2,6,347,467), (37185,6,5,311,439), (37518,2,3,239,271), (37883,2,2,283,827), (38211,2,2,139,347), (38212,1,3,167,311)],
   [(38258,1,1,331,463), (38442,5,3,983,331), (38505,5,2,563,163), (38634,4,6,647,523), (38752,5,1,107,311), (38765,3,1,479,683), (38917,4,1,107,503), (39234,1,16,631,43), (39409,2,7,163,107), (39450,0,0,0,0), (39453,4,3,439,107), (39669,2,18,239,47), (39731,3,1,691,251), (39845,1,2,131,167), (40334,2,1,179,151), (40446,6,2,587,127), (40764,2,17,907,619), (40854,3,2,127,151), (41005,2,2,211,151), (41583,7,3,227,271), (41851,3,6,167,131), (41914,3,2,499,271), (41967,3,4,191,599), (42063,7,3,467,683), (42116,1,2,719,383)],
   [(42500,9,4,139,251), (43077,5,3,131,983), (43448,14,3,199,547), (43580,1,4,191,107), (43627,5,9,607,227), (43886,5,5,643,647), (44173,6,17,179,719), (44380,12,4,151,211), (44657,2,4,167,691), (44665,11,7,223,167), (44910,19,2,0,199), (45107,1,8,251,887), (45410,19,2,0,443), (45605,1,3,383,631), (45664,2,5,131,167), (45684,9,10,151,191), (45951,9,1,691,631), (46117,1,8,239,787), (46155,1,3,907,283), (46765,4,5,967,727), (46773,1,1,211,283), (47047,1,10,947,167), (47140,10,1,283,331), (47214,4,6,127,271), (47235,3,2,283,607)],
   [(47460,1,1,859,311), (47560,3,1,131,1103), (47825,4,11,151,131), (47929,9,4,199,491), (47972,6,8,331,163), (48038,4,18,211,107), (48074,7,3,251,151), (48083,11,4,43,503), (48138,6,13,251,383), (48693,9,2,491,751), (48696,5,2,743,167), (48880,3,2,431,191), (49916,2,1,643,647), (50188,5,3,239,151), (50248,16,3,131,619), (50263,16,9,283,127), (50443,2,5,139,127), (50478,11,5,311,223), (51017,1,7,823,139), (51041,5,1,479,139), (51230,7,9,563,431), (52014,3,1,131,139), (52039,2,5,599,223), (52353,3,5,107,139), (52707,16,6,491,479)],
   [(52757,1,11,683,47), (52799,2,4,199,283), (52804,7,5,467,659), (52863,0,0,0,0), (52902,5,3,131,239), (53018,8,1,499,151), (53021,10,11,359,71), (53155,1,16,443,887), (53276,8,9,479,107), (53297,1,4,1051,467), (53347,1,1,127,439), (53367,3,8,1031,439), (53440,1,10,683,83), (53491,4,4,443,331), (53531,2,3,239,587), (53533,3,3,311,191), (53534,2,13,127,43), (53775,4,1,607,431), (53790,4,14,107,307), (54024,6,1,359,239), (54039,7,2,587,971), (54203,3,14,911,179), (54434,6,13,131,251), (55638,5,6,827,547), (56081,1,1,167,751)],
   [(56415,1,5,167,191), (56561,1,3,431,311), (56592,4,2,443,563), (56913,1,4,659,167), (57060,8,1,239,643), (57079,11,5,367,139), (57194,2,2,331,419), (57912,6,9,139,367), (58003,2,4,223,367), (58117,1,3,163,191), (58196,7,4,211,127), (58291,5,4,139,163), (58331,11,5,307,563), (58632,3,4,179,643), (58649,0,0,0,0), (59243,2,1,1019,163), (59785,15,6,0,919), (59824,1,2,127,991), (59852,6,3,191,151), (59879,6,6,499,227), (59967,9,4,83,787), (60040,12,20,359,59), (60630,14,4,0,499), (60634,3,8,251,131), (61079,1,2,311,223)],
   [(61509,5,14,419,947), (61516,1,7,827,311), (61936,1,4,107,311), (62003,4,1,163,307), (62367,12,7,859,167), (62866,7,6,127,587), (62909,2,3,223,179), (63414,1,2,331,251), (63425,1,24,131,1063), (63762,4,1,1163,191), (64328,2,4,467,563), (64541,14,9,0,223), (64724,1,4,563,883), (64861,5,18,419,47), (65059,2,4,211,139), (65235,8,7,563,131), (65273,13,4,0,523), (65491,13,2,0,239), (66023,1,15,359,71), (66134,3,1,347,131), (66356,2,11,151,239), (66963,6,1,251,911), (66983,13,8,0,571), (67046,3,9,547,439), (67062,1,4,787,331)],
   [(67236,1,1,347,599), (67261,4,1,431,967), (67378,1,1,439,211), (67531,8,5,631,179), (67632,2,6,239,491), (68502,6,3,163,347), (68511,9,4,227,107), (68741,4,11,227,127), (68788,13,1,0,347), (69122,13,9,0,131), (69703,1,9,331,47), (69748,12,13,151,431), (69787,1,9,311,739), (70348,6,2,827,139), (70385,4,6,131,139), (70658,7,3,283,163), (70747,0,0,0,0), (70887,12,8,0,431), (71310,7,3,179,163), (71325,11,5,379,331), (71685,10,5,71,467), (72025,3,12,379,163), (72337,9,20,43,139), (72387,6,7,751,167), (72434,1,8,179,991)],
   [(72466,1,7,251,367), (72494,7,3,547,503), (72752,9,14,491,43), (72955,2,5,571,499), (73122,3,1,1103,971), (73555,6,1,163,467), (73722,12,2,0,1051), (74864,7,4,1019,191), (75284,2,11,227,43), (75336,5,2,419,659), (75355,9,1,103,499), (75403,8,12,659,43), (75447,12,7,0,383), (75680,1,2,211,991), (75697,8,3,443,383), (75869,2,1,151,163), (75895,9,4,131,163), (76045,8,7,179,487), (76092,5,8,967,131), (76187,2,1,131,431), (76606,3,8,479,607)]].flatten),
  (187643, [(767,3,15,283,47), (11162,1,8,383,431), (20359,8,5,587,227), (20437,10,2,523,239), (23019,2,1,431,379), (25075,14,5,1051,311), (30929,7,1,467,107), (31158,1,13,139,347), (35915,3,5,199,863), (60888,9,4,151,167)]),
  (188077, [(31344,18,6,139,107), (41249,3,3,163,643), (51498,6,2,139,239), (55571,6,2,643,271), (62487,5,8,359,487), (73995,2,11,131,727)]),
  (188263, [(2798,7,9,151,47), (17582,4,1,419,907), (36174,1,12,251,1163), (38301,5,2,1019,271), (43883,6,3,491,883), (57613,1,1,1151,191), (67510,1,1,239,331)]),
  (188387, [(319,20,7,167,107), (1662,1,7,439,131), (2291,11,1,239,431), (2644,3,3,107,971), (2795,6,8,587,239), (2820,6,8,107,139), (4757,7,12,131,727), (5289,3,4,479,383), (10578,3,2,151,383), (13604,1,2,659,883), (16254,14,4,47,547), (16753,9,3,107,151), (16920,1,9,107,1031), (20421,1,5,239,179), (20623,4,7,827,887), (25929,2,4,787,179), (26909,12,1,227,307), (40737,1,4,179,163), (41052,2,3,487,211), (45110,7,3,127,571), (46377,4,9,347,107), (46931,1,3,827,743), (51168,2,4,131,179), (53579,13,5,43,139), (60302,2,5,223,491), (64962,1,8,1019,67), (65059,1,6,487,139), (73530,4,1,131,199), (74062,12,1,0,787)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part762_ok : Checked (Cleared 24 31 checks part762) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part768 : List Entry := [
  (188449, [(6335,8,4,251,307), (8762,1,1,379,307), (15953,9,6,239,503), (23971,3,1,739,983), (26875,1,1,311,307), (34570,10,8,431,47), (45716,2,11,463,67), (74748,2,3,331,239)]),
  (188759, [(18685,8,1,1063,127), (49845,6,3,251,163), (60403,10,4,239,139), (72711,3,2,179,467)]),
  (188821, [(14278,13,21,127,47), (30946,1,6,151,271), (44196,1,18,631,383), (47390,1,1,167,263), (49417,2,4,131,151)]),
  (189131, [(15993,3,7,151,211), (19330,3,1,191,199), (19776,6,1,227,263), (22851,2,7,331,691), (34344,2,6,439,659), (38762,4,2,431,239), (44050,8,7,47,743), (53515,1,15,971,179), (68932,2,5,691,967), (73734,1,6,647,199), (74828,2,4,523,683)]),
  (189503, [(9165,12,4,743,127), (19646,2,5,367,179), (22370,1,5,599,823), (30001,5,11,571,43), (30228,6,2,179,563), (32342,4,1,631,127), (62028,2,3,1163,199)]),
  (189751, [(21899,13,1,211,163), (23478,6,6,443,463), (37199,3,2,307,127), (52573,2,11,1103,211), (53149,1,1,311,823), (59067,2,1,127,227), (60583,6,2,127,163), (74900,11,8,0,503), (76201,5,16,563,179)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part768_ok : Checked (Cleared 24 31 checks part768) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part774 : List Entry := [
  (190061, [(5188,1,3,127,199), (11984,3,10,487,199), (14975,2,2,503,523), (51791,5,4,331,479)]),
  (190123, [(8826,3,1,239,379), (10494,11,1,83,479), (15926,8,14,163,199), (16009,3,9,163,251), (23406,3,1,139,1063), (38631,1,3,419,223), (47471,13,3,739,151), (51712,3,9,199,131)]),
  (190433, [(7224,3,10,971,691), (15480,10,6,47,223), (18023,12,8,47,1151), (49800,6,1,107,647), (56529,1,7,251,983), (63554,6,1,163,167)]),
  (190681, [(898,8,19,59,167), (26369,3,1,107,271), (40328,4,2,139,223), (41542,4,2,263,211), (58439,1,16,823,1063)]),
  (190867, [(1294,3,6,523,191), (4468,1,5,487,211), (7559,5,6,211,127), (9369,4,4,1171,563), (10462,3,6,251,191), (16705,7,4,743,383), (16791,4,12,271,43), (18985,2,3,107,547), (19514,4,5,907,503), (20867,9,13,907,431), (32014,2,2,967,151), (37702,1,11,347,263), (38324,11,1,1171,191), (39616,8,4,823,307), (40792,3,9,179,43), (44162,4,6,271,239), (44659,9,15,191,419), (46845,6,1,727,443), (50137,7,2,179,107), (52919,3,2,283,107), (55956,3,18,107,647), (58308,3,1,263,127), (61950,5,4,107,163), (64479,1,2,547,151), (67406,3,3,503,263), (68300,9,6,107,227), (74446,5,2,211,311), (76535,6,2,571,991)]),
  (191053, [(24820,3,7,139,127), (40657,5,2,379,163), (41034,1,4,347,211), (50482,8,1,127,199)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part774_ok : Checked (Cleared 24 31 checks part774) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part780 : List Entry := [
  (191239, [(2642,18,13,107,131), (21692,6,1,139,751), (34142,1,10,191,739), (42606,1,5,503,131), (71418,5,1,691,383)]),
  (191363, [(5422,5,3,607,487), (11858,8,4,643,239), (23242,10,10,223,443), (66518,3,4,151,719)]),
  (192107, [(1650,14,3,347,167), (5185,2,3,179,191), (14711,1,3,131,199), (17671,3,2,127,283), (29005,2,9,151,251), (59651,13,1,0,163), (61963,1,3,263,211), (62512,8,4,499,431), (67096,11,1,271,211)]),
  (192169, [(8644,5,11,127,107), (20511,8,10,163,179), (32796,5,7,131,211), (57445,1,6,607,151), (66035,9,6,131,383), (75208,10,3,0,107)]),
  (192293, [(4229,4,6,491,223), (17142,4,15,307,43), (27333,2,7,127,167), (52478,8,1,439,211)]),
  (192541, [(4374,8,2,659,359), (5590,4,16,179,59), (10251,11,10,491,271), (10451,6,4,139,107), (41748,4,10,179,59), (45894,3,1,719,263), (46352,4,5,379,571), (50184,10,7,991,271), (50664,12,4,211,739), (50827,8,9,47,163), (58310,4,1,967,643)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part780_ok : Checked (Cleared 24 31 checks part780) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part786 : List Entry := [
  (192727, [(1933,9,14,43,131), (15687,1,1,127,367), (41365,6,2,107,443), (60435,2,2,239,179)]),
  (192851, [(1593,2,1,107,859), (10659,2,9,683,47), (21156,10,2,103,383), (23274,9,1,43,199), (29410,3,6,127,211), (51337,2,1,139,211), (56502,1,2,383,823), (67937,3,4,107,787)]),
  (193099, [(4465,5,5,643,859), (7379,2,2,199,751), (20335,7,11,547,107), (24116,14,9,547,139), (34681,2,8,151,859), (35945,2,1,659,607), (40665,6,1,827,439), (44368,7,7,307,127), (69488,6,11,283,463), (73150,5,7,179,107)]),
  (193223, [
   [(16,14,2,439,619), (206,1,7,167,467), (273,1,8,751,487), (394,4,2,151,131), (530,1,3,107,691), (622,8,2,131,463), (771,2,14,167,599), (862,11,14,659,439), (1206,1,4,619,379), (1247,16,8,239,487), (1666,3,1,283,347), (1784,8,14,439,311), (1942,2,3,223,163), (2128,1,4,179,1163), (2243,3,2,199,307), (2343,5,2,139,859), (2492,5,2,127,619), (3053,2,2,151,179), (3659,5,8,379,83), (3967,3,6,251,331), (3969,4,1,191,167), (4380,4,2,479,163), (4513,5,11,151,127), (4680,4,22,107,139), (4719,2,7,347,859)],
   [(4956,3,8,107,619), (5097,1,9,643,263), (5134,1,1,239,191), (5436,4,12,131,383), (5499,14,8,367,587), (5629,5,8,1103,499), (5760,2,8,347,251), (6225,6,14,367,859), (6258,2,3,439,283), (6608,9,1,131,443), (6690,4,1,683,367), (6699,2,7,811,379), (6712,15,3,191,199), (6925,1,5,379,491), (7029,9,11,523,43), (7115,7,10,167,523), (7220,1,18,167,1123), (7368,1,3,311,367), (7566,3,3,1019,227), (7880,8,5,367,179), (8012,2,2,139,419), (8413,3,6,367,311), (8574,8,2,191,151), (8626,11,6,199,1087), (8663,6,3,239,1031)],
   [(8883,2,2,347,127), (9053,9,7,911,419), (9192,7,5,619,127), (10026,12,2,227,127), (10105,4,1,683,211), (10309,4,12,443,167), (10920,2,7,491,127), (11238,4,28,503,131), (11329,12,4,823,383), (11441,4,4,239,211), (11682,4,7,199,127), (11743,6,1,163,751), (11843,4,3,491,107), (12189,1,7,431,263), (12503,1,16,647,383), (12534,10,5,43,179), (12596,4,3,347,1063), (12757,23,5,1123,227), (12850,3,3,263,251), (13439,8,7,47,991), (13627,1,3,307,571), (13719,9,3,139,151), (13886,6,11,307,151), (14164,4,3,127,647), (14448,8,6,127,379)],
   [(14455,1,5,239,683), (14506,1,2,571,139), (14646,1,7,479,199), (14794,6,4,179,107), (14816,8,8,331,139), (14946,6,3,127,107), (15132,12,5,43,983), (15371,17,6,431,131), (15463,4,21,199,347), (15602,5,8,383,163), (15731,2,13,211,367), (15785,4,2,131,107), (15911,1,1,179,443), (16085,4,1,431,139), (16269,1,1,179,107), (16372,1,5,223,107), (16497,6,12,211,67), (16716,5,4,127,211), (16817,6,9,547,59), (17148,4,1,191,151), (17362,4,3,631,139), (17501,11,3,743,139), (17636,7,7,167,151), (17766,1,1,347,127), (17806,7,8,347,863)],
   [(17851,1,8,971,43), (18027,2,2,107,127), (18075,1,9,167,523), (18153,2,13,151,43), (18219,9,1,127,251), (18493,5,12,263,131), (18593,20,4,311,919), (18660,8,5,223,587), (19241,0,0,0,0), (19559,1,3,331,283), (19692,1,8,967,227), (19798,8,1,283,127), (20005,2,17,223,571), (20038,2,1,179,383), (20368,2,5,1123,127), (20477,2,6,167,467), (20650,5,7,107,883), (20851,7,3,883,439), (21047,6,9,131,283), (21103,4,13,139,307), (21582,1,6,167,151), (21639,1,3,179,191), (21665,2,2,107,911), (21741,8,2,139,379), (21840,1,5,491,331)],
   [(22163,9,3,719,499), (22446,5,3,739,967), (22729,5,1,179,263), (22737,10,1,107,251), (22876,13,1,419,223), (22919,2,2,383,151), (23116,2,9,211,139), (23265,4,9,179,199), (23273,9,10,167,107), (23377,2,4,107,139), (23519,11,1,211,199), (23660,4,3,1123,499), (23840,1,14,131,199), (24053,4,3,163,223), (24220,15,14,307,151), (24371,14,9,499,223), (24599,3,3,383,163), (24639,1,3,199,823), (24843,1,9,823,367), (25097,2,3,563,919), (25275,5,6,647,239), (25316,3,8,307,131), (25476,1,2,139,883), (25660,2,6,563,179), (25720,9,6,563,131)],
   [(25861,1,2,587,311), (26184,1,9,223,163), (26508,1,1,1087,367), (26534,4,1,787,487), (26554,2,2,283,251), (26572,1,14,191,239), (26642,1,16,151,379), (27608,8,9,131,179), (27799,10,1,43,127), (28156,3,4,179,599), (28180,2,1,211,127), (28346,5,2,1087,1091), (28623,4,5,131,127), (28738,10,1,823,859), (28851,1,2,463,487), (28986,1,8,383,59), (29263,11,1,43,251), (29664,3,8,1187,607), (29782,7,4,691,587), (30048,9,8,479,59), (30266,1,1,151,359), (30279,7,2,499,751), (30476,2,3,191,1051), (30926,2,26,199,139), (31007,1,9,199,47)],
   [(31060,6,1,439,499), (31154,2,2,163,599), (31407,8,2,131,107), (31417,5,1,223,163), (31433,1,1,307,239), (31499,2,3,167,563), (31777,7,13,139,67), (31949,4,15,331,1103), (32038,3,11,1187,503), (32101,5,3,1103,983), (32174,6,1,151,859), (32289,10,3,251,1151), (32318,1,4,379,127), (33377,6,11,211,283), (33533,6,6,151,251), (33600,4,8,739,311), (34010,4,14,683,191), (34496,1,17,523,163), (34824,8,9,43,383), (35045,9,2,419,107), (35156,4,5,827,887), (35176,4,5,439,547), (35606,10,10,647,131), (35672,7,1,167,347), (35767,16,3,347,127)],
   [(35888,4,6,571,467), (35997,1,4,251,151), (36075,2,7,127,107), (36312,2,3,839,479), (36454,16,1,431,199), (36540,1,12,727,599), (37266,1,7,307,151), (37783,2,6,151,199), (38320,5,2,199,1103), (38482,0,0,0,0), (39011,9,2,463,787), (39431,5,8,283,263), (39712,1,3,311,751), (40153,2,3,359,443), (40305,4,3,479,107), (40348,7,4,151,211), (40865,3,9,179,263), (40938,9,3,911,179), (41022,7,7,239,131), (41219,3,6,379,631), (41284,9,4,859,887), (41333,4,1,199,211), (41595,4,5,107,251), (41624,3,3,983,499), (41647,8,2,1051,167)],
   [(41725,1,4,107,139), (41968,5,32,367,59), (42138,6,1,131,563), (42638,8,3,839,359), (42799,1,3,151,139), (42853,2,7,499,151), (42960,8,1,227,739), (43077,12,3,131,139), (43082,2,1,191,1051), (43129,1,2,139,227), (43311,4,3,571,643), (43845,2,2,179,263), (44415,6,22,283,947), (44514,1,7,431,151), (44648,8,3,631,163), (44699,7,7,823,251), (44821,2,1,751,263), (44839,1,8,631,607), (44903,3,4,443,251), (45049,2,6,263,983), (45234,2,1,607,151), (45236,8,10,59,127), (45383,13,13,211,607), (45526,1,4,347,127), (45621,1,8,311,131)],
   [(45689,5,2,223,199), (45762,3,3,131,107), (45777,3,5,887,859), (45810,1,8,211,107), (45852,16,1,0,131), (45938,3,3,167,131), (46039,1,4,331,439), (46116,5,5,107,547), (46530,2,5,179,127), (46551,9,9,563,127), (46750,1,8,127,331), (47022,10,3,587,223), (47986,2,2,739,307), (48090,4,2,191,683), (48098,6,3,239,179), (48121,1,5,199,251), (48291,3,14,107,1163), (48366,2,4,167,211), (48741,3,2,179,107), (48977,5,8,191,47), (49003,2,12,191,439), (49190,4,1,131,199), (49500,8,9,127,587), (49596,1,6,263,587), (49898,3,6,463,467)],
   [(50054,4,4,227,211), (50055,3,10,163,1123), (51231,5,12,347,283), (51528,4,2,191,227), (51585,5,3,659,263), (51671,2,3,223,443), (51729,7,6,491,127), (51825,1,16,907,251), (52786,2,13,223,967), (53197,1,6,443,311), (53298,5,2,283,383), (53605,10,16,131,47), (53789,1,4,827,199), (53834,6,1,191,127), (54266,3,4,719,379), (54361,4,10,359,239), (54764,2,2,179,1151), (55011,6,4,347,971), (55438,4,4,359,367), (55570,1,17,811,199), (55616,2,3,227,179), (55724,5,10,223,167), (55835,13,11,0,107), (56054,2,8,151,419), (56055,12,5,139,127)],
   [(56144,7,3,311,227), (56290,3,2,1031,151), (56416,1,9,439,827), (56427,5,9,239,179), (56982,13,4,0,563), (57312,4,11,131,431), (57327,8,9,691,47), (58396,1,6,163,443), (58520,4,13,503,383), (58557,4,1,283,331), (58609,2,7,419,503), (58706,6,2,367,151), (58917,7,2,839,1163), (59043,13,2,0,383), (59366,3,1,139,743), (59387,1,6,239,131), (59480,4,1,239,439), (59645,12,3,1051,443), (59759,7,4,191,199), (59833,11,3,179,463), (60239,2,10,347,331), (60393,8,1,947,131), (60491,3,10,191,499), (60744,12,6,0,179), (61025,12,6,0,811)],
   [(61289,3,2,919,227), (61501,1,3,379,607), (61879,8,1,739,1019), (61943,2,1,151,431), (62268,1,4,211,383), (62511,3,1,283,139), (62812,11,2,587,607), (62864,2,2,647,739), (63063,3,4,1051,1151), (63210,4,10,151,263), (63701,1,3,139,1163), (63980,5,4,131,211), (64593,9,3,139,619), (64840,8,9,631,179), (65217,3,9,331,311), (65360,3,5,547,359), (65445,12,1,0,683), (65491,6,1,811,499), (65686,4,6,487,1051), (66253,2,1,139,431), (67295,3,3,947,347), (67378,6,4,1103,283), (67467,8,1,619,131), (67510,1,2,691,419), (67512,1,9,107,467)],
   [(68137,8,5,463,347), (68407,3,9,107,919), (68872,9,2,199,719), (69101,3,4,419,1051), (69118,6,8,419,127), (69330,11,5,0,211), (69551,11,5,0,107), (70344,10,1,79,127), (70540,11,6,0,379), (70686,8,3,43,599), (70881,3,1,571,199), (71036,1,23,151,83), (71301,3,4,1151,199), (71380,1,3,647,163), (71741,2,1,107,127), (72025,3,2,263,163), (72790,4,1,163,331), (72951,10,6,0,883), (73251,10,5,0,587), (73533,3,10,1163,283), (73627,6,1,883,1187), (73953,2,7,947,107), (74386,6,10,223,251), (74598,8,3,947,383), (75297,7,1,491,127)],
   [(75379,2,1,107,179), (75480,3,2,691,599), (75483,2,14,331,607), (75508,5,3,131,107), (75549,1,1,1123,887), (75594,4,2,191,647), (75630,3,3,131,367), (76196,4,6,151,227), (76594,5,6,167,479), (76648,4,10,127,43)]].flatten),
  (193471, [(2061,12,2,47,643), (5874,4,3,239,211), (9082,5,4,179,271), (10161,4,1,139,283), (18603,3,5,131,311), (20947,5,8,1171,359), (32901,10,6,47,751), (39715,9,5,271,139), (40843,0,0,0,0), (41317,0,0,0,0), (51353,3,4,131,211), (65023,6,5,967,163), (75008,5,6,311,647)]),
  (193657, [(11460,3,8,167,107), (16220,2,2,107,191), (22584,8,2,167,367), (27821,2,12,1063,199), (40420,3,2,467,139), (53083,3,2,263,191), (56781,11,2,311,211), (63591,7,12,823,263), (75536,3,8,127,239), (76298,1,11,311,419)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part786_ok : Checked (Cleared 24 31 checks part786) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part792 : List Entry := [
  (193967, [(17183,1,8,787,431), (41211,5,11,887,443), (41654,2,6,227,503), (41825,6,4,107,227)]),
  (194153, [(54811,9,16,523,43), (63074,9,2,419,131), (64095,4,19,523,463), (65473,1,7,211,571)]),
  (194339, [(1585,1,3,139,179), (2659,11,3,211,179), (2961,7,7,503,163), (5289,1,9,131,103), (24327,5,4,919,523), (64672,11,3,0,239)]),
  (194401, [(16635,12,2,43,331), (19979,3,3,167,131), (22511,5,2,127,179), (24983,3,10,883,211), (29673,1,1,443,647), (47021,15,4,0,251), (52949,1,5,419,151), (66005,4,5,443,571), (69010,1,9,907,199)]),
  (194587, [(12034,6,12,251,359), (13173,4,1,563,443), (15539,2,11,491,719), (68835,11,11,0,419), (70414,2,2,227,499)]),
  (194897, [(45536,15,3,211,967), (53276,3,11,271,1163), (66612,11,2,0,719)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part792_ok : Checked (Cleared 24 31 checks part792) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part798 : List Entry := [
  (195269, [(29231,9,10,263,179), (31362,2,3,227,139), (43970,5,4,547,743), (46930,15,3,0,139), (53769,5,3,1187,107), (59544,3,3,107,239), (60495,5,2,239,307), (73235,5,7,263,131), (73342,8,1,139,547), (74725,4,3,107,167), (75943,2,2,283,127)]),
  (195331, [(7623,11,2,151,131), (43118,6,6,179,191), (43387,4,12,479,131), (51655,4,2,167,443), (51869,13,10,251,127)]),
  (195641, [(21082,12,11,919,823), (33717,3,1,151,983), (36128,11,1,199,607), (59972,2,7,331,127), (61095,5,3,271,1103), (70015,8,6,163,179)]),
  (195703, [(6996,2,3,379,179), (8880,2,18,199,167), (12264,2,7,167,359), (23319,5,1,131,1031), (32835,1,1,239,1123), (44922,5,1,227,359), (45838,1,12,127,743), (47405,3,4,659,127), (47425,7,21,167,431), (59211,4,5,379,131), (63136,11,4,0,227), (65842,10,7,251,1019), (66330,2,1,347,263), (68056,5,6,139,167), (68446,1,3,239,599), (69731,3,1,211,251), (70111,4,7,487,1187), (70119,1,1,167,467), (73174,10,5,0,599)]),
  (195827, [(12797,4,4,499,491), (20195,2,5,179,647), (30775,5,2,271,443), (41153,5,10,107,43), (58744,4,2,107,151), (63153,10,13,887,239), (67365,10,1,0,131), (67821,1,4,1171,479)]),
  (196013, [(29704,23,1,0,463), (59935,10,8,71,163), (70133,2,6,271,479)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part798_ok : Checked (Cleared 24 31 checks part798) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part804 : List Entry := [
  (196199, [(22081,1,3,127,271), (22231,6,6,107,379), (29173,1,5,131,523), (35890,7,9,283,43), (35894,1,3,223,839), (55094,1,15,787,151), (56126,1,1,179,347), (62448,3,4,983,227)]),
  (196447, [(4827,6,12,1123,151), (7803,2,16,179,43), (10439,3,2,151,127), (13989,14,4,43,347)]),
  (196633, [(27920,5,3,211,523), (28096,7,4,167,263), (38036,1,3,191,443), (53546,3,3,227,163), (60384,1,4,223,167), (65440,1,4,607,251), (67494,1,5,383,191)]),
  (196943, [(2350,4,5,1163,863), (15811,5,4,139,1039), (56809,2,10,127,223), (59284,11,2,0,227), (60462,5,1,167,131), (71337,5,10,383,887)]),
  (197129, [(1247,1,7,827,839), (15394,4,7,211,131), (24485,3,4,859,211), (26556,2,2,479,643), (27848,8,1,43,131), (38466,1,1,659,1019), (39939,1,2,1087,947), (42937,1,1,239,887), (46741,3,6,251,199), (59512,1,2,503,131), (67227,6,1,347,1031)]),
  (197191, [(23821,7,3,107,359), (24855,1,4,467,547), (29733,2,2,599,167), (63476,5,1,443,223), (64767,9,8,283,71), (72465,2,7,431,383)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part804_ok : Checked (Cleared 24 31 checks part804) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part810 : List Entry := [
  (197377, [(22708,2,6,631,311), (28317,14,7,43,307), (33869,1,3,311,631), (34012,9,1,199,331), (50535,9,1,347,827), (52423,1,1,251,227), (54964,9,4,263,983), (60166,3,3,379,643), (71983,7,6,263,367)]),
  (197563, [(1874,7,8,151,271), (5066,11,5,139,131), (38393,12,5,47,239), (43347,4,4,383,947), (44853,6,11,499,163), (48866,6,10,359,311), (49968,1,2,263,491), (51116,9,9,199,283), (56463,2,10,1039,227), (70515,3,9,139,491), (74831,3,2,347,239)]),
  (197749, [(3602,9,1,71,263), (27104,7,2,191,887), (30573,5,3,139,563), (32160,1,6,331,571), (56553,8,1,991,131), (70188,3,4,743,839)]),
  (198059, [(15093,1,5,191,227), (15298,1,3,127,163), (28468,2,1,631,139), (51127,9,9,347,863), (53336,1,1,331,131), (61031,8,2,211,739), (65129,1,2,263,191), (67469,7,3,163,1039)]),
  (198307, [(15933,2,3,439,307), (33354,11,2,131,167), (36894,12,10,383,599), (37496,1,1,739,439), (49959,8,3,199,367)]),
  (199051, [(4962,4,2,163,107), (26828,3,2,163,887), (36538,8,8,131,283), (43688,3,16,283,47), (57214,3,8,887,151), (66453,1,14,223,47)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part810_ok : Checked (Cleared 24 31 checks part810) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part816 : List Entry := [
  (199237, [(3188,1,7,211,311), (12310,5,12,283,71), (31218,8,2,251,263), (38356,6,9,467,1039), (53428,6,5,487,107), (56161,3,5,179,163)]),
  (199919, [(10759,13,5,43,191), (20756,3,1,151,607), (21338,7,1,439,127), (37905,2,4,499,311), (40377,3,2,1063,631), (42141,13,6,211,839), (44672,8,1,127,439), (58368,2,3,199,151), (76426,8,3,0,107)]),
  (199981, [(14124,4,2,227,271), (35748,1,3,179,1051), (54935,3,11,587,443), (55450,1,3,479,167), (55789,11,12,0,151), (67631,5,6,151,491), (73659,7,23,211,47)]),
  (200539, [(479,6,11,107,523), (2150,5,5,199,251), (6450,6,8,751,647), (18271,4,12,251,223), (33276,4,4,211,163), (44844,2,4,491,127), (71546,1,9,131,43)]),
  (200663, [(374,5,2,419,131), (5664,2,3,487,131), (14320,2,10,227,167), (60470,4,1,1123,239)]),
  (200911, [(8788,3,3,379,163), (15555,6,10,131,307), (44231,8,4,419,127), (57758,6,2,691,179), (60673,8,1,239,739), (75059,4,12,107,271)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part816_ok : Checked (Cleared 24 31 checks part816) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part822 : List Entry := [
  (201221, [(19453,1,4,223,599), (56087,10,1,0,199), (76236,8,2,0,107)]),
  (201283, [
   [(1589,1,4,139,431), (6350,5,2,131,563), (10576,5,4,139,571), (11113,1,1,283,1063), (11413,3,6,131,379), (11424,2,2,499,191), (11901,8,9,1019,139), (13050,8,2,107,347), (13755,5,10,307,47), (17458,0,0,0,0), (17671,1,2,367,107), (17772,8,1,191,347), (17992,8,2,839,107), (17998,1,5,311,271), (24346,1,4,419,751), (31734,0,0,0,0), (33023,10,4,379,383), (33324,2,18,271,971), (34961,9,2,191,467), (35396,10,4,431,331), (42847,2,3,971,863), (48034,1,1,167,139), (48561,11,6,167,163), (50243,2,1,163,607), (51418,10,5,163,139)],
   [(52375,11,1,0,199), (55557,2,3,587,163), (58194,10,10,0,499), (58985,8,1,167,971), (59355,1,3,127,271), (67230,8,11,47,383), (72210,6,5,191,107), (74542,5,1,659,379), (75770,1,6,523,263)]].flatten),
  (201779, [
   [(758,7,4,307,1019), (862,8,5,151,263), (893,25,6,1051,239), (1088,7,1,311,131), (1141,3,1,151,307), (1308,8,3,227,239), (1557,2,10,223,307), (1793,1,12,107,463), (2007,1,8,107,151), (2176,6,4,199,239), (2390,1,1,367,467), (2408,2,2,563,643), (2781,4,14,151,43), (2915,3,1,571,107), (3010,1,2,163,443), (3183,20,3,439,107), (3354,8,11,271,151), (3777,10,7,263,647), (3836,6,1,131,163), (4558,5,6,127,191), (4572,6,7,151,131), (4683,2,8,263,67), (4697,4,2,443,191), (5201,9,3,139,151), (5436,7,1,139,211)],
   [(5891,6,2,251,227), (6328,3,1,163,131), (6550,6,2,127,139), (6750,3,4,127,139), (6956,1,4,383,239), (7437,8,5,227,263), (7441,5,1,359,199), (7568,7,1,619,431), (7593,3,12,263,907), (7729,2,1,227,263), (7851,2,5,311,619), (8601,2,1,127,211), (8946,1,1,271,839), (9105,1,5,1039,271), (9182,12,1,107,239), (9529,5,9,251,43), (9566,1,4,179,1103), (9787,9,7,787,659), (9829,4,1,167,199), (10139,1,9,107,619), (10352,3,3,151,107), (10938,12,3,811,311), (10963,4,4,991,367), (10983,17,10,163,71), (11490,11,3,811,499)],
   [(11507,6,9,167,43), (11587,9,5,1087,751), (11911,4,7,131,251), (12229,8,2,103,787), (12237,12,5,191,907), (12252,5,5,907,659), (12762,1,1,191,947), (12943,12,23,359,59), (13927,9,7,307,1051), (13934,6,1,151,139), (14018,2,5,151,139), (14075,6,11,211,151), (14276,3,2,683,223), (14281,1,5,127,167), (14302,3,7,199,139), (14447,3,3,383,431), (14765,3,2,307,199), (14805,4,9,683,479), (14844,1,18,431,139), (15288,2,3,107,263), (15405,5,3,743,419), (15586,2,16,127,43), (15611,2,7,431,331), (15620,1,3,487,151), (16425,3,2,223,163)],
   [(16732,8,3,191,167), (17514,1,2,131,487), (17626,12,12,127,659), (17874,26,3,223,359), (17901,2,3,1087,167), (18117,4,1,947,251), (18136,2,5,659,211), (18157,6,5,139,307), (18275,4,1,163,463), (19452,14,9,823,839), (19671,1,2,607,827), (19883,2,4,1019,859), (19934,13,12,43,163), (20169,1,3,619,211), (20438,3,9,659,211), (20471,3,5,199,227), (20678,1,3,311,179), (20680,3,1,191,479), (20968,7,3,163,599), (21371,1,1,739,199), (22405,5,7,467,227), (22488,17,5,383,743), (22492,1,3,131,271), (22549,7,1,631,127), (22890,3,6,647,347)],
   [(22935,12,4,163,131), (22936,1,3,839,367), (23124,3,7,479,127), (23329,15,7,47,439), (23526,3,16,139,271), (23964,10,10,487,571), (24003,12,9,1123,167), (24312,3,10,463,163), (24422,13,1,631,107), (24528,4,13,223,43), (24949,1,6,127,439), (24957,1,1,383,107), (25492,2,1,127,107), (25614,6,3,379,607), (26078,8,1,107,811), (26114,5,1,179,211), (26187,3,7,167,131), (26389,1,4,199,811), (26526,1,10,151,907), (26587,1,11,311,107), (27314,1,4,251,907), (27353,6,5,659,499), (27436,3,2,199,167), (29034,2,1,139,227), (29227,3,2,151,179)],
   [(29282,7,10,367,727), (29422,3,4,263,211), (29548,1,2,367,491), (30160,7,10,179,503), (30175,2,7,151,331), (30641,4,2,139,331), (31555,7,2,911,547), (31858,12,3,383,127), (32087,2,13,107,947), (32329,9,3,727,751), (32510,1,3,263,719), (32571,3,5,163,859), (32679,3,1,947,1087), (32712,6,10,127,43), (32981,4,13,151,251), (33558,6,4,107,263), (34160,1,13,139,43), (34459,10,2,199,439), (34873,16,4,0,263), (34929,4,18,107,43), (34984,1,8,179,199), (35044,6,1,727,367), (35304,1,5,823,431), (35515,9,1,947,487), (35561,2,1,239,191)],
   [(35660,7,2,919,199), (35695,5,1,263,983), (35731,15,7,0,971), (35760,6,1,127,547), (35869,12,1,787,463), (36158,1,5,491,167), (36801,1,3,139,983), (36901,4,3,647,359), (36908,12,10,199,227), (37296,7,2,227,251), (37343,6,5,367,131), (37770,1,6,263,1163), (37786,7,4,151,683), (38123,6,4,1171,163), (38175,9,9,739,151), (38960,9,3,47,307), (39010,1,2,859,211), (39420,7,5,359,619), (39729,8,8,307,43), (40163,6,6,499,463), (40246,2,6,383,1051), (40681,2,5,359,691), (40937,1,8,419,347), (40969,2,1,947,239), (41049,2,7,439,983)],
   [(41282,2,9,1019,271), (41723,8,3,431,307), (42194,1,3,419,571), (42543,13,1,0,1151), (42547,2,1,199,683), (42597,11,2,199,211), (42673,4,6,491,823), (42694,4,8,439,523), (42828,1,5,683,367), (42889,6,10,223,151), (42952,4,2,691,271), (43505,2,10,443,43), (44790,5,20,647,47), (45630,7,5,479,107), (45684,9,1,127,191), (45797,3,2,1091,863), (45843,4,2,107,227), (46005,1,5,151,599), (46076,4,1,1091,503), (46481,6,1,383,719), (46678,3,1,503,107), (47082,2,1,127,503), (47201,8,13,347,239), (47210,4,5,347,331), (47255,2,12,191,43)],
   [(47257,1,5,359,227), (47445,3,9,419,563), (47548,1,6,1039,107), (47813,6,1,587,383), (48115,5,9,139,59), (48332,2,10,419,491), (48933,11,22,0,727), (49162,4,5,743,479), (49169,1,2,167,487), (49208,11,12,0,419), (49498,1,3,223,211), (50095,1,5,127,991), (50315,4,2,947,167), (50573,1,3,631,1031), (50731,2,2,163,107), (50937,3,1,743,151), (51012,5,1,659,211), (51216,3,1,419,271), (51265,2,3,419,523), (51835,1,6,631,1091), (51901,6,3,163,571), (51982,8,6,659,691), (52007,4,4,151,443), (52202,3,1,691,239), (52324,2,15,311,1163)],
   [(52652,2,14,811,47), (52720,10,3,367,347), (53085,3,2,151,107), (53094,2,6,199,251), (53487,0,0,0,0), (54185,2,3,223,571), (54197,8,1,787,223), (54291,7,3,347,131), (54339,1,6,263,223), (54526,10,2,0,487), (54660,10,2,0,311), (54762,10,10,0,131), (54803,5,1,151,199), (54997,10,5,0,307), (55139,10,1,0,227), (56024,3,2,659,607), (56059,5,1,523,911), (56158,8,15,199,131), (56176,1,4,211,263), (56414,2,7,439,523), (56433,4,1,307,751), (56459,10,2,0,331), (56617,2,14,499,43), (56819,2,6,619,239), (56820,4,4,1187,859)],
   [(57535,10,2,0,491), (57576,10,13,0,443), (57635,7,2,379,967), (57905,7,8,179,883), (57934,1,4,151,691), (57967,4,3,347,107), (58080,2,9,367,223), (58131,2,6,127,491), (58183,5,9,1163,131), (59126,1,5,607,331), (59138,5,3,223,131), (59212,1,1,719,991), (59297,9,4,0,239), (59744,3,4,1031,191), (59759,1,13,887,1091), (60585,9,11,0,359), (60785,2,9,359,43), (60852,3,9,127,263), (60896,5,2,691,107), (60906,1,8,647,491), (60948,1,8,251,379), (61327,5,4,127,223), (61618,7,1,811,563), (61710,3,6,647,163), (61793,4,14,743,463)],
   [(61960,1,1,139,151), (62033,1,3,127,107), (62239,2,5,727,227), (62355,1,7,107,199), (62423,9,7,0,887), (62555,6,2,107,439), (62904,9,1,0,599), (63129,9,4,0,479), (63190,2,4,347,107), (63215,3,5,163,439), (63469,9,6,0,431), (63485,1,1,599,263), (63717,6,4,307,311), (63730,7,8,419,307), (63921,1,10,859,163), (64061,7,7,947,479), (64208,6,8,127,691), (64439,1,7,223,131), (64543,1,12,131,127), (65221,5,1,1019,127), (65322,8,1,227,431), (65337,4,6,223,439), (65439,1,5,163,443), (65618,1,7,491,131), (65623,5,9,131,191)],
   [(65678,3,6,127,191), (65736,6,2,179,607), (66082,1,9,647,179), (66191,8,4,0,271), (66248,1,4,367,127), (66442,4,6,167,191), (66607,3,3,467,191), (66928,2,3,191,479), (66983,6,4,239,199), (67166,5,3,223,167), (67555,3,10,911,383), (67693,3,1,859,263), (67788,2,5,223,647), (67852,8,10,0,67), (68071,8,4,0,311), (68142,5,1,787,127), (68370,8,13,0,59), (68873,3,1,211,163), (68888,8,3,0,599), (68920,3,12,163,239), (69144,4,2,139,179), (69561,1,25,151,43), (70018,2,1,223,587), (70328,8,23,0,179), (70908,1,3,263,431)],
   [(70929,1,7,467,239), (71018,3,10,251,167), (71353,8,9,0,191), (72226,8,11,0,199), (72326,8,3,0,379), (72756,1,1,199,239), (72856,8,2,0,131), (73414,8,9,0,163), (73444,1,3,271,223), (74019,6,10,839,131), (74036,3,2,487,211), (74122,3,4,139,127), (74337,3,4,443,227), (74521,8,2,0,139), (74668,8,1,0,239), (74682,8,4,0,151), (74690,7,2,379,131), (74926,2,1,467,107), (75142,8,4,0,199), (75153,1,4,659,223), (75260,1,22,619,571), (75521,1,1,487,359), (75842,6,4,139,167), (75911,2,2,127,139), (76110,3,6,383,659)],
   [(76146,6,2,127,211), (76311,7,12,0,107), (76350,5,8,107,139), (76427,6,4,227,263), (76914,4,1,787,523)]].flatten),
  (202151, [(18448,2,5,139,263), (20990,8,1,311,163), (23872,12,5,523,787), (24227,8,6,383,911), (29465,1,2,739,331), (37725,6,7,211,251), (46785,5,1,367,127), (54065,10,2,0,1039), (54698,10,2,0,127), (61867,1,6,223,211), (71585,2,9,283,887)]),
  (202399, [(2493,15,2,599,131), (4911,3,10,163,947), (23881,3,6,463,659), (31829,2,3,131,1051), (40506,12,3,223,191), (40657,6,1,263,431), (56524,6,6,167,1123), (59486,4,7,191,163), (65142,3,1,211,719), (66215,2,3,263,487), (66730,1,3,163,127), (76555,7,2,0,587)]),
  (202523, [(602,6,5,167,503), (5705,7,4,179,331), (5971,4,3,311,487), (7520,0,0,0,0), (17155,0,0,0,0), (17370,1,12,739,643), (24711,2,4,179,131), (25619,3,22,199,151), (27840,4,3,347,499), (29168,2,2,263,179), (31854,9,2,743,727), (37860,3,8,523,967), (39976,6,8,1087,419), (41461,1,6,163,107), (43575,12,4,0,131), (45117,2,4,179,263), (46466,11,10,587,347), (50058,8,3,571,271), (50182,6,9,239,107), (51389,2,9,599,811), (53277,10,1,0,107), (58633,9,3,0,107), (58646,2,1,359,223), (61288,0,0,0,0), (65928,8,2,0,131), (69102,8,12,0,547), (74475,3,1,107,863), (76933,7,8,0,199)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part822_ok : Checked (Cleared 24 31 checks part822) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part828 : List Entry := [
  (202771, [(5299,8,4,127,607), (12173,8,2,83,659), (25474,2,18,179,439), (28521,11,4,307,331), (57782,2,5,647,307), (66533,7,4,463,239), (69556,6,1,139,967)]),
  (202957, [(16320,2,4,191,179), (19134,3,4,211,523), (36554,10,12,971,239), (44286,6,12,359,383), (72420,4,4,251,419)]),
  (203081, [(3299,10,8,43,107), (5246,1,5,1087,211), (8937,5,4,163,307), (36158,2,1,307,223), (60431,6,6,131,107), (62322,1,2,199,1187)]),
  (203143, [(6075,12,7,43,199), (19425,6,1,191,127), (21604,3,5,151,947), (36649,2,12,239,607), (52523,3,7,283,491), (58941,3,2,139,503), (59987,5,1,379,251), (68844,3,11,467,107)]),
  (203267, [(4782,4,29,307,43), (6742,11,2,107,151), (7740,6,1,647,127), (8024,4,3,479,503), (9606,4,1,107,263), (15163,2,10,1019,163), (18431,11,4,571,179), (20270,4,6,607,811), (21605,3,3,131,467), (22246,1,1,331,827), (22274,2,1,659,139), (22761,1,3,191,139), (23940,2,3,911,467), (25897,2,8,163,251), (27902,2,7,191,163), (33383,1,11,1019,107), (37737,6,15,503,43), (44993,9,3,151,331), (46687,1,6,859,347), (48167,2,6,211,251), (53934,10,6,0,547), (56547,2,4,571,887), (61388,3,6,347,167), (64872,4,10,1091,659), (65202,6,3,307,547), (68297,2,1,223,151), (71902,1,6,487,127), (75689,7,2,0,751)]),
  (203453, [(11777,11,3,139,739), (14578,5,3,491,631), (16566,2,8,227,463), (22942,2,12,347,607), (26283,2,2,683,151), (44324,5,4,1151,107), (45580,11,2,0,191), (45856,10,5,139,227), (76410,4,5,167,271)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part828_ok : Checked (Cleared 24 31 checks part828) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part834 : List Entry := [
  (203639, [(6729,2,5,307,139), (29725,9,14,967,43), (30427,1,1,491,743), (46859,4,3,811,1123), (51603,3,9,839,59), (59726,2,3,439,139), (61227,1,10,311,739), (63190,2,2,107,199), (68855,8,11,0,463)]),
  (203701, [(7900,1,3,199,251), (15247,1,2,367,179), (30392,2,2,643,967), (39334,6,7,479,307), (40239,8,4,107,503), (48400,5,1,191,227), (65549,1,16,151,251), (72741,7,3,0,239), (74584,6,1,1171,239)]),
  (203887, [(12233,5,4,619,947), (42677,1,4,271,383), (76163,7,1,0,647)]),
  (204011, [(9234,1,8,307,191), (11782,2,2,823,239), (14216,3,1,163,883), (29311,2,6,163,191), (39812,6,6,227,1063), (43311,1,2,307,883)]),
  (204569, [(425,5,1,883,151), (15046,17,1,487,127), (43482,1,4,743,223), (43751,2,1,331,107)]),
  (204817, [(7687,2,1,419,227), (12828,4,2,199,599), (48271,7,3,131,1087), (62063,3,2,367,127)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part834_ok : Checked (Cleared 24 31 checks part834) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part840 : List Entry := [
  (205189, [(8289,6,3,751,283), (24871,9,4,683,991), (43303,1,1,439,131), (59598,4,3,1019,151), (60685,6,2,479,283), (74591,7,1,0,659)]),
  (205747, [(36120,6,4,223,151), (45727,4,2,127,419), (47499,10,2,0,983), (58994,4,4,331,191), (61089,1,13,383,79), (72985,6,7,0,179)]),
  (206243, [(8342,1,8,607,139), (23266,6,14,227,151), (62576,7,3,0,127), (70520,3,1,127,199), (76196,6,4,0,223)]),
  (206429, [(15374,2,3,131,127), (15418,6,4,571,151), (33479,5,19,151,43), (34364,1,2,151,127), (38997,1,1,439,191), (40712,5,6,127,199), (52602,2,4,719,631), (56942,8,7,0,283), (62799,7,6,0,379), (75724,6,9,0,727)]),
  (206491, [(37385,1,2,523,223), (54068,3,2,883,227), (69560,1,5,431,443), (74716,6,5,0,971)]),
  (206863, [(277,1,11,163,43), (7986,2,7,431,223), (13459,2,11,199,263), (16694,17,8,347,43), (23037,8,2,179,647), (26348,1,3,367,1031), (46784,6,1,151,1039), (49163,6,5,107,1051), (52473,2,3,107,211), (52961,1,9,191,43), (59083,5,4,139,503), (73241,6,2,0,347)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part840_ok : Checked (Cleared 24 31 checks part840) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part846 : List Entry := [
  (207049, [(2537,3,5,211,419), (4456,15,1,179,283), (7442,14,6,131,199), (10621,4,4,443,191), (18596,4,7,127,211), (28607,1,1,271,419), (30377,2,19,179,547), (53904,2,12,1171,467), (53931,8,8,0,811), (62463,7,2,0,1123)]),
  (207359, [(8282,2,7,139,491), (12793,2,1,127,479), (13538,8,8,139,131), (15485,2,3,547,359), (19804,2,6,271,1103), (37664,8,5,43,191), (41595,1,12,311,271), (54703,2,3,127,151), (55212,3,3,163,251), (58755,7,12,0,43), (64106,1,7,179,619), (64643,1,3,179,283), (65232,4,3,227,683), (67111,2,16,983,283), (70721,5,8,383,439)]),
  (207421, [(12492,8,5,787,131), (26316,4,4,487,179), (42107,6,3,367,1163), (43465,3,1,199,131), (54420,6,3,239,179), (61625,4,1,887,127), (67719,6,5,0,367), (72078,1,1,367,347)]),
  (207731, [(1773,10,7,43,199), (18394,2,6,131,127), (22868,3,5,643,239), (42441,4,6,379,139), (43257,4,8,131,211), (48203,7,1,1087,283), (54743,7,6,199,619), (67222,4,10,463,631)]),
  (207793, [(26903,1,8,139,271), (39826,1,4,479,379), (41753,3,1,359,547), (42199,2,2,151,683), (63899,1,11,887,163), (69012,6,5,0,263), (69488,5,2,151,283)]),
  (207979, [(4897,5,3,151,179), (6091,4,1,691,331), (16074,3,2,1087,439), (32919,7,22,367,43), (39805,1,9,199,43), (40835,5,7,151,743), (41392,8,1,383,547), (44164,7,15,211,47), (56996,4,1,131,139)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part846_ok : Checked (Cleared 24 31 checks part846) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part852 : List Entry := [
  (208289, [(16971,2,7,907,163), (27842,1,13,191,479), (34428,1,3,139,179), (42437,3,8,859,431), (54023,7,2,0,211), (69466,6,5,0,199), (76169,5,8,0,271)]),
  (208723, [(916,10,6,443,127), (32965,5,15,139,43), (53172,1,1,131,631), (56216,3,5,107,431)]),
  (208847, [(2878,8,2,271,379), (6031,9,8,131,647), (8177,1,5,139,907), (18294,6,12,167,283), (21372,11,7,59,883), (23490,3,4,599,491), (25551,9,5,47,571), (45010,1,3,347,107), (72240,2,12,1103,47)]),
  (209591, [(5963,2,3,487,191), (16115,11,6,199,503), (28951,3,4,379,503), (32605,1,4,163,443), (34395,11,13,0,563), (48812,3,5,571,827), (69838,1,4,179,1019), (75895,5,3,0,239)]),
  (209653, [(10148,3,9,139,331), (43215,8,2,0,127), (46145,5,1,271,139), (46802,8,2,0,643), (56353,1,10,359,163), (76339,3,1,523,619)]),
  (210149, [(340,6,7,139,127), (5744,18,1,1039,139), (5834,2,3,167,563), (50482,4,11,503,691), (53261,5,6,479,151)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part852_ok : Checked (Cleared 24 31 checks part852) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part858 : List Entry := [
  (210211, [(344,6,4,367,331), (886,7,2,163,223), (10481,6,1,199,307), (16884,11,7,107,619), (22532,3,3,107,191), (32779,3,5,263,179), (33820,4,5,571,647), (50586,1,4,523,347), (75250,5,4,0,787), (75581,4,14,139,983), (76669,1,8,827,107)]),
  (210521, [(8379,2,2,691,491), (15067,3,4,271,131), (67124,5,15,0,127), (67242,1,12,331,107), (67931,5,7,0,599), (71791,2,1,587,599), (74295,4,2,419,307)]),
  (210583, [(12116,6,5,827,683), (24931,4,2,311,131), (27047,12,5,0,127), (43327,1,3,127,571), (45426,4,2,839,163), (46313,7,15,0,863), (63053,2,5,139,419), (68190,5,2,0,239), (71398,5,1,0,223), (75050,5,15,0,431)]),
  (210893, [(19564,4,9,1087,719), (28878,2,6,379,191), (62110,1,2,887,1063)]),
  (211513, [(5062,11,4,103,523), (29909,2,4,863,983), (32310,7,7,719,227), (32583,6,8,307,271), (36066,1,8,311,59), (62232,1,5,379,139), (67876,1,1,367,1039)]),
  (211637, [(16118,9,9,151,107), (27477,11,2,0,359), (48927,7,2,0,307), (57267,1,5,271,199), (67823,1,2,127,107)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part858_ok : Checked (Cleared 24 31 checks part858) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part864 : List Entry := [
  (211699, [(25144,12,2,0,191), (30310,5,21,127,199), (42712,2,5,179,239), (45451,7,2,0,487), (64257,1,3,479,131), (67703,1,3,179,823), (76039,4,3,0,491)]),
  (211823, [(1062,2,1,139,823), (19052,8,4,223,107), (22804,5,2,331,223), (27279,4,3,107,167), (38090,1,3,587,359), (70894,1,12,1151,239)]),
  (212071, [(2491,3,6,787,599), (5617,1,2,683,239), (55237,3,3,223,307), (61489,2,3,131,359), (64235,2,5,223,107), (65471,1,2,191,163), (69224,5,2,0,499)]),
  (212567, [(16103,1,5,131,751), (16738,4,2,127,631), (17213,3,2,1187,239), (18759,4,3,239,199), (31550,4,1,107,599), (33699,1,14,587,751), (51087,3,7,743,127), (72093,2,5,467,463), (74815,4,7,0,907)]),
  (212753, [(9779,8,8,43,227), (23951,3,11,283,1031), (28294,10,4,0,223), (41645,7,8,0,191), (53157,6,3,0,863), (58976,5,2,0,523), (71488,4,2,0,107)]),
  (212939, [(8751,5,7,719,631), (27631,8,11,79,211), (35730,3,14,223,199), (60064,1,18,191,983), (72556,3,1,107,887)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part864_ok : Checked (Cleared 24 31 checks part864) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part870 : List Entry := [
  (213001, [(1799,10,3,263,383), (7348,16,12,563,43), (7877,4,6,367,919), (28247,1,9,263,151), (33187,8,8,0,643), (39216,4,3,167,107), (51947,1,1,107,487), (67292,4,2,0,239), (72004,4,2,0,139), (76316,1,7,151,127)]),
  (213373, [(6817,3,2,383,499), (13712,4,2,631,163), (22642,8,16,419,227), (44923,5,5,907,151), (61141,3,2,751,487), (62313,2,8,239,179), (62741,5,5,0,151), (64983,1,2,907,571)]),
  (213559, [(7095,2,2,263,191), (18708,1,6,179,971), (22840,2,9,947,787), (35474,8,1,0,139), (40764,2,1,491,151), (41153,1,1,127,647), (44073,0,0,0,0), (47470,6,4,0,307), (53792,1,5,179,367), (57854,2,1,263,467), (66990,4,2,0,127), (76945,2,9,191,47)]),
  (213869, [(17759,4,2,643,131), (37600,1,1,643,167), (49730,3,10,311,251), (58186,4,2,431,239), (60482,4,7,139,1163), (71416,4,11,0,151), (71590,4,14,0,563), (73649,2,1,523,863)]),
  (213931, [(2209,1,7,479,331), (3236,25,7,619,239), (3304,15,7,367,659), (6753,9,7,523,419), (7749,5,2,499,263), (8526,4,7,523,263), (9615,3,8,571,283), (14955,4,5,359,211), (20259,3,5,523,131), (24925,4,3,163,211), (25635,1,3,419,239), (27477,2,3,383,131), (34515,1,9,823,43), (35661,4,5,443,487), (37165,7,1,0,467), (40334,0,0,0,0), (41132,1,1,631,163), (45866,5,2,167,131), (47672,4,6,1163,167), (50908,3,14,191,379), (57375,3,9,1171,359), (58688,5,7,0,163), (58862,2,1,139,151), (60705,4,21,0,479), (71072,4,5,0,839), (75757,4,2,0,739), (76798,4,1,0,131)]),
  (214117, [(3783,9,8,263,1031), (54567,5,6,0,151), (58679,3,1,199,359), (61372,4,1,0,227), (65516,3,10,971,271)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part870_ok : Checked (Cleared 24 31 checks part870) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part876 : List Entry := [
  (214241, [(3849,3,15,151,83), (8689,6,1,251,467), (10175,6,7,131,239), (18889,5,2,359,179), (19199,6,12,271,191), (32785,6,2,251,643), (71111,4,11,0,43), (73227,4,1,0,839), (74963,4,1,0,139)]),
  (214303, [(3953,1,1,283,379), (8089,3,10,151,379), (35140,7,1,0,1091), (53203,1,6,487,239), (60399,4,2,0,127), (75797,1,2,307,163)]),
  (214427, [(17303,1,4,271,967), (32068,4,2,199,167), (75501,4,5,0,151)]),
  (215357, [(6533,6,1,167,599), (29476,1,4,563,467), (35895,1,4,839,191), (47991,2,2,467,131), (47998,5,3,0,283), (52424,2,4,1039,1051), (57259,2,10,163,499), (59063,4,4,0,283), (59854,3,1,107,151)]),
  (215419, [(34827,2,6,1039,107), (45023,1,3,283,167), (49021,3,3,523,223), (54045,4,1,0,331), (57190,4,2,0,367), (66038,4,4,0,643), (68799,1,6,491,179)]),
  (215729, [(4794,2,1,223,191), (10679,1,1,1031,163), (34716,1,11,131,167), (44634,3,14,163,107), (57289,4,2,0,887), (57542,4,2,0,919), (59033,4,14,0,127), (66985,3,5,0,751), (67011,2,10,223,367), (67811,3,16,0,107), (73180,3,14,0,419)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part876_ok : Checked (Cleared 24 31 checks part876) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part882 : List Entry := [
  (215791, [(8413,2,5,379,383), (21490,10,6,0,919), (43941,5,6,0,227), (56404,1,1,223,179)]),
  (215977, [(9353,11,5,139,739), (11463,8,3,1031,811), (41172,5,7,0,127), (42680,5,3,0,191), (72499,2,9,251,67)]),
  (216101, [(421,12,21,179,79), (19080,1,3,863,179), (39584,1,22,739,139)]),
  (216287, [(2867,7,6,1187,467), (5009,7,6,991,139), (12762,2,2,811,263), (40857,5,3,0,263)]),
  (216473, [(8164,1,22,179,263), (14526,2,18,311,47), (34843,1,2,1123,1171), (56653,4,8,0,631)]),
  (216721, [(27479,7,4,0,127), (44994,4,2,0,131), (60133,3,1,0,647), (63541,3,2,0,139)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part882_ok : Checked (Cleared 24 31 checks part882) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part888 : List Entry := [
  (216907, [(9394,1,1,811,131), (44180,2,12,139,379), (52447,3,1,347,139), (54450,4,1,0,107), (57460,3,2,0,151), (66432,3,6,0,307)]),
  (217031, [(43477,2,2,227,647), (58033,1,3,347,139)]),
  (217279, [
   [(3102,1,4,239,463), (3758,9,1,127,367), (7262,3,3,251,491), (9028,3,7,383,151), (17951,4,6,307,499), (18626,5,5,367,1103), (20520,6,14,719,151), (21148,8,2,0,271), (21641,8,3,0,263), (22230,2,6,739,347), (26414,2,6,311,1091), (28013,6,1,0,151), (28109,6,5,0,751), (30141,6,3,0,719), (30171,6,1,0,251), (33315,1,2,911,587), (38143,3,6,191,223), (45797,3,9,787,139), (46504,4,9,0,359), (48591,3,5,139,227), (50243,2,6,191,127), (54905,3,2,0,331), (59359,1,1,311,787), (60883,3,15,0,223), (61376,3,3,0,179)],
   [(61857,2,15,463,419), (62345,3,7,0,191), (62969,3,1,0,307), (66090,3,7,0,139), (69684,1,15,151,647), (76253,1,12,251,911)]].flatten),
  (217403, [(309,9,10,211,1091), (946,8,7,223,479), (50359,4,17,0,1151)]),
  (217589, [(6027,16,2,47,131), (10598,1,2,251,263), (18509,3,7,251,1171), (23048,1,10,223,503), (47870,4,5,0,127), (73987,3,1,0,211)]),
  (217837, [(3860,2,8,179,383), (5976,5,1,151,751), (15126,6,3,547,223), (22876,3,7,271,1151), (53558,3,7,0,191), (71744,2,9,839,131), (75075,2,15,0,443)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part888_ok : Checked (Cleared 24 31 checks part888) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part894 : List Entry := [
  (218147, [(1566,5,2,503,131), (21414,7,7,0,127), (25083,6,3,0,419), (32777,5,5,0,743), (38188,2,2,919,607), (48160,3,3,0,1063), (58609,1,1,467,311), (67002,3,4,0,127), (74053,2,10,0,67), (76155,2,1,0,199)]),
  (218209, [(8673,3,3,223,719), (30115,5,2,0,643), (34508,4,1,0,163), (48631,2,3,239,227)]),
  (218333, [(13531,2,9,967,167), (26867,1,13,107,151), (34468,4,1,0,331), (40148,2,8,443,283), (41871,2,4,367,127), (44315,1,1,271,491), (71778,1,3,239,151), (75896,2,7,0,439)]),
  (218767, [(1969,11,6,683,227), (19279,5,4,571,211), (36839,2,1,223,163), (37271,3,3,691,131), (43698,3,1,0,919), (68578,2,1,0,367), (69926,1,1,163,227), (76945,2,1,0,151)]),
  (218891, [
   [(36,1,4,367,683), (166,2,2,151,139), (495,2,4,107,883), (688,4,10,359,163), (981,5,13,271,167), (1696,5,3,107,487), (1768,11,17,103,311), (1806,14,5,47,151), (2416,2,4,127,211), (2462,13,2,191,163), (2605,1,6,367,463), (2832,1,2,131,271), (3003,5,5,131,751), (3431,3,2,127,131), (3478,6,9,151,79), (3777,3,2,179,211), (3871,2,2,983,283), (4291,1,9,571,347), (4537,17,6,907,1031), (4764,3,2,223,331), (5251,7,9,491,191), (5419,4,9,599,163), (5582,3,1,1019,127), (5596,6,3,283,383), (5759,2,8,251,359)],
   [(6217,19,1,487,127), (6272,5,4,139,947), (6350,8,2,43,443), (6453,2,15,191,491), (6700,2,1,223,199), (6925,1,13,823,43), (7087,1,3,487,151), (7162,11,4,439,443), (7318,2,2,163,467), (7484,16,10,0,311), (7532,1,1,347,163), (7690,6,19,191,251), (7855,10,6,131,907), (8089,1,2,379,139), (8299,9,4,199,643), (8347,4,1,311,163), (8558,2,12,839,1087), (8695,3,10,191,223), (9121,12,2,43,199), (9578,1,6,367,1171), (9657,1,6,107,179), (9725,3,3,439,691), (9845,1,11,151,823), (9856,7,9,431,419), (10926,4,2,131,379)],
   [(10941,1,5,107,383), (11102,3,3,139,271), (11260,2,1,271,751), (11566,4,5,523,1163), (11567,2,1,571,631), (11596,2,2,607,107), (11626,2,1,211,271), (11737,3,4,887,131), (11739,10,13,227,379), (12459,7,19,223,251), (12635,2,4,599,127), (12776,4,5,211,239), (12945,9,3,167,139), (12956,3,1,107,151), (13072,10,5,0,263), (13240,4,8,491,911), (13291,5,2,379,491), (13461,3,3,223,191), (13569,4,9,107,163), (13596,2,3,479,467), (13838,1,16,523,1171), (13908,4,1,127,179), (14692,3,1,367,1091), (14731,5,6,479,127), (14744,7,12,647,43)],
   [(14747,2,4,659,491), (15193,7,1,607,163), (15240,1,5,227,179), (15301,1,1,607,787), (15480,5,12,643,1163), (15575,5,4,199,163), (15694,1,1,227,571), (15989,7,8,839,983), (16463,8,9,0,839), (16648,6,2,751,211), (16732,5,1,571,727), (16778,4,5,643,131), (16870,8,1,0,607), (17545,2,8,199,239), (17783,2,7,127,859), (17929,3,7,727,199), (18595,7,5,0,263), (18834,2,4,467,191), (19223,7,7,0,967), (19264,6,1,263,227), (19518,7,7,0,479), (19816,4,8,167,499), (19828,4,7,691,211), (20510,6,12,0,127), (20980,4,2,523,571)],
   [(21089,3,8,587,107), (21109,6,11,0,59), (21180,6,4,0,223), (21500,3,7,359,727), (21749,5,1,1039,439), (21852,2,1,131,379), (21992,1,16,571,691), (22914,2,5,311,107), (23177,5,12,131,127), (23341,1,7,691,167), (23386,6,2,0,439), (23478,5,12,227,151), (24046,5,2,0,199), (24050,5,2,0,1171), (24078,5,3,0,439), (24105,5,4,0,167), (25032,5,3,0,283), (25184,3,9,523,991), (25330,5,8,0,59), (25964,3,1,227,503), (26192,5,1,0,647), (26273,5,1,0,419), (26441,5,11,0,1063), (26491,1,5,383,127), (26800,2,7,127,839)],
   [(26927,1,3,467,227), (27022,3,1,211,1171), (27195,2,4,151,131), (27257,1,1,383,311), (27327,1,4,167,139), (27360,5,2,0,179), (27556,5,2,0,127), (27992,4,11,1163,467), (28487,4,3,283,607), (28792,3,2,107,179), (29043,5,5,0,431), (29205,4,9,811,751), (29275,1,7,139,163), (29867,3,1,139,1087), (29966,4,1,0,127), (30209,4,8,0,379), (30315,4,1,0,1031), (30789,3,1,383,107), (30806,2,3,1123,811), (30908,4,6,0,1123), (31285,3,15,283,107), (31482,4,5,0,263), (31564,2,13,1063,43), (31691,4,2,0,599), (31777,1,4,139,1039)],
   [(31816,4,10,0,823), (32003,1,1,167,563), (32034,2,7,1039,379), (32035,3,7,251,107), (32096,4,2,0,503), (32201,2,1,131,887), (32377,2,1,467,1031), (32413,4,4,0,443), (32980,3,5,1051,631), (33157,3,21,167,263), (33370,4,1,0,827), (33443,4,3,0,659), (33508,4,6,0,139), (33608,2,8,347,107), (33844,4,4,0,127), (33975,4,1,0,887), (34575,2,8,223,127), (34950,2,3,563,131), (35037,4,6,0,139), (35475,4,3,0,151), (35482,4,4,0,331), (36170,2,8,463,919), (36541,4,4,0,379), (36617,4,11,0,631), (36901,2,1,179,607)],
   [(36993,4,5,0,1031), (37058,4,4,0,367), (37109,4,2,0,311), (37160,4,3,0,223), (37238,4,12,0,211), (37587,4,2,0,839), (37592,4,3,0,607), (37749,4,4,0,479), (38020,4,14,0,43), (38229,3,10,127,179), (38231,4,3,0,1151), (38248,4,5,0,971), (38519,4,10,0,131), (38868,1,5,107,179), (39259,2,7,331,311), (39396,4,2,0,151), (39883,3,4,0,199), (40291,3,7,0,643), (40659,3,5,0,163), (40732,2,3,587,239), (40745,3,3,0,139), (40806,1,9,359,179), (41198,3,1,0,139), (41663,3,2,0,107), (41669,3,12,0,211)],
   [(41796,3,5,0,739), (42018,3,5,0,463), (42051,3,1,0,751), (42068,1,8,631,127), (42149,1,1,947,919), (42392,3,4,0,107), (42529,3,4,0,1051), (42607,3,4,0,127), (42608,1,3,367,211), (42647,3,5,0,311), (43034,3,2,0,607), (43133,3,8,0,1063), (43190,3,11,0,43), (43492,3,8,0,487), (43638,2,15,419,463), (44003,3,3,0,971), (44122,1,7,151,283), (44350,3,6,0,139), (44548,3,14,0,163), (44849,3,5,0,107), (45184,2,3,691,379), (45906,3,1,0,347), (46010,3,14,0,67), (46181,1,6,223,619), (46223,1,1,1087,907)],
   [(46234,1,8,127,107), (47137,3,12,0,163), (47177,3,8,0,823), (47261,3,6,0,431), (47663,3,1,0,919), (47676,1,1,827,587), (47812,3,3,0,751), (47921,2,15,131,191), (48063,3,4,0,107), (48075,1,8,823,1103), (48085,3,4,0,347), (48164,1,5,251,223), (48209,3,8,0,827), (48380,3,3,0,239), (48400,3,4,0,227), (48457,1,2,139,251), (48606,3,5,0,211), (48769,3,5,0,947), (48796,3,1,0,631), (48853,3,6,0,263), (48891,3,8,0,71), (49019,3,2,0,127), (49418,1,14,199,151), (49544,3,1,0,863), (49654,3,2,0,127)],
   [(49947,3,4,0,223), (50055,3,5,0,251), (50740,3,7,0,883), (50743,3,3,0,1187), (51509,3,5,0,223), (51643,3,9,0,283), (51812,3,2,0,659), (51910,2,5,271,631), (52009,3,6,0,263), (52048,1,10,311,47), (52646,3,3,0,643), (52926,3,6,0,547), (53182,1,3,151,167), (53295,2,6,283,431), (53417,3,15,0,67), (53750,1,3,443,991), (53926,3,9,0,271), (54140,3,7,0,151), (54481,3,1,0,151), (54531,3,3,0,659), (54661,3,10,0,59), (54979,2,12,151,139), (55011,3,2,0,691), (55095,3,11,0,71), (55293,3,1,0,907)],
   [(55333,3,7,0,223), (55495,3,6,0,311), (55646,1,8,227,211), (55806,3,6,0,163), (55895,3,4,0,827), (55964,3,4,0,787), (56758,3,1,0,163), (56887,3,2,0,523), (56911,3,15,0,163), (57728,2,2,607,1063), (57878,2,1,1051,139), (57998,3,14,0,431), (58128,1,6,107,239), (58180,1,1,443,827), (58349,3,6,0,1019), (58713,3,2,0,131), (58921,3,1,0,907), (58964,3,4,0,211), (59032,3,7,0,131), (59387,3,3,0,919), (59776,2,9,0,139), (59852,2,3,0,239), (60095,2,5,0,251), (60381,2,1,0,439), (60526,2,9,0,479)],
   [(60537,2,2,0,367), (61150,2,1,0,359), (61309,2,4,0,571), (61352,2,2,0,191), (61423,2,1,0,479), (61511,2,6,0,163), (61654,1,4,211,523), (61959,1,2,1163,547), (61972,2,4,0,199), (62101,2,3,0,127), (62222,2,11,0,179), (62271,2,3,0,439), (62990,2,3,0,127), (63121,1,3,719,107), (63212,2,5,0,179), (63305,2,2,0,1087), (63424,2,1,0,107), (63591,1,2,227,683), (63787,2,1,0,1091), (63978,2,1,0,131), (63989,2,6,0,443), (64177,1,6,311,251), (64202,2,8,0,1039), (64372,1,16,863,503), (64463,1,6,239,107)],
   [(64629,2,2,0,947), (65247,2,2,0,227), (65322,2,9,0,367), (65444,2,5,0,739), (65952,2,2,0,107), (66005,0,0,0,0), (66048,2,3,0,367), (66281,2,3,0,863), (66646,2,4,0,827), (66787,2,3,0,163), (66988,1,2,487,743), (67473,1,4,683,827), (67625,2,4,0,263), (67929,2,3,0,1087), (67944,2,5,0,151), (68020,2,5,0,127), (68026,2,4,0,167), (68146,2,6,0,211), (68163,2,4,0,719), (68222,2,1,0,151), (68381,2,5,0,907), (68620,2,1,0,311), (68628,2,13,0,607), (68757,2,2,0,347), (68979,2,8,0,347)],
   [(69251,1,7,191,719), (69402,2,5,0,839), (69872,2,7,0,491), (70041,2,10,0,43), (70043,1,2,179,251), (70200,2,2,0,151), (70387,2,3,0,223), (70692,2,7,0,379), (71000,1,16,151,43), (71205,2,5,0,443), (71389,2,4,0,107), (71736,2,7,0,127), (71885,2,13,0,179), (71902,2,3,0,743), (72417,1,8,167,163), (72453,1,5,947,131), (72723,2,1,0,239), (73534,2,5,0,331), (73753,1,4,167,139), (73986,2,6,0,107), (74055,2,2,0,283), (74193,1,3,359,1171), (74344,2,1,0,751), (74583,2,11,0,163), (74691,1,8,199,271)],
   [(74777,2,1,0,887), (74813,2,1,0,283), (75247,2,1,0,907), (75336,2,1,0,191), (75637,2,1,0,131), (75876,2,2,0,463), (75988,1,10,359,191), (76119,2,7,0,107), (76230,2,9,0,811), (76276,1,7,251,967), (76841,1,6,127,523)]].flatten),
  (219139, [(24493,1,10,127,571), (33894,1,1,431,227), (38458,3,4,0,271)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part894_ok : Checked (Cleared 24 31 checks part894) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part900 : List Entry := [
  (219449, [(5656,9,6,311,863), (10173,10,1,439,107), (10922,3,1,167,107), (14473,7,10,199,139), (30872,3,1,347,151), (37365,3,1,0,151), (37746,3,1,0,307), (40033,1,1,127,211), (40387,1,2,523,199), (54772,2,2,0,883), (56793,2,4,0,151), (69177,2,6,0,503)]),
  (220007, [
   [(5490,4,2,1031,331), (6917,8,4,347,223), (10001,1,1,127,1031), (11800,8,6,0,179), (18644,1,3,467,227), (22018,5,2,0,163), (24496,4,5,0,1039), (25635,4,3,0,167), (27179,4,6,0,131), (31700,3,10,0,739), (32838,3,5,0,491), (32892,3,10,0,131), (33950,1,5,131,523), (34871,3,12,0,619), (38168,3,1,0,163), (43581,1,5,179,439), (51356,1,3,487,107), (52940,2,1,0,887), (53918,2,20,0,1039), (55588,2,5,0,251), (57987,2,4,0,491), (58061,2,11,0,107), (63683,2,6,0,163), (64138,2,5,0,223), (66168,2,2,0,499)],
   [(66492,2,4,0,263), (67054,1,3,271,223), (69379,2,10,0,283), (73481,2,2,0,887), (75018,1,8,479,139), (75727,2,3,0,619)]].flatten),
  (220193, [(3643,3,3,307,1091), (18523,4,2,367,1019), (31874,2,3,151,167), (35952,3,1,0,887), (63114,2,6,0,383), (67700,2,11,0,83), (70752,2,1,0,383), (71824,2,5,0,139)]),
  (220379, [(11352,1,3,523,967), (28423,3,1,0,179), (35952,3,7,0,419), (37005,3,4,0,139), (46474,2,6,0,179), (46527,1,1,643,683), (47570,2,5,0,167), (75504,2,3,0,479)]),
  (220751, [(43129,1,2,223,151), (46801,2,7,0,307), (54425,2,4,0,179), (64476,2,1,0,179), (76798,1,4,0,131)]),
  (220937, [(3612,3,3,199,787), (14484,2,7,991,223), (19901,4,1,0,587), (31375,3,11,0,47), (32121,3,6,0,263), (33655,2,12,179,251), (38964,2,2,0,911), (53893,2,2,0,383), (62385,2,5,0,239), (74984,1,5,0,191)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part900_ok : Checked (Cleared 24 31 checks part900) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part906 : List Entry := [
  (220999, [(8075,8,7,107,727), (18829,4,12,0,43), (27997,3,8,0,563), (28190,3,1,0,683), (40816,2,9,0,311), (45000,2,2,0,127), (50644,2,4,0,971), (59304,2,5,0,967), (63257,2,2,0,367), (70561,1,5,0,431)]),
  (221681, [(2081,15,1,383,307), (9091,1,5,211,823), (20876,1,3,139,463), (21289,3,8,0,811), (28050,2,2,0,263), (33278,2,3,0,863), (37524,2,7,0,179), (52336,1,2,0,107), (58706,1,11,0,251), (69656,1,3,0,179)]),
  (221743, [
   [(387,4,12,331,107), (688,10,1,191,151), (731,4,5,271,139), (846,11,8,1171,739), (911,2,8,239,223), (1392,5,3,251,587), (1452,1,5,127,239), (1990,1,3,107,839), (3055,16,4,0,191), (3369,11,5,131,151), (3397,8,6,227,271), (3398,7,9,683,499), (3670,2,2,107,307), (3741,3,4,1123,211), (3819,13,4,0,191), (4047,1,1,131,359), (4166,12,1,0,223), (4277,3,11,167,491), (4282,2,14,127,271), (4477,1,5,283,367), (4751,4,1,227,107), (4931,5,10,911,151), (5320,5,9,107,211), (5346,1,2,499,191), (5354,9,1,0,823)],
   [(5400,4,2,1151,1163), (5482,1,4,1163,571), (5546,2,7,443,139), (5639,3,2,139,107), (5762,2,1,643,619), (6220,0,0,0,0), (6306,8,10,0,179), (6336,3,3,251,347), (6608,1,5,367,199), (6644,8,11,0,179), (6751,3,1,139,563), (6829,7,8,0,211), (6909,1,7,139,199), (6928,3,6,383,439), (7345,7,12,0,227), (7382,2,6,307,131), (7627,7,4,0,1171), (7654,1,15,167,239), (7953,5,1,223,379), (7990,4,3,223,163), (8657,3,2,547,283), (8737,4,7,151,127), (8747,6,5,0,191), (8945,1,1,107,347), (9273,1,13,1103,883)],
   [(9294,1,3,383,163), (9295,2,1,523,151), (9570,4,2,499,131), (9630,5,3,0,211), (9712,5,10,0,283), (9862,5,5,0,151), (10007,5,7,0,127), (10191,5,2,0,271), (10310,4,1,263,191), (10499,1,5,587,163), (10635,5,17,0,307), (10660,1,6,167,263), (10768,5,5,0,151), (10961,2,10,911,47), (11080,1,3,307,607), (11740,1,2,227,727), (11883,4,1,0,127), (12384,4,7,0,179), (12427,4,1,0,479), (12511,2,8,167,107), (12561,4,3,0,151), (12660,4,7,0,191), (13406,4,1,0,419), (13573,4,2,0,139), (13717,4,2,0,523)],
   [(14194,4,3,0,919), (14395,3,2,107,863), (14724,3,1,199,167), (14824,1,2,163,139), (14899,3,7,911,223), (14903,4,3,0,383), (15287,4,21,0,59), (15505,1,12,419,359), (16092,2,8,439,151), (16497,3,13,0,131), (16591,3,12,0,167), (16668,1,2,643,823), (16697,2,7,1163,739), (16732,3,17,0,163), (16943,1,5,163,907), (17038,3,1,0,1051), (17280,3,2,0,911), (17286,2,6,383,487), (17372,2,5,607,683), (17470,3,2,0,223), (18274,3,7,0,743), (18462,3,3,0,191), (18570,1,2,359,811), (18576,3,5,0,167), (18746,3,7,0,643)],
   [(19237,1,3,1031,163), (19583,3,12,0,859), (19827,2,1,107,631), (20108,3,1,0,599), (20253,1,2,139,179), (20311,3,9,0,107), (20321,3,12,0,263), (20450,3,1,0,131), (20497,1,11,907,239), (20797,3,4,0,199), (20808,3,3,0,107), (20891,1,1,179,139), (21009,3,4,0,191), (21287,1,2,199,431), (21373,3,12,0,263), (21424,3,4,0,967), (21751,3,1,0,1063), (22102,3,4,0,347), (22316,1,5,383,479), (22574,3,11,0,1171), (22741,3,9,0,127), (23096,3,2,0,211), (23152,3,13,0,139), (23277,1,1,199,331), (23341,3,1,0,683)],
   [(23528,3,1,0,607), (23869,2,16,0,599), (23951,1,10,1051,191), (24045,2,4,0,727), (24299,2,8,0,991), (24637,2,2,0,191), (24985,2,17,0,43), (25027,2,9,0,127), (25227,2,2,0,383), (25487,2,3,0,283), (25887,2,2,0,251), (26085,2,8,0,139), (26149,2,3,0,379), (26275,2,12,0,359), (26762,2,29,0,43), (26773,2,4,0,263), (26966,2,4,0,199), (27053,2,6,0,499), (27105,2,1,0,947), (27448,2,2,0,463), (27542,1,1,251,107), (27800,2,3,0,251), (27864,1,3,163,131), (28426,2,5,0,1187), (28708,2,1,0,563)],
   [(28874,2,4,0,107), (29041,2,12,0,563), (29111,1,3,439,139), (29252,2,10,0,43), (29418,1,1,191,347), (29751,1,1,419,131), (29957,2,1,0,503), (29967,2,9,0,631), (30401,1,4,211,167), (30438,2,3,0,107), (30745,2,13,0,163), (31003,2,4,0,1091), (31175,1,9,571,191), (31222,1,1,463,271), (31466,2,1,0,503), (31471,2,1,0,439), (31545,2,2,0,163), (31884,2,8,0,739), (31906,2,9,0,211), (32096,1,1,563,151), (32202,2,17,0,179), (32420,1,5,431,911), (32524,2,6,0,127), (32824,1,8,263,43), (32917,1,3,163,127)],
   [(33122,2,9,0,631), (33338,2,2,0,163), (33394,1,8,1163,587), (33518,2,1,0,419), (33676,2,7,0,379), (33733,2,4,0,991), (33783,2,2,0,547), (33882,2,6,0,359), (33905,2,7,0,167), (34164,2,4,0,751), (34279,2,2,0,211), (34433,2,1,0,199), (34443,2,3,0,347), (34468,2,4,0,283), (34846,2,15,0,467), (35100,2,5,0,863), (35145,2,5,0,859), (35518,2,1,0,811), (35751,1,2,223,827), (35798,2,12,0,743), (36083,2,3,0,251), (36113,2,2,0,1087), (36937,1,13,227,499), (37036,2,6,0,719), (37160,2,6,0,151)],
   [(37239,2,7,0,907), (37299,2,6,0,239), (37557,2,2,0,1019), (37953,2,2,0,107), (38265,1,7,823,683), (38399,2,9,0,83), (38774,2,9,0,467), (38784,2,3,0,107), (39073,2,16,0,43), (39210,2,11,0,1031), (39310,2,1,0,607), (40133,2,2,0,263), (40326,2,4,0,331), (40420,2,8,0,271), (40725,2,9,0,191), (40736,2,2,0,367), (40979,2,9,0,211), (41071,2,5,0,307), (41257,1,6,239,691), (41290,1,2,151,883), (41642,1,13,191,127), (41689,2,6,0,379), (41954,2,15,0,107), (42283,2,1,0,619), (42431,2,5,0,139)],
   [(43086,2,9,0,131), (43162,2,1,0,191), (43221,2,5,0,179), (43381,1,7,383,467), (43399,1,9,107,191), (43592,2,1,0,107), (43676,2,1,0,647), (44251,1,8,127,59), (44935,2,2,0,839), (45091,2,8,0,163), (45158,2,1,0,1151), (45351,2,3,0,887), (45496,2,3,0,479), (46114,2,7,0,131), (46280,1,8,487,479), (46350,2,1,0,467), (46526,2,9,0,107), (46751,2,8,0,107), (47038,2,7,0,643), (47144,1,7,107,683), (47282,1,2,0,179), (47456,1,1,0,167), (47785,1,6,0,251), (47902,1,5,0,191), (48144,1,3,0,863)],
   [(48324,1,3,0,419), (48387,1,10,0,43), (48466,1,5,0,223), (49260,1,2,0,211), (49339,1,21,0,43), (49644,1,2,0,1039), (49884,1,7,0,211), (49907,1,1,0,571), (50138,1,5,0,263), (50156,1,3,0,367), (50303,1,11,0,383), (50885,1,9,0,419), (50976,1,8,0,467), (51300,1,5,0,467), (51684,1,2,0,151), (52241,1,6,0,107), (52280,1,17,0,487), (52288,1,2,0,151), (52714,1,2,0,191), (53144,1,4,0,523), (53152,1,7,0,191), (53282,1,4,0,139), (53662,1,16,0,127), (53715,1,1,0,271), (54008,1,3,0,839)],
   [(54010,1,7,0,463), (54080,1,10,0,859), (54407,1,5,0,151), (54483,1,9,0,131), (54605,1,3,0,499), (54610,1,5,0,563), (54954,1,3,0,1151), (55347,1,8,0,619), (55484,1,2,0,383), (55526,1,10,0,607), (55728,1,9,0,107), (55873,1,7,0,503), (55937,1,2,0,971), (56424,1,1,0,911), (56588,1,8,0,103), (56690,1,7,0,239), (56936,1,11,0,599), (57143,1,6,0,211), (57333,1,1,0,743), (57839,1,10,0,367), (58100,1,7,0,907), (58908,1,3,0,479), (59074,1,13,0,179), (59280,1,4,0,683), (59516,1,9,0,947)],
   [(59732,1,14,0,107), (59803,1,3,0,911), (59859,1,7,0,1163), (59860,1,1,0,523), (60096,1,8,0,367), (60141,1,14,0,43), (60155,1,11,0,283), (60382,1,2,0,1187), (60620,1,9,0,271), (60672,1,6,0,1091), (60677,1,6,0,367), (60754,1,2,0,419), (60883,1,3,0,431), (61049,1,3,0,463), (61570,1,7,0,1171), (61660,1,4,0,347), (61871,1,2,0,683), (62024,1,6,0,139), (62104,1,1,0,631), (62291,1,6,0,419), (62313,1,1,0,139), (62458,1,5,0,379), (63082,1,8,0,907), (63086,1,1,0,647), (63468,1,10,0,83)],
   [(63622,1,3,0,179), (63638,1,1,0,683), (63720,1,11,0,643), (63744,1,4,0,383), (63862,1,8,0,47), (63979,1,6,0,163), (64099,1,7,0,239), (64113,1,4,0,631), (64912,1,3,0,211), (65009,1,5,0,811), (65464,1,3,0,223), (65593,1,5,0,163), (65912,1,11,0,191), (66488,1,11,0,67), (66966,1,4,0,107), (67598,1,3,0,419), (67633,1,3,0,307), (67645,1,2,0,223), (67752,1,8,0,487), (68033,1,4,0,179), (68051,1,10,0,1151), (68133,1,5,0,239), (68466,1,5,0,271), (68683,1,1,0,239), (68704,1,15,0,107)],
   [(68848,1,12,0,719), (69097,1,5,0,1091), (69104,1,8,0,607), (69961,1,2,0,131), (70213,1,7,0,547), (70375,1,1,0,139), (70492,1,1,0,131), (71129,1,8,0,127), (71308,1,10,0,607), (71322,1,11,0,487), (71379,1,6,0,251), (71402,1,2,0,131), (71639,1,7,0,787), (71708,1,2,0,439), (72000,1,8,0,727), (72040,1,3,0,199), (72201,1,3,0,139), (72246,1,16,0,59), (73057,1,8,0,191), (73290,1,8,0,163), (73449,1,5,0,379), (73916,1,4,0,191), (74110,1,4,0,1187), (74429,1,2,0,199), (74675,1,3,0,431)],
   [(74777,1,4,0,107), (75230,1,4,0,379), (75494,1,1,0,307), (75529,1,14,0,59), (75858,1,4,0,223), (75887,1,4,0,347), (75959,1,5,0,743), (76196,1,15,0,191), (76366,1,2,0,107), (76681,1,1,0,167), (76798,1,11,0,151)]].flatten),
  (221929, [(3066,1,3,223,199), (53915,1,2,0,563), (59205,1,5,0,1031), (62510,1,1,0,1063)]),
  (222239, [(2107,13,11,163,103), (3143,1,12,643,239), (8083,3,1,947,223), (9141,4,7,0,631), (9776,4,2,0,239), (25011,2,2,0,647), (26154,2,1,0,131), (28100,2,1,0,283), (30090,2,6,0,1087), (42121,1,10,0,499), (60369,1,2,0,971), (63511,1,2,0,151), (66887,1,14,0,347)]),
  (222487, [(5348,6,2,0,179), (24981,2,1,0,467), (72275,1,5,0,379)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part906_ok : Checked (Cleared 24 31 checks part906) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
noncomputable def part912 : List Entry := [
  (222611, [
   [(265,4,2,823,311), (683,5,9,239,47), (1745,15,8,0,971), (5898,3,4,863,239), (6506,1,6,127,251), (6906,1,1,139,307), (7141,1,14,127,383), (8164,4,7,0,439), (9125,3,5,0,311), (10153,3,1,0,379), (11022,0,0,0,0), (12435,1,6,307,983), (13446,2,1,0,107), (16168,0,0,0,0), (20463,2,13,0,659), (22247,2,4,0,107), (22968,2,2,0,311), (25127,2,2,0,107), (27374,1,2,0,107), (27950,0,0,0,0), (29174,1,8,0,47), (31479,1,1,0,239), (33394,1,3,0,163), (35545,1,4,0,631), (44171,1,4,0,131)],
   [(49426,1,4,0,311), (50813,1,3,0,107), (55679,1,4,0,347), (56342,1,1,0,191), (56682,1,7,0,179), (57300,1,12,0,47), (57926,1,4,0,131), (58022,1,1,0,151), (58585,1,1,0,227), (69145,1,3,0,1039), (70578,1,7,0,739), (71151,1,4,0,331), (73233,1,4,0,271), (73618,1,10,0,227), (74818,1,8,0,563), (76344,1,7,0,467)]].flatten),
  (222797, [(15204,2,1,0,227), (18754,2,1,0,179), (28492,1,8,0,107), (30016,1,3,0,311), (34287,1,6,0,887), (59563,1,5,0,179)]),
  (222983, [(8448,1,2,863,167), (8715,2,4,0,359), (15982,1,13,0,439), (18905,1,14,0,311), (23917,1,20,0,43), (25097,1,1,0,839), (30960,1,7,0,523), (35777,1,8,0,43), (62839,1,9,0,131)]),
  (223417, [(17307,1,2,0,127), (26754,1,1,0,179), (31511,1,1,0,151), (33417,1,6,0,823), (42796,1,2,0,587), (51465,1,7,0,443), (54836,1,6,0,263), (66429,1,7,0,359)]),
  (223541, [(1303,1,2,727,499), (14023,1,1,0,131), (23910,1,4,0,383), (36883,1,11,0,131), (63163,1,7,0,1031), (73215,1,1,0,487)]),
  (223603, [(47595,1,2,0,1019)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part912_ok : Checked (Cleared 24 31 checks part912) := ⟨by decide +kernel⟩

noncomputable def cert : List Entry := [part0, part6, part12, part18, part24, part30, part36, part42, part48, part54, part60, part66, part72, part78, part84, part90, part96, part102, part108, part114, part120, part126, part132, part138, part144, part150, part156, part162, part168, part174, part180, part186, part192, part198, part204, part210, part216, part222, part228, part234, part240, part246, part252, part258, part264, part270, part276, part282, part288, part294, part300, part306, part312, part318, part324, part330, part336, part342, part348, part354, part360, part366, part372, part378, part384, part390, part396, part402, part408, part414, part420, part426, part432, part438, part444, part450, part456, part462, part468, part474, part480, part486, part492, part498, part504, part510, part516, part522, part528, part534, part540, part546, part552, part558, part564, part570, part576, part582, part588, part594, part600, part606, part612, part618, part624, part630, part636, part642, part648, part654, part660, part666, part672, part678, part684, part690, part696, part702, part708, part714, part720, part726, part732, part738, part744, part750, part756, part762, part768, part774, part780, part786, part792, part798, part804, part810, part816, part822, part828, part834, part840, part846, part852, part858, part864, part870, part876, part882, part888, part894, part900, part906, part912].flatten

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem covered : covers 7213 31 bad cert := by unfold covers; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem cert_ok : Cleared 24 31 checks cert := by
  unfold Cleared
  simp only [cert,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,Bool.and_eq_true]
  exact ⟨part0_ok.proof, part6_ok.proof, part12_ok.proof, part18_ok.proof, part24_ok.proof, part30_ok.proof, part36_ok.proof, part42_ok.proof, part48_ok.proof, part54_ok.proof, part60_ok.proof, part66_ok.proof, part72_ok.proof, part78_ok.proof, part84_ok.proof, part90_ok.proof, part96_ok.proof, part102_ok.proof, part108_ok.proof, part114_ok.proof, part120_ok.proof, part126_ok.proof, part132_ok.proof, part138_ok.proof, part144_ok.proof, part150_ok.proof, part156_ok.proof, part162_ok.proof, part168_ok.proof, part174_ok.proof, part180_ok.proof, part186_ok.proof, part192_ok.proof, part198_ok.proof, part204_ok.proof, part210_ok.proof, part216_ok.proof, part222_ok.proof, part228_ok.proof, part234_ok.proof, part240_ok.proof, part246_ok.proof, part252_ok.proof, part258_ok.proof, part264_ok.proof, part270_ok.proof, part276_ok.proof, part282_ok.proof, part288_ok.proof, part294_ok.proof, part300_ok.proof, part306_ok.proof, part312_ok.proof, part318_ok.proof, part324_ok.proof, part330_ok.proof, part336_ok.proof, part342_ok.proof, part348_ok.proof, part354_ok.proof, part360_ok.proof, part366_ok.proof, part372_ok.proof, part378_ok.proof, part384_ok.proof, part390_ok.proof, part396_ok.proof, part402_ok.proof, part408_ok.proof, part414_ok.proof, part420_ok.proof, part426_ok.proof, part432_ok.proof, part438_ok.proof, part444_ok.proof, part450_ok.proof, part456_ok.proof, part462_ok.proof, part468_ok.proof, part474_ok.proof, part480_ok.proof, part486_ok.proof, part492_ok.proof, part498_ok.proof, part504_ok.proof, part510_ok.proof, part516_ok.proof, part522_ok.proof, part528_ok.proof, part534_ok.proof, part540_ok.proof, part546_ok.proof, part552_ok.proof, part558_ok.proof, part564_ok.proof, part570_ok.proof, part576_ok.proof, part582_ok.proof, part588_ok.proof, part594_ok.proof, part600_ok.proof, part606_ok.proof, part612_ok.proof, part618_ok.proof, part624_ok.proof, part630_ok.proof, part636_ok.proof, part642_ok.proof, part648_ok.proof, part654_ok.proof, part660_ok.proof, part666_ok.proof, part672_ok.proof, part678_ok.proof, part684_ok.proof, part690_ok.proof, part696_ok.proof, part702_ok.proof, part708_ok.proof, part714_ok.proof, part720_ok.proof, part726_ok.proof, part732_ok.proof, part738_ok.proof, part744_ok.proof, part750_ok.proof, part756_ok.proof, part762_ok.proof, part768_ok.proof, part774_ok.proof, part780_ok.proof, part786_ok.proof, part792_ok.proof, part798_ok.proof, part804_ok.proof, part810_ok.proof, part816_ok.proof, part822_ok.proof, part828_ok.proof, part834_ok.proof, part840_ok.proof, part846_ok.proof, part852_ok.proof, part858_ok.proof, part864_ok.proof, part870_ok.proof, part876_ok.proof, part882_ok.proof, part888_ok.proof, part894_ok.proof, part900_ok.proof, part906_ok.proof, part912_ok.proof,trivial⟩

theorem classify {t q j : ℕ} (ht : 1 ≤ t) (ht' : t ≤ 223606)
    (fac : ∀ p : ℕ, p.Prime → p ∣ t → p%4 = 3 ∧ 19 < p)
    (h : Peak t q j) (hf : 31 ∣ t) : Allowed t q j j := by
  have ⟨hl,hu⟩ := range31 h hf
  exact certified (n := 24) (lim := 7213) ht ht' fac h hf hl (by omega) (by decide)
    bad bad_ok checks check_valid cert covered cert_ok

end SquareWindow.F31

theorem OMA.solution : OMA.R_oeis_a398604_R1_H2_R1_H2_R1.H2 := by
  intro t q j ht hm hq hq' hj cp fac low high nq nr hf h23 h31 hs
  simp only [pow_two] at low high h23 h31 hs
  have h : SquareWindow.Peak t q j := ⟨hq,hq',hj,cp,low,high,nq,nr,h23,h31,hs⟩
  rcases hf with h' | h'
  · exact SquareWindow.F23.classify ht hm fac h h'
  · exact SquareWindow.F31.classify ht hm fac h h'
