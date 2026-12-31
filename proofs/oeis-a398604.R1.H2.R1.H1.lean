import OMAReductions.R_oeis_a398604_R1_H2_R1

-- Credit: @Aranduil
-- Source: https://oeis.org/A398604
-- Examples: https://oeis.org/A093365 and https://oeis.org/A093366
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/229041
-- We use @sunidhiashtekar's marked_window from this reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3c6f63d4c02f75ee90340a1181dd76345bdf61d4/reductions/oeis-a398604.R1.lean
-- The one-hit observation appears in @i-qedaudit's original reduction.

/-!
A finite obstruction for arithmetic progressions of two-square norms which pass through an
axis square. The proof uses a bit for each pair consisting of a candidate step multiplier
and the index of the marked square. For an inert prime p, any nonconstant progression modulo
p can hit zero in at most one place, and the same place must hit zero modulo p².
That gives small, periodic masks. Every remaining pair has a direct elementary obstruction.

The question motivating the bounds is Hugo Pfoertner's OEIS A398604, with endpoint data from
A093365 (December 2026 corrections). The one-hit window is the observation of @i-qedaudit
in the first reduction there. @wzwzwz9394 described using inert-prime residues of step
multipliers in the project notes. The bit-mask implementation and verification are independent.
-/

namespace AxisSquare

def Norm (x : ℕ) : Prop := ∃ a b : ℕ, x = a^2 + b^2
def Positive (x : ℕ) : Prop := ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ x = a^2 + b^2
def Run (n L d : ℕ) : Prop := ∀ i < n, i*d ≤ L ∧ Norm (L - i*d)

theorem inert {x p : ℕ} (hp : p.Prime) (hm : p%4 = 3)
    (hx : Norm x) (hd : p ∣ x) : p*p ∣ x := by
  by_cases hz : x = 0
  · simp [hz]
  have h := Nat.eq_sq_add_sq_iff.mp hx p (Nat.mem_primeFactors.mpr ⟨hp,hd,hz⟩) hm
  rw [← Nat.factorization_def x hp] at h
  obtain ⟨k,hk⟩ := h
  have ht := (hp.dvd_iff_one_le_factorization hz).mp hd
  rw [← pow_two, hp.pow_dvd_iff_le_factorization hz]
  omega

/-- The least nonnegative index with residue zero, even if it is beyond the progression. -/
theorem window {n L d p : ℕ} (hp : p.Prime) (hm : p%4 = 3)
    (hd : ¬ p ∣ d) (r : Run n L d) :
    ∃ i < p, n ≤ p+i ∧
      (if i < n then L ≡ i*d [MOD p*p] else L ≡ i*d [MOD p]) := by
  let : Fact p.Prime := ⟨hp⟩
  have hu : (d : ZMod p) ≠ 0 := by simpa [ZMod.natCast_eq_zero_iff]
  let i := ((L : ZMod p) / d).val
  have hi : i < p := ZMod.val_lt _
  have modp : L ≡ i*d [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, show (i : ZMod p) = (L : ZMod p)/d from
      ZMod.natCast_zmod_val _]
    field_simp
  by_cases h : i < n
  · obtain ⟨bound,rep⟩ := r i h
    have d1 := (Nat.modEq_iff_dvd' bound).mp modp.symm
    have d2 := inert hp hm rep d1
    refine ⟨i,hi,?_,by rw [if_pos h]; exact ((Nat.modEq_iff_dvd' bound).mpr d2).symm⟩
    by_contra! h'
    obtain ⟨bx,rx⟩ := r (p+i) h'
    have hsplit : L - i*d = (L-(p+i)*d) + p*d := by
      rw [add_mul] at bx ⊢
      omega
    rw [hsplit] at d1 d2
    have d3 := inert hp hm rx ((Nat.dvd_add_iff_left (dvd_mul_right p d)).mpr d1)
    exact hd ((Nat.mul_dvd_mul_iff_left hp.pos).mp ((Nat.dvd_add_iff_right d3).mpr d2))
  · exact ⟨i,hi,by omega,by simpa [h]⟩

theorem forced {n L d p : ℕ} (hp : p.Prime) (hm : p%4 = 3)
    (hn : 2*p ≤ n) (r : Run n L d) : p ∣ d := by
  by_contra hd
  obtain ⟨i,hi,hi',_⟩ := window hp hm hd r
  omega

theorem base {n L d : ℕ} (hn : 22 ≤ n) (hd : 4 ∣ d) (r : Run n L d) : 924 ∣ d := by
  have h3 := forced (p := 3) (by decide) (by decide) (by omega) r
  have h7 := forced (p := 7) (by decide) (by decide) (by omega) r
  have h11 := forced (p := 11) (by decide) (by decide) (by omega) r
  omega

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

abbrev validRows (n p m lo : ℕ) (rs : Rows) : Prop :=
  rs.length = 2*p ∧ ∀ a : Fin (2*p), 0 < a.val → a.val ≠ p →
    let z := rs.getD a.val (0,0)
    ((924 * (a.val+m-p)) * z.1) % m = 1 ∧ z.2 = spanBits (lo-a.val) (min n (2*p-a.val))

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

theorem hits_scatter {p m n i j x q lo : ℕ} {rs : Rows}
    (v : validRows n p m lo rs) (_hp : 0 < p) (hmp : p ≤ m)
    (hi : i < p) (hj : j < p+i) (hjn : j < n) (hne : j ≠ i) (hl : lo ≤ p+i)
    (hc : x + j*(924*q) ≡ i*(924*q) [MOD m]) :
    (scatter n m x rs).testBit (n*(q%m)+j) = true := by
  let a := p+i-j
  let z := rs.getD a (0,0)
  have ha : a < 2*p := by dsimp [a]; omega
  obtain ⟨inv,slot⟩ : (924*(a+m-p)*z.1)%m = 1 ∧ z.2 = spanBits (lo-a) (min n (2*p-a)) :=
    v.2 ⟨a,ha⟩ (by dsimp [a]; omega) (by change a ≠ p; dsimp [a]; omega)
  have hmem : z ∈ rs := by
    have le : a < rs.length := v.1.symm ▸ ha
    rw [show z = rs[a] from List.getD_eq_getElem rs _ le]
    exact List.getElem_mem _
  have hx : z.2.testBit j = true := by
    rw [slot]
    apply spanBits_ok <;> dsimp [a] <;> omega
  have inv' : ((924 : ZMod m)*(a+(m:ZMod m)-p))*z.1 = 1 := by
    have cast : (((924*(a+m-p)*z.1:ℕ) : ZMod m)) = 1 := by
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
    have ex : (x : ZMod m) = (924*(a+(m:ZMod m)-p))*q := by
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

abbrev Sieve.Valid (s : Sieve) (n bound : ℕ) : Prop :=
  s.p.Prime ∧ s.p % 4 = 3 ∧ ¬ s.p ∣ 924 ∧
  bound < s.p*2^s.height ∧ bound < s.p*s.p*2^s.depth ∧
  (s.p ≤ n ∨ validRows n s.p s.p (n+s.p) s.primeRows) ∧
  validRows n s.p (s.p*s.p) n s.squareRows

def Sieve.bits (s : Sieve) (n x : ℕ) : ℕ :=
  let p := s.p
  let noHit := tiles (n*p) (spanBits 0 n ||| scatter n p x s.primeRows) s.height
  let hit := tiles (n*(p*p)) (scatter n (p*p) x s.squareRows) s.depth
  let axis := if x % p = 0 then tiles n (spanBits (n-p) p) 15 else 0
  noHit ||| hit ||| axis

theorem marked {n L q j x bound : ℕ} (hj : j < n) (hq : q ≤ bound) (hmax : bound < 2^15)
    (hl : L = x + j*(924*q)) (r : Run n L (924*q)) (s : Sieve) (hs : s.Valid n bound) :
    (s.bits n x).testBit (n*q+j) = true := by
  obtain ⟨hp,hm,hk,wd,wd',v,v'⟩ := hs
  have p := hp.pos
  dsimp only [Sieve.bits]
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_or, Bool.or_eq_true]
  by_cases hd : s.p ∣ 924*q
  · have hq' := (hp.dvd_mul.mp hd).resolve_left hk
    left; left
    apply tile_hit p (hq.trans_lt wd)
    simp [Nat.testBit_or, Nat.mod_eq_zero_of_dvd hq', spanBits_ok (Nat.zero_le j) hj]
  obtain ⟨i,hi,lo,w⟩ := window hp hm hd r
  rw [hl] at w
  by_cases h : i < n
  · rw [if_pos h] at w
    by_cases e : j = i
    · right
      subst i
      have z : x % s.p = 0 := by
        have eq := Nat.ModEq.of_dvd (dvd_mul_right s.p s.p) w
        exact Nat.mod_eq_zero_of_dvd (by simpa using eq)
      rw [if_pos z]
      exact tile_bit (spanBits_ok (by omega) hi) (hq.trans_lt hmax)
    left; right
    apply tile_hit (Nat.mul_pos p p) (hq.trans_lt wd')
    exact hits_scatter v' p (Nat.le_mul_of_pos_right _ p) hi (by omega) hj e lo w
  · rw [if_neg h] at w
    left; left
    apply tile_hit p (hq.trans_lt wd)
    rw [Nat.testBit_or, Bool.or_eq_true]
    right
    exact hits_scatter (v.resolve_left (by omega)) p le_rfl hi (by omega) hj (by omega)
      (by omega) w

end AxisSquare

namespace AxisSquare

def Peak (n cap t q j : ℕ) : Prop :=
  0 < q ∧ j < n ∧ t*t+j*(924*q) ≤ cap ∧ t.Coprime (924*q) ∧
  Run n (t*t+j*(924*q)) (924*q)

/-- A factor coprime to its cofactor must be a norm itself. -/
abbrev obstruct (m r : ℕ) : Prop := r%4 = 3 ∧ r ∣ m ∧ Nat.gcd r (m/r) = 1

theorem no_obstruction {x r : ℕ} (u : Norm x) (h : obstruct x r) : False := by
  obtain ⟨hm,hd,hc⟩ := h
  have hr : r ≠ 0 := by omega
  have hy : x/r ≠ 0 := by
    intro hy
    rw [hy, Nat.gcd_zero_right] at hc
    omega
  have hxy : x ≠ 0 := by
    rintro rfl
    simp at hy
  have hu : Norm r := by
    apply Nat.eq_sq_add_sq_iff.mpr
    intro p hp h3
    obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hp
    have nd : ¬ p ∣ x/r := by
      intro hx
      have hh := Nat.dvd_gcd dvd hx
      rw [hc, Nat.dvd_one] at hh
      exact prime.ne_one hh
    have he := Nat.eq_sq_add_sq_iff.mp u p
      (Nat.mem_primeFactors.mpr ⟨prime,dvd_trans dvd hd,hxy⟩) h3
    rw [← Nat.factorization_def x prime] at he
    have hf := Nat.factorization_mul hr hy
    rw [Nat.mul_div_cancel' hd] at hf
    rw [hf, Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nd, add_zero,
      Nat.factorization_def r prime] at he
    exact he
  obtain ⟨a,b,e⟩ := hu
  have sq (x : ℕ) : x^2%4 ≤ 1 := by
    rw [Nat.pow_mod]
    have lt := Nat.mod_lt x (show 0 < 4 by decide)
    interval_cases x%4 <;> decide
  rw [e,Nat.add_mod] at hm
  have ha := sq a
  have hb := sq b
  omega

/-- The upper and lower obstruction distances must add to at most the requested length. -/
abbrev tailCheck (n cap t q a b p r : ℕ) : Prop :=
  a+b ≤ n ∧
  (cap < t*t + a*(924*q) ∨ obstruct (t*t + a*(924*q)) p) ∧
  (t*t < b*(924*q) ∨ obstruct (t*t - b*(924*q)) r)

theorem tail_reject {n cap t q j a b p r : ℕ} (h : Peak n cap t q j)
    (u : tailCheck n cap t q a b p r) : False := by
  obtain ⟨_,hj,hc,_,run⟩ := h
  obtain ⟨hab,hp,hr⟩ := u
  by_cases ha : a ≤ j
  · have eq : t*t + j*(924*q) = t*t + a*(924*q) + (j-a)*(924*q) := by
      rw [add_assoc, ← add_mul, Nat.add_sub_of_le ha]
    have hn := (run (j-a) (by omega)).2
    rw [eq, Nat.add_sub_cancel] at hn
    exact no_obstruction hn (hp.resolve_left (by omega))
  · obtain ⟨bound,rep⟩ := run (b+j) (by omega)
    rw [add_mul] at bound rep
    have eq : t*t + j*(924*q) - (b*(924*q)+j*(924*q)) = t*t - b*(924*q) := by omega
    rw [eq] at rep
    exact no_obstruction rep (hr.resolve_left (by omega))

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

def Tail.ok (n cap t : ℕ) (r : Tail) :=
  decide (¬ t.Coprime (924*r.1) ∨ tailCheck n cap t r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2)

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

def screen (n bound x : ℕ) (s : List Sieve) :=
  s.foldl (fun b p => b &&& p.bits n x) (spanBits n (n*(bound+1)))

def checkEntry (n bound cap : ℕ) (s : List Sieve) (entry : Entry) : Bool :=
  let b := screen n bound (entry.1*entry.1) s
  (b &&& unionBits (Tail.block n) entry.2 == b) && entry.2.all (Tail.ok n cap entry.1)

theorem screen_bit {n bound cap t q j : ℕ} (h : Peak n cap t q j)
    (hq : q ≤ bound) (hmax : bound < 2^15) (s : List Sieve)
    (v : ∀ p ∈ s, p.Valid n bound) :
    (screen n bound (t*t) s).testBit (n*q+j) = true := by
  have aux (b : ℕ) (hit : b.testBit (n*q+j) = true) :
      (s.foldl (fun b p => b &&& p.bits n (t*t)) b).testBit (n*q+j) = true := by
    induction s generalizing b with
    | nil => exact hit
    | cons a l ih =>
      apply ih (fun p hp => v p (List.mem_cons_of_mem _ hp))
      rw [Nat.testBit_and, hit, marked h.2.1 hq hmax rfl h.2.2.2.2 a (v a (by simp))]
      rfl
  apply aux
  apply spanBits_ok
  · exact (Nat.le_mul_of_pos_right _ h.1).trans (Nat.le_add_right _ _)
  · rw [mul_add,mul_one]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ hq) h.2.1

theorem checkEntry_ok {n bound cap t q j : ℕ} (h : Peak n cap t q j)
    (hq : q ≤ bound) (hmax : bound < 2^15) (s : List Sieve)
    (v : ∀ p ∈ s, p.Valid n bound) (ls : List Tail)
    (ok : checkEntry n bound cap s (t,ls) = true) : False := by
  have ht := screen_bit h hq hmax s v
  simp only [checkEntry,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  have z := congrArg (fun x : ℕ => x.testBit (n*q+j)) ok.1
  simp only [Nat.testBit_and,ht,Bool.true_and] at z
  obtain ⟨r,hr,hz⟩ := unionBits_iff.mp z
  have e := block_iff h.2.1 r hz
  have y := ok.2 r hr
  simp only [Tail.ok, decide_eq_true_eq,e] at y
  exact tail_reject h (y.resolve_left (not_not.mpr h.2.2.2.1))

end AxisSquare

namespace AxisSquare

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

/-- A forbidden divisor of t either violates coprimality with 924 or gives a positive norm. -/
abbrev Ban := ℕ × ℕ × ℕ × ℕ

abbrev Ban.Valid (r : Ban) :=
  (1 < r.1 ∧ r.1 ∣ 924) ∨
    (0 < r.2.2.1 ∧ 0 < r.2.2.2 ∧ r.1^2 = r.2.2.1^2 + r.2.2.2^2)

def Ban.bits (r : Ban) := tiles r.1 1 r.2.1

theorem remove_divisor {t q : ℕ} (ht : 0 < t) (h : ¬ Positive (t^2))
    (cp : t.Coprime (924*q)) (r : Ban) (v : Ban.Valid r) (u : (Ban.bits r).testBit t = true) :
    False := by
  have hd : r.1 ∣ t := tile_dvd u
  rcases v with ⟨hl,d⟩ | ⟨a,b,e⟩
  · have g := Nat.dvd_gcd hd (dvd_mul_of_dvd_left d q)
    rw [cp.gcd_eq_one, Nat.dvd_one] at g
    omega
  · obtain ⟨m,rfl⟩ := hd
    have hm : 0 < m := Nat.pos_of_mul_pos_left ht
    apply h
    refine ⟨r.2.2.1*m,r.2.2.2*m,by positivity,by positivity,?_⟩
    rw [mul_pow,e]
    ring

/-- Verify a block in one definition before checking the next block. Separate
    asynchronous theorem jobs would retain many large bit masks simultaneously. -/
structure Checked (P : Prop) : Type where
  proof : P

abbrev Cleared (n bound cap : ℕ) (s : List Sieve) (rows : List Entry) :=
  rows.all (checkEntry n bound cap s) = true

def covers (lim : ℕ) (bad : List Ban) (rows : List Entry) : Prop :=
  let all := spanBits 1 (lim+1)
  let marked := unionBits Ban.bits bad ||| unionBits (fun r : Entry => (1 : ℕ) <<< r.1) rows
  all &&& marked = all

/-- An arithmetic progression of n two-square norms through t² with primitive step. -/
def Forbidden (n cap : ℕ) : Prop :=
  ∀ L d : ℕ, L ≤ cap → 0 < d → 4 ∣ d → Run n L d →
    ∀ t j : ℕ, j < n → t % 2 = 1 → t.Coprime d → L - j*d = t^2 → Positive (t^2)

theorem certified {n bound cap lim : ℕ} (hn : 22 ≤ n) (hb : bound < 2^15)
    (htop : cap < (lim+1)^2) (hd : cap < (n-1)*(924*(bound+1)))
    (bad : List Ban) (vb : ∀ z ∈ bad, Ban.Valid z)
    (s : List Sieve) (v : ∀ z ∈ s, z.Valid n bound)
    (rows : List Entry) (c : covers lim bad rows)
    (ok : Cleared n bound cap s rows) : Forbidden n cap := by
  intro L d hc hpos h4 run t j hj ho cp he
  by_contra neg
  have ht : 0 < t := by omega
  have ht' : t ≤ lim := by
    by_contra! h
    have h' := Nat.pow_le_pow_left (show lim+1 ≤ t by omega) 2
    omega
  obtain ⟨q,rfl⟩ := base hn h4 run
  have qpos := Nat.pos_of_mul_pos_left hpos
  have qle : q ≤ bound := by
    by_contra! h
    have hmul := Nat.mul_le_mul_left (n-1) (Nat.mul_le_mul_left 924 (show bound+1 ≤ q by omega))
    have endpt := (run (n-1) (by omega)).1
    omega
  have eq : L = t*t+j*(924*q) := by
    rw [pow_two] at he
    have e := (run j hj).1
    omega
  have peak : Peak n cap t q j := ⟨qpos,hj,eq ▸ hc,cp,eq ▸ run⟩
  unfold covers at c
  have hx := congrArg (fun x : ℕ => x.testBit t) c
  have hit : (spanBits 1 (lim+1)).testBit t = true := spanBits_ok ht (by omega)
  simp only [Nat.testBit_and,hit,Bool.true_and,Nat.testBit_or,Bool.or_eq_true] at hx
  rcases hx with hbad | good
  · obtain ⟨z,hz,hbit⟩ := unionBits_iff.mp hbad
    exact remove_divisor ht neg cp z (vb z hz) hbit
  obtain ⟨⟨a,ls⟩,mem,e⟩ := unionBits_iff.mp good
  have ate : a=t := by simpa [Nat.shiftLeft_eq,Nat.testBit_two_pow] using e
  subst a
  exact checkEntry_ok peak qle hb s v ls (List.all_eq_true.mp ok _ mem)

theorem cut {n m cap : ℕ} (hm : 0 < m) (hlen : m ≤ n) (e : Forbidden m cap) :
    Forbidden n cap := by
  intro L d hc hd hf ap t j hj ht cp eq
  obtain ⟨B,i,le,lt,equal,sub⟩ :=
    SquareProgressionGaps.marked_window (S := OMA.S_oeis_a398604.SumTwoSq) hm hlen hj ap
  exact e B d (le.trans hc) hd hf sub t i lt ht cp (equal.trans eq)

end AxisSquare

namespace AxisSquare.Range22

def bad : List Ban := [
  (2,10,0,0), (3,9,0,0), (7,8,0,0), (11,7,0,0), (5,8,3,4),
  (13,7,5,12), (17,7,8,15), (29,6,20,21), (37,5,12,35), (41,5,9,40),
  (53,5,28,45), (61,5,11,60), (73,4,48,55), (89,4,39,80), (97,4,65,72),
  (101,4,20,99), (109,4,60,91), (113,4,15,112), (137,3,88,105), (149,3,51,140),
  (157,3,85,132), (173,3,52,165), (181,3,19,180), (193,3,95,168), (197,3,28,195),
  (229,3,60,221), (233,3,105,208), (241,3,120,209), (257,3,32,255), (269,3,69,260),
  (277,2,115,252), (281,2,160,231), (293,2,68,285), (313,2,25,312), (317,2,75,308),
  (337,2,175,288), (349,2,180,299), (353,2,225,272), (373,2,252,275), (389,2,189,340),
  (397,2,228,325), (401,2,40,399), (409,2,120,391), (421,2,29,420), (433,2,145,408),
  (449,2,280,351), (457,2,168,425), (461,2,261,380), (509,2,220,459), (521,2,279,440),
  (541,2,341,420), (557,1,165,532), (569,1,231,520), (577,1,48,575), (593,1,368,465),
  (601,1,240,551), (613,1,35,612), (617,1,105,608), (641,1,200,609), (653,1,315,572),
  (661,1,300,589), (673,1,385,552), (677,1,52,675)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem bad_ok : ∀ z ∈ bad, Ban.Valid z := by
  intro z hz
  have h : bad.all (fun x => decide (Ban.Valid x)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h z hz)
def s19 : Sieve := ⟨19,2,0,
  [],
  [
  (0,0), (236,2097152), (80,3145728), (85,3670016), (211,3932160),
  (355,4063232), (299,4128768), (354,4161536), (58,4177920), (136,4186112),
  (111,4190208), (170,4192256), (349,4193280), (347,4193792), (272,4194048),
  (340,4194176), (333,4194240), (319,2097120), (277,1048560), (0,0),
  (84,262140), (42,131070), (28,65535), (21,32767), (89,16383),
  (14,8191), (12,4095), (191,2047), (250,1023), (225,511),
  (303,255), (7,127), (62,63), (6,31), (150,15),
  (276,7), (281,3), (125,1)]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem ok19 : s19.Valid 22 61 := by decide +kernel

def s23 : Sieve := ⟨23,2,0,
  [
  (0,0), (6,0), (3,0), (2,0), (13,0),
  (15,0), (1,0), (14,0), (18,0), (16,0),
  (19,0), (11,0), (12,0), (4,0), (7,0),
  (5,0), (9,0), (22,0), (8,0), (10,0),
  (21,0), (20,0), (17,0), (0,0), (6,2097152),
  (3,1048576), (2,524288), (13,262144), (15,131072), (1,65536),
  (14,32768), (18,16384), (16,8192), (19,4096), (11,2048),
  (12,1024), (4,512), (7,256), (5,128), (9,64),
  (22,32), (8,16), (10,8), (21,4), (20,2),
  (17,1)],
  [
  (0,0), (213,2097152), (72,3145728), (393,3670016), (358,3932160),
  (84,4063232), (369,4128768), (359,4161536), (524,4177920), (108,4186112),
  (157,4190208), (126,4192256), (426,4193280), (257,4193792), (168,4194048),
  (189,4194176), (216,4194240), (252,4194272), (514,4194288), (378,4194296),
  (504,4194300), (227,4194302), (454,4194303), (0,0), (75,4194303),
  (302,2097151), (25,1048575), (151,524287), (15,262143), (277,131071),
  (313,65535), (340,32767), (361,16383), (272,8191), (103,4095),
  (403,2047), (372,1023), (421,511), (5,255), (170,127),
  (160,63), (445,31), (171,15), (136,7), (457,3),
  (316,1)]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem ok23 : s23.Valid 22 61 := by decide +kernel

def s31 : Sieve := ⟨31,1,0,
  [
  (0,0), (5,0), (18,0), (12,0), (9,0),
  (1,0), (6,0), (14,0), (20,0), (4,0),
  (16,0), (23,0), (3,0), (29,0), (7,0),
  (21,0), (10,0), (24,0), (2,0), (28,0),
  (8,0), (15,0), (27,0), (11,0), (17,0),
  (25,0), (30,0), (22,0), (19,0), (13,0),
  (26,0), (0,0), (5,2097152), (18,3145728), (12,3670016),
  (9,3932160), (1,4063232), (6,4128768), (14,4161536), (20,4177920),
  (4,4186112), (16,2093056), (23,1046528), (3,523264), (29,261632),
  (7,130816), (21,65408), (10,32704), (24,16352), (2,8176),
  (28,4088), (8,2044), (15,1022), (27,511), (11,255),
  (17,127), (25,63), (30,31), (22,15), (19,7),
  (13,3), (26,1)],
  [
  (0,0), (129,2097152), (266,3145728), (756,3670016), (784,3932160),
  (1,4063232), (347,4128768), (882,4161536), (795,4177920), (438,4186112),
  (47,4190208), (674,4192256), (406,4193280), (215,4193792), (906,4194048),
  (362,4194176), (258,4194240), (551,4194272), (2,4194288), (803,4194296),
  (876,4194300), (387,4194302), (430,4194303), (724,4194303), (141,4194303),
  (645,4194303), (774,4194303), (487,4194303), (329,4194303), (13,4194303),
  (26,4194303), (0,0), (935,4194303), (948,4194303), (632,4194303),
  (474,4194303), (187,4194303), (316,4194303), (820,4194303), (237,4194303),
  (531,4194303), (574,2097151), (85,1048575), (158,524287), (959,262143),
  (410,131071), (703,65535), (599,32767), (55,16383), (746,8191),
  (555,4095), (287,2047), (914,1023), (523,511), (166,255),
  (79,127), (614,63), (960,31), (177,15), (205,7),
  (695,3), (832,1)]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem ok31 : s31.Valid 22 61 := by decide +kernel

def s43 : Sieve := ⟨43,1,0,
  [
  (0,0), (41,0), (42,0), (28,0), (21,0),
  (34,0), (14,0), (12,0), (32,0), (38,0),
  (17,0), (35,0), (7,0), (23,0), (6,0),
  (40,0), (16,0), (10,0), (19,0), (18,0),
  (30,0), (4,0), (39,0), (13,0), (25,0),
  (24,0), (33,0), (27,0), (3,0), (37,0),
  (20,0), (36,0), (8,0), (26,0), (5,0),
  (11,0), (31,0), (29,0), (9,0), (22,0),
  (15,0), (1,0), (2,0), (0,0), (41,2097152),
  (42,3145728), (28,3670016), (21,3932160), (34,4063232), (14,4128768),
  (12,4161536), (32,4177920), (38,4186112), (17,4190208), (35,4192256),
  (7,4193280), (23,4193792), (6,4194048), (40,4194176), (16,4194240),
  (10,4194272), (19,4194288), (18,4194296), (30,4194300), (4,4194302),
  (39,2097151), (13,1048575), (25,524287), (24,262143), (33,131071),
  (27,65535), (3,32767), (37,16383), (20,8191), (36,4095),
  (8,2047), (26,1023), (5,511), (11,255), (31,127),
  (29,63), (9,31), (22,15), (15,7), (1,3),
  (2,1)],
  [
  (0,0), (1761,2097152), (902,3145728), (1017,3670016), (1612,3932160),
  (292,4063232), (100,4128768), (1130,4161536), (634,4177920), (1414,4186112),
  (1737,4190208), (809,4192256), (179,4193280), (1356,4193792), (1339,4194048),
  (1717,4194176), (274,4194240), (569,4194272), (148,4194288), (1695,4194296),
  (804,4194300), (1681,4194302), (1673,4194303), (185,4194303), (584,4194303),
  (411,4194303), (979,4194303), (1618,4194303), (863,4194303), (1585,4194303),
  (1138,4194303), (1541,4194303), (1513,4194303), (370,4194303), (822,4194303),
  (1387,4194303), (1321,4194303), (1233,4194303), (740,4194303), (925,4194303),
  (617,4194303), (1,4194303), (2,4194303), (0,0), (1847,4194303),
  (1848,4194303), (1232,4194303), (924,4194303), (1109,4194303), (616,4194303),
  (528,4194303), (462,4194303), (1027,4194303), (1479,4194303), (336,4194303),
  (308,4194303), (711,4194303), (264,4194303), (986,4194303), (231,4194303),
  (870,4194303), (1438,4194303), (1265,4194303), (1664,4194303), (176,4194303),
  (168,2097151), (1045,1048575), (154,524287), (1701,262143), (1280,131071),
  (1575,65535), (132,32767), (510,16383), (493,8191), (1670,4095),
  (1040,2047), (112,1023), (435,511), (1215,255), (719,127),
  (1749,63), (1557,31), (237,15), (832,7), (947,3),
  (88,1)]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem ok43 : s43.Valid 22 61 := by decide +kernel

def checks : List Sieve := [s19, s23, s31, s43]
theorem check_valid : ∀ z ∈ checks, z.Valid 22 61 := by
  simp only [checks, List.mem_cons, List.not_mem_nil, or_false]
  intro z h
  rcases h with rfl|rfl|rfl|rfl
  · exact ok19
  · exact ok23
  · exact ok31
  · exact ok43

set_option maxRecDepth 8192 in
noncomputable def part0 : List Entry := [
  (1, []),
  (19, [(1,19,1,19,0), (6,4,1,31,0), (16,5,1,59,0), (32,3,1,47,0), (48,2,1,47,0), (49,1,1,47,0)]),
  (23, [(3,7,1,31,0), (11,3,1,67,0), (19,6,1,31,0), (38,3,1,31,0), (41,1,1,107,0), (57,2,1,31,0)]),
  (31, [(20,4,1,103,0)]),
  (43, [(25,5,1,239,0), (57,12,1,331,0)]),
  (47, [(1,17,3,19,0), (33,4,1,23,0), (48,6,1,179,0), (60,3,1,127,0)]),
  (59, [(2,4,1,83,23), (52,4,1,419,0), (57,4,1,23,0)]),
  (67, [(48,4,1,59,0)]),
  (71, [(3,12,2,47,0)]),
  (79, [(18,9,1,211,0), (36,7,1,47,0), (57,3,1,107,0)]),
  (83, []),
  (103, []),
  (107, [(1,7,13,19,0), (6,2,3,31,0), (57,4,1,151,0)]),
  (127, [(3,8,6,47,0), (57,3,1,23,0)]),
  (131, [(3,1,7,31,0), (31,4,1,103,0), (57,6,1,211,0)]),
  (139, [(46,10,1,431,0)]),
  (151, [(19,3,2,163,0), (26,5,1,131,0)]),
  (163, []),
  (167, [(52,3,1,71,0), (57,8,1,227,0)]),
  (179, [(21,6,2,23,0), (43,8,1,31,0)]),
  (191, []),
  (199, [(46,5,1,67,0), (57,4,1,107,0)]),
  (211, [(49,13,1,419,0)]),
  (223, [(35,1,2,59,0), (38,9,1,487,47)]),
  (227, [(23,8,3,59,0), (46,4,2,59,0), (52,3,2,419,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part0_ok : Checked (Cleared 22 61 1184129 checks part0) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part25 : List Entry := [
  (239, [(19,5,4,47,0), (31,2,2,191,0), (38,9,2,23,0)]),
  (251, [(44,6,2,191,0), (57,1,2,103,0)]),
  (263, [(19,9,4,367,0), (46,16,2,359,0), (57,3,2,367,0)]),
  (271, [(19,3,5,23,0), (57,1,2,23,0)]),
  (283, [(8,5,1,67,139), (10,4,4,67,43), (19,1,5,59,0), (20,2,2,67,43), (30,6,3,239,0), (40,1,1,67,43), (60,3,2,239,0)]),
  (307, [(25,1,5,239,0), (38,2,3,23,0)]),
  (311, [(34,4,4,79,0), (51,4,3,223,0)]),
  (331, [(57,3,3,59,0)]),
  (347, [(19,6,1,23,163), (38,3,4,23,0), (58,1,3,191,0)]),
  (359, [(38,5,4,167,0), (57,4,3,83,0)]),
  (361, [(7,4,11,23,47), (10,1,3,67,47), (20,4,3,167,103), (22,4,2,59,79), (38,0,0,0,0), (43,1,4,103,0), (45,11,4,239,0), (56,6,3,199,0), (61,3,3,227,0)]),
  (367, [(19,3,7,103,47), (25,12,1,347,151)]),
  (379, [(55,1,3,139,0), (57,2,2,307,47)]),
  (383, []),
  (419, [(57,1,4,23,0)]),
  (431, [(10,2,5,167,67), (20,1,6,167,103)]),
  (437, [(1,7,1,179,191), (8,3,2,47,167), (9,6,5,67,31), (10,6,5,239,71), (11,1,3,139,383), (13,3,1,83,67), (18,3,4,67,107), (19,0,0,0,0), (20,3,4,239,67), (21,1,2,71,59), (22,5,2,31,83), (25,6,2,139,71), (26,9,2,31,131), (28,13,3,163,263), (30,2,7,239,0), (33,5,1,47,383), (34,1,7,79,0), (35,1,2,107,47), (36,8,2,83,107), (38,0,0,0,0), (40,3,2,151,67), (43,4,5,31,0), (44,4,1,347,83), (51,2,5,223,0), (52,6,1,59,131), (56,14,4,59,0), (57,0,0,0,0), (58,3,4,103,0), (59,2,4,47,0), (60,1,4,239,0), (61,2,3,83,131)]),
  (439, [(8,1,3,83,23)]),
  (443, [(57,1,1,83,67)]),
  (463, [(38,1,2,23,127)]),
  (467, [(46,5,6,67,0)]),
  (479, [(38,12,7,23,0)]),
  (487, [(10,1,10,239,71), (25,4,4,139,71)]),
  (491, []),
  (499, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part25_ok : Checked (Cleared 22 61 1184129 checks part25) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part50 : List Entry := [
  (503, [(9,3,1,239,179), (12,1,3,79,71), (57,4,5,59,0)]),
  (523, [(23,4,6,179,151), (46,2,3,179,151)]),
  (529, [(19,9,2,67,47), (43,14,2,59,151), (57,3,1,67,367)]),
  (547, [(46,1,8,31,0)]),
  (563, [(19,4,1,67,227), (38,2,3,67,59)]),
  (571, [(26,5,1,503,79), (60,3,6,23,0)]),
  (587, [(33,6,2,419,43)]),
  (589, [(4,5,2,23,163), (5,1,1,419,47), (7,2,7,67,23), (9,2,4,211,83), (11,6,8,23,151), (12,15,2,59,107), (14,1,4,67,59), (17,2,7,239,83), (21,2,3,47,103), (23,1,4,127,43), (25,6,1,127,79), (28,2,2,71,59), (29,5,6,131,59), (30,5,4,127,67), (31,0,0,0,0), (32,1,6,383,179), (34,1,7,239,107), (35,1,10,251,43), (38,0,0,0,0), (39,7,2,23,191), (42,1,9,47,0), (48,9,1,311,443), (51,4,8,23,0), (52,8,1,59,47), (54,1,4,79,251), (55,3,3,563,139), (57,0,0,0,0), (58,16,3,0,59), (61,3,3,47,79)]),
  (599, [(19,13,1,23,139), (38,9,1,199,47), (57,6,2,199,163)]),
  (607, [(57,6,2,23,107)]),
  (619, [(13,2,1,31,211), (26,1,10,31,131), (52,2,5,59,131)]),
  (631, []),
  (643, [(9,1,1,67,151), (12,9,8,59,107)]),
  (647, [(41,6,3,103,23), (57,9,6,79,47)]),
  (659, [(61,2,1,23,307)]),
  (683, [(3,6,6,179,23), (6,3,3,179,23)]),
  (691, [(14,11,5,271,47), (35,6,2,659,47), (57,2,2,491,263)]),
  (701, [(37,1,4,43,59)]),
  (709, [(57,7,1,283,619)]),
  (713, [(5,4,3,251,499), (11,2,14,67,19), (19,4,1,83,167), (32,5,2,127,227), (34,6,3,71,59), (38,2,10,83,67), (52,1,7,139,71), (55,2,4,307,59), (57,6,3,211,79)]),
  (719, []),
  (727, [(38,1,1,191,59), (57,2,11,331,0)]),
  (733, []),
  (739, [(45,1,14,239,0)]),
  (743, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part50_ok : Checked (Cleared 22 61 1184129 checks part50) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part75 : List Entry := [
  (751, []),
  (757, [(5,1,9,59,107)]),
  (761, [(30,2,6,487,47), (57,2,6,23,107)]),
  (769, [(19,2,3,139,199), (57,4,1,23,199)]),
  (773, [(19,3,4,499,163), (40,2,1,127,47), (44,2,6,43,347), (47,5,1,839,127)]),
  (787, [(27,1,3,151,23)]),
  (797, [(7,4,2,71,59), (52,2,7,59,47)]),
  (809, []),
  (811, []),
  (817, [(1,1,2,251,331), (3,11,4,23,163), (6,6,2,67,163), (7,1,3,59,227), (15,3,1,83,47), (17,1,4,167,107), (20,3,4,79,691), (22,3,10,59,23), (24,4,2,223,139), (25,5,1,23,131), (30,2,3,79,499), (31,4,1,71,67), (40,9,2,107,691), (44,3,5,379,23), (45,1,2,83,499), (48,2,1,223,139), (50,11,2,71,367), (55,4,3,47,67), (60,1,3,79,151), (61,2,6,151,67)]),
  (821, [(38,6,1,479,71)]),
  (823, [(13,12,7,167,59), (38,1,4,491,47)]),
  (827, [(19,3,3,163,71), (38,3,3,43,83), (45,3,1,83,47)]),
  (829, [(4,11,2,307,67)]),
  (839, [(19,2,2,587,263), (57,3,11,23,347)]),
  (853, [(57,1,2,223,59)]),
  (857, [(38,4,4,23,79)]),
  (859, []),
  (863, [(3,6,7,43,239), (6,3,10,43,179), (19,2,2,199,79)]),
  (877, [(19,1,1,43,139), (22,1,2,379,59), (55,2,5,47,67), (57,8,1,0,71)]),
  (881, [(57,3,8,83,199)]),
  (883, [(19,5,2,479,71), (38,9,1,23,71), (57,6,4,23,251)]),
  (887, []),
  (893, [(11,8,4,23,59), (12,1,4,199,71), (13,2,17,167,59), (31,6,1,107,179), (33,5,5,71,23), (35,6,6,127,179), (39,7,6,83,23), (41,2,4,479,103), (43,1,1,563,571), (46,2,2,67,491), (49,4,9,751,23)]),
  (907, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part75_ok : Checked (Cleared 22 61 1184129 checks part75) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part100 : List Entry := [
  (911, [(34,1,7,79,307)]),
  (919, []),
  (929, [(38,4,9,499,47)]),
  (937, [(57,6,2,0,47)]),
  (941, [(19,2,7,211,107), (38,1,6,211,199), (57,1,4,83,199)]),
  (947, [(8,7,1,79,71), (10,1,2,223,607), (16,6,2,131,59), (20,1,1,127,607), (40,4,5,311,67)]),
  (953, []),
  (961, []),
  (967, [(19,3,1,383,71), (29,3,3,103,31), (38,5,1,103,107)]),
  (971, [(7,3,1,223,103)]),
  (977, []),
  (983, [(34,2,5,383,23)]),
  (989, [(1,8,2,131,59), (4,2,3,131,83), (8,1,4,131,79), (19,3,4,59,31), (38,3,2,67,31), (41,5,2,79,47), (51,2,5,823,19), (57,1,6,59,379)]),
  (991, []),
  (997, []),
  (1009, []),
  (1013, [(10,2,4,311,47), (20,1,2,311,47), (38,5,5,0,23)]),
  (1019, [(28,1,11,23,179), (31,6,4,0,47), (57,3,1,0,71)]),
  (1021, [(54,3,9,0,23)]),
  (1031, []),
  (1033, []),
  (1039, [(38,1,2,179,103), (58,2,6,0,47)]),
  (1049, []),
  (1051, []),
  (1061, [(57,2,3,0,887)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part100_ok : Checked (Cleared 22 61 1184129 checks part100) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part125 : List Entry := [
  (1063, [(9,1,9,251,23)]),
  (1069, []),
  (1081, [(5,4,6,0,127), (24,1,3,0,167), (28,1,5,0,523), (38,1,1,0,59), (42,1,1,0,163), (48,1,12,0,31)]),
  (1087, [(29,1,2,0,71)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part125_ok : Checked (Cleared 22 61 1184129 checks part125) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def cert : List Entry := [part0, part25, part50, part75, part100, part125].flatten

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem covered : covers 1088 bad cert := by unfold covers; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem cert_ok : Cleared 22 61 1184129 checks cert := by
  unfold Cleared
  simp only [cert,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,Bool.and_eq_true]
  exact ⟨part0_ok.proof, part25_ok.proof, part50_ok.proof, part75_ok.proof, part100_ok.proof, part125_ok.proof,trivial⟩

theorem exclude : Forbidden 22 1184129 :=
  certified (by decide) (by decide) (by decide) (by decide) bad bad_ok checks check_valid cert covered cert_ok

end AxisSquare.Range22

namespace AxisSquare.Range28

def bad : List Ban := [
  (2,12,0,0), (3,11,0,0), (7,10,0,0), (11,10,0,0), (5,11,3,4),
  (13,9,5,12), (17,9,8,15), (29,8,20,21), (37,8,12,35), (41,8,9,40),
  (53,7,28,45), (61,7,11,60), (73,7,48,55), (89,7,39,80), (97,6,65,72),
  (101,6,20,99), (109,6,60,91), (113,6,15,112), (137,6,88,105), (149,6,51,140),
  (157,6,85,132), (173,6,52,165), (181,5,19,180), (193,5,95,168), (197,5,28,195),
  (229,5,60,221), (233,5,105,208), (241,5,120,209), (257,5,32,255), (269,5,69,260),
  (277,5,115,252), (281,5,160,231), (293,5,68,285), (313,5,25,312), (317,5,75,308),
  (337,5,175,288), (349,5,180,299), (353,5,225,272), (373,4,252,275), (389,4,189,340),
  (397,4,228,325), (401,4,40,399), (409,4,120,391), (421,4,29,420), (433,4,145,408),
  (449,4,280,351), (457,4,168,425), (461,4,261,380), (509,4,220,459), (521,4,279,440),
  (541,4,341,420), (557,4,165,532), (569,4,231,520), (577,4,48,575), (593,4,368,465),
  (601,4,240,551), (613,4,35,612), (617,4,105,608), (641,4,200,609), (653,4,315,572),
  (661,4,300,589), (673,4,385,552), (677,4,52,675)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem bad_ok : ∀ z ∈ bad, Ban.Valid z := by
  intro z hz
  have h : bad.all (fun x => decide (Ban.Valid x)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h z hz)
def s19 : Sieve := ⟨19,7,2,
  [],
  [
  (0,0), (236,134217728), (80,201326592), (85,234881024), (211,251658240),
  (355,260046848), (299,264241152), (354,266338304), (58,267386880), (136,267911168),
  (111,268173312), (170,134086656), (349,67043328), (347,33521664), (272,16760832),
  (340,8380416), (333,4190208), (319,2095104), (277,1047552), (0,0),
  (84,261888), (42,130944), (28,65472), (21,32736), (89,16368),
  (14,8184), (12,4092), (191,2046), (250,1023), (225,511),
  (303,255), (7,127), (62,63), (6,31), (150,15),
  (276,7), (281,3), (125,1)]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem ok19 : s19.Valid 28 1336 := by decide +kernel

def s23 : Sieve := ⟨23,6,2,
  [],
  [
  (0,0), (213,134217728), (72,201326592), (393,234881024), (358,251658240),
  (84,260046848), (369,264241152), (359,266338304), (524,267386880), (108,267911168),
  (157,268173312), (126,268304384), (426,268369920), (257,268402688), (168,268419072),
  (189,268427264), (216,268431360), (252,268433408), (514,268434432), (378,134217216),
  (504,67108608), (227,33554304), (454,16777152), (0,0), (75,4194288),
  (302,2097144), (25,1048572), (151,524286), (15,262143), (277,131071),
  (313,65535), (340,32767), (361,16383), (272,8191), (103,4095),
  (403,2047), (372,1023), (421,511), (5,255), (170,127),
  (160,63), (445,31), (171,15), (136,7), (457,3),
  (316,1)]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem ok23 : s23.Valid 28 1336 := by decide +kernel

def s31 : Sieve := ⟨31,6,1,
  [
  (0,0), (5,0), (18,0), (12,0), (9,0),
  (1,0), (6,0), (14,0), (20,0), (4,0),
  (16,0), (23,0), (3,0), (29,0), (7,0),
  (21,0), (10,0), (24,0), (2,0), (28,0),
  (8,0), (15,0), (27,0), (11,0), (17,0),
  (25,0), (30,0), (22,0), (19,0), (13,0),
  (26,0), (0,0), (5,134217728), (18,201326592), (12,234881024),
  (9,117440512), (1,58720256), (6,29360128), (14,14680064), (20,7340032),
  (4,3670016), (16,1835008), (23,917504), (3,458752), (29,229376),
  (7,114688), (21,57344), (10,28672), (24,14336), (2,7168),
  (28,3584), (8,1792), (15,896), (27,448), (11,224),
  (17,112), (25,56), (30,28), (22,14), (19,7),
  (13,3), (26,1)],
  [
  (0,0), (129,134217728), (266,201326592), (756,234881024), (784,251658240),
  (1,260046848), (347,264241152), (882,266338304), (795,267386880), (438,267911168),
  (47,268173312), (674,268304384), (406,268369920), (215,268402688), (906,268419072),
  (362,268427264), (258,268431360), (551,268433408), (2,268434432), (803,268434944),
  (876,268435200), (387,268435328), (430,268435392), (724,268435424), (141,268435440),
  (645,268435448), (774,268435452), (487,268435454), (329,268435455), (13,268435455),
  (26,268435455), (0,0), (935,268435455), (948,268435455), (632,268435455),
  (474,134217727), (187,67108863), (316,33554431), (820,16777215), (237,8388607),
  (531,4194303), (574,2097151), (85,1048575), (158,524287), (959,262143),
  (410,131071), (703,65535), (599,32767), (55,16383), (746,8191),
  (555,4095), (287,2047), (914,1023), (523,511), (166,255),
  (79,127), (614,63), (960,31), (177,15), (205,7),
  (695,3), (832,1)]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem ok31 : s31.Valid 28 1336 := by decide +kernel

def s43 : Sieve := ⟨43,5,0,
  [
  (0,0), (41,0), (42,0), (28,0), (21,0),
  (34,0), (14,0), (12,0), (32,0), (38,0),
  (17,0), (35,0), (7,0), (23,0), (6,0),
  (40,0), (16,0), (10,0), (19,0), (18,0),
  (30,0), (4,0), (39,0), (13,0), (25,0),
  (24,0), (33,0), (27,0), (3,0), (37,0),
  (20,0), (36,0), (8,0), (26,0), (5,0),
  (11,0), (31,0), (29,0), (9,0), (22,0),
  (15,0), (1,0), (2,0), (0,0), (41,134217728),
  (42,201326592), (28,234881024), (21,251658240), (34,260046848), (14,264241152),
  (12,266338304), (32,267386880), (38,267911168), (17,268173312), (35,268304384),
  (7,268369920), (23,268402688), (6,268419072), (40,268427264), (16,134213632),
  (10,67106816), (19,33553408), (18,16776704), (30,8388352), (4,4194176),
  (39,2097088), (13,1048544), (25,524272), (24,262136), (33,131068),
  (27,65534), (3,32767), (37,16383), (20,8191), (36,4095),
  (8,2047), (26,1023), (5,511), (11,255), (31,127),
  (29,63), (9,31), (22,15), (15,7), (1,3),
  (2,1)],
  [
  (0,0), (1761,134217728), (902,201326592), (1017,234881024), (1612,251658240),
  (292,260046848), (100,264241152), (1130,266338304), (634,267386880), (1414,267911168),
  (1737,268173312), (809,268304384), (179,268369920), (1356,268402688), (1339,268419072),
  (1717,268427264), (274,268431360), (569,268433408), (148,268434432), (1695,268434944),
  (804,268435200), (1681,268435328), (1673,268435392), (185,268435424), (584,268435440),
  (411,268435448), (979,268435452), (1618,268435454), (863,268435455), (1585,268435455),
  (1138,268435455), (1541,268435455), (1513,268435455), (370,268435455), (822,268435455),
  (1387,268435455), (1321,268435455), (1233,268435455), (740,268435455), (925,268435455),
  (617,268435455), (1,268435455), (2,268435455), (0,0), (1847,268435455),
  (1848,268435455), (1232,268435455), (924,268435455), (1109,268435455), (616,268435455),
  (528,268435455), (462,268435455), (1027,268435455), (1479,268435455), (336,268435455),
  (308,268435455), (711,268435455), (264,268435455), (986,268435455), (231,134217727),
  (870,67108863), (1438,33554431), (1265,16777215), (1664,8388607), (176,4194303),
  (168,2097151), (1045,1048575), (154,524287), (1701,262143), (1280,131071),
  (1575,65535), (132,32767), (510,16383), (493,8191), (1670,4095),
  (1040,2047), (112,1023), (435,511), (1215,255), (719,127),
  (1749,63), (1557,31), (237,15), (832,7), (947,3),
  (88,1)]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem ok43 : s43.Valid 28 1336 := by decide +kernel

def s47 : Sieve := ⟨47,5,0,
  [
  (0,0), (44,0), (22,0), (46,0), (11,0),
  (37,0), (23,0), (13,0), (29,0), (31,0),
  (42,0), (4,0), (35,0), (7,0), (30,0),
  (28,0), (38,0), (33,0), (39,0), (32,0),
  (21,0), (20,0), (2,0), (6,0), (41,0),
  (45,0), (27,0), (26,0), (15,0), (8,0),
  (14,0), (9,0), (19,0), (17,0), (40,0),
  (12,0), (43,0), (5,0), (16,0), (18,0),
  (34,0), (24,0), (10,0), (36,0), (1,0),
  (25,0), (3,0), (0,0), (44,134217728), (22,201326592),
  (46,234881024), (11,251658240), (37,260046848), (23,264241152), (13,266338304),
  (29,267386880), (31,267911168), (42,268173312), (4,268304384), (35,268369920),
  (7,268402688), (30,268419072), (28,268427264), (38,268431360), (33,268433408),
  (39,268434432), (32,268434944), (21,134217472), (20,67108736), (2,33554368),
  (6,16777184), (41,8388592), (45,4194296), (27,2097148), (26,1048574),
  (15,524287), (8,262143), (14,131071), (9,65535), (19,32767),
  (17,16383), (40,8191), (12,4095), (43,2047), (5,1023),
  (16,511), (18,255), (34,127), (24,63), (10,31),
  (36,15), (1,7), (25,3), (3,1)],
  [
  (0,0), (373,134217728), (774,201326592), (892,234881024), (810,251658240),
  (1776,260046848), (634,264241152), (1423,266338304), (1063,267386880), (219,267911168),
  (2016,268173312), (2072,268304384), (364,268369920), (1934,268402688), (453,268419072),
  (122,268427264), (696,268431360), (1161,268433408), (744,268434432), (455,268434944),
  (1290,268435200), (490,268435328), (1835,268435392), (899,268435424), (746,268435440),
  (1784,268435448), (1343,268435452), (637,268435454), (438,268435455), (1935,268435455),
  (1659,268435455), (244,268435455), (113,268435455), (910,268435455), (980,268435455),
  (1798,268435455), (1359,268435455), (1274,268435455), (1661,268435455), (488,268435455),
  (1820,268435455), (1387,268435455), (339,268435455), (976,268435455), (565,268435455),
  (1952,268435455), (1695,268435455), (0,0), (514,268435455), (257,268435455),
  (1644,268435455), (1233,268435455), (1870,268435455), (822,268435455), (389,268435455),
  (1721,268435455), (548,268435455), (935,268435455), (850,268435455), (411,268435455),
  (1229,268435455), (1299,268435455), (2096,268435455), (1965,268435455), (550,268435455),
  (274,268435455), (1771,268435455), (1572,134217727), (866,67108863), (425,33554431),
  (1463,16777215), (1310,8388607), (374,4194303), (1719,2097151), (919,1048575),
  (1754,524287), (1465,262143), (1048,131071), (1513,65535), (2087,32767),
  (1756,16383), (275,8191), (1845,4095), (137,2047), (193,1023),
  (1990,511), (1146,255), (786,127), (1575,63), (433,31),
  (1399,15), (1317,7), (1435,3), (1836,1)]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem ok47 : s47.Valid 28 1336 := by decide +kernel

def checks : List Sieve := [s19, s23, s31, s43, s47]
theorem check_valid : ∀ z ∈ checks, z.Valid 28 1336 := by
  simp only [checks, List.mem_cons, List.not_mem_nil, or_false]
  intro z h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact ok19
  · exact ok23
  · exact ok31
  · exact ok43
  · exact ok47

set_option maxRecDepth 8192 in
noncomputable def part0 : List Entry := [
  (1, [(437,5,1,179,0), (874,6,1,83,0), (1311,3,1,863,0)]),
  (19, [(115,6,1,127,0), (253,5,1,83,0), (506,4,1,691,0), (553,6,1,163,0), (713,4,1,191,0), (897,4,1,103,0), (1183,1,1,547,0)]),
  (23, [(93,5,1,71,0), (124,4,1,463,0), (164,5,1,59,0), (171,1,1,59,0), (190,4,1,103,0), (211,7,1,359,0), (304,2,1,283,0), (437,0,0,0,0), (466,1,1,59,0), (512,4,1,211,0), (513,2,1,79,0), (722,3,1,227,0), (798,4,1,443,0), (1026,1,1,79,0), (1124,22,1,31,0), (1159,2,1,223,0), (1311,0,0,0,0), (1330,3,1,359,0)]),
  (31, [(347,9,1,19,0), (437,1,1,127,0), (893,6,1,71,0), (920,3,1,107,0), (1311,1,1,71,0)]),
  (43, [(552,3,1,571,0), (621,3,1,631,0), (1311,2,1,139,0)]),
  (47, [(209,2,1,71,0), (589,3,1,71,0)]),
  (59, [(171,3,1,31,0), (266,2,1,131,0), (1311,7,1,151,0)]),
  (67, [(345,16,1,1327,0)]),
  (71, [(703,5,1,223,0), (713,13,1,191,0), (1265,1,1,199,0)]),
  (79, [(18,9,1,211,0), (437,4,1,31,0), (874,2,1,31,0)]),
  (83, [(184,3,1,599,0), (368,9,1,127,0), (589,7,1,47,0), (874,14,1,1499,0), (1311,3,1,31,0)]),
  (103, [(437,6,1,59,0), (1254,2,1,131,0)]),
  (107, []),
  (127, [(874,1,1,151,0)]),
  (131, [(399,6,1,911,0), (532,4,1,199,0), (798,3,1,911,0), (1311,3,1,83,0)]),
  (139, []),
  (151, [(248,7,1,331,0), (1311,2,1,103,0), (1330,6,1,31,0)]),
  (163, [(874,5,1,883,0), (1240,16,1,191,0), (1273,3,1,71,0)]),
  (167, [(52,3,1,71,0), (104,15,1,787,0), (115,1,1,163,0), (575,2,1,71,0)]),
  (179, [(437,1,1,31,0), (855,7,1,107,0), (1274,1,1,19,0), (1311,2,1,239,0)]),
  (191, [(437,3,1,103,0)]),
  (199, [(437,2,1,131,0), (621,3,1,71,0), (874,1,1,131,0), (1311,1,1,79,0)]),
  (211, [(668,2,1,19,0), (1197,1,1,883,0), (1311,2,1,79,0)]),
  (223, [(253,9,1,59,0), (437,1,1,127,0), (874,1,1,31,0)]),
  (227, []),
  (239, [(1311,1,1,107,0)]),
  (251, [(437,1,1,67,0), (817,13,1,67,0), (874,3,1,59,0)]),
  (263, [(713,2,1,43,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part0_ok : Checked (Cleared 28 1336 33344305 checks part0) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part28 : List Entry := [
  (271, [(133,3,1,71,0), (138,1,1,103,0), (760,2,1,163,0), (874,2,1,71,0)]),
  (283, [(589,3,1,887,0), (874,3,1,431,0), (1178,2,1,359,0), (1311,2,1,431,0)]),
  (307, [(196,1,1,59,0), (247,1,1,167,0)]),
  (311, [(252,1,1,139,0), (299,3,1,199,0)]),
  (331, [(391,6,1,419,0), (874,6,1,83,0), (920,1,1,67,0), (1104,4,1,199,0), (1311,3,1,31,0)]),
  (347, [(253,2,1,467,0), (506,1,1,467,0), (1242,3,1,31,0), (1258,17,1,83,0), (1273,1,1,443,0)]),
  (359, [(1035,6,1,467,0)]),
  (361, [(437,0,0,0,0), (443,4,1,227,0), (629,3,1,523,0), (644,4,1,347,0), (658,11,1,31,0), (828,3,1,79,0), (858,7,1,151,0), (989,2,1,107,0), (1246,8,1,1327,0), (1265,5,1,311,0), (1334,6,1,1171,0)]),
  (367, [(437,1,1,271,0), (874,1,1,199,0), (1311,1,1,859,0)]),
  (379, [(437,1,1,31,0), (1127,10,1,1747,0)]),
  (383, [(1311,1,1,647,0)]),
  (419, [(1311,7,1,167,0)]),
  (431, [(331,4,1,71,0)]),
  (437, [(18,3,4,67,107), (21,1,2,71,59), (28,13,3,163,263), (52,6,1,59,131), (62,3,2,179,79), (65,3,4,211,0), (93,2,3,179,0), (94,2,3,67,0), (95,0,0,0,0), (114,0,0,0,0), (121,1,1,67,71), (124,5,1,83,79), (134,10,2,47,0), (167,8,2,191,0), (187,3,2,331,0), (189,4,2,379,0), (190,0,0,0,0), (207,0,0,0,0), (216,7,1,71,0), (251,5,1,239,0), (261,7,1,479,0), (266,0,0,0,0), (280,6,1,547,0), (282,5,1,103,0), (285,0,0,0,0), (293,2,1,103,0), (309,6,1,107,0), (310,2,1,83,0), (311,10,1,83,0), (320,10,1,1123,0), (334,4,1,191,0), (345,0,0,0,0), (354,10,1,331,0), (359,7,1,139,0), (361,0,0,0,0), (397,1,1,199,0), (402,8,1,71,0), (403,3,1,431,0), (404,3,1,107,0), (406,1,1,211,0), (414,0,0,0,0), (423,7,1,131,0), (430,7,1,523,0), (438,5,1,463,0), (452,8,1,59,0), (454,1,1,83,0), (455,8,1,1579,0), (465,5,1,79,0), (492,2,1,139,0), (495,11,1,59,0), (497,1,1,499,0), (499,2,1,103,0), (516,4,1,67,0), (537,1,1,83,0), (538,1,1,239,0), (543,2,1,71,0), (564,11,1,43,0), (585,5,1,659,0), (589,0,0,0,0), (592,1,1,227,0), (593,1,1,631,0), (610,4,1,103,0), (627,0,0,0,0), (630,2,1,67,0), (640,5,1,1123,0), (669,5,1,919,0), (679,6,1,67,0), (703,0,0,0,0), (710,3,1,1091,0), (714,3,1,599,0), (716,2,1,811,0), (723,1,1,179,0), (726,5,1,311,0), (731,1,1,71,0), (741,0,0,0,0), (752,4,1,311,0), (757,2,1,379,0), (774,1,1,127,0), (779,0,0,0,0), (794,5,1,59,0), (817,0,0,0,0), (824,1,1,79,0), (826,11,1,83,0), (827,1,1,619,0), (841,4,1,431,0), (867,7,1,163,0), (868,5,1,347,0), (874,0,0,0,0), (910,4,1,1579,0), (912,0,0,0,0), (919,2,1,907,0), (920,0,0,0,0), (929,13,1,127,0), (931,0,0,0,0), (961,1,1,59,0), (965,2,1,67,0), (988,0,0,0,0), (1005,16,1,463,0), (1013,6,1,367,0), (1033,6,1,71,0), (1051,3,1,1031,0), (1053,8,1,211,0), (1054,2,1,1283,0), (1055,5,1,71,0), (1058,0,0,0,0), (1065,2,1,1091,0), (1082,3,1,191,0), (1096,8,1,139,0), (1103,7,1,587,0), (1117,2,1,103,0), (1128,10,1,347,0), (1137,6,1,139,0), (1144,4,1,199,0), (1146,4,1,127,0), (1151,1,1,643,0), (1160,1,1,563,0), (1196,0,0,0,0), (1220,2,1,103,0), (1229,5,1,1151,0), (1239,11,1,907,0), (1240,6,1,1931,0), (1268,2,1,151,0), (1271,8,1,563,0), (1295,1,1,283,0), (1298,1,1,79,0), (1305,2,1,787,0), (1315,1,1,59,0), (1333,7,1,151,0)]),
  (439, [(92,4,2,107,19), (437,4,1,71,0), (782,1,1,127,0)]),
  (443, [(874,2,1,127,0)]),
  (463, [(209,5,2,71,0), (418,3,1,311,0)]),
  (467, [(791,5,1,1063,0)]),
  (479, [(1311,14,1,103,0)]),
  (487, [(112,3,3,419,0), (1035,5,1,19,0)]),
  (491, []),
  (499, [(262,5,1,859,31)]),
  (503, [(874,2,1,67,0), (1064,3,1,419,0), (1225,2,1,83,0)]),
  (523, [(23,4,6,179,151)]),
  (529, [(245,1,2,491,0), (247,7,2,223,0), (418,9,1,31,0), (419,1,1,79,0), (494,6,1,107,0), (570,4,1,547,0), (589,6,1,47,0), (664,2,1,823,0), (893,1,1,71,0), (988,3,1,107,0), (1083,3,1,587,0), (1140,2,1,547,0), (1235,3,1,211,0), (1242,0,0,0,0)]),
  (547, [(1311,2,1,163,0), (1314,8,1,19,0)]),
  (563, [(323,3,2,71,0), (437,6,1,67,0), (515,2,1,283,0), (646,3,1,367,0), (1242,4,1,79,0), (1311,2,1,67,0)]),
  (571, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part28_ok : Checked (Cleared 28 1336 33344305 checks part28) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part56 : List Entry := [
  (587, [(69,3,3,71,83), (653,1,1,479,0)]),
  (589, [(29,5,6,131,59), (69,1,5,499,107), (138,2,3,131,0), (153,5,3,79,0), (161,3,3,67,0), (184,1,3,599,0), (207,6,2,59,0), (210,3,2,503,0), (228,0,0,0,0), (247,0,0,0,0), (253,8,2,67,0), (301,10,2,23,0), (319,4,2,103,0), (368,8,2,127,0), (376,13,1,191,0), (391,1,1,139,0), (459,6,1,71,0), (460,9,1,151,0), (499,8,1,491,0), (529,3,1,359,0), (564,7,1,83,0), (621,2,1,59,0), (634,3,1,71,0), (635,1,1,683,0), (667,1,1,151,0), (713,0,0,0,0), (736,4,1,127,0), (828,5,1,151,0), (846,3,1,823,0), (848,3,1,107,0), (874,0,0,0,0), (989,3,1,71,0), (1016,4,1,1103,0), (1079,2,1,67,0), (1093,2,1,59,0), (1100,7,1,1327,0), (1104,10,1,47,0), (1150,3,1,83,0), (1173,1,1,103,0), (1242,1,1,59,0), (1265,6,1,1511,0), (1268,7,1,347,0), (1311,0,0,0,0)]),
  (599, [(342,1,2,199,0), (621,1,1,383,0), (1311,1,1,71,0)]),
  (607, []),
  (619, [(52,2,5,59,131), (874,3,1,131,0)]),
  (631, [(168,3,3,71,0), (874,16,1,47,0)]),
  (643, [(247,4,2,227,0)]),
  (647, [(95,19,5,271,0), (368,3,2,167,0), (437,1,2,643,0)]),
  (659, [(437,2,2,863,0), (513,3,1,59,0), (708,1,1,47,0), (874,1,1,863,0), (1311,1,1,283,0)]),
  (683, [(989,2,1,239,0)]),
  (691, [(920,2,1,71,0), (988,1,1,71,0)]),
  (701, [(1311,1,1,191,0)]),
  (709, [(713,2,1,151,0), (1311,2,1,487,0)]),
  (713, [(5,4,3,251,499), (19,4,1,83,167), (34,6,3,71,59), (38,2,10,83,67), (52,1,7,139,71), (55,2,4,307,59), (57,6,3,211,79), (102,2,1,71,59), (104,10,6,787,0), (114,3,5,211,0), (133,1,5,71,0), (153,3,4,283,0), (208,5,3,787,0), (209,2,1,823,367), (228,8,3,271,0), (285,2,2,379,0), (310,0,0,0,0), (323,6,2,43,0), (329,4,1,131,79), (342,1,2,211,0), (412,3,2,607,0), (418,1,2,823,0), (475,20,1,167,127), (514,2,1,631,67), (608,1,1,139,0), (618,2,1,607,0), (620,0,0,0,0), (627,7,1,43,0), (670,2,1,71,0), (684,7,1,839,0), (717,3,1,83,0), (733,3,1,59,0), (760,2,1,331,0), (779,19,1,1487,0), (824,4,1,211,0), (826,1,1,67,0), (833,10,1,67,0), (836,2,1,1307,0), (874,0,0,0,0), (877,6,1,563,0), (908,13,1,463,0), (912,2,1,271,0), (931,4,1,443,0), (950,10,1,167,0), (972,2,1,103,0), (1026,5,1,191,0), (1028,1,1,631,0), (1045,4,1,71,0), (1049,1,1,127,0), (1051,2,1,131,0), (1094,1,1,67,0), (1102,4,1,307,0), (1140,6,1,43,0), (1159,2,1,151,0), (1178,0,0,0,0), (1187,4,1,71,0), (1197,4,1,839,0), (1216,1,1,479,0), (1235,3,1,239,0), (1258,3,1,67,0), (1292,8,1,79,0)]),
  (719, [(627,3,1,607,0), (1254,2,1,331,0)]),
  (727, [(1280,1,1,167,0)]),
  (733, [(722,4,1,619,0)]),
  (739, [(513,2,2,151,0), (517,1,2,251,0), (654,3,1,103,0), (874,2,1,211,0)]),
  (743, [(874,5,1,739,0), (950,2,1,83,0), (1311,4,1,439,0)]),
  (751, [(1311,4,1,103,0)]),
  (757, [(5,1,9,59,107)]),
  (761, []),
  (769, []),
  (773, [(989,5,1,107,0)]),
  (787, [(1311,2,1,1531,0)]),
  (797, [(322,13,3,911,0), (644,7,2,179,0)]),
  (809, [(529,2,2,1031,0), (874,3,1,43,0)]),
  (811, [(494,1,2,563,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part56_ok : Checked (Cleared 28 1336 33344305 checks part56) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part84 : List Entry := [
  (817, [(30,2,3,79,499), (40,9,2,107,691), (69,9,6,71,79), (92,1,8,283,0), (207,3,2,71,79), (289,7,3,307,0), (322,3,3,163,0), (414,2,1,263,79), (437,0,0,0,0), (483,2,2,163,0), (505,1,2,67,0), (506,2,2,103,0), (552,7,2,179,0), (575,1,2,151,0), (589,0,0,0,0), (598,4,2,883,0), (621,1,2,71,0), (769,10,1,883,0), (782,11,1,31,0), (805,4,1,79,0), (855,0,0,0,0), (874,0,0,0,0), (998,7,1,103,0), (1138,4,1,163,0), (1178,0,0,0,0), (1288,3,1,179,0)]),
  (821, [(124,16,6,191,0), (966,1,1,83,0)]),
  (823, [(1311,10,1,79,0)]),
  (827, [(19,3,3,163,71), (38,3,3,43,83), (1196,4,1,163,0), (1311,1,1,191,0)]),
  (829, [(179,1,3,827,31), (779,2,1,23,0), (1311,4,1,83,0)]),
  (839, [(874,2,1,71,0), (1159,1,1,599,0)]),
  (853, []),
  (857, [(219,4,3,139,59), (855,2,1,139,0), (874,7,1,163,0)]),
  (859, [(798,3,2,443,0)]),
  (863, [(437,1,2,139,0)]),
  (877, [(926,7,1,1307,0)]),
  (881, []),
  (883, [(1102,2,1,439,0), (1219,3,1,67,0), (1311,1,1,71,0)]),
  (887, [(115,2,2,331,163)]),
  (893, [(99,5,7,467,59), (207,4,5,107,0), (232,2,1,127,131), (258,13,1,23,191), (322,4,1,79,163), (331,2,3,71,0), (345,7,3,151,0), (413,3,3,463,0), (430,7,3,691,0), (437,0,0,0,0), (464,1,2,127,0), (475,0,0,0,0), (483,5,2,151,0), (506,1,2,179,0), (667,5,2,331,0), (744,3,2,1163,0), (765,3,2,71,0), (828,1,2,107,0), (874,0,0,0,0), (920,10,1,131,0), (1045,0,0,0,0), (1081,0,0,0,0), (1116,2,1,1163,0), (1173,7,1,107,0), (1174,2,1,83,0), (1273,0,0,0,0), (1290,4,1,179,0)]),
  (907, [(874,2,2,179,0), (1045,7,1,79,0)]),
  (911, [(437,3,1,631,359), (1235,1,1,1103,0)]),
  (919, [(494,8,2,31,0)]),
  (929, [(228,5,5,67,0), (456,4,3,31,0), (828,1,2,1039,0), (959,11,1,151,0), (1219,2,1,19,0)]),
  (937, [(115,2,7,71,163)]),
  (941, [(19,2,7,211,107), (874,5,2,67,0)]),
  (947, [(1317,3,1,263,0)]),
  (953, [(437,1,3,751,0), (1159,1,1,71,0)]),
  (961, [(437,1,3,163,0), (528,6,2,59,0), (779,1,2,83,0), (874,3,2,211,0), (1196,7,1,251,0), (1259,2,1,23,0), (1311,2,1,211,0)]),
  (967, [(1083,11,1,179,0)]),
  (971, [(414,4,3,59,0), (874,2,2,67,0)]),
  (977, [(184,8,6,283,0), (494,1,3,59,0)]),
  (983, [(437,21,2,211,43), (874,12,1,547,43), (1311,7,1,211,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part84_ok : Checked (Cleared 28 1336 33344305 checks part84) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part112 : List Entry := [
  (989, [(57,1,6,59,379), (123,5,1,163,131), (152,9,4,547,263), (238,10,1,103,59), (240,15,1,263,271), (259,1,2,71,307), (266,2,4,131,0), (304,7,2,1567,263), (342,4,1,547,379), (399,1,3,283,0), (437,0,0,0,0), (494,3,3,83,0), (507,3,3,67,0), (532,1,2,131,0), (556,5,1,1091,67), (589,2,1,59,107), (620,5,2,211,0), (684,2,2,547,0), (714,7,2,911,0), (724,7,2,199,0), (741,2,2,83,0), (798,3,2,151,0), (836,2,2,1223,0), (855,2,2,127,0), (893,3,2,463,0), (931,17,2,31,0), (950,2,2,523,0), (969,1,2,71,0), (1026,3,2,199,0), (1081,0,0,0,0), (1083,5,1,251,0), (1204,0,0,0,0), (1235,2,1,227,0), (1292,2,1,179,0), (1330,2,1,67,0)]),
  (991, [(678,4,2,967,0), (1311,3,1,311,0)]),
  (997, [(152,2,1,107,103), (344,1,4,59,0), (874,3,2,43,0)]),
  (1009, [(437,1,3,431,0), (736,1,2,223,0)]),
  (1013, [(437,4,1,983,131), (1045,9,2,127,0)]),
  (1019, []),
  (1021, [(1178,6,1,2063,0)]),
  (1031, [(115,1,4,83,127), (817,1,1,79,107), (969,4,2,367,0)]),
  (1033, []),
  (1039, [(513,1,3,107,0)]),
  (1049, [(437,2,1,1123,59), (994,5,2,1039,0)]),
  (1051, [(323,6,1,107,199)]),
  (1061, [(152,4,1,1163,31), (874,7,2,79,0)]),
  (1063, []),
  (1069, [(76,2,5,967,443), (589,4,3,23,0), (830,6,2,1487,0), (1273,13,1,59,0)]),
  (1081, [(5,12,6,83,127), (76,6,1,379,79), (112,2,6,127,419), (114,1,1,859,71), (178,8,8,191,0), (193,5,1,59,131), (248,2,6,331,0), (305,2,5,163,0), (342,4,4,919,0), (386,3,4,331,0), (417,9,4,67,0), (475,1,3,83,0), (483,0,0,0,0), (494,8,3,631,0), (513,4,3,83,0), (532,2,3,1031,0), (554,3,2,79,71), (570,2,3,67,0), (589,1,3,887,0), (646,4,2,71,0), (684,2,2,919,0), (703,3,2,239,0), (741,6,2,31,0), (779,1,2,307,0), (806,5,2,431,0), (874,0,0,0,0), (931,1,2,199,0), (999,11,2,67,0), (1026,2,2,83,0), (1058,0,0,0,0), (1083,1,2,59,0), (1088,8,2,859,0), (1102,2,1,59,83), (1121,5,2,103,0), (1140,1,2,67,0), (1178,1,2,359,0), (1196,0,0,0,0), (1235,1,2,71,0), (1311,0,0,0,0), (1330,3,1,211,0)]),
  (1087, [(332,4,4,167,0), (498,6,1,67,131), (1311,1,1,691,0)]),
  (1091, [(209,7,4,31,151), (874,1,2,31,0)]),
  (1093, [(483,6,3,139,0)]),
  (1097, [(780,6,2,2039,0)]),
  (1103, [(380,5,1,523,31), (713,1,1,787,199), (874,6,2,79,0), (1045,1,2,167,0)]),
  (1109, [(552,1,3,83,0), (603,1,1,619,107)]),
  (1117, [(437,2,4,59,0)]),
  (1121, [(184,2,2,263,191), (205,1,7,67,0), (230,2,6,103,0), (414,1,3,71,107), (453,4,4,307,0), (806,2,2,67,0), (1300,10,2,683,0), (1334,3,2,251,0)]),
  (1123, [(437,1,4,31,0), (527,3,3,107,0), (1311,3,2,67,0)]),
  (1129, [(689,5,3,1523,0), (1017,8,1,79,67), (1026,1,2,79,0)]),
  (1151, [(399,1,4,59,0), (956,5,2,211,0)]),
  (1153, [(437,2,4,31,0), (1023,6,2,311,0), (1178,1,1,1543,479)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part112_ok : Checked (Cleared 28 1336 33344305 checks part112) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part140 : List Entry := [
  (1163, [(513,1,3,59,0), (1216,5,2,227,0)]),
  (1171, [(1007,3,2,179,0), (1081,2,2,127,0), (1311,2,2,1499,0)]),
  (1181, [(874,3,2,103,0), (1064,1,2,67,0)]),
  (1187, [(868,5,2,547,0)]),
  (1193, [(377,3,2,191,139)]),
  (1201, [(437,4,1,223,79), (1081,3,2,43,0)]),
  (1213, [(684,2,3,347,0)]),
  (1217, [(396,10,3,283,31)]),
  (1223, [(437,1,2,67,83), (782,4,3,59,0), (1063,1,2,59,0)]),
  (1229, [(714,1,3,599,0)]),
  (1231, [(713,1,2,47,79), (1074,2,2,227,0)]),
  (1237, [(243,6,2,83,463), (598,7,1,787,647)]),
  (1249, [(375,6,3,1747,71), (874,5,2,1307,0), (958,4,1,47,199), (1158,5,2,103,0)]),
  (1259, [(189,2,3,827,487), (684,1,3,67,0)]),
  (1273, [(240,2,8,179,0), (322,7,6,167,0), (589,0,0,0,0), (851,7,3,199,0), (989,2,2,1447,0), (1138,2,1,103,251), (1150,1,1,127,131), (1242,3,2,139,0)]),
  (1277, [(115,2,2,467,127), (1311,4,2,991,0)]),
  (1279, [(368,1,5,131,0), (437,3,1,311,691), (1311,1,2,311,0)]),
  (1283, [(266,3,3,1019,79), (816,21,1,19,67), (874,3,3,59,0), (1007,5,2,467,0), (1311,2,2,59,0)]),
  (1289, [(19,5,4,863,79), (104,7,2,1327,787), (208,10,1,71,787), (437,4,1,1607,103)]),
  (1291, [(19,4,1,383,79)]),
  (1297, [(437,1,5,167,0)]),
  (1301, [(477,1,1,83,19), (644,3,1,67,227)]),
  (1303, [(566,1,4,491,0), (713,5,3,83,0), (1268,10,2,23,0)]),
  (1307, [(437,1,5,71,0), (1069,1,2,19,0)]),
  (1319, [(437,1,5,211,0), (690,11,3,107,0)]),
  (1321, [(19,1,1,751,47)]),
  (1327, [(299,1,1,211,67)]),
  (1333, [(233,3,9,179,0), (437,7,2,647,107), (460,1,1,19,919), (532,6,1,107,571), (552,4,2,19,59), (690,5,3,431,0), (798,3,3,383,0), (874,6,1,631,107), (893,2,1,83,163), (920,6,3,47,0), (931,3,3,103,0), (1035,9,1,607,67), (1051,2,2,823,0), (1311,3,2,71,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part140_ok : Checked (Cleared 28 1336 33344305 checks part140) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part168 : List Entry := [
  (1349, [(9,5,4,223,211), (124,6,16,191,0), (161,4,2,467,691), (215,7,9,443,151), (496,3,4,239,0), (618,2,4,151,0), (653,1,2,787,167), (777,4,1,439,139), (782,1,3,59,0), (874,0,0,0,0), (1025,2,2,83,0), (1101,6,2,347,0), (1147,1,2,79,0), (1196,12,2,59,0), (1242,4,2,283,0)]),
  (1357, [(25,10,5,367,827), (171,1,2,131,971), (209,2,1,599,127), (217,2,2,383,67), (252,1,2,139,263), (323,2,7,71,0), (346,8,6,419,0), (399,5,1,71,167), (436,1,4,151,83), (437,0,0,0,0), (494,1,5,251,0), (554,7,4,31,0), (570,3,4,67,0), (779,3,3,107,0), (831,6,1,859,83), (874,0,0,0,0), (915,3,3,379,0), (988,5,3,199,0), (1197,11,2,67,0), (1292,9,2,31,0), (1335,3,2,139,0)]),
  (1361, [(368,2,5,571,59), (873,5,1,167,67)]),
  (1367, [(285,1,2,479,127)]),
  (1373, [(216,1,3,359,59), (380,4,1,563,151)]),
  (1381, [(552,1,1,83,43)]),
  (1399, [(19,8,5,139,311), (23,1,2,283,719), (456,1,2,23,523), (644,5,3,839,71)]),
  (1409, [(437,2,3,127,67), (1311,2,1,163,67)]),
  (1423, [(506,1,1,431,71)]),
  (1427, [(475,3,1,59,71)]),
  (1429, [(552,1,1,859,571), (589,3,1,67,463), (730,1,2,31,487), (1178,3,1,79,643)]),
  (1433, [(437,4,2,71,83), (1311,2,2,139,0)]),
  (1439, [(897,4,3,31,0)]),
  (1447, [(228,1,1,59,199), (437,6,2,67,163)]),
  (1451, [(437,1,6,47,0)]),
  (1453, [(304,3,1,31,563), (608,2,4,59,0), (874,7,3,107,0), (897,1,3,367,0)]),
  (1457, [(57,1,13,131,383), (69,4,3,139,823), (138,2,4,139,43), (171,5,5,859,499), (239,13,1,271,839), (322,8,8,911,0), (437,1,6,43,0), (513,5,5,59,0), (667,1,4,283,0), (777,1,3,223,0), (874,1,3,251,0), (920,2,1,19,79), (966,3,3,179,0), (1311,1,2,103,0)]),
  (1459, [(437,1,6,191,0), (760,8,4,1571,0)]),
  (1471, []),
  (1481, [(133,8,2,599,131), (437,1,6,31,0)]),
  (1483, [(23,3,2,439,19), (391,2,3,59,83)]),
  (1487, [(323,2,1,31,151), (437,4,2,503,79), (646,1,1,31,499), (765,1,4,71,0), (874,2,1,503,79), (1173,1,3,31,0)]),
  (1489, [(69,2,2,71,311), (215,5,11,443,151), (437,12,3,1723,251), (874,6,3,1723,0), (1273,2,1,139,439), (1311,4,1,1723,251)]),
  (1493, []),
  (1499, [(931,3,3,107,0)]),
  (1501, [(46,4,7,71,359), (69,7,11,911,83), (93,6,11,179,71), (253,1,1,131,599), (322,3,1,59,359), (345,4,3,787,443), (375,4,5,1747,71), (604,6,3,811,383), (690,2,4,787,0), (933,1,2,163,59), (1035,6,1,1871,443), (1135,10,3,59,0), (1183,8,3,2731,0)]),
  (1511, [(437,21,1,2551,227), (1311,7,2,2551,0)]),
  (1523, [(437,2,3,311,251), (874,1,3,311,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part168_ok : Checked (Cleared 28 1336 33344305 checks part168) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part196 : List Entry := [
  (1531, [(874,1,3,647,0), (950,9,1,139,67)]),
  (1541, [(200,3,4,199,151), (239,5,4,659,103), (266,8,1,599,59), (283,5,2,1831,971), (380,11,7,431,0), (475,5,6,479,0), (482,1,3,71,59), (589,1,4,103,79), (637,7,5,167,0), (961,7,1,271,367), (1102,1,1,487,151), (1140,4,3,131,0), (1161,1,3,347,0), (1311,0,0,0,0)]),
  (1543, [(133,21,4,31,907), (437,1,3,31,67), (874,5,3,311,0), (1140,1,2,79,467)]),
  (1549, [(437,4,6,71,0), (874,2,3,71,0)]),
  (1553, [(23,4,7,167,439), (412,2,2,43,607), (1054,1,3,19,0)]),
  (1559, [(667,10,2,151,107)]),
  (1567, []),
  (1571, [(627,5,2,463,131), (1265,3,3,311,0)]),
  (1577, [(23,16,1,379,919), (115,8,4,107,619), (337,4,7,107,59), (674,2,4,107,0), (690,4,1,491,227), (817,0,0,0,0), (1058,9,3,131,0), (1104,2,3,1031,0), (1288,2,3,1759,0)]),
  (1579, []),
  (1583, []),
  (1597, [(817,3,1,239,263), (1311,3,1,571,31)]),
  (1601, [(380,7,2,971,31), (437,3,5,307,367), (513,5,4,43,227), (646,3,3,103,31)]),
  (1607, [(437,14,1,47,131), (703,6,3,271,31), (874,7,4,47,0), (1292,6,2,179,23)]),
  (1609, [(368,6,3,167,211), (456,5,5,31,71), (760,1,3,191,71), (912,18,4,23,0)]),
  (1613, []),
  (1619, [(560,2,2,79,643)]),
  (1621, [(464,1,5,59,107), (874,5,4,1327,0)]),
  (1627, [(874,4,2,127,79)]),
  (1633, [(68,2,5,163,167), (76,2,4,467,1303), (152,1,2,467,1303), (172,3,3,347,163), (228,1,3,83,211), (282,6,7,359,827), (344,9,8,31,59), (380,2,1,127,79), (418,3,1,487,1279), (506,0,0,0,0), (513,2,3,419,359), (519,3,1,347,83), (570,2,3,967,227), (577,12,6,59,0), (760,1,2,127,151), (817,2,4,587,0), (893,2,4,811,0), (940,1,4,1171,0), (1102,2,3,59,0), (1216,2,2,191,443)]),
  (1637, []),
  (1657, [(437,4,5,31,823), (874,2,4,31,0)]),
  (1663, [(437,2,2,127,107), (546,4,6,239,0), (874,1,1,127,107), (1292,3,2,1087,151)]),
  (1667, [(376,6,8,191,0), (437,1,1,31,227), (690,1,5,71,0)]),
  (1669, [(874,3,3,43,179)]),
  (1693, [(266,6,3,599,59), (370,6,9,103,0), (713,5,5,43,0)]),
  (1697, [(551,1,3,163,31), (1311,1,2,79,83)]),
  (1699, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part196_ok : Checked (Cleared 28 1336 33344305 checks part196) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part224 : List Entry := [
  (1709, [(742,2,1,263,127)]),
  (1721, [(621,1,3,79,103), (805,7,2,43,67)]),
  (1723, [(310,2,6,23,227), (437,12,1,1051,1091)]),
  (1733, [(713,16,1,503,107), (874,1,4,691,0), (1173,2,3,67,0)]),
  (1741, [(703,3,3,127,31)]),
  (1747, [(690,3,5,431,0), (966,2,4,379,0)]),
  (1753, [(304,7,1,439,271), (1104,7,1,67,31), (1288,4,1,83,1163)]),
  (1759, []),
  (1777, [(437,1,5,383,787), (627,6,4,2447,59), (1097,8,1,19,1171), (1254,3,2,2447,59)]),
  (1783, [(266,5,4,163,131)]),
  (1787, [(437,1,2,719,1303), (570,1,4,967,227), (817,2,3,59,79), (850,1,1,71,607), (874,5,1,1759,1303)]),
  (1789, [(644,1,1,331,439)]),
  (1801, [(874,2,5,311,0)]),
  (1811, [(874,9,5,31,0)]),
  (1817, [(136,1,2,83,919), (247,4,9,131,59), (323,6,4,67,367), (450,3,4,359,887), (461,6,4,263,103), (475,3,8,191,0), (494,2,8,131,0), (541,9,1,1019,67), (544,6,3,59,131), (646,3,2,67,367), (771,2,5,107,0), (779,6,1,31,1151), (782,0,0,0,0), (811,3,2,1279,71), (858,3,5,151,0), (874,0,0,0,0), (893,2,5,71,0), (903,3,4,71,0), (931,7,4,127,0), (1007,1,4,107,0), (1064,1,2,151,271), (1330,2,3,167,0)]),
  (1823, [(380,1,1,227,523), (437,1,2,1291,211)]),
  (1829, [(207,1,8,359,67), (322,1,2,79,71), (400,6,8,743,71), (414,9,4,139,67), (483,1,4,103,163), (1081,3,4,191,0), (1211,2,1,19,167), (1311,2,1,71,199)]),
  (1831, [(437,2,2,167,79)]),
  (1847, [(161,2,11,139,151), (342,4,4,1559,43), (437,3,4,191,307), (874,3,2,2287,307), (1311,1,3,191,0)]),
  (1849, [(209,1,3,163,491), (874,2,5,751,0), (1054,1,2,499,83), (1066,1,4,607,0), (1311,2,3,67,0)]),
  (1861, [(575,2,3,347,311), (608,3,5,31,367), (874,2,4,431,43), (1159,2,3,67,31)]),
  (1867, []),
  (1871, [(391,1,6,179,331), (836,2,3,67,811), (1311,3,1,127,43)]),
  (1873, [(359,1,3,127,139)]),
  (1877, [(437,3,2,71,107), (1173,8,4,83,0)]),
  (1879, []),
  (1889, [(437,1,9,347,0), (893,7,1,379,1223)]),
  (1901, [(80,3,1,1291,107), (437,3,1,107,59)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part224_ok : Checked (Cleared 28 1336 33344305 checks part224) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part252 : List Entry := [
  (1907, [(551,4,2,59,83), (713,5,6,587,0), (874,5,5,163,0), (1178,1,4,71,0)]),
  (1909, [(38,2,2,107,1187), (93,3,1,691,59), (152,1,1,347,59), (171,6,1,431,127), (228,1,7,191,79), (294,8,2,691,1319), (551,1,1,311,223), (570,1,7,271,0), (589,3,7,1571,0), (646,1,2,71,103), (722,4,6,179,0), (869,3,3,739,67), (887,1,1,2083,107), (931,5,5,127,0), (973,4,5,67,0), (1016,4,4,103,0)]),
  (1913, [(266,2,1,367,619), (874,2,1,547,347), (943,2,2,211,107)]),
  (1931, [(437,1,2,239,83), (1311,4,4,2687,0)]),
  (1933, [(874,2,4,1439,67)]),
  (1949, [(232,3,3,191,59), (266,2,6,523,191), (464,2,2,1759,211)]),
  (1951, [(69,6,1,31,191), (215,1,3,1091,443), (437,1,5,983,359), (874,1,5,59,0), (1273,3,4,271,0)]),
  (1957, [(345,4,13,1327,0), (464,5,1,499,71), (659,5,7,107,0), (668,2,7,487,0), (993,2,1,379,1039), (1058,2,1,163,67), (1081,2,2,239,107)]),
  (1973, [(380,8,1,479,23), (828,1,2,223,131), (874,4,2,227,59), (1242,4,3,1291,67), (1311,1,4,191,0)]),
  (1979, [(211,1,9,83,47), (266,2,7,163,131)]),
  (1987, [(149,8,8,163,31), (570,3,1,43,67), (828,3,4,43,79)]),
  (1993, [(380,1,1,1907,71), (1330,2,4,79,0)]),
  (1997, [(93,4,1,151,691), (1311,1,4,1667,0)]),
  (1999, [(57,8,9,31,67), (874,3,5,311,0), (1064,2,1,1031,743)]),
  (2003, []),
  (2011, [(513,6,1,251,739), (1311,3,2,107,31)]),
  (2017, [(209,9,7,43,139), (1311,3,4,1447,0)]),
  (2021, [(161,2,5,2011,71), (400,4,10,743,71), (437,2,3,31,151), (776,4,1,19,163), (813,9,2,887,59), (874,1,6,31,0), (897,10,3,127,19), (1127,5,4,151,0), (1173,5,4,31,0), (1178,3,2,23,139), (1311,2,1,59,151)]),
  (2027, [(1140,1,4,31,0)]),
  (2029, [(235,1,11,191,211), (437,4,6,31,83), (1104,3,1,523,31)]),
  (2033, [(276,2,2,103,719), (450,1,6,359,887), (582,5,2,251,223), (589,0,0,0,0), (880,2,2,167,83), (989,4,5,631,0), (1173,3,1,179,67), (1216,0,0,0,0), (1254,0,0,0,0)]),
  (2039, [(247,1,1,131,307)]),
  (2053, [(437,1,2,31,83), (759,1,1,67,1051)]),
  (2063, [(133,5,9,79,31), (172,1,7,19,347), (344,4,13,31,59), (1273,6,4,31,0)]),
  (2069, [(57,2,3,31,71), (874,1,6,59,0), (1311,4,4,491,0)]),
  (2077, [(460,3,3,71,103), (575,5,6,43,479), (836,6,4,151,59), (869,6,6,71,0), (874,2,1,2423,359), (1150,6,3,1951,479)]),
  (2081, [(171,2,2,1091,71)]),
  (2083, [(437,2,11,31,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part252_ok : Checked (Cleared 28 1336 33344305 checks part252) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part280 : List Entry := [
  (2087, [(437,9,8,31,67)]),
  (2089, [(798,3,3,331,31), (817,2,4,443,431)]),
  (2099, [(414,6,3,79,31), (442,2,4,1091,607), (690,4,2,59,191)]),
  (2111, [(316,2,1,23,487), (897,1,2,607,59)]),
  (2113, [(304,1,4,59,211)]),
  (2129, [(874,1,6,367,0), (920,13,2,3659,127)]),
  (2131, [(817,8,2,83,71)]),
  (2137, [(855,5,1,1483,83), (874,1,5,71,167), (1121,8,2,71,43)]),
  (2141, [(437,8,5,1051,1091), (608,3,1,67,59), (1216,2,5,1427,0)]),
  (2143, [(598,4,1,239,167), (817,7,7,67,0)]),
  (2153, [(589,2,1,139,79), (966,3,2,239,79), (1178,1,4,139,43), (1311,3,2,887,199)]),
  (2161, [(380,1,8,971,31)]),
  (2179, [(76,5,5,431,947), (138,2,2,331,311), (240,3,2,2099,263), (713,10,2,163,79)]),
  (2201, [(247,3,1,23,311), (437,6,8,43,67), (494,2,3,43,271), (798,2,1,67,59), (988,1,2,43,107), (994,0,0,0,0), (1150,3,4,59,79), (1235,3,1,383,211), (1311,2,3,43,131)]),
  (2203, []),
  (2207, [(676,3,1,839,31), (1127,4,1,71,271)]),
  (2209, [(665,1,1,691,163), (1173,2,5,19,0)]),
  (2213, [(90,1,6,107,103), (475,10,11,167,127), (552,1,1,2087,107), (589,8,2,179,43), (794,2,1,107,23), (950,5,6,167,0)]),
  (2221, [(437,4,6,47,107), (532,3,4,31,223), (897,1,1,419,71), (1216,3,5,1087,0)]),
  (2237, [(78,7,1,67,23), (437,11,12,211,43), (713,6,5,1951,103), (874,7,6,547,43)]),
  (2239, [(760,2,2,2251,79), (1325,1,5,59,0)]),
  (2243, [(437,1,7,71,251), (876,8,2,499,31), (931,13,1,3307,79)]),
  (2251, [(646,1,1,79,103)]),
  (2267, [(26,2,1,691,911), (437,5,1,199,1871)]),
  (2269, [(76,5,1,127,211), (437,2,4,31,103), (874,1,2,31,103), (1121,4,3,191,419)]),
  (2273, [(589,4,1,487,107), (1012,1,1,103,1831)]),
  (2281, [(58,2,5,31,199), (874,5,6,67,127)]),
  (2287, [(1296,1,5,59,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part280_ok : Checked (Cleared 28 1336 33344305 checks part280) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part308 : List Entry := [
  (2293, [(506,6,2,439,139), (1265,4,1,3011,1823), (1311,6,3,71,359)]),
  (2297, [(464,2,6,967,59)]),
  (2309, [(26,8,1,31,79), (200,4,6,211,139), (418,1,2,67,727), (874,1,7,331,0)]),
  (2311, [(437,1,3,107,227), (1104,3,1,263,31)]),
  (2333, [(437,1,14,179,0), (1311,3,5,163,0)]),
  (2339, [(38,6,1,107,787), (152,2,1,83,59), (1081,2,1,139,71)]),
  (2341, [(736,2,2,211,587)]),
  (2347, [(368,2,14,223,503)]),
  (2351, [(437,2,5,647,911), (1311,8,4,1663,59)]),
  (2357, []),
  (2369, [(19,1,4,383,347), (73,15,2,1279,991), (133,4,4,463,2239), (202,5,9,59,1607), (217,13,7,79,67), (228,1,10,107,139), (304,6,4,191,359), (409,4,2,79,71), (437,0,0,0,0), (578,1,6,83,179), (589,2,3,487,263), (795,3,4,691,131), (817,2,3,503,71), (987,1,2,971,647), (1140,1,2,1327,139), (1330,13,3,31,151)]),
  (2371, []),
  (2377, [(437,1,2,167,1531), (1288,5,2,503,71), (1311,2,5,563,0)]),
  (2381, [(874,1,3,31,811)]),
  (2383, [(209,4,1,1303,1531), (437,3,1,71,1511)]),
  (2389, [(460,1,2,179,967), (608,4,11,211,0), (779,4,4,983,67), (1216,2,6,211,0), (1311,5,2,739,307)]),
  (2393, [(152,8,1,107,43)]),
  (2399, [(120,3,3,2239,151), (437,8,6,31,263), (589,7,2,67,523), (598,2,1,107,191)]),
  (2411, []),
  (2413, [(106,2,9,71,59), (230,4,4,103,383), (529,5,1,59,151), (575,12,7,2251,83), (617,3,4,131,139), (793,2,2,599,151), (794,3,3,1163,199), (874,0,0,0,0), (1005,13,3,163,191), (1104,1,5,1087,643), (1150,6,6,2251,0), (1190,8,1,1759,59), (1288,1,2,59,727), (1311,0,0,0,0)]),
  (2417, [(437,6,2,103,67), (759,4,9,431,0), (988,9,4,31,379), (1007,3,1,59,2027)]),
  (2423, [(437,1,2,83,139), (759,1,2,47,67), (1102,1,3,1579,439), (1150,5,3,599,127)]),
  (2437, []),
  (2441, [(817,2,3,1451,1283)]),
  (2447, [(437,8,15,467,0), (1035,4,5,659,607)]),
  (2449, [(38,7,2,43,139), (92,7,2,463,19), (331,6,10,43,127), (346,2,5,71,419), (759,2,3,251,1231), (1311,1,1,83,419), (1324,4,5,59,0)]),
  (2459, [(544,1,1,79,211), (828,6,1,79,227), (1081,1,2,31,59), (1103,3,6,79,0), (1311,2,5,43,0)]),
  (2461, [(150,3,1,1579,71), (266,2,1,727,887), (288,10,2,311,71), (323,1,2,419,263), (418,1,4,71,811), (436,3,4,139,83), (532,1,1,727,67), (572,1,2,59,71), (589,3,3,71,1627), (672,2,4,67,503), (678,1,6,2179,19), (697,4,10,179,0), (836,3,2,131,811), (940,1,5,1523,503), (1045,4,5,571,139), (1058,0,0,0,0), (1083,2,7,163,0), (1273,1,3,359,83), (1335,3,5,227,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part308_ok : Checked (Cleared 28 1336 33344305 checks part308) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part336 : List Entry := [
  (2467, [(280,6,3,107,283), (437,4,7,647,59), (874,2,8,647,0), (1311,2,6,167,0)]),
  (2473, [(874,8,4,151,211)]),
  (2477, []),
  (2489, [(115,1,3,151,59), (150,2,2,1579,71), (151,4,1,571,83), (161,2,3,379,83), (361,0,0,0,0), (368,11,7,199,619), (828,13,6,107,307), (1088,3,7,859,0), (1209,2,3,107,179)]),
  (2503, [(1081,4,5,1231,67), (1122,5,7,211,0)]),
  (2521, []),
  (2531, [(817,1,1,103,419)]),
  (2537, [(437,4,7,503,71), (1311,2,6,523,0)]),
  (2539, [(1311,2,1,71,139)]),
  (2543, [(1311,1,4,107,31)]),
  (2549, [(285,1,7,79,67)]),
  (2551, [(627,8,10,71,127)]),
  (2557, []),
  (2573, [(266,14,5,367,107), (437,4,11,47,131), (678,1,1,719,587), (874,2,9,47,0), (969,2,1,331,359), (1061,2,4,191,1619), (1311,2,5,67,59)]),
  (2579, [(930,6,7,131,647)]),
  (2591, []),
  (2593, [(874,11,1,167,79), (1311,1,6,107,0)]),
  (2609, [(437,10,1,31,59), (665,2,1,79,251), (1189,1,7,263,0)]),
  (2617, [(23,1,5,31,239), (92,2,16,71,103)]),
  (2621, [(874,2,1,31,79)]),
  (2633, [(92,3,4,659,463)]),
  (2641, [(71,8,1,199,251), (120,1,1,503,59), (329,3,7,431,59), (589,0,0,0,0), (729,8,7,131,67), (759,2,1,467,619), (851,4,1,643,1607), (858,1,1,271,83), (1058,2,2,283,179), (1081,3,7,59,0), (1191,3,7,211,0), (1200,2,3,1583,131), (1219,2,5,163,251)]),
  (2647, [(437,2,11,1051,1091), (479,12,6,307,347), (646,1,5,79,59), (1033,5,3,67,659)]),
  (2657, []),
  (2659, [(1123,1,2,1087,223)]),
  (2663, [(115,3,5,47,59), (437,1,4,67,1871), (893,6,3,1523,311)]),
  (2671, []),
  (2677, [(437,5,7,31,107)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part336_ok : Checked (Cleared 28 1336 33344305 checks part336) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part364 : List Entry := [
  (2683, [(368,4,1,743,43), (401,2,5,887,359), (962,6,2,563,1439), (1150,1,7,1039,0)]),
  (2687, [(361,3,3,79,139), (874,4,6,983,1151), (1121,2,5,191,419)]),
  (2689, [(133,3,1,83,67), (437,2,3,227,59), (1311,4,1,71,59)]),
  (2693, [(437,1,2,727,587), (950,3,1,67,43)]),
  (2699, []),
  (2707, [(138,1,4,227,151), (874,2,3,83,127), (969,7,1,163,131), (1159,4,2,367,23)]),
  (2711, [(209,2,1,67,59)]),
  (2713, [(184,2,5,179,1259)]),
  (2719, [(401,1,1,31,103), (627,4,4,311,347), (920,4,3,2551,151), (1311,5,7,67,0)]),
  (2729, [(138,1,4,67,151)]),
  (2731, [(1102,1,8,31,0)]),
  (2741, []),
  (2749, [(23,7,2,223,467), (437,9,1,31,79), (1311,3,1,31,67)]),
  (2753, []),
  (2767, [(874,1,4,311,347), (1271,2,1,599,83)]),
  (2773, [(76,1,3,83,1367), (95,4,4,131,271), (190,2,2,131,271), (624,1,14,43,0), (851,1,6,127,79), (992,8,2,71,19)]),
  (2777, [(209,1,2,31,83), (418,2,1,827,83), (836,1,7,827,59)]),
  (2789, [(966,2,1,1327,31), (1311,1,4,839,31)]),
  (2791, [(161,1,10,43,683), (322,4,5,487,683), (874,1,1,283,163)]),
  (2797, [(554,5,6,1187,83), (826,1,11,83,0), (1311,6,2,151,683)]),
  (2801, []),
  (2803, []),
  (2819, [(314,1,3,263,1171), (690,2,4,83,571), (989,2,4,79,67)]),
  (2833, [(803,1,3,71,751)]),
  (2837, []),
  (2843, [(23,1,1,743,79), (418,1,1,859,79), (684,3,3,163,911), (874,4,11,1499,0), (1311,7,7,127,0)]),
  (2851, [(361,3,3,59,2179), (836,3,10,1279,347), (920,1,7,443,71)]),
  (2857, [(437,6,1,71,251), (792,3,4,307,283)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part364_ok : Checked (Cleared 28 1336 33344305 checks part364) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part392 : List Entry := [
  (2861, [(874,2,3,139,263), (1150,4,6,71,587)]),
  (2869, [(23,1,1,739,59), (410,5,3,883,1447), (414,5,4,71,79), (432,1,7,919,139), (582,5,3,487,383), (648,5,5,2399,379), (690,3,2,71,59), (713,6,2,367,523), (864,2,9,223,439), (966,6,1,131,67), (1005,1,3,71,103), (1058,2,1,67,103), (1127,6,1,59,191)]),
  (2879, [(57,7,8,2027,71), (76,4,2,199,83), (897,1,6,79,103)]),
  (2881, [(46,5,1,431,283), (216,4,10,163,103), (475,1,2,443,31), (874,4,2,227,103), (1112,2,9,71,0), (1311,3,2,191,127)]),
  (2887, [(736,7,1,67,79), (972,4,1,31,443), (1071,3,7,859,127), (1219,3,8,439,0), (1311,3,2,127,31)]),
  (2897, [(356,1,5,1619,59), (908,5,3,2083,59), (979,4,10,151,0), (1178,1,3,307,467), (1216,1,3,191,167)]),
  (2903, [(874,3,3,191,1123)]),
  (2909, [(475,3,2,31,107)]),
  (2917, [(483,2,9,59,1459), (874,1,2,419,59)]),
  (2921, [(171,2,1,467,71), (188,1,9,83,443), (289,4,9,587,31), (342,1,1,467,167), (372,4,7,79,67), (380,4,2,59,131), (504,6,14,67,179), (646,3,3,163,619), (806,2,1,163,443), (816,18,1,107,431), (893,11,1,619,383), (910,10,4,223,151), (974,4,1,419,83), (1235,5,2,151,67)]),
  (2927, [(247,5,4,71,127), (1081,2,9,31,0)]),
  (2939, [(437,2,1,31,79)]),
  (2953, [(437,1,2,71,67), (498,2,2,223,151), (874,3,1,547,67), (1219,1,1,223,31)]),
  (2957, [(690,5,3,167,2531), (989,5,3,127,79)]),
  (2963, [(266,1,10,283,83), (437,2,1,251,59)]),
  (2969, [(874,1,11,1259,0), (1178,2,6,163,107)]),
  (2971, [(184,2,4,67,827), (1311,1,2,107,491)]),
  (2999, [(437,6,1,71,443), (828,2,12,331,0), (855,7,1,227,151), (1311,2,1,71,1399)]),
  (3001, [(1311,7,5,1847,151)]),
  (3011, [(563,4,7,103,59)]),
  (3013, [(171,2,2,251,643), (266,4,15,367,107), (329,3,4,3119,71), (337,2,10,163,331), (414,0,0,0,0), (418,1,3,439,1171), (582,2,2,563,251), (703,3,4,107,271), (714,5,3,1187,179), (760,1,4,1399,239), (817,8,5,199,71), (876,3,7,499,31), (931,3,7,163,1499), (950,4,7,139,191), (988,6,1,419,347), (1030,3,2,571,1031), (1064,1,5,367,1663), (1313,3,3,139,2267), (1334,0,0,0,0)]),
  (3019, [(1121,1,1,67,211), (1311,2,4,839,67)]),
  (3023, [(69,3,2,523,239), (1330,2,8,43,0)]),
  (3037, [(152,1,10,467,139), (1064,6,4,83,59)]),
  (3041, [(19,1,3,107,67)]),
  (3049, [(539,1,6,619,107), (811,2,2,191,127), (1311,2,3,131,251)]),
  (3053, [(1261,4,7,31,67)]),
  (3061, [(690,1,9,1459,31)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part392_ok : Checked (Cleared 28 1336 33344305 checks part392) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part420 : List Entry := [
  (3067, []),
  (3079, [(247,1,8,71,127), (437,1,3,127,367), (1311,3,1,31,367)]),
  (3083, [(50,8,1,787,31), (759,1,3,167,1567), (893,5,2,163,31)]),
  (3089, [(437,5,2,31,211), (494,6,3,71,107)]),
  (3097, [(368,2,1,151,59), (414,1,4,127,179), (483,7,9,103,1499), (621,1,6,263,103), (713,6,11,503,107), (847,3,7,443,227), (943,6,1,83,1667), (989,1,2,59,83), (995,3,1,727,107), (1013,3,3,79,151), (1081,4,3,191,67), (1165,4,3,359,59), (1272,4,4,191,59), (1311,0,0,0,0)]),
  (3109, [(494,1,1,31,79), (874,2,4,191,79), (1235,3,2,1103,67)]),
  (3119, [(437,1,5,151,67), (1120,1,5,191,523), (1311,1,7,79,491)]),
  (3121, [(874,1,2,1847,1787), (1102,5,6,2711,71)]),
  (3137, [(782,2,1,19,1523), (828,3,8,443,487), (1104,5,6,139,487)]),
  (3149, [(671,1,2,227,1607), (1216,1,5,59,211)]),
  (3163, [(415,8,1,227,1607), (589,4,1,23,67)]),
  (3167, [(437,1,1,107,251), (1030,2,3,571,1031)]),
  (3169, [(874,1,5,191,1123), (1022,2,3,1163,31)]),
  (3173, [(92,2,7,983,83), (207,4,1,107,347), (378,5,1,2339,59), (437,0,0,0,0), (544,9,7,859,79), (552,11,6,631,1279), (851,6,1,311,571), (869,7,1,307,631), (1219,3,6,823,619), (1311,0,0,0,0)]),
  (3181, [(483,4,3,2111,107)]),
  (3187, [(266,2,4,211,1307), (437,1,11,43,67), (532,1,2,211,1307), (1003,6,7,163,107)]),
  (3191, [(1311,6,2,167,83)]),
  (3193, [(276,1,1,983,223), (430,10,1,163,71), (437,5,7,227,499), (828,5,1,83,139), (874,5,4,43,83), (1026,4,2,79,643), (1064,4,2,71,227), (1127,3,1,43,1867), (1216,3,1,163,1091)]),
  (3197, [(114,7,6,3079,271), (127,1,1,59,223), (147,1,11,107,1823), (190,4,5,83,127), (209,1,1,71,491), (380,2,3,83,71), (508,1,7,79,83), (517,1,1,1291,191), (551,7,1,31,131), (874,0,0,0,0), (875,5,7,59,31), (931,12,2,383,79), (1102,4,2,1451,307), (1121,5,3,71,79), (1190,4,5,1759,59)]),
  (3203, []),
  (3209, [(1235,2,7,151,71)]),
  (3217, [(930,5,3,191,67), (1035,4,8,3499,127), (1159,6,8,59,83)]),
  (3221, [(437,1,1,83,307), (577,1,3,443,19), (589,5,2,67,167)]),
  (3229, []),
  (3251, [(874,2,3,167,31)]),
  (3253, []),
  (3257, [(46,2,2,2591,2851), (152,8,1,67,71), (437,11,2,151,139), (874,6,1,71,139)]),
  (3259, [(483,1,1,239,31), (921,2,1,31,2647)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part420_ok : Checked (Cleared 28 1336 33344305 checks part420) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part448 : List Entry := [
  (3271, [(966,1,1,59,67)]),
  (3299, [(247,1,1,107,127), (494,1,1,547,131), (988,4,4,71,139)]),
  (3301, [(1288,1,6,211,31)]),
  (3307, [(437,1,8,139,103), (644,4,6,19,67), (874,3,4,419,103)]),
  (3313, []),
  (3317, [(322,5,1,919,19), (363,5,1,67,83), (418,5,1,167,79), (437,3,1,2459,59), (800,7,7,23,1579), (828,3,4,307,47), (1045,2,1,167,1283), (1081,3,6,347,151), (1311,1,5,2459,47)]),
  (3319, [(727,1,2,463,107), (912,8,14,23,0), (1023,3,10,211,23)]),
  (3323, [(262,1,4,1259,23), (736,6,6,43,211), (1097,2,2,1063,463), (1254,4,3,347,23)]),
  (3329, []),
  (3331, []),
  (3337, [(437,5,4,31,59), (575,2,17,2251,83), (874,3,2,631,59), (1150,1,11,2251,0)]),
  (3343, []),
  (3347, []),
  (3359, [(587,1,5,263,167), (874,1,3,59,1307)]),
  (3361, [(171,16,1,383,103), (874,4,3,251,1051), (1311,1,2,83,1051)]),
  (3371, [(299,1,5,659,2207), (437,4,1,83,131), (874,2,7,83,1231)]),
  (3373, [(399,3,7,1307,199), (798,3,16,79,0), (1311,4,1,191,139)]),
  (3389, [(345,1,1,79,31)]),
  (3391, [(589,4,7,47,71)]),
  (3397, [(38,7,3,139,443), (152,5,3,839,83), (304,9,2,659,2239), (749,2,3,283,2659)]),
  (3401, [(55,3,1,151,263), (182,5,1,59,727), (213,1,1,2927,487), (368,2,1,431,79), (437,0,0,0,0), (562,1,3,1759,59), (992,2,11,139,71), (1223,1,5,479,1087), (1311,0,0,0,0)]),
  (3407, [(325,2,1,211,79), (1007,14,1,103,503), (1254,3,1,71,83)]),
  (3413, [(1240,7,4,47,1931)]),
  (3433, [(57,2,1,31,71), (437,1,7,2719,59), (646,2,3,31,59)]),
  (3449, [(437,2,1,151,103), (532,1,1,83,47), (874,1,3,151,83), (910,6,8,223,151)]),
  (3457, [(589,4,2,71,2663)]),
  (3461, [(874,11,4,67,347)]),
  (3463, [(207,2,3,227,59), (726,3,5,547,59), (874,7,4,1871,163)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part448_ok : Checked (Cleared 28 1336 33344305 checks part448) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part476 : List Entry := [
  (3467, [(703,3,3,139,31), (874,5,2,31,131)]),
  (3469, [(1311,2,2,167,127)]),
  (3473, [(76,2,2,883,1019), (95,4,5,223,103), (152,1,1,883,1019), (252,2,3,79,1319), (424,3,2,223,67), (475,5,1,59,103), (608,9,4,347,103), (613,2,2,307,383), (816,1,2,71,163), (817,4,1,139,71), (999,4,1,1423,859), (1026,1,10,127,71), (1064,3,1,107,2003), (1102,1,5,283,227), (1119,4,2,107,2467), (1140,2,4,163,419), (1178,5,3,131,1447), (1311,0,0,0,0)]),
  (3481, [(59,0,0,0,0), (247,2,1,31,619), (294,1,2,79,67), (1235,2,8,127,131)]),
  (3491, [(437,4,5,127,347), (874,2,4,127,103)]),
  (3499, [(23,2,7,743,67), (437,1,4,619,103), (552,1,3,79,2143), (1083,2,2,103,419)]),
  (3511, [(460,2,1,31,67), (874,2,1,379,179)]),
  (3517, [(399,6,2,227,67), (437,1,3,1427,131), (538,3,2,67,139), (574,2,1,139,383), (1102,1,2,2447,499), (1140,5,4,83,103)]),
  (3527, []),
  (3529, [(437,4,7,2939,59), (874,2,5,2939,47)]),
  (3533, [(114,1,1,347,163)]),
  (3539, [(690,2,2,79,307), (874,2,4,571,179)]),
  (3541, [(690,4,1,79,83), (874,6,1,71,79)]),
  (3547, [(544,4,12,859,79), (598,2,8,271,103), (874,2,1,239,83)]),
  (3557, []),
  (3559, [(437,2,2,31,103), (589,9,6,47,239), (874,1,1,31,103), (930,1,1,47,131)]),
  (3569, [(46,2,2,151,139), (152,2,3,1459,167), (154,3,3,547,487), (760,2,1,59,2971), (868,1,1,2687,263)]),
  (3571, []),
  (3581, [(805,1,6,79,587), (1216,8,1,383,163)]),
  (3583, [(95,1,1,1559,71), (912,4,2,839,1123), (949,3,2,191,911), (1178,8,2,383,107)]),
  (3593, [(1173,1,2,251,71)]),
  (3607, [(997,1,1,103,163)]),
  (3613, [(1081,3,1,59,383)]),
  (3617, [(874,1,2,443,359)]),
  (3623, [(322,4,2,179,1051), (1311,2,2,443,31)]),
  (3629, [(115,2,5,619,79), (529,1,1,751,103), (665,0,0,0,0), (989,1,11,59,107), (1104,1,1,1231,1103)]),
  (3631, [(133,1,1,359,967)]),
  (3637, [(575,4,3,71,347), (874,6,3,79,271)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part476_ok : Checked (Cleared 28 1336 33344305 checks part476) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part504 : List Entry := [
  (3643, [(494,2,3,223,67), (989,3,6,31,631)]),
  (3659, [(437,2,10,1039,443), (804,3,2,251,503)]),
  (3671, []),
  (3673, [(1199,1,1,79,1831)]),
  (3677, [(1147,7,6,127,59)]),
  (3691, [(874,1,2,383,59)]),
  (3697, []),
  (3701, [(828,6,4,863,79)]),
  (3709, [(608,3,9,127,31)]),
  (3713, [(172,1,16,19,359), (437,1,2,31,83), (618,6,8,263,467), (817,2,3,107,83), (874,1,1,59,83), (930,1,7,191,67)]),
  (3719, [(23,2,4,1483,163), (1032,1,4,131,31), (1058,7,3,163,59), (1265,5,3,59,907)]),
  (3727, [(874,3,1,3739,79), (880,4,1,139,59), (1311,2,6,3739,631)]),
  (3733, []),
  (3739, [(437,2,3,503,223), (851,1,7,1399,127), (893,3,1,127,311)]),
  (3749, [(23,0,0,0,0), (95,1,4,227,83), (152,9,3,431,263), (418,2,1,179,2687), (589,1,4,199,59), (627,4,6,139,307), (874,0,0,0,0), (991,2,6,199,311), (1083,1,1,859,331), (1293,2,1,103,83), (1311,0,0,0,0)]),
  (3761, [(115,1,1,727,139), (437,3,1,167,103), (735,4,2,79,1543), (837,2,2,83,67), (950,5,2,47,239), (1265,1,2,59,167)]),
  (3767, [(38,4,2,227,79), (391,12,3,227,59), (851,5,2,59,67)]),
  (3769, [(414,3,11,71,499), (621,2,8,71,31)]),
  (3779, [(645,5,1,67,1487), (874,5,4,107,83), (1273,6,1,59,439)]),
  (3781, [(437,0,0,0,0), (506,1,3,103,59), (644,5,2,443,2243), (907,4,2,2203,151), (989,1,2,139,191), (1219,4,1,563,727), (1271,4,8,271,503)]),
  (3793, [(874,1,11,239,211), (1311,1,12,1303,0)]),
  (3797, [(418,4,7,647,307), (782,2,9,163,2267), (836,2,6,647,103), (1330,2,1,43,607)]),
  (3803, [(621,6,4,383,31), (775,3,1,67,19)]),
  (3821, []),
  (3823, [(713,2,2,47,307), (741,4,3,1367,59), (943,1,1,1567,163), (1178,4,3,1091,379)]),
  (3833, [(57,4,1,127,43), (368,1,8,2447,3319), (513,10,1,31,991)]),
  (3841, [(95,1,4,1187,179), (144,3,2,347,3203), (217,6,10,2203,179), (361,4,4,1283,83), (506,0,0,0,0), (548,1,2,83,179), (685,3,6,59,79), (703,2,7,59,443), (722,2,2,1283,83), (741,1,16,1399,31), (893,1,1,503,331), (1120,6,5,331,239), (1178,1,2,499,151), (1292,12,2,223,103)]),
  (3847, [(437,2,13,167,47), (665,1,1,179,31), (874,1,11,167,79), (1054,1,4,211,71), (1311,5,5,67,31)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part504_ok : Checked (Cleared 28 1336 33344305 checks part504) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part532 : List Entry := [
  (3851, [(437,1,7,31,659)]),
  (3853, [(367,1,1,3067,2423), (1220,2,3,127,79)]),
  (3863, [(437,1,3,71,1559), (874,2,6,2203,1459), (1013,7,2,271,251), (1196,3,1,2659,71)]),
  (3877, [(437,3,10,107,383), (874,2,5,223,383), (1311,1,5,107,1459)]),
  (3881, [(874,1,1,31,67)]),
  (3889, [(437,1,12,191,211), (1150,2,3,71,223)]),
  (3901, [(46,2,1,19,823), (361,2,4,131,167), (418,2,5,31,151), (816,3,19,19,67), (836,1,3,31,59), (921,2,2,2423,1319), (1254,1,2,2371,59), (1311,5,4,79,419)]),
  (3907, []),
  (3911, [(1311,1,5,1319,283)]),
  (3917, [(475,2,2,199,59), (893,1,4,107,1523), (1248,1,1,271,1231), (1311,3,5,463,59)]),
  (3919, [(874,2,1,67,43)]),
  (3923, [(285,2,1,31,127), (437,2,2,283,83)]),
  (3929, []),
  (3931, [(247,1,1,71,103)]),
  (3937, [(57,2,2,67,1447), (76,1,4,659,347), (114,1,1,67,1447), (152,1,2,191,347), (161,3,3,1607,47), (207,2,2,59,199), (874,2,11,383,223), (1311,3,7,67,131)]),
  (3943, [(23,20,1,307,991), (736,7,2,31,271)]),
  (3947, [(322,4,1,59,131), (323,2,4,2731,467), (437,1,6,71,83), (551,3,1,23,139), (874,6,3,79,83)]),
  (3953, []),
  (3967, []),
  (3989, [(1127,3,1,71,59)]),
  (4001, [(19,1,3,83,71), (874,1,4,283,79), (1068,3,4,31,431), (1311,1,6,1699,83)]),
  (4003, [(874,2,1,199,911)]),
  (4007, [(399,2,4,163,227), (570,3,2,83,811), (989,1,5,619,103)]),
  (4009, [(75,1,2,431,59), (76,0,0,0,0), (207,4,2,71,271), (302,16,3,31,331), (453,7,2,71,331), (471,1,1,1319,491), (816,8,11,107,431), (920,8,4,71,131), (1196,1,2,251,59), (1288,1,10,383,271)]),
  (4013, [(437,1,1,503,79)]),
  (4019, [(253,1,5,3299,971), (437,5,3,31,151), (1178,2,1,83,43)]),
  (4021, [(155,9,2,283,139), (532,1,2,83,523), (598,2,1,83,163), (874,7,2,107,439)]),
  (4027, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part532_ok : Checked (Cleared 28 1336 33344305 checks part532) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part560 : List Entry := [
  (4049, [(874,3,4,191,487), (1273,8,9,59,307), (1311,2,6,191,491)]),
  (4051, [(437,1,7,83,1231), (1191,1,6,71,2803)]),
  (4057, [(285,2,3,107,31), (855,1,1,479,31), (1110,6,2,131,1759)]),
  (4061, [(226,2,10,1907,383), (276,2,2,167,331), (437,3,4,503,79), (874,4,2,71,79), (1311,1,2,503,2939)]),
  (4073, [(874,3,3,2767,1063), (1311,2,2,2767,1063)]),
  (4079, []),
  (4091, []),
  (4093, [(92,2,2,1447,607), (418,7,9,127,271), (989,1,2,19,83)]),
  (4099, [(57,1,4,151,523), (437,1,5,31,2011), (1311,3,9,179,367), (1334,1,9,47,563)]),
  (4111, [(855,1,7,991,331)]),
  (4117, [(114,6,4,59,727), (171,4,4,59,1823), (209,1,4,103,79), (342,2,2,59,1823), (380,1,1,1987,307), (430,7,2,47,743), (476,4,6,199,59), (570,6,7,263,227), (589,3,2,467,83), (608,7,2,563,127), (817,2,2,67,71), (926,1,3,643,103), (1001,2,8,379,151), (1007,3,4,163,1123), (1064,1,5,71,283), (1075,4,1,83,283), (1140,3,6,263,79), (1178,2,1,523,83), (1202,7,4,19,3407), (1240,1,2,587,839)]),
  (4127, [(690,1,6,43,1447), (700,1,1,71,31), (1311,2,1,67,227)]),
  (4129, [(209,5,1,23,67)]),
  (4133, [(817,1,1,331,499)]),
  (4139, []),
  (4153, [(311,7,1,59,67), (437,5,5,491,727), (874,3,6,947,31), (1104,3,3,31,271)]),
  (4157, [(893,1,1,71,127), (1178,6,2,4327,59), (1190,1,4,2087,131), (1334,1,2,1619,83)]),
  (4159, [(69,1,4,131,127), (494,3,1,1223,79)]),
  (4177, [(1196,8,2,787,107)]),
  (4189, []),
  (4201, [(874,2,1,83,79)]),
  (4211, [(437,5,2,571,83), (828,1,1,131,1103)]),
  (4217, [(1159,5,3,307,31)]),
  (4219, [(874,8,2,31,79)]),
  (4229, []),
  (4231, [(1330,3,13,31,151)]),
  (4237, [(77,1,2,991,67), (110,1,3,71,271), (154,7,1,251,67), (207,4,5,3079,1823), (345,8,1,1559,59), (606,3,5,691,347), (713,1,5,167,239), (851,1,2,67,59), (1265,7,3,2203,71), (1288,1,1,1151,151)]),
  (4241, [(874,1,2,31,331), (1026,5,3,1567,79)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part560_ok : Checked (Cleared 28 1336 33344305 checks part560) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part588 : List Entry := [
  (4243, [(114,8,4,31,59), (380,6,2,263,1987), (381,2,1,67,23), (570,4,9,263,227), (1140,2,7,263,79), (1273,1,3,71,59)]),
  (4253, [(1311,4,15,103,0)]),
  (4259, [(482,2,3,167,131), (817,2,1,3271,59), (1173,1,4,263,139)]),
  (4261, [(283,1,1,71,163), (1311,2,1,67,367)]),
  (4271, [(437,1,2,31,1223), (502,7,3,947,67), (608,1,1,3407,263), (874,1,1,239,1223)]),
  (4273, [(1012,2,1,263,179), (1235,1,1,263,227)]),
  (4283, [(23,1,5,431,107)]),
  (4289, [(437,1,3,71,223), (817,1,5,1831,683), (828,1,8,67,271), (1058,1,1,83,863), (1242,1,1,743,239)]),
  (4297, [(989,4,1,71,163)]),
  (4309, [(211,3,17,1051,59), (437,2,10,503,79), (466,1,2,151,59), (494,1,2,1319,2011), (598,2,1,211,191), (763,2,2,331,79), (846,2,4,1607,1151), (897,1,6,59,179), (1121,1,8,191,491), (1269,5,5,103,79), (1311,6,4,47,263)]),
  (4313, [(253,4,1,1427,71), (322,3,2,151,199), (368,5,7,2803,587), (437,0,0,0,0), (494,0,0,0,0), (550,1,1,83,139), (634,2,5,151,79), (713,2,2,167,59), (805,6,1,691,283), (1023,1,3,607,283), (1037,2,1,307,79), (1058,1,1,263,599), (1104,3,10,107,263), (1173,2,3,2467,71)]),
  (4327, [(247,8,7,31,2411), (494,4,5,31,167), (908,6,1,59,4099), (1311,3,3,2423,59)]),
  (4337, [(1042,7,2,127,1811)]),
  (4339, [(437,1,11,571,1187)]),
  (4349, [(19,2,3,163,43), (38,1,5,163,331), (586,2,5,103,179), (1288,4,4,67,71)]),
  (4357, [(1007,1,11,103,419)]),
  (4363, [(437,6,1,499,251)]),
  (4373, [(551,1,2,107,251)]),
  (4391, [(181,2,1,751,4099), (874,1,5,131,379)]),
  (4393, [(23,0,0,0,0), (62,6,1,439,79), (114,3,1,743,59), (190,2,2,347,151), (251,13,1,211,67), (285,1,7,67,431), (380,1,1,347,151), (660,2,4,2591,263), (784,2,6,263,3491), (788,3,1,59,83), (817,7,2,131,1499), (855,2,6,1871,103), (1017,1,7,2111,131), (1140,5,5,283,563), (1178,3,2,1783,59)]),
  (4397, [(430,1,8,47,743), (437,2,10,811,179), (874,1,5,811,179), (1045,5,3,131,59)]),
  (4409, [(361,4,6,383,107), (1035,2,1,1091,1787), (1311,3,7,107,139)]),
  (4421, [(342,4,4,139,59), (437,2,1,59,2467), (874,1,1,59,83), (1311,4,5,47,139)]),
  (4423, []),
  (4429, [(39,8,5,127,83), (276,2,8,83,1579), (322,3,1,191,367), (437,2,5,59,2711), (644,3,4,467,67), (966,1,5,191,251)]),
  (4441, [(1311,1,1,83,359)]),
  (4447, [(1178,2,1,83,1259), (1242,3,2,71,631)]),
  (4451, [(874,6,2,3191,59), (1159,1,7,131,103)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part588_ok : Checked (Cleared 28 1336 33344305 checks part588) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part616 : List Entry := [
  (4457, [(207,1,3,263,1451), (266,1,2,151,3583), (345,2,7,1559,59), (437,1,1,31,283), (874,1,14,127,103)]),
  (4463, [(19,2,1,283,239), (95,5,3,131,163), (115,2,2,1607,2659), (437,4,9,179,3547), (851,1,3,59,83), (874,2,6,179,31)]),
  (4481, [(184,10,4,251,47), (912,1,8,59,311), (1311,2,3,239,251)]),
  (4483, [(437,1,4,523,487), (817,4,5,127,211), (837,1,8,2143,19)]),
  (4489, [(421,2,2,59,83), (437,1,1,199,131)]),
  (4493, []),
  (4507, [(931,5,7,59,31)]),
  (4513, [(184,1,2,163,59), (276,2,1,2971,83), (855,1,5,331,79)]),
  (4517, [(323,5,1,59,743), (969,7,4,4723,79), (1102,4,6,179,1451), (1311,1,2,103,2927)]),
  (4519, [(1187,4,6,2039,59), (1311,1,2,107,83)]),
  (4523, []),
  (4541, [(317,1,6,499,1367), (437,0,0,0,0), (527,3,1,67,139), (1234,2,5,151,499), (1242,4,2,59,127), (1311,0,0,0,0)]),
  (4547, [(1202,5,1,31,643)]),
  (4549, [(391,1,1,79,131), (437,1,5,83,127), (1235,1,2,743,1459), (1311,2,5,131,151)]),
  (4561, [(114,1,2,467,491), (874,3,1,71,67), (1292,2,1,311,179)]),
  (4567, [(437,2,5,251,1483), (874,1,5,251,307), (980,4,1,2423,107)]),
  (4577, [(38,2,1,2243,311), (209,6,2,47,127), (323,3,5,811,167), (437,0,0,0,0), (448,3,7,59,103), (494,2,1,271,487), (570,5,3,1259,563), (735,1,5,67,227), (756,1,4,947,79), (780,5,1,127,59), (817,5,1,67,3659), (827,6,1,3823,439), (836,3,3,331,631), (855,6,2,31,563), (874,0,0,0,0), (950,1,2,4079,103), (1045,3,9,227,647), (1054,6,1,487,823), (1083,5,9,59,179), (1140,4,2,79,67), (1141,4,1,167,67), (1199,1,4,1223,599), (1216,7,2,263,59), (1292,6,4,139,1579)]),
  (4583, [(1026,3,1,199,167)]),
  (4591, [(342,2,1,331,131), (713,8,3,43,1151), (1235,2,7,3863,1103)]),
  (4597, [(1012,2,4,151,4099)]),
  (4601, [(1127,3,4,839,307), (1265,5,1,103,127), (1317,6,4,283,67)]),
  (4603, [(437,1,1,127,331), (589,1,1,227,131), (874,3,3,1931,283), (1178,1,7,2459,1423)]),
  (4621, [(437,3,3,283,67), (874,3,3,131,2711)]),
  (4637, [(138,2,5,103,31), (276,1,3,103,163), (874,2,4,127,967), (1292,1,2,547,83)]),
  (4639, [(874,1,12,3343,83), (912,2,4,79,43)]),
  (4643, [(155,3,3,107,347), (456,2,3,23,83), (684,1,2,787,83), (798,4,1,71,59)]),
  (4649, [(950,3,1,79,239), (1311,4,3,83,3923)]),
  (4651, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part616_ok : Checked (Cleared 28 1336 33344305 checks part616) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part644 : List Entry := [
  (4657, [(502,3,5,2647,359)]),
  (4661, [(437,5,4,31,263), (874,7,2,307,263), (1288,6,11,2543,983)]),
  (4663, []),
  (4673, [(254,5,1,79,223)]),
  (4679, []),
  (4681, [(437,4,1,571,131), (874,2,1,571,43), (1219,5,1,283,59), (1330,1,3,3767,487)]),
  (4691, [(437,5,3,271,2203), (778,4,5,3559,1459)]),
  (4703, [(247,1,5,167,2251), (483,1,1,1451,227), (1127,1,1,179,607)]),
  (4721, [(851,11,3,1627,163), (1225,4,1,59,71), (1311,1,2,827,271)]),
  (4723, [(323,4,2,83,103), (437,3,2,103,179), (955,9,1,1031,103), (1104,4,4,431,67), (1311,1,4,103,3923)]),
  (4729, []),
  (4733, [(874,4,6,283,211), (1119,1,6,131,107), (1311,1,4,107,211)]),
  (4751, [(87,1,3,131,163), (817,2,1,839,71)]),
  (4757, [(874,2,1,31,107), (1178,6,14,47,271)]),
  (4759, [(1209,2,2,3023,71)]),
  (4769, [(245,8,6,4339,59), (368,1,6,127,3643), (529,2,9,607,103), (736,3,3,1951,3643), (787,2,4,83,79), (989,8,10,79,31), (1061,2,3,271,4099), (1097,2,7,223,311), (1128,3,4,3163,1163), (1288,1,2,1543,83), (1316,1,3,103,59)]),
  (4783, [(932,1,1,151,31)]),
  (4787, [(969,3,1,67,31)]),
  (4789, [(575,4,1,107,103), (798,4,6,991,311)]),
  (4793, [(437,1,3,479,211), (1196,3,7,787,107)]),
  (4799, [(92,7,3,131,67), (437,1,3,71,523)]),
  (4801, [(167,1,4,67,19), (299,8,1,3347,503)]),
  (4813, [(38,1,1,227,79), (697,3,4,179,479), (874,3,5,191,127)]),
  (4817, [(448,1,3,211,1559)]),
  (4831, [(57,1,1,131,3823), (228,5,2,367,1063), (437,8,12,47,127), (1104,1,3,107,79)]),
  (4841, [(713,7,1,43,2531), (1281,3,1,19,967), (1311,3,2,199,107), (1330,6,1,479,43)]),
  (4853, [(11,10,4,191,79), (57,2,1,79,71), (71,10,3,1579,251), (95,3,4,67,107), (217,10,5,947,103), (266,6,6,479,443), (372,5,11,71,191), (434,5,5,947,139), (589,6,2,47,563), (606,5,4,419,103), (715,4,1,223,251), (817,3,4,1091,2671), (950,1,5,283,599), (1121,6,3,139,1019), (1273,4,8,1031,271)]),
  (4861, [(765,1,1,83,1571)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part644_ok : Checked (Cleared 28 1336 33344305 checks part644) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part672 : List Entry := [
  (4871, [(207,6,2,19,79), (437,3,4,887,59), (874,5,2,151,59)]),
  (4877, [(575,3,4,439,83), (713,3,4,139,1831), (1102,1,4,4567,67)]),
  (4889, [(190,10,4,379,227), (1127,5,3,3559,31)]),
  (4897, [(285,4,4,131,71), (1311,1,3,107,103)]),
  (4903, [(209,2,4,643,59), (748,2,2,239,131), (775,2,1,19,151), (846,3,5,19,1607)]),
  (4909, [(677,6,1,139,19)]),
  (4919, [(589,2,4,743,67), (1178,1,2,743,67)]),
  (4931, [(342,6,1,59,1663), (491,1,10,83,59)]),
  (4933, [(437,1,2,4091,571), (837,1,12,2939,19), (874,11,1,271,571)]),
  (4937, [(19,2,2,503,59), (437,4,3,491,199), (548,1,7,31,191), (749,11,2,67,31)]),
  (4943, []),
  (4951, [(1311,2,2,79,347)]),
  (4957, []),
  (4967, [(266,5,2,139,2399), (1058,2,3,239,463), (1251,3,2,67,479)]),
  (4969, []),
  (4973, []),
  (4987, [(361,5,3,439,167), (1035,2,2,107,1123), (1311,2,1,71,1151)]),
  (4993, []),
  (4997, [(72,2,5,379,811), (108,3,5,67,103), (598,2,3,3671,71), (667,3,3,419,227), (1081,9,9,0,139), (1104,3,5,127,859), (1240,1,6,239,587)]),
  (4999, [(11,1,2,71,167), (372,3,1,131,107), (437,1,3,71,547), (744,2,3,199,139), (846,3,1,59,1439), (897,2,3,1987,199), (959,4,2,59,191), (1127,8,7,263,311), (1311,2,1,103,547)]),
  (5003, [(437,6,3,79,251), (1045,8,2,1499,1427)]),
  (5009, [(874,2,2,1531,79)]),
  (5011, [(437,1,5,211,83), (669,2,7,307,1559), (988,5,6,199,971)]),
  (5021, [(529,1,7,431,67), (1026,8,2,151,563)]),
  (5023, [(247,3,4,71,59), (608,2,1,23,71)]),
  (5029, [(221,8,2,59,719), (418,6,4,863,23), (703,3,2,311,127), (722,4,8,1579,223), (874,1,3,227,263), (1311,1,2,191,263), (1334,1,1,367,103)]),
  (5039, [(276,16,3,103,47), (437,4,4,31,131), (690,3,5,1847,139), (874,2,2,31,131)]),
  (5041, [(483,2,9,59,31), (874,1,1,131,83)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part672_ok : Checked (Cleared 28 1336 33344305 checks part672) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part700 : List Entry := [
  (5051, [(437,1,3,347,2791), (874,5,4,251,1619)]),
  (5053, [(62,0,0,0,0), (209,2,5,2939,47), (266,5,6,1931,199), (299,21,3,59,859), (418,1,4,2939,191), (475,1,7,607,967), (874,2,2,4919,359), (1021,6,2,947,23), (1104,3,8,263,131), (1219,7,1,0,2347)]),
  (5059, [(124,3,1,347,19), (190,2,3,59,103)]),
  (5077, []),
  (5081, [(1132,1,9,1571,79), (1178,3,2,607,107)]),
  (5087, [(95,2,2,103,3719), (513,2,1,43,607), (874,2,1,151,67), (989,4,2,139,131)]),
  (5099, [(69,4,4,179,647), (958,1,4,1459,131)]),
  (5101, [(72,3,3,127,347), (152,6,2,163,179), (301,1,2,167,67)]),
  (5107, [(138,1,6,79,463), (1311,6,1,0,467)]),
  (5113, [(305,2,2,59,3907), (437,6,9,2687,59)]),
  (5119, [(437,2,1,71,79), (1311,2,2,67,31)]),
  (5129, [(156,4,5,2707,103), (361,1,1,67,571), (410,7,2,2411,311), (418,3,4,163,263), (465,3,5,107,103), (494,6,6,79,31), (567,1,7,211,43), (684,2,2,563,59), (696,1,1,67,2687), (729,2,1,1427,127), (912,5,1,191,67), (927,1,3,283,1607), (928,1,1,163,71), (1059,1,2,3359,67), (1178,1,1,131,167), (1216,5,6,547,367), (1254,1,4,163,283)]),
  (5147, [(542,4,5,1279,163), (760,8,3,103,127), (943,2,8,31,71)]),
  (5149, [(44,3,2,1619,151), (92,1,17,2731,31), (235,5,1,131,59), (989,4,1,71,199), (1081,3,5,167,3119), (1205,7,1,0,1103), (1219,2,2,103,83)]),
  (5153, [(759,2,1,179,83), (846,1,3,59,1439), (1311,1,3,307,59)]),
  (5167, [(437,1,2,619,1559), (532,6,2,307,431)]),
  (5171, [(124,5,4,1559,419), (299,3,2,19,2719), (437,2,4,31,1223)]),
  (5177, [(414,3,2,71,491), (693,1,2,283,1439), (874,1,5,131,1031), (920,1,1,139,859), (1196,2,2,19,2087)]),
  (5179, [(690,11,2,0,1723)]),
  (5189, [(817,2,1,67,71)]),
  (5197, [(285,1,5,67,251), (1007,1,6,31,107)]),
  (5209, [(1196,6,1,0,359)]),
  (5221, [(104,1,2,59,103), (123,3,7,2999,523), (156,9,8,67,31), (228,3,1,659,1187), (532,1,11,79,199), (743,1,9,719,151), (817,1,5,167,59), (836,2,6,67,83), (878,2,5,59,223), (927,1,3,79,379), (1034,1,3,2903,79), (1045,4,1,1051,223), (1178,3,2,79,167), (1197,6,2,0,191)]),
  (5227, [(19,4,1,59,71), (69,1,1,331,31), (115,4,2,839,131), (152,5,4,167,107), (437,1,3,883,151)]),
  (5231, [(798,2,15,907,131), (874,4,1,127,67)]),
  (5233, [(817,1,5,199,431), (1311,1,3,691,3407)]),
  (5237, [(437,6,5,71,59), (897,1,6,131,107), (1124,6,6,0,67)]),
  (5261, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part700_ok : Checked (Cleared 28 1336 33344305 checks part700) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part728 : List Entry := [
  (5273, [(312,2,2,1523,619), (437,8,1,4723,3559), (874,4,4,4723,83), (955,1,1,4679,1319), (1065,2,1,2447,151)]),
  (5279, []),
  (5281, [(46,7,3,79,571)]),
  (5293, [(228,2,2,179,71), (299,2,1,1583,563), (453,6,7,19,131), (874,4,5,307,359)]),
  (5297, []),
  (5303, [(552,7,7,59,31), (713,8,3,0,131), (931,6,1,683,227)]),
  (5309, [(342,1,9,503,239), (437,1,1,223,79)]),
  (5323, [(449,4,8,31,67), (611,7,4,103,4111), (1174,2,1,107,19), (1311,5,5,0,4111)]),
  (5333, [(414,5,6,139,59), (874,3,2,67,263)]),
  (5347, [(380,4,3,331,23), (827,1,4,479,3823), (874,6,5,0,127)]),
  (5351, [(152,4,1,499,359), (304,2,3,499,43), (391,2,2,1823,31), (1311,4,1,0,131)]),
  (5377, [(279,1,4,1039,83), (372,1,1,263,1583), (390,3,2,127,103), (483,2,2,163,311), (621,2,2,79,151), (919,2,3,139,211), (943,5,1,163,263), (958,2,7,383,911), (1158,2,1,59,307)]),
  (5381, [(1219,2,1,59,71)]),
  (5387, [(23,5,1,359,103)]),
  (5393, [(322,1,1,683,431)]),
  (5399, [(646,1,6,563,31), (1288,3,4,443,2339)]),
  (5407, [(38,12,4,223,59), (161,2,2,107,4219), (822,6,9,0,79), (1096,2,1,379,59), (1311,2,1,131,227)]),
  (5413, [(529,1,2,1511,67), (665,1,7,131,251), (760,4,7,103,127)]),
  (5417, [(483,8,1,151,107), (1196,4,3,0,359)]),
  (5419, [(228,4,3,223,1039)]),
  (5431, [(513,4,1,31,331), (670,3,7,83,3643)]),
  (5437, [(437,3,1,83,1259), (703,3,4,211,827), (1235,4,6,0,139)]),
  (5441, [(817,3,3,439,71), (912,4,1,223,991)]),
  (5443, []),
  (5449, [(171,5,1,3083,79)]),
  (5461, [(437,1,4,199,59), (874,1,2,191,59), (1095,3,4,31,83), (1311,3,3,0,2803)]),
  (5471, [(860,1,1,2731,211)]),
  (5477, [(1311,1,1,47,1907)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part728_ok : Checked (Cleared 28 1336 33344305 checks part728) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part756 : List Entry := [
  (5479, [(31,3,8,347,431), (228,11,1,79,67), (342,3,10,103,31)]),
  (5483, [(483,7,1,383,31)]),
  (5497, [(57,4,3,223,103), (76,3,1,223,311), (171,3,1,271,103), (437,0,0,0,0), (499,3,2,79,59), (532,3,4,1187,103), (589,2,3,443,107), (620,2,1,179,5119), (627,1,1,127,191), (669,4,4,83,347), (671,1,4,263,1031), (760,4,5,127,107), (775,2,2,107,2819), (817,5,3,0,467), (893,2,1,103,83), (898,4,6,0,919), (1007,1,6,131,103), (1045,1,7,919,1787), (1197,1,5,263,311), (1232,2,1,1999,107), (1237,3,5,0,3527), (1254,2,7,71,83), (1295,1,1,3643,4231)]),
  (5501, [(668,1,4,199,107)]),
  (5503, [(437,8,3,0,31), (1311,3,1,0,31)]),
  (5507, [(874,3,5,103,2459), (966,3,3,31,127)]),
  (5519, []),
  (5521, [(190,2,1,1399,59)]),
  (5527, [(498,5,1,227,31), (552,1,4,59,1259), (828,1,3,107,787)]),
  (5531, [(437,1,2,139,1171), (589,1,2,1187,163), (874,1,1,71,1171), (1178,3,1,0,163), (1311,2,20,59,107)]),
  (5549, [(37,1,1,23,3271), (46,2,1,71,4483), (95,1,1,2851,67), (285,2,5,739,487), (407,3,5,227,5171), (874,2,6,199,1223)]),
  (5557, [(713,4,1,0,619), (1159,3,1,0,103)]),
  (5561, [(437,1,2,1103,499), (837,4,1,0,359)]),
  (5563, [(1216,3,4,0,151)]),
  (5569, [(299,2,5,67,19)]),
  (5573, [(299,1,23,59,859), (874,3,1,0,683), (1178,1,2,67,59)]),
  (5581, [(486,4,2,379,83), (759,2,1,83,211), (969,1,2,751,263)]),
  (5591, []),
  (5609, [(465,5,2,0,367), (1104,2,2,0,151), (1311,2,3,0,103)]),
  (5623, [(266,2,3,151,59), (897,1,3,103,79)]),
  (5633, [(437,1,2,491,67), (665,3,1,0,2063), (874,2,1,0,67), (1102,2,6,0,79), (1140,2,2,0,71), (1311,1,2,311,5179)]),
  (5639, [(403,2,1,971,71), (989,2,1,0,227), (1311,2,1,0,59)]),
  (5641, [(114,4,1,271,83), (207,2,7,1567,139)]),
  (5647, [(851,2,7,0,79), (1311,1,4,79,4943)]),
  (5651, [(437,1,1,71,59)]),
  (5653, [(437,4,3,0,131)]),
  (5657, [(589,3,3,0,2399)]),
  (5659, [(30,4,1,503,443), (391,4,1,0,31)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part756_ok : Checked (Cleared 28 1336 33344305 checks part756) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part784 : List Entry := [
  (5669, [(1235,2,1,0,43), (1325,1,3,0,239)]),
  (5683, []),
  (5689, []),
  (5693, [(152,5,2,263,227), (437,1,3,47,67), (627,2,5,0,47), (874,1,11,271,571), (969,2,2,0,31), (1026,1,2,0,907)]),
  (5701, [(95,1,1,59,79), (155,3,7,1399,59), (1005,1,2,0,683), (1076,1,2,0,1471)]),
  (5711, [(437,1,2,31,103), (1197,1,1,0,139)]),
  (5717, [(506,1,7,647,31)]),
  (5737, [(437,2,1,0,2083), (966,1,2,0,43)]),
  (5741, [(437,1,3,0,43), (621,1,1,0,59), (874,1,10,0,3163), (1121,1,5,0,31)]),
  (5743, [(437,1,3,0,271), (532,1,1,0,311), (1007,1,2,0,503)]),
  (5749, [(76,4,1,67,211), (495,1,1,0,379), (874,1,1,0,83)]),
  (5773, [(84,1,1,0,2999), (108,1,10,0,1571), (437,0,0,0,0), (475,1,2,0,263), (558,1,2,0,67), (589,1,3,0,547), (608,1,5,0,71), (646,1,2,0,487), (779,1,4,0,103), (806,1,8,0,71), (1045,1,1,0,83), (1209,1,6,0,131), (1235,1,6,0,167)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part784_ok : Checked (Cleared 28 1336 33344305 checks part784) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def cert : List Entry := [part0, part28, part56, part84, part112, part140, part168, part196, part224, part252, part280, part308, part336, part364, part392, part420, part448, part476, part504, part532, part560, part588, part616, part644, part672, part700, part728, part756, part784].flatten

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem covered : covers 5774 bad cert := by unfold covers; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem cert_ok : Cleared 28 1336 33344305 checks cert := by
  unfold Cleared
  simp only [cert,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,Bool.and_eq_true]
  exact ⟨part0_ok.proof, part28_ok.proof, part56_ok.proof, part84_ok.proof, part112_ok.proof, part140_ok.proof, part168_ok.proof, part196_ok.proof, part224_ok.proof, part252_ok.proof, part280_ok.proof, part308_ok.proof, part336_ok.proof, part364_ok.proof, part392_ok.proof, part420_ok.proof, part448_ok.proof, part476_ok.proof, part504_ok.proof, part532_ok.proof, part560_ok.proof, part588_ok.proof, part616_ok.proof, part644_ok.proof, part672_ok.proof, part700_ok.proof, part728_ok.proof, part756_ok.proof, part784_ok.proof,trivial⟩

theorem exclude : Forbidden 28 33344305 :=
  certified (by decide) (by decide) (by decide) (by decide) bad bad_ok checks check_valid cert covered cert_ok

end AxisSquare.Range28

namespace AxisSquare.Range34

def bad : List Ban := [
  (2,14,0,0), (3,14,0,0), (7,12,0,0), (11,12,0,0), (5,13,3,4),
  (13,11,5,12), (17,11,8,15), (29,10,20,21), (37,10,12,35), (41,10,9,40),
  (53,9,28,45), (61,9,11,60), (73,9,48,55), (89,9,39,80), (97,9,65,72),
  (101,8,20,99), (109,8,60,91), (113,8,15,112), (137,8,88,105), (149,8,51,140),
  (157,8,85,132), (173,8,52,165), (181,8,19,180), (193,8,95,168), (197,7,28,195),
  (229,7,60,221), (233,7,105,208), (241,7,120,209), (257,7,32,255), (269,7,69,260),
  (277,7,115,252), (281,7,160,231), (293,7,68,285), (313,7,25,312), (317,7,75,308),
  (337,7,175,288), (349,7,180,299), (353,7,225,272), (373,7,252,275), (389,7,189,340),
  (397,6,228,325), (401,6,40,399), (409,6,120,391), (421,6,29,420), (433,6,145,408),
  (449,6,280,351), (457,6,168,425), (461,6,261,380), (509,6,220,459), (521,6,279,440),
  (541,6,341,420), (557,6,165,532), (569,6,231,520), (577,6,48,575), (593,6,368,465),
  (601,6,240,551), (613,6,35,612), (617,6,105,608), (641,6,200,609), (653,6,315,572),
  (661,6,300,589), (673,6,385,552), (677,6,52,675)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem bad_ok : ∀ z ∈ bad, Ban.Valid z := by
  intro z hz
  have h : bad.all (fun x => decide (Ban.Valid x)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h z hz)
def s19 : Sieve := ⟨19,11,6,
  [],
  [
  (0,0), (236,8589934592), (80,12884901888), (85,15032385536), (211,16106127360),
  (355,8053063680), (299,4026531840), (354,2013265920), (58,1006632960), (136,503316480),
  (111,251658240), (170,125829120), (349,62914560), (347,31457280), (272,15728640),
  (340,7864320), (333,3932160), (319,1966080), (277,983040), (0,0),
  (84,245760), (42,122880), (28,61440), (21,30720), (89,15360),
  (14,7680), (12,3840), (191,1920), (250,960), (225,480),
  (303,240), (7,120), (62,60), (6,30), (150,15),
  (276,7), (281,3), (125,1)]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem ok19 : s19.Valid 34 20386 := by decide +kernel

def s23 : Sieve := ⟨23,10,6,
  [],
  [
  (0,0), (213,8589934592), (72,12884901888), (393,15032385536), (358,16106127360),
  (84,16642998272), (369,16911433728), (359,17045651456), (524,17112760320), (108,17146314752),
  (157,17163091968), (126,17171480576), (426,17175674880), (257,8587837440), (168,4293918720),
  (189,2146959360), (216,1073479680), (252,536739840), (514,268369920), (378,134184960),
  (504,67092480), (227,33546240), (454,16773120), (0,0), (75,4193280),
  (302,2096640), (25,1048320), (151,524160), (15,262080), (277,131040),
  (313,65520), (340,32760), (361,16380), (272,8190), (103,4095),
  (403,2047), (372,1023), (421,511), (5,255), (170,127),
  (160,63), (445,31), (171,15), (136,7), (457,3),
  (316,1)]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem ok23 : s23.Valid 34 20386 := by decide +kernel

def s31 : Sieve := ⟨31,10,5,
  [],
  [
  (0,0), (129,8589934592), (266,12884901888), (756,15032385536), (784,16106127360),
  (1,16642998272), (347,16911433728), (882,17045651456), (795,17112760320), (438,17146314752),
  (47,17163091968), (674,17171480576), (406,17175674880), (215,17177772032), (906,17178820608),
  (362,17179344896), (258,17179607040), (551,17179738112), (2,17179803648), (803,17179836416),
  (876,17179852800), (387,17179860992), (430,17179865088), (724,17179867136), (141,17179868160),
  (645,17179868672), (774,17179868928), (487,17179869056), (329,17179869120), (13,8589934560),
  (26,4294967280), (0,0), (935,1073741820), (948,536870910), (632,268435455),
  (474,134217727), (187,67108863), (316,33554431), (820,16777215), (237,8388607),
  (531,4194303), (574,2097151), (85,1048575), (158,524287), (959,262143),
  (410,131071), (703,65535), (599,32767), (55,16383), (746,8191),
  (555,4095), (287,2047), (914,1023), (523,511), (166,255),
  (79,127), (614,63), (960,31), (177,15), (205,7),
  (695,3), (832,1)]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem ok31 : s31.Valid 34 20386 := by decide +kernel

def s43 : Sieve := ⟨43,9,4,
  [
  (0,0), (41,0), (42,0), (28,0), (21,0),
  (34,0), (14,0), (12,0), (32,0), (38,0),
  (17,0), (35,0), (7,0), (23,0), (6,0),
  (40,0), (16,0), (10,0), (19,0), (18,0),
  (30,0), (4,0), (39,0), (13,0), (25,0),
  (24,0), (33,0), (27,0), (3,0), (37,0),
  (20,0), (36,0), (8,0), (26,0), (5,0),
  (11,0), (31,0), (29,0), (9,0), (22,0),
  (15,0), (1,0), (2,0), (0,0), (41,8589934592),
  (42,12884901888), (28,15032385536), (21,16106127360), (34,16642998272), (14,16911433728),
  (12,17045651456), (32,17112760320), (38,17146314752), (17,8573157376), (35,4286578688),
  (7,2143289344), (23,1071644672), (6,535822336), (40,267911168), (16,133955584),
  (10,66977792), (19,33488896), (18,16744448), (30,8372224), (4,4186112),
  (39,2093056), (13,1046528), (25,523264), (24,261632), (33,130816),
  (27,65408), (3,32704), (37,16352), (20,8176), (36,4088),
  (8,2044), (26,1022), (5,511), (11,255), (31,127),
  (29,63), (9,31), (22,15), (15,7), (1,3),
  (2,1)],
  [
  (0,0), (1761,8589934592), (902,12884901888), (1017,15032385536), (1612,16106127360),
  (292,16642998272), (100,16911433728), (1130,17045651456), (634,17112760320), (1414,17146314752),
  (1737,17163091968), (809,17171480576), (179,17175674880), (1356,17177772032), (1339,17178820608),
  (1717,17179344896), (274,17179607040), (569,17179738112), (148,17179803648), (1695,17179836416),
  (804,17179852800), (1681,17179860992), (1673,17179865088), (185,17179867136), (584,17179868160),
  (411,17179868672), (979,17179868928), (1618,17179869056), (863,17179869120), (1585,17179869152),
  (1138,17179869168), (1541,17179869176), (1513,17179869180), (370,17179869182), (822,17179869183),
  (1387,17179869183), (1321,17179869183), (1233,17179869183), (740,17179869183), (925,17179869183),
  (617,17179869183), (1,17179869183), (2,17179869183), (0,0), (1847,17179869183),
  (1848,17179869183), (1232,17179869183), (924,17179869183), (1109,17179869183), (616,17179869183),
  (528,17179869183), (462,17179869183), (1027,17179869183), (1479,8589934591), (336,4294967295),
  (308,2147483647), (711,1073741823), (264,536870911), (986,268435455), (231,134217727),
  (870,67108863), (1438,33554431), (1265,16777215), (1664,8388607), (176,4194303),
  (168,2097151), (1045,1048575), (154,524287), (1701,262143), (1280,131071),
  (1575,65535), (132,32767), (510,16383), (493,8191), (1670,4095),
  (1040,2047), (112,1023), (435,511), (1215,255), (719,127),
  (1749,63), (1557,31), (237,15), (832,7), (947,3),
  (88,1)]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem ok43 : s43.Valid 34 20386 := by decide +kernel

def s47 : Sieve := ⟨47,9,4,
  [
  (0,0), (44,0), (22,0), (46,0), (11,0),
  (37,0), (23,0), (13,0), (29,0), (31,0),
  (42,0), (4,0), (35,0), (7,0), (30,0),
  (28,0), (38,0), (33,0), (39,0), (32,0),
  (21,0), (20,0), (2,0), (6,0), (41,0),
  (45,0), (27,0), (26,0), (15,0), (8,0),
  (14,0), (9,0), (19,0), (17,0), (40,0),
  (12,0), (43,0), (5,0), (16,0), (18,0),
  (34,0), (24,0), (10,0), (36,0), (1,0),
  (25,0), (3,0), (0,0), (44,8589934592), (22,12884901888),
  (46,15032385536), (11,16106127360), (37,16642998272), (23,16911433728), (13,17045651456),
  (29,17112760320), (31,17146314752), (42,17163091968), (4,17171480576), (35,17175674880),
  (7,17177772032), (30,8588886016), (28,4294443008), (38,2147221504), (33,1073610752),
  (39,536805376), (32,268402688), (21,134201344), (20,67100672), (2,33550336),
  (6,16775168), (41,8387584), (45,4193792), (27,2096896), (26,1048448),
  (15,524224), (8,262112), (14,131056), (9,65528), (19,32764),
  (17,16382), (40,8191), (12,4095), (43,2047), (5,1023),
  (16,511), (18,255), (34,127), (24,63), (10,31),
  (36,15), (1,7), (25,3), (3,1)],
  [
  (0,0), (373,8589934592), (774,12884901888), (892,15032385536), (810,16106127360),
  (1776,16642998272), (634,16911433728), (1423,17045651456), (1063,17112760320), (219,17146314752),
  (2016,17163091968), (2072,17171480576), (364,17175674880), (1934,17177772032), (453,17178820608),
  (122,17179344896), (696,17179607040), (1161,17179738112), (744,17179803648), (455,17179836416),
  (1290,17179852800), (490,17179860992), (1835,17179865088), (899,17179867136), (746,17179868160),
  (1784,17179868672), (1343,17179868928), (637,17179869056), (438,17179869120), (1935,17179869152),
  (1659,17179869168), (244,17179869176), (113,17179869180), (910,17179869182), (980,17179869183),
  (1798,17179869183), (1359,17179869183), (1274,17179869183), (1661,17179869183), (488,17179869183),
  (1820,17179869183), (1387,17179869183), (339,17179869183), (976,17179869183), (565,17179869183),
  (1952,17179869183), (1695,17179869183), (0,0), (514,17179869183), (257,17179869183),
  (1644,17179869183), (1233,17179869183), (1870,17179869183), (822,17179869183), (389,17179869183),
  (1721,17179869183), (548,17179869183), (935,17179869183), (850,17179869183), (411,17179869183),
  (1229,17179869183), (1299,8589934591), (2096,4294967295), (1965,2147483647), (550,1073741823),
  (274,536870911), (1771,268435455), (1572,134217727), (866,67108863), (425,33554431),
  (1463,16777215), (1310,8388607), (374,4194303), (1719,2097151), (919,1048575),
  (1754,524287), (1465,262143), (1048,131071), (1513,65535), (2087,32767),
  (1756,16383), (275,8191), (1845,4095), (137,2047), (193,1023),
  (1990,511), (1146,255), (786,127), (1575,63), (433,31),
  (1399,15), (1317,7), (1435,3), (1836,1)]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem ok47 : s47.Valid 34 20386 := by decide +kernel

def s59 : Sieve := ⟨59,9,3,
  [
  (0,0), (56,0), (28,0), (58,0), (14,0),
  (23,0), (29,0), (8,0), (7,0), (39,0),
  (41,0), (48,0), (44,0), (27,0), (4,0),
  (47,0), (33,0), (38,0), (49,0), (34,0),
  (50,0), (42,0), (24,0), (5,0), (22,0),
  (40,0), (43,0), (13,0), (2,0), (6,0),
  (53,0), (57,0), (46,0), (16,0), (19,0),
  (37,0), (54,0), (35,0), (17,0), (9,0),
  (25,0), (10,0), (21,0), (26,0), (12,0),
  (55,0), (32,0), (15,0), (11,0), (18,0),
  (20,0), (52,0), (51,0), (30,0), (36,0),
  (45,0), (1,0), (31,0), (3,0), (0,0),
  (56,8589934592), (28,12884901888), (58,15032385536), (14,16106127360), (23,16642998272),
  (29,16911433728), (8,17045651456), (7,17112760320), (39,17146314752), (41,17163091968),
  (48,17171480576), (44,17175674880), (27,17177772032), (4,17178820608), (47,17179344896),
  (33,17179607040), (38,17179738112), (49,17179803648), (34,17179836416), (50,17179852800),
  (42,17179860992), (24,17179865088), (5,17179867136), (22,17179868160), (40,17179868672),
  (43,8589934336), (13,4294967168), (2,2147483584), (6,1073741792), (53,536870896),
  (57,268435448), (46,134217724), (16,67108862), (19,33554431), (37,16777215),
  (54,8388607), (35,4194303), (17,2097151), (9,1048575), (25,524287),
  (10,262143), (21,131071), (26,65535), (12,32767), (55,16383),
  (32,8191), (15,4095), (11,2047), (18,1023), (20,511),
  (52,255), (51,127), (30,63), (36,31), (45,15),
  (1,7), (31,3), (3,1)],
  [
  (0,0), (1944,8589934592), (146,12884901888), (3008,15032385536), (1607,16106127360),
  (2088,16642998272), (1799,16911433728), (1365,17045651456), (1187,17112760320), (2812,17146314752),
  (454,17163091968), (2349,17171480576), (103,17175674880), (1089,17177772032), (417,17178820608),
  (2879,17179344896), (2865,17179607040), (1690,17179738112), (1052,17179803648), (34,17179836416),
  (1820,17179852800), (219,17179860992), (319,17179865088), (3132,17179867136), (2028,17179868160),
  (40,17179868672), (1518,17179868928), (1783,17179869056), (3188,17179869120), (2366,17179869152),
  (407,17179869168), (2535,17179869176), (695,17179869180), (2730,17179869182), (2143,17179869183),
  (1217,17179869183), (2178,17179869183), (2277,17179869183), (3380,17179869183), (68,17179869183),
  (438,17179869183), (2783,17179869183), (80,17179869183), (85,17179869183), (1251,17179869183),
  (1589,17179869183), (1979,17179869183), (2434,17179869183), (1073,17179869183), (136,17179869183),
  (2085,17179869183), (170,17179869183), (3178,17179869183), (1387,17179869183), (272,17179869183),
  (340,17179869183), (2774,17179869183), (680,17179869183), (1360,17179869183), (0,0),
  (2121,17179869183), (2801,17179869183), (707,17179869183), (3141,17179869183), (3209,17179869183),
  (2094,17179869183), (303,17179869183), (3311,17179869183), (1396,17179869183), (3345,17179869183),
  (2408,17179869183), (1047,17179869183), (1502,17179869183), (1892,17179869183), (2230,17179869183),
  (3396,17179869183), (3401,17179869183), (698,17179869183), (3043,17179869183), (3413,17179869183),
  (101,17179869183), (1204,17179869183), (1303,17179869183), (2264,17179869183), (1338,17179869183),
  (751,8589934591), (2786,4294967295), (946,2147483647), (3074,1073741823), (1115,536870911),
  (293,268435455), (1698,134217727), (1963,67108863), (3441,33554431), (1453,16777215),
  (349,8388607), (3162,4194303), (3262,2097151), (1661,1048575), (3447,524287),
  (2429,262143), (1791,131071), (616,65535), (602,32767), (3064,16383),
  (2392,8191), (3378,4095), (1132,2047), (3027,1023), (669,511),
  (2294,255), (2116,127), (1682,63), (1393,31), (1874,15),
  (473,7), (3335,3), (1537,1)]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem ok59 : s59.Valid 34 20386 := by decide +kernel

def checks : List Sieve := [s19, s23, s31, s43, s47, s59]
theorem check_valid : ∀ z ∈ checks, z.Valid 34 20386 := by
  simp only [checks, List.mem_cons, List.not_mem_nil, or_false]
  intro z h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok19
  · exact ok23
  · exact ok31
  · exact ok43
  · exact ok47
  · exact ok59

set_option maxRecDepth 8192 in
noncomputable def part0 : List Entry := [
  (1, [(4807,1,1,103,0)]),
  (19, [(9498,9,1,8087,0), (9982,2,1,211,0), (10603,3,1,83,0), (13438,2,1,787,0), (13547,0,0,0,0), (17112,1,1,2579,0)]),
  (23, [(1330,3,1,359,0), (3085,2,1,151,0), (3401,2,1,547,0), (7429,0,0,0,0), (10602,8,1,1543,0), (10830,6,1,1571,0), (12307,2,1,1303,0), (13167,10,1,10079,0), (14725,9,1,71,0), (15903,1,1,83,0), (17081,7,1,3631,0), (17328,5,1,283,0)]),
  (31, [(437,1,1,127,0), (1786,3,1,71,0), (3059,1,1,167,0), (3933,1,1,383,0), (5472,4,1,139,0), (6403,1,1,1019,0), (7567,4,1,83,0), (8949,1,1,227,0), (9177,6,1,467,0), (10488,6,1,883,0), (11750,1,1,179,0), (12926,2,1,479,0), (13547,0,0,0,0), (13984,2,1,2203,0), (15238,1,1,1571,0), (15523,4,1,2287,0), (16530,2,1,599,0), (19209,6,1,223,0), (19665,4,1,5927,0)]),
  (43, [(4807,4,1,211,0), (5301,2,1,107,0), (6726,6,1,67,0), (9614,2,1,211,0), (13547,1,1,131,0), (15352,2,1,271,0)]),
  (47, [(2346,3,1,127,0), (3420,3,1,79,0), (9073,1,1,199,0), (9424,3,1,79,0), (11408,1,1,967,0), (13547,1,1,83,0), (16864,4,1,43,0)]),
  (59, [(1311,7,1,151,0), (2185,9,1,71,0), (6555,3,1,71,0), (13547,1,1,463,0), (18791,2,1,67,0)]),
  (67, [(3059,2,1,227,0)]),
  (71, []),
  (79, [(5909,3,1,67,0)]),
  (83, [(4332,1,1,983,0), (7429,3,1,367,0), (10203,1,1,223,0)]),
  (103, [(4712,4,1,2063,0)]),
  (107, []),
  (127, [(19883,3,1,23,0)]),
  (131, []),
  (139, [(6785,1,1,83,0), (9296,3,1,1019,0), (9821,6,1,79,0), (12236,5,1,1667,0), (16910,4,1,151,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part0_ok : Checked (Cleared 34 20386 621618713 checks part0) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part16 : List Entry := [
  (151, [(2185,3,1,907,0), (6107,2,1,191,0), (13547,1,1,359,0)]),
  (163, [(4960,4,1,191,0), (13547,3,1,419,0)]),
  (167, [(13547,1,1,443,0)]),
  (179, [(13547,1,1,419,0), (16169,2,1,607,0)]),
  (191, [(6417,2,1,1567,0), (16120,4,1,983,0)]),
  (199, [(3505,2,1,167,0), (4370,3,1,823,0), (10051,7,1,79,0), (18791,3,1,443,0)]),
  (211, [(9039,2,1,67,0)]),
  (223, [(14964,3,1,271,0), (20026,3,1,4127,0)]),
  (227, [(6923,2,1,103,0), (13110,4,1,347,0), (19228,7,1,1567,0)]),
  (239, [(1978,10,1,19,0)]),
  (251, [(817,13,1,67,0), (7544,8,1,239,0), (12673,1,1,911,0), (13547,3,1,2539,0), (15806,3,1,491,0)]),
  (263, []),
  (271, [(7429,2,1,127,0), (13547,3,1,79,0)]),
  (283, [(1178,2,1,359,0)]),
  (307, [(16606,4,1,71,0)]),
  (311, [(13110,2,1,163,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part16_ok : Checked (Cleared 34 20386 621618713 checks part16) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part32 : List Entry := [
  (331, [(3496,3,1,139,0)]),
  (347, [(9315,1,1,227,0), (13547,3,1,67,0)]),
  (359, [(2295,1,1,107,0), (13547,4,1,6599,0)]),
  (361, [(6717,4,1,991,0), (8487,8,1,79,0), (14443,5,1,5651,0), (14973,1,1,2311,0), (17825,3,1,643,0), (18538,1,1,347,0), (18786,2,1,5051,0)]),
  (367, [(3565,3,1,1291,0), (13547,5,1,47,0), (19646,1,1,2111,0)]),
  (379, [(4712,2,1,1283,0), (5313,5,1,67,0)]),
  (383, []),
  (419, [(4805,1,1,83,0), (7068,8,1,151,0), (15903,1,1,79,0)]),
  (431, [(18538,2,1,191,0)]),
  (437, [
   [(114,0,0,0,0), (585,5,1,659,0), (1054,2,1,1283,0), (1479,1,1,151,0), (1488,5,1,1931,0), (2418,4,1,79,0), (2604,6,1,103,0), (2769,2,1,191,0), (2821,3,1,131,0), (2945,0,0,0,0), (3038,12,1,439,0), (3131,3,1,71,0), (3176,2,1,67,0), (3217,5,1,107,0), (4025,0,0,0,0), (4061,5,1,139,0), (4214,12,1,163,0), (4278,0,0,0,0), (4371,1,1,911,0), (4867,1,1,1471,0), (4919,16,1,3463,0), (4960,5,1,71,0), (5332,3,1,71,0), (5432,1,1,139,0), (5951,2,1,491,0)],
   [(6184,3,1,71,0), (6560,1,1,103,0), (6908,1,1,71,0), (7429,0,0,0,0), (7869,2,1,2099,0), (8058,3,1,67,0), (8273,3,1,479,0), (8858,1,1,263,0), (9052,2,1,331,0), (9192,7,1,1303,0), (9796,4,1,647,0), (10199,1,1,503,0), (10312,3,1,499,0), (10602,0,0,0,0), (10905,5,1,67,0), (11156,2,1,79,0), (11625,5,1,347,0), (11749,8,1,127,0), (11825,1,1,83,0), (12152,3,1,439,0), (13206,4,1,2699,0), (13330,6,1,563,0), (13788,5,1,311,0), (14596,1,1,283,0), (14601,2,1,71,0)],
   [(14663,4,1,79,0), (14858,0,0,0,0), (15117,1,1,239,0), (15624,1,1,103,0), (15635,3,1,179,0), (15934,5,1,331,0), (15961,8,1,103,0), (16058,1,1,83,0), (16805,1,1,83,0), (17081,0,0,0,0), (17174,5,1,103,0), (17577,2,1,2251,0), (18000,3,1,211,0), (18518,1,1,1019,0), (18593,3,1,1951,0), (18799,4,1,127,0), (18817,1,1,103,0), (18910,2,1,227,0), (18941,1,1,239,0), (19334,12,1,67,0), (19401,3,1,587,0), (19437,0,0,0,0), (19530,1,1,487,0), (20274,1,1,251,0), (20367,3,1,79,0)]].flatten),
  (439, [(9614,4,1,103,0), (10051,1,1,83,0), (20102,4,1,587,0)]),
  (443, [(7068,2,1,23,0)]),
  (463, []),
  (467, []),
  (479, [(14915,1,1,107,0)]),
  (487, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part32_ok : Checked (Cleared 34 20386 621618713 checks part32) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part48 : List Entry := [
  (491, [(6245,1,1,151,0), (13547,2,1,1663,0), (18734,4,1,383,0)]),
  (499, [(8303,1,1,71,0), (19366,1,1,487,0)]),
  (503, []),
  (523, [(2185,3,1,79,0), (5301,2,1,1031,0), (5520,3,1,179,0)]),
  (529, [(2470,4,1,151,0), (2945,5,1,2383,0), (4123,1,1,83,0), (5301,2,1,179,0), (10526,4,1,1487,0), (11191,2,1,103,0), (13299,2,1,263,0), (15841,3,1,163,0), (18753,1,1,2287,0), (20026,12,1,271,0)]),
  (547, [(15903,2,1,643,0)]),
  (563, [(17917,4,1,367,0)]),
  (571, []),
  (587, [(3197,4,1,743,0), (6118,5,1,719,0)]),
  (589, [
   [(210,3,2,503,0), (391,1,1,139,0), (459,6,1,71,0), (529,3,1,359,0), (828,5,1,151,0), (848,3,1,107,0), (1016,4,1,1103,0), (1794,2,1,139,0), (2162,1,1,523,0), (2369,13,1,223,0), (2575,5,1,179,0), (2714,3,1,163,0), (2783,3,1,79,0), (2852,0,0,0,0), (3151,2,1,131,0), (3384,8,1,79,0), (3668,10,1,523,0), (3795,2,1,1511,0), (3913,3,1,67,0), (4071,2,1,163,0), (4117,3,1,719,0), (4202,3,1,103,0), (4416,4,1,71,0), (4655,0,0,0,0), (4784,3,1,67,0)],
   [(4945,6,1,239,0), (5198,1,1,1447,0), (5336,1,1,971,0), (5474,6,1,67,0), (5773,1,1,167,0), (5934,2,1,1499,0), (6031,2,1,79,0), (6138,0,0,0,0), (6394,2,1,307,0), (6536,0,0,0,0), (6555,0,0,0,0), (6739,2,1,367,0), (6807,4,1,823,0), (6919,8,1,3931,0), (6992,0,0,0,0), (7038,1,1,107,0), (7314,1,1,251,0), (7391,0,0,0,0), (7616,7,1,307,0), (7830,4,1,151,0), (8096,13,1,8311,0), (8303,0,0,0,0), (8648,2,1,167,0), (8958,6,1,67,0), (9729,1,1,67,0)],
   [(9936,5,1,127,0), (9946,6,1,1051,0), (10261,0,0,0,0), (10350,1,1,587,0), (10368,3,1,239,0), (10879,2,1,1471,0), (11151,10,1,6619,0), (11609,0,0,0,0), (11684,1,1,547,0), (11983,1,1,79,0), (12097,2,1,1171,0), (12236,0,0,0,0), (12259,2,1,727,0), (12484,1,1,139,0), (12604,3,1,83,0), (12766,2,1,347,0), (13041,2,1,1811,0), (13712,2,1,367,0), (13789,1,1,167,0), (13846,2,1,839,0), (13961,1,1,599,0), (14213,1,1,2011,0), (14495,3,1,1163,0), (14582,2,1,139,0), (14674,6,1,3343,0)],
   [(14917,5,1,67,0), (16008,3,1,167,0), (16082,1,1,1291,0), (16215,12,1,239,0), (16284,2,1,331,0), (16378,0,0,0,0), (16928,5,1,131,0), (17204,1,1,347,0), (17247,3,1,251,0), (17415,4,1,283,0), (17427,2,1,67,0), (17480,0,0,0,0), (17549,1,1,127,0), (17917,0,0,0,0), (17986,2,1,1667,0), (18056,9,1,71,0), (18998,1,1,823,0), (19251,0,0,0,0), (19389,1,1,163,0), (19468,0,0,0,0), (19527,4,1,571,0), (19665,0,0,0,0)]].flatten),
  (599, [(6992,1,1,883,0)]),
  (607, [(13547,4,1,1811,0)]),
  (619, [(10005,1,1,1367,0), (13984,2,1,83,0), (16606,1,1,1583,0)]),
  (631, []),
  (643, [(6251,1,1,103,0), (12502,6,1,251,0), (14725,2,1,179,0), (15732,5,1,103,0)]),
  (647, [(19627,5,1,191,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part48_ok : Checked (Cleared 34 20386 621618713 checks part48) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part64 : List Entry := [
  (659, [(17480,4,1,59,0)]),
  (683, []),
  (691, [(8303,1,1,211,0), (11408,1,1,563,0), (13547,1,1,151,0), (16606,9,1,1783,0)]),
  (701, []),
  (709, [(713,2,1,151,0), (9177,4,1,47,0)]),
  (713, [
   [(19,4,1,83,167), (114,3,5,211,0), (228,8,3,271,0), (285,2,2,379,0), (342,1,2,211,0), (475,20,1,167,127), (826,1,1,67,0), (1499,7,1,103,0), (1546,1,1,691,0), (1634,4,1,907,0), (1653,1,1,83,0), (2062,3,1,67,0), (2204,2,1,307,0), (2425,4,1,131,0), (2432,1,1,1427,0), (2451,4,1,67,0), (2546,4,1,103,0), (2582,10,1,79,0), (2660,1,1,179,0), (2679,6,1,307,0), (2926,5,1,359,0), (2983,3,1,283,0), (3021,1,1,107,0), (3154,1,1,167,0), (3553,6,1,107,0)],
   [(3705,1,1,239,0), (3724,1,1,443,0), (4180,1,1,71,0), (4465,8,1,127,0), (4693,1,1,751,0), (4943,3,1,67,0), (4997,4,1,67,0), (5016,5,1,67,0), (5244,0,0,0,0), (5339,3,1,191,0), (5358,3,1,307,0), (5364,2,1,1483,0), (5674,4,1,263,0), (5776,3,1,239,0), (5947,3,1,79,0), (5966,5,1,3347,0), (6004,1,1,947,0), (6082,3,1,67,0), (6192,3,1,199,0), (6241,16,1,107,0), (6251,11,1,271,0), (6345,7,1,131,0), (6509,0,0,0,0), (6517,3,1,2203,0), (6536,1,1,907,0)],
   [(6745,11,1,83,0), (6916,1,1,263,0), (6992,0,0,0,0), (7011,10,1,107,0), (7144,2,1,863,0), (7258,1,1,67,0), (7467,3,1,151,0), (7562,5,1,67,0), (7592,4,1,1583,0), (7809,1,1,331,0), (8056,1,1,151,0), (8151,1,1,727,0), (8189,2,1,211,0), (8284,5,1,191,0), (8292,7,1,67,0), (8379,4,1,107,0), (8607,1,1,643,0), (8664,2,1,239,0), (8702,6,1,1259,0), (8778,2,1,3307,0), (9272,5,1,79,0), (9275,2,1,227,0), (9488,6,1,167,0), (9690,2,1,1951,0), (9804,1,1,67,0)],
   [(9823,2,1,191,0), (10089,3,1,131,0), (10210,3,1,1063,0), (10279,2,1,443,0), (10393,5,1,283,0), (10520,5,1,227,0), (10580,0,0,0,0), (10602,0,0,0,0), (10735,2,1,3719,0), (10830,6,1,103,0), (10849,1,1,983,0), (10885,6,1,179,0), (10963,1,1,499,0), (11001,9,1,619,0), (11180,4,1,1283,0), (11293,0,0,0,0), (11457,9,1,191,0), (11894,4,1,167,0), (12024,3,1,191,0), (12027,5,1,131,0), (12066,6,1,103,0), (12350,1,1,67,0), (12635,1,1,163,0), (12730,1,1,463,0), (13281,2,1,2207,0)],
   [(13414,3,1,691,0), (13461,2,1,439,0), (13593,0,0,0,0), (13642,10,1,79,0), (14174,1,1,1123,0), (14269,1,1,83,0), (14307,5,1,647,0), (14934,2,1,179,0), (15048,6,1,743,0), (15173,2,1,2087,0), (15295,0,0,0,0), (15409,7,1,167,0), (15428,8,1,227,0), (15523,4,1,919,0), (15960,7,1,8543,0), (16055,1,1,103,0), (16340,1,1,79,0), (16349,3,1,787,0), (16549,7,1,719,0), (16625,1,1,487,0), (16657,2,1,839,0), (16815,5,1,2663,0), (16853,19,1,83,0), (16865,2,1,107,0), (17022,4,1,2539,0)],
   [(17069,4,1,103,0), (17120,4,1,79,0), (17518,3,1,563,0), (17585,7,1,967,0), (17700,6,1,983,0), (17727,3,1,3571,0), (18183,6,1,67,0), (18202,3,1,1279,0), (18278,2,1,71,0), (18335,2,1,179,0), (18411,6,1,83,0), (18449,2,1,263,0), (18772,7,1,439,0), (18791,0,0,0,0), (18827,5,1,163,0), (18886,3,1,1427,0), (18980,5,1,191,0), (19228,0,0,0,0), (19399,2,1,5783,0), (19494,4,1,947,0), (19753,4,1,1499,0), (19893,1,1,3803,0), (19988,1,1,67,0), (20197,9,1,10243,0)]].flatten),
  (719, [(5890,1,1,131,0), (13547,1,1,443,0), (19964,1,1,223,0)]),
  (727, [(3496,3,1,131,0), (6555,6,1,739,0), (13110,3,1,739,0)]),
  (733, []),
  (739, [(4864,2,1,179,0), (13547,2,1,103,0), (18377,2,1,3067,0)]),
  (743, [(13718,6,1,79,0)]),
  (751, []),
  (757, [(20026,2,1,43,0)]),
  (761, [(11730,7,1,19,0)]),
  (769, [(13547,5,1,271,0)]),
  (773, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part64_ok : Checked (Cleared 34 20386 621618713 checks part64) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part80 : List Entry := [
  (787, [(8227,1,1,263,0), (13547,4,1,103,0), (17825,4,1,167,0)]),
  (797, [(322,13,3,911,0), (6612,1,1,139,0), (8625,1,1,179,0), (8835,3,1,619,0)]),
  (809, [(874,3,1,43,0), (13547,4,1,1831,0)]),
  (811, [(3496,2,1,83,0), (3933,4,1,347,0)]),
  (817, [(207,3,2,71,79), (322,3,3,163,0), (2139,2,1,83,0), (2356,0,0,0,0), (4681,2,1,631,0), (5704,4,1,67,0), (7774,1,1,431,0), (9196,0,0,0,0), (12972,3,1,103,0), (14260,2,1,619,0), (14329,2,1,79,0), (16215,1,1,139,0), (17537,0,0,0,0)]),
  (821, []),
  (823, [(13547,3,1,211,0), (15010,4,1,7351,0)]),
  (827, [(19,3,3,163,71), (3059,1,1,139,0)]),
  (829, [(779,2,1,23,0), (9013,2,1,79,0), (12635,3,1,59,0)]),
  (839, [(4847,1,1,31,0), (6517,1,1,1163,0)]),
  (853, []),
  (857, [(14145,3,1,131,0)]),
  (859, [(15732,1,1,179,0), (18791,3,1,139,0)]),
  (863, []),
  (877, [(9177,3,1,1187,0), (12121,2,1,127,0)]),
  (881, [(17803,10,1,367,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part80_ok : Checked (Cleared 34 20386 621618713 checks part80) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part96 : List Entry := [
  (883, [(13547,3,1,67,0), (15314,2,1,307,0)]),
  (887, [(11224,2,1,107,0)]),
  (893, [(464,1,2,127,0), (1174,2,1,83,0), (1955,7,1,191,0), (2976,7,1,419,0), (3410,2,1,107,0), (6417,1,1,2243,0), (6716,1,1,1879,0), (6992,0,0,0,0), (7130,5,1,191,0), (8119,7,1,359,0), (11408,2,1,127,0), (12029,7,1,2371,0), (13547,0,0,0,0), (15686,1,1,487,0), (17917,0,0,0,0)]),
  (907, []),
  (911, [(13547,3,1,239,0), (18696,3,1,67,0)]),
  (919, []),
  (929, [(11977,2,1,2767,0)]),
  (937, []),
  (941, [(2852,4,1,1663,0), (10051,3,1,3779,0)]),
  (947, []),
  (953, [(5111,1,1,131,0), (12369,2,1,907,0)]),
  (961, [(1196,7,1,251,0), (1647,2,1,179,0), (3268,10,1,4651,0), (5635,5,1,179,0), (6783,1,1,1327,0), (6951,2,1,67,0), (6992,2,1,151,0), (7705,1,1,223,0), (7866,2,1,3779,0), (9177,5,1,2099,0), (9462,2,1,503,0), (12236,2,1,419,0), (12673,10,1,67,0), (13547,0,0,0,0), (13984,1,1,151,0), (14421,5,1,47,0), (15352,4,1,491,0), (17802,3,1,383,0), (18031,3,1,271,0), (18791,1,1,71,0), (19152,3,1,1439,0)]),
  (967, [(3610,2,1,83,0)]),
  (971, []),
  (977, [(4370,2,1,191,0), (6555,1,1,67,0), (7866,7,1,647,0), (13110,2,1,643,0), (13547,1,1,523,0), (19665,6,1,2707,0)]),
  (983, [(437,21,2,211,43), (1748,6,1,547,0), (8740,3,1,71,0), (13547,1,1,127,0), (16279,7,1,3931,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part96_ok : Checked (Cleared 34 20386 621618713 checks part96) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part112 : List Entry := [
  (989, [(1292,2,1,179,0), (1349,2,1,883,0), (1767,2,1,607,0), (1951,13,1,811,0), (2170,3,1,1487,0), (2786,1,1,491,0), (3534,1,1,607,0), (3553,11,1,163,0), (4123,1,1,127,0), (4902,0,0,0,0), (5301,4,1,71,0), (5795,1,1,139,0), (7106,8,1,79,0), (8246,14,1,47,0), (9424,2,1,367,0), (9804,0,0,0,0), (11811,2,1,3319,0), (12276,1,1,1087,0), (12369,3,1,199,0), (12958,2,1,1619,0), (13357,2,1,83,0), (13547,0,0,0,0), (14212,4,1,79,0), (14444,0,0,0,0), (15531,1,1,79,0), (16910,6,1,2339,0), (18259,6,1,1303,0), (19095,3,1,2767,0)]),
  (991, []),
  (997, [(20254,2,1,823,0)]),
  (1009, [(8246,1,1,823,0), (18446,5,1,191,0)]),
  (1013, [(12834,1,1,103,0), (13547,7,1,271,0)]),
  (1019, [(13547,7,1,79,0), (13669,6,1,227,0)]),
  (1021, [(13547,8,1,251,0), (15893,1,1,19,0)]),
  (1031, []),
  (1033, []),
  (1039, [(6324,1,1,127,0), (12369,3,1,103,0)]),
  (1049, [(13984,2,1,827,0), (16545,9,1,1999,0)]),
  (1051, [(2139,4,1,79,0), (13547,3,1,587,0)]),
  (1061, []),
  (1063, []),
  (1069, []),
  (1081, [(684,2,2,919,0), (1026,2,2,83,0), (1178,1,2,359,0), (2945,2,1,227,0), (9803,1,1,419,0), (10013,2,1,211,0), (13376,1,1,71,0), (13547,0,0,0,0), (14136,4,1,71,0), (17670,3,1,223,0), (20311,6,1,739,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part112_ok : Checked (Cleared 34 20386 621618713 checks part112) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part128 : List Entry := [
  (1087, []),
  (1091, [(12616,4,1,487,0)]),
  (1093, [(13547,4,1,131,0), (19665,2,1,103,0)]),
  (1097, []),
  (1103, [(18745,9,1,103,0)]),
  (1109, [(8189,4,1,43,0)]),
  (1117, [(1449,3,1,1367,0), (7657,3,1,79,0), (13547,1,1,43,0)]),
  (1121, [(1334,3,2,251,0), (1426,18,1,47,0), (3565,13,1,1063,0), (3795,2,1,311,0), (4140,10,1,83,0), (4554,9,1,367,0), (5681,0,0,0,0), (5704,6,1,271,0), (8502,4,1,163,0), (10375,10,1,179,0), (12772,6,1,311,0), (14570,1,1,263,0), (17043,0,0,0,0), (18308,2,1,79,0), (19136,1,1,211,0), (20026,0,0,0,0)]),
  (1123, [(4278,2,1,67,0), (18791,1,1,79,0)]),
  (1129, [(5842,1,1,103,0), (6118,1,1,131,0), (9177,2,1,2011,0), (11162,1,1,307,0), (14725,4,1,163,0), (18354,1,1,2011,0), (19251,3,1,859,0)]),
  (1151, [(4278,2,1,379,0), (6479,1,1,631,0), (13984,1,1,599,0)]),
  (1153, [(17518,1,1,23,0)]),
  (1163, [(1216,5,2,227,0), (12369,2,1,787,0), (17974,6,1,211,0)]),
  (1171, [(15249,3,1,2671,0)]),
  (1181, [(11362,7,1,83,0)]),
  (1187, [(868,5,2,547,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part128_ok : Checked (Cleared 34 20386 621618713 checks part128) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part144 : List Entry := [
  (1193, []),
  (1201, [(13547,2,1,107,0)]),
  (1213, [(6118,1,1,47,0), (8556,2,1,1319,0), (14725,2,1,67,0)]),
  (1217, [(2622,6,1,43,0), (3564,3,1,71,0)]),
  (1223, []),
  (1229, [(6992,1,1,179,0), (16261,3,1,331,0), (17231,3,1,151,0), (18869,1,1,199,0)]),
  (1231, [(19589,1,1,443,0)]),
  (1237, [(19696,3,1,103,0)]),
  (1249, []),
  (1259, [(11191,2,1,619,0), (16568,1,1,79,0)]),
  (1273, [(851,7,3,199,0), (2553,4,1,107,0), (5796,5,1,131,0), (12121,4,1,139,0)]),
  (1277, [(5704,3,1,47,0)]),
  (1279, [(19228,2,1,503,0)]),
  (1283, [(13547,2,1,151,0)]),
  (1289, []),
  (1291, [(10013,3,1,2131,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part144_ok : Checked (Cleared 34 20386 621618713 checks part144) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part160 : List Entry := [
  (1297, [(13547,2,1,971,0)]),
  (1301, [(6118,3,1,263,0), (13547,2,1,4723,0), (20102,3,1,619,0)]),
  (1303, [(9215,1,1,139,0)]),
  (1307, []),
  (1319, [(14536,3,1,643,0)]),
  (1321, []),
  (1327, [(299,1,1,211,67)]),
  (1333, [
   [(233,3,9,179,0), (437,7,2,647,107), (690,5,3,431,0), (798,3,3,383,0), (874,6,1,631,107), (931,3,3,103,0), (1311,3,2,71,0), (1656,2,2,379,0), (1748,3,2,631,0), (1862,3,2,379,0), (2365,0,0,0,0), (2369,2,1,127,0), (2622,2,1,631,0), (3153,2,1,131,0), (3211,6,1,67,0), (3496,9,1,47,0), (3933,1,1,71,0), (4306,2,1,643,0), (4370,6,1,1063,0), (5244,1,1,631,0), (5336,4,1,167,0), (5438,1,1,83,0), (5840,4,1,1531,0), (5934,0,0,0,0), (6118,2,1,79,0)],
   [(6422,3,1,67,0), (6498,3,1,179,0), (6555,4,1,1063,0), (6992,5,1,71,0), (7296,2,1,163,0), (7866,2,1,3739,0), (7942,4,1,263,0), (8189,2,1,719,0), (8455,4,1,151,0), (8855,4,1,19,0), (8993,1,1,587,0), (9177,4,1,167,0), (9253,7,1,79,0), (9959,6,1,131,0), (10373,2,1,379,0), (10982,1,1,251,0), (11362,3,1,307,0), (11575,5,1,227,0), (11799,2,1,131,0), (11913,4,1,947,0), (12236,1,1,79,0), (12673,3,1,103,0), (12806,5,1,359,0), (13262,3,1,107,0), (13547,0,0,0,0)],
   [(13680,4,1,563,0), (13775,4,1,3623,0), (13984,8,1,503,0), (14003,2,1,199,0), (14237,5,1,103,0), (14421,3,1,1531,0), (14466,5,1,67,0), (14858,5,1,2111,0), (15571,3,1,5119,0), (15637,3,1,199,0), (16169,5,1,131,0), (16549,1,1,127,0), (16583,5,1,311,0), (16629,3,1,251,0), (17296,1,1,211,0), (17347,5,1,67,0), (17480,2,1,71,0), (17641,2,1,223,0), (17917,6,1,163,0), (18240,1,1,79,0), (18506,7,1,367,0), (18791,0,0,0,0), (19209,8,1,71,0), (19903,2,1,1907,0), (20378,1,1,83,0)]].flatten),
  (1349, [(1426,2,2,827,0), (1488,1,2,239,0), (7687,4,1,127,0), (8648,10,1,1231,0), (9729,1,1,347,0), (13018,2,1,163,0), (18123,2,1,83,0), (18378,7,1,103,0)]),
  (1357, [(217,2,2,383,67), (323,2,7,71,0), (1767,5,2,691,0), (2241,1,1,443,0), (3534,3,1,1091,0), (4123,6,1,3119,0), (4161,5,1,67,0), (8246,3,1,3119,0), (10281,0,0,0,0), (11248,4,1,67,0), (15485,1,1,71,0), (15666,1,1,127,0), (16872,8,1,311,0), (17546,1,1,2687,0), (18164,3,1,103,0), (18259,1,1,67,0), (18354,0,0,0,0), (19646,5,1,8059,0)]),
  (1361, [(18538,2,1,19,0)]),
  (1367, []),
  (1373, []),
  (1381, []),
  (1399, [(2185,3,1,599,0), (2679,1,1,31,0), (13846,2,1,491,0)]),
  (1409, [(8246,2,1,1511,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part160_ok : Checked (Cleared 34 20386 621618713 checks part160) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part176 : List Entry := [
  (1423, [(3933,1,1,67,0), (11609,2,1,1567,0)]),
  (1427, [(13547,5,1,163,0), (15314,2,1,1279,0)]),
  (1429, [(13547,2,1,379,0), (17480,4,1,547,0)]),
  (1433, [(437,4,2,71,83), (1767,6,2,59,0), (9348,1,1,131,0)]),
  (1439, [(4712,5,1,263,0)]),
  (1447, [(14835,4,1,179,0)]),
  (1451, [(9614,1,1,67,0), (13547,9,1,9479,0)]),
  (1453, []),
  (1457, [
   [(57,1,13,131,383), (69,4,3,139,823), (322,8,8,911,0), (777,1,3,223,0), (874,1,3,251,0), (1311,1,2,103,0), (2406,1,1,379,0), (2622,4,1,71,0), (3128,9,1,79,0), (3933,3,1,79,0), (4370,4,1,131,0), (4788,3,1,239,0), (5175,2,1,2851,0), (5263,1,1,83,0), (5681,10,1,43,0), (6555,6,1,607,0), (7866,5,1,607,0), (7933,7,1,1511,0), (8740,2,1,131,0), (8786,9,1,71,0), (9269,0,0,0,0), (9538,3,1,1103,0), (10028,3,1,71,0), (10051,3,1,151,0), (10564,2,1,419,0)],
   [(10925,2,1,127,0), (11799,1,1,79,0), (12027,1,1,179,0), (12236,5,1,547,0), (12696,2,1,1619,0), (13396,2,1,211,0), (13547,0,0,0,0), (14340,5,1,283,0), (14573,3,1,67,0), (14820,8,1,727,0), (14921,2,1,103,0), (15042,1,1,2903,0), (15162,3,1,1699,0), (16169,1,1,1459,0), (16284,9,1,8779,0), (16383,1,1,67,0), (16606,2,1,283,0), (17043,8,1,103,0), (17157,2,1,79,0), (17628,1,1,1459,0), (17917,2,1,179,0), (19589,4,1,2659,0), (19931,1,1,71,0), (20102,5,1,307,0), (20159,2,1,79,0)],
   [(20273,6,1,743,0)]].flatten),
  (1459, []),
  (1471, [(3534,7,1,67,0), (5301,3,1,83,0), (9331,9,1,283,0), (15903,1,1,83,0)]),
  (1481, [(16475,1,1,79,0)]),
  (1483, [(9614,4,1,1319,0), (13547,2,1,199,0)]),
  (1487, [(1550,2,2,347,0), (12540,1,1,619,0)]),
  (1489, [(874,6,3,1723,0), (1311,4,1,1723,251), (2622,2,1,1723,0), (13547,1,1,1319,0)]),
  (1493, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part176_ok : Checked (Cleared 34 20386 621618713 checks part176) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part192 : List Entry := [
  (1499, [(8901,3,1,71,0), (11868,5,1,479,0), (13547,7,1,83,0), (16169,4,1,211,0)]),
  (1501, [(690,2,4,787,0), (3059,0,0,0,0), (3956,2,1,1327,0), (10879,12,1,487,0), (13547,0,0,0,0)]),
  (1511, [(437,21,1,2551,227), (13547,2,1,67,0)]),
  (1523, []),
  (1531, [(1957,2,1,251,23), (15314,5,1,311,0)]),
  (1541, [(1140,4,3,131,0), (2565,3,2,563,0), (4104,9,1,431,0), (6820,6,1,139,0), (8246,1,1,311,0), (10147,8,1,3371,0), (10602,1,1,107,0)]),
  (1543, [(9424,1,1,43,0), (17763,5,1,71,0)]),
  (1549, []),
  (1553, [(13547,3,1,67,0)]),
  (1559, [(4623,1,1,991,0), (15314,2,1,2999,0)]),
  (1567, [(13547,3,1,443,0)]),
  (1571, []),
  (1577, [(13547,0,0,0,0)]),
  (1579, [(9177,3,1,487,0), (12236,2,1,67,0), (13547,12,1,131,0)]),
  (1583, [(10640,2,1,359,0), (18515,4,1,3691,0)]),
  (1597, [(11362,2,1,811,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part192_ok : Checked (Cleared 34 20386 621618713 checks part192) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part208 : List Entry := [
  (1601, [(513,5,4,43,227), (13547,3,1,1571,0), (19456,4,1,67,0)]),
  (1607, [(5377,12,1,79,0)]),
  (1609, [(3427,5,1,19,0), (13547,1,1,1747,0)]),
  (1613, [(2185,4,1,179,107), (3059,5,1,139,0), (6555,2,1,79,0)]),
  (1619, [(13547,7,1,163,0)]),
  (1621, [(2139,6,2,2383,0), (13547,4,1,223,0)]),
  (1627, []),
  (1633, [(1520,13,1,487,151), (2418,1,2,107,0), (6802,6,1,1451,0), (10013,2,1,971,0), (14782,3,1,67,0), (17001,1,1,2131,0), (17081,2,1,67,0)]),
  (1637, [(9444,2,1,79,0), (10488,2,1,3863,0)]),
  (1657, [(20026,3,1,59,0)]),
  (1663, []),
  (1667, []),
  (1669, [(7429,1,1,151,0), (16616,5,1,151,0)]),
  (1693, [(12255,2,1,239,0), (16606,3,1,199,0)]),
  (1697, [(6789,3,1,179,0)]),
  (1699, [(5146,1,1,887,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part208_ok : Checked (Cleared 34 20386 621618713 checks part208) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part224 : List Entry := [
  (1709, [(1748,1,2,67,0), (10124,1,1,79,0)]),
  (1721, []),
  (1723, [(13547,9,1,43,0)]),
  (1733, []),
  (1741, [(1748,3,2,79,0)]),
  (1747, [(690,3,5,431,0), (6118,2,1,443,0), (14973,1,1,107,0)]),
  (1753, [(9269,1,1,67,0), (13547,2,1,739,0)]),
  (1759, [(5476,3,1,47,0)]),
  (1777, [(9424,1,1,1427,0)]),
  (1783, [(3059,1,2,263,0), (13547,1,1,1907,0), (17385,2,1,43,0), (18791,2,1,107,0)]),
  (1787, [(8303,5,1,599,0)]),
  (1789, [(3059,5,1,67,131), (13547,4,1,131,0)]),
  (1801, [(1900,7,2,131,0)]),
  (1811, [(7799,2,1,263,0), (17043,6,1,199,0)]),
  (1817, [(1786,1,3,71,0), (8835,1,1,1367,0), (9576,1,1,67,0), (12958,4,1,107,0), (15342,5,1,67,0), (17825,0,0,0,0)]),
  (1823, [(5704,1,1,379,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part224_ok : Checked (Cleared 34 20386 621618713 checks part224) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part240 : List Entry := [
  (1829, [
   [(207,1,8,359,67), (322,1,2,79,71), (1311,2,1,71,199), (2622,1,2,71,0), (3648,2,1,227,0), (4351,1,1,79,0), (4692,5,1,1747,0), (4807,7,1,71,0), (4921,2,1,139,0), (5548,4,1,163,0), (5681,1,1,311,0), (7429,2,1,79,0), (8550,7,1,67,0), (8740,5,1,491,0), (8930,1,1,67,0), (9177,2,1,1543,0), (9614,9,1,683,0), (10051,11,1,107,0), (10146,5,1,1619,0), (10304,3,1,1319,0), (10488,5,1,3851,0), (11362,2,1,127,0), (11438,1,1,271,0), (12067,1,1,643,0), (12673,3,1,179,0)],
   [(13053,4,1,67,0), (13984,5,1,331,0), (14402,7,1,83,0), (15525,1,1,991,0), (15732,3,1,83,0), (16123,2,1,67,0), (16128,2,1,83,0), (16606,3,1,983,0), (16645,3,1,83,0), (17328,6,1,83,0), (17825,0,0,0,0), (17917,5,1,1663,0), (18791,4,1,251,0), (19044,1,1,239,0), (19057,0,0,0,0), (19228,10,1,83,0), (19665,2,1,3163,0), (19856,4,1,107,0)]].flatten),
  (1831, [(13547,4,1,491,0), (14421,9,1,443,0)]),
  (1847, [(874,3,2,2287,307), (13547,3,1,163,0)]),
  (1849, [(874,2,5,751,0), (1551,8,3,1187,0), (3473,8,2,103,0), (5681,5,1,223,0), (9443,1,1,251,0), (18538,9,1,271,0)]),
  (1861, [(16399,3,1,743,0)]),
  (1867, [(2139,2,2,79,0), (13547,3,1,239,0), (15903,2,1,211,0), (16554,3,1,2383,0)]),
  (1871, [(1311,3,1,127,43), (2622,5,2,3407,0), (7866,3,1,383,0), (13547,5,1,47,0)]),
  (1873, [(8303,3,1,103,0)]),
  (1877, [(1976,15,2,71,0), (2497,6,2,167,0), (13547,1,1,131,0), (19304,2,1,1439,0)]),
  (1879, [(5187,1,1,1039,0), (13547,2,1,2687,0)]),
  (1889, [(2185,4,2,607,0), (13547,2,1,547,0)]),
  (1901, [(10051,2,1,163,0)]),
  (1907, [(2967,4,2,163,0), (5301,1,1,311,0), (13299,4,1,683,0)]),
  (1909, [(646,1,2,71,103), (1596,3,1,2063,79), (2356,3,2,127,0), (5583,3,1,523,0), (7843,0,0,0,0), (8835,2,1,211,0), (8958,3,1,179,0), (9424,7,1,2531,0), (10621,4,1,67,0), (16720,1,1,127,0), (19798,6,1,4259,0), (19824,4,1,239,0)]),
  (1913, [(19437,11,1,1523,0)]),
  (1931, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part240_ok : Checked (Cleared 34 20386 621618713 checks part240) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part256 : List Entry := [
  (1933, [(18259,8,1,419,0), (18354,1,1,1163,0)]),
  (1949, [(266,2,6,523,191), (464,2,2,1759,211)]),
  (1951, [(2162,2,2,191,0), (10051,2,1,499,0)]),
  (1957, [(659,5,7,107,0), (2450,2,2,107,0), (7843,1,1,71,0), (13547,0,0,0,0), (16215,7,1,107,0), (17043,0,0,0,0), (17710,1,1,127,0), (18883,8,1,311,0)]),
  (1973, [(1311,1,4,191,0), (5244,1,1,839,0), (7866,2,1,127,0), (11096,1,1,443,0), (15732,1,1,127,0), (16169,3,1,47,0)]),
  (1979, [(16492,2,1,103,0)]),
  (1987, [(15985,4,1,1103,0)]),
  (1993, [(1736,9,3,19,0), (13547,1,1,1483,0)]),
  (1997, []),
  (1999, [(5704,4,1,131,0), (10013,1,1,1091,0), (15295,5,1,5779,0)]),
  (2003, []),
  (2011, []),
  (2017, []),
  (2021, [(2356,8,1,887,139), (4278,7,2,151,0), (4712,4,1,887,0), (5890,4,1,199,0), (7130,1,1,571,0), (7695,7,1,71,0), (11780,2,1,199,0), (11799,3,1,167,0), (12834,6,1,383,0), (13547,4,1,59,0)]),
  (2027, []),
  (2029, [(1426,3,2,479,359), (11362,2,1,2143,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part256_ok : Checked (Cleared 34 20386 621618713 checks part256) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part272 : List Entry := [
  (2033, [(6555,0,0,0,0), (18166,1,1,131,0)]),
  (2039, [(3999,6,2,19,0), (8277,6,1,499,0), (12995,1,1,79,0), (13547,1,1,83,0)]),
  (2053, []),
  (2063, [(14053,3,1,191,0)]),
  (2069, [(4172,4,2,19,0)]),
  (2077, [(2185,7,1,1223,131), (2392,2,2,211,0), (3363,4,2,103,0), (4370,5,2,3491,0), (4788,1,1,71,0), (5358,6,1,983,0), (8189,4,1,179,0), (8303,9,1,127,0), (8930,8,1,83,0), (9215,1,1,163,0), (9614,10,1,431,0), (10051,1,1,199,0), (10488,1,1,547,0), (10501,2,1,131,0), (11172,2,1,227,0), (11661,2,1,167,0), (12236,6,1,139,0), (14744,3,1,191,0), (16739,2,1,1123,0), (16758,3,1,631,0), (17423,11,1,79,0), (18285,3,1,163,0), (18791,2,1,463,0), (18998,4,1,2467,0)]),
  (2081, [(13547,2,1,5407,0), (14421,13,1,47,0), (20045,1,1,83,0)]),
  (2083, [(5301,3,1,47,0), (9177,1,1,83,0), (18354,13,1,9127,0)]),
  (2087, []),
  (2089, [(14725,2,1,3019,0), (18259,1,1,1279,0)]),
  (2099, [(3933,1,2,727,0), (11799,1,1,191,0)]),
  (2111, [(2139,1,3,43,0), (6194,8,1,71,0)]),
  (2113, [(14136,5,1,131,0)]),
  (2129, [(13547,4,1,227,0)]),
  (2131, [(13547,3,1,211,0)]),
  (2137, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part272_ok : Checked (Cleared 34 20386 621618713 checks part272) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part288 : List Entry := [
  (2141, [(1216,2,5,1427,0)]),
  (2143, [(817,7,7,67,0), (3268,3,2,311,0), (13547,1,1,491,0)]),
  (2153, [(13547,5,1,47,0)]),
  (2161, []),
  (2179, [(13547,2,1,127,0), (18354,4,1,1087,0)]),
  (2201, [(437,6,8,43,67), (2438,2,1,103,127), (2470,2,3,151,0), (2821,0,0,0,0), (3496,2,1,139,67), (3956,5,2,139,0), (5035,5,2,419,0), (5054,5,2,103,0), (5681,4,1,823,0), (5947,6,1,839,0), (7429,2,1,307,0), (9614,1,1,103,0), (11362,2,1,823,0), (11730,1,1,223,0), (12255,1,1,107,0), (13110,3,1,4483,0), (13547,0,0,0,0), (13889,4,1,239,0), (14155,2,1,239,0), (15048,1,1,4007,0), (15518,8,1,1123,0), (16340,1,1,163,0), (17961,3,1,239,0), (19608,3,1,2963,0), (20033,3,1,2939,0)]),
  (2203, [(12028,2,1,139,0)]),
  (2207, [(4332,1,2,107,0), (13547,1,1,2731,0)]),
  (2209, [(6118,1,1,251,0), (15295,1,1,199,0), (18354,4,1,179,0)]),
  (2213, [(475,10,11,167,127)]),
  (2221, [(3496,3,1,1319,67), (11267,1,1,1051,0)]),
  (2237, [(437,11,12,211,43), (13547,1,1,43,0)]),
  (2239, [(3128,8,2,79,0)]),
  (2243, [(1426,3,4,271,0), (7258,4,1,599,0), (10925,4,1,43,0), (14630,1,1,463,0)]),
  (2251, [(4123,6,1,383,59)]),
  (2267, [(8303,3,1,79,0), (11625,1,1,19,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part288_ok : Checked (Cleared 34 20386 621618713 checks part288) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part304 : List Entry := [
  (2269, [(10013,6,1,443,0)]),
  (2273, [(12121,5,1,6343,0), (14789,5,1,487,0)]),
  (2281, [(6555,4,1,311,0)]),
  (2287, []),
  (2293, [(1265,4,1,3011,1823), (13547,1,1,199,0)]),
  (2297, [(7866,1,1,239,0)]),
  (2309, []),
  (2311, []),
  (2333, [(5704,4,2,47,0), (7106,1,1,787,0), (19513,2,1,359,0)]),
  (2339, [(4541,5,1,131,103)]),
  (2341, [(19095,1,1,71,0)]),
  (2347, []),
  (2351, []),
  (2357, []),
  (2369, [(2325,1,3,571,0), (5301,4,2,331,0), (6859,1,1,839,0), (7011,3,1,1459,0), (8246,1,1,251,0), (11780,13,1,263,0), (12559,3,1,2251,0), (17119,5,1,211,0), (17762,4,1,503,0)]),
  (2371, [(5244,2,2,47,0), (6992,2,1,71,0), (14973,2,1,47,0), (18507,1,1,103,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part304_ok : Checked (Cleared 34 20386 621618713 checks part304) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part320 : List Entry := [
  (2377, [(13051,5,1,307,0)]),
  (2381, [(6479,15,1,251,0)]),
  (2383, [(2852,8,2,151,79), (14260,11,1,199,0)]),
  (2389, [(13547,1,1,2411,0)]),
  (2393, [(3534,5,1,2699,83), (17637,4,1,47,0), (17670,1,1,2699,0), (19228,3,1,467,0)]),
  (2399, [(13547,4,1,823,0)]),
  (2411, [(4674,5,1,4079,151), (13547,4,1,227,0)]),
  (2413, [(1851,1,4,131,0), (2852,1,3,263,0), (10856,5,1,1879,0), (11247,1,1,83,0), (12564,9,1,307,0), (12972,9,1,7103,0)]),
  (2417, [(20026,8,1,43,0)]),
  (2423, [(7843,1,1,331,0), (13547,1,1,223,0)]),
  (2437, [(9982,4,1,19,0)]),
  (2441, [(9982,8,1,71,0), (15903,4,1,2711,0), (20102,3,1,79,0)]),
  (2447, [(13547,7,1,911,0)]),
  (2449, [(759,2,3,251,1231), (4370,5,2,71,0), (5405,5,2,103,0), (6118,4,2,719,0), (6745,3,1,83,0), (7505,0,0,0,0), (7866,1,1,127,0), (9177,4,1,151,0), (9614,1,1,1063,0), (9918,7,1,131,0), (10925,2,1,71,0), (12008,0,0,0,0), (12236,2,1,719,0), (12255,8,1,739,0), (13357,1,1,743,0), (13490,4,1,379,0), (14858,4,1,4663,0), (15010,0,0,0,0), (17388,3,1,1151,0), (17898,3,1,863,0), (17917,2,1,211,0), (18354,2,1,151,0), (18538,0,0,0,0), (18791,2,1,83,0), (19941,2,1,839,0)]),
  (2459, [(5865,1,2,127,0), (16006,2,1,163,0)]),
  (2461, [(589,3,3,71,1627), (1463,4,5,79,0), (2356,7,1,2239,167), (2679,1,3,2903,0), (2945,11,1,5851,1487), (4743,2,2,79,0), (6829,1,1,167,0), (11191,2,1,67,0), (13547,0,0,0,0), (14415,2,1,139,0), (15314,9,1,151,0), (17081,5,1,71,0), (18791,0,0,0,0), (19964,0,0,0,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part320_ok : Checked (Cleared 34 20386 621618713 checks part320) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part336 : List Entry := [
  (2467, []),
  (2473, []),
  (2477, [(4370,2,1,71,139), (8740,1,1,71,0), (12834,2,1,59,0), (16657,7,1,359,0), (19623,1,1,47,0)]),
  (2489, [(2852,5,1,367,347), (8494,7,1,151,0), (9269,4,1,263,0)]),
  (2503, [(10013,2,1,883,0), (13547,1,1,151,0)]),
  (2521, [(3496,2,1,2207,139)]),
  (2531, [(14725,3,1,307,0), (14858,1,1,47,0), (16606,1,1,163,0)]),
  (2537, [(5290,1,2,751,0), (7239,1,1,83,0), (12834,1,1,47,0), (12977,1,1,23,0), (13547,1,1,83,0), (14352,1,1,103,0), (14478,1,1,71,0), (15545,1,1,67,0), (15903,3,1,2711,0), (17081,4,1,103,0), (19437,2,1,271,0)]),
  (2539, [(14260,3,1,223,0)]),
  (2543, [(2603,1,3,1039,0), (20045,4,1,419,0)]),
  (2549, []),
  (2551, [(13547,3,1,131,0), (18848,4,1,311,0)]),
  (2557, [(10511,1,1,103,0)]),
  (2573, [(2622,1,3,67,0), (2645,1,3,103,0), (2679,4,3,71,0), (2691,2,3,787,0), (2983,4,3,523,0), (3496,11,3,227,0), (5681,11,1,43,443), (6170,5,2,5867,0), (6486,2,2,1031,0), (8721,1,1,127,0), (9082,4,1,1523,0), (11989,5,1,151,0), (12874,1,1,751,0), (13225,5,1,127,0), (13751,5,1,107,0), (15732,12,1,71,0), (16048,1,1,163,0), (17195,1,1,1087,0), (19437,0,0,0,0), (19570,1,1,443,0), (20368,4,1,811,0)]),
  (2579, [(15502,3,1,31,0), (18259,3,1,127,0)]),
  (2591, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part336_ok : Checked (Cleared 34 20386 621618713 checks part336) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part352 : List Entry := [
  (2593, [(7912,4,1,743,0), (9890,7,1,67,0), (9982,6,1,443,0)]),
  (2609, [(1767,5,1,71,1103), (2976,1,1,107,859), (6479,6,2,347,0), (8265,5,1,1559,0), (15677,2,1,103,0)]),
  (2617, [(7657,7,1,491,0), (9982,1,1,71,0)]),
  (2621, [(15314,3,1,179,0)]),
  (2633, [(3914,1,2,571,0), (8740,2,1,83,0), (17480,1,1,83,0), (18791,3,1,3607,0)]),
  (2641, [(2356,0,0,0,0), (3932,6,1,2351,1583), (9269,6,1,827,0), (18699,2,1,1259,0)]),
  (2647, [(8740,3,1,179,0)]),
  (2657, [(8556,7,1,19,0), (19711,6,1,911,0)]),
  (2659, [(4142,1,2,127,0), (16606,17,1,223,0)]),
  (2663, [(5474,1,1,1103,827), (11362,6,1,271,0), (13547,1,1,131,0), (15157,3,1,19,0), (17043,4,1,271,0)]),
  (2671, [(13547,3,1,359,0)]),
  (2677, []),
  (2683, [(13547,9,1,439,0)]),
  (2687, [(12958,7,1,151,0), (13547,2,1,127,0)]),
  (2689, []),
  (2693, [(13843,9,1,131,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part352_ok : Checked (Cleared 34 20386 621618713 checks part352) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part368 : List Entry := [
  (2699, [(4807,1,1,3359,739), (8645,1,1,83,0), (9614,1,1,1951,0)]),
  (2707, [(1159,4,2,367,23), (12673,1,1,431,0), (13547,1,1,347,0)]),
  (2711, []),
  (2713, [(7657,1,2,467,0), (14421,2,1,43,0), (17480,2,1,4211,0)]),
  (2719, [(8436,2,1,967,0)]),
  (2729, [(6924,6,2,67,0), (15295,4,1,107,0)]),
  (2731, [(13547,3,1,79,0)]),
  (2741, [(13547,4,1,151,0)]),
  (2749, [(6118,8,2,359,0), (7130,2,2,191,0), (18354,6,1,1499,0), (18814,3,1,103,0)]),
  (2753, [(12493,3,1,271,0), (15903,4,1,151,0)]),
  (2767, [(2945,2,3,59,0), (4807,2,2,307,0)]),
  (2773, [(10925,1,1,239,0), (12369,2,1,1487,0), (13547,3,1,487,0), (14904,7,1,587,0), (15903,3,1,43,0), (20026,3,1,2531,0)]),
  (2777, [(1748,3,5,431,0), (4123,5,1,619,691), (13547,1,1,983,0)]),
  (2789, [(8291,1,2,223,0), (12179,3,1,3767,0)]),
  (2791, [(13547,4,1,7523,0)]),
  (2797, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part368_ok : Checked (Cleared 34 20386 621618713 checks part368) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part384 : List Entry := [
  (2801, [(9982,5,1,139,0)]),
  (2803, [(1767,8,3,131,719), (3534,4,3,131,0), (13547,4,1,271,0), (16641,4,1,1447,0), (17917,2,1,79,0)]),
  (2819, []),
  (2833, []),
  (2837, []),
  (2843, [(684,3,3,163,911), (11408,5,1,3919,0)]),
  (2851, [(6555,1,2,311,0), (13110,2,1,71,0)]),
  (2857, [(1482,5,6,79,0), (13547,10,1,967,0)]),
  (2861, [(13889,4,1,103,0)]),
  (2869, [(713,6,2,367,523), (4902,0,0,0,0), (10633,2,1,83,0), (11765,4,1,3691,0), (13361,2,1,139,0)]),
  (2879, [(10881,1,1,191,0), (11500,5,1,283,0), (20026,4,1,179,0)]),
  (2881, [(1495,2,4,19,491), (5704,3,2,191,0), (7657,26,2,107,0), (11362,4,1,919,0), (13547,1,1,199,0), (19361,9,1,8887,0), (19561,3,1,263,0)]),
  (2887, []),
  (2897, [(3534,2,1,563,467), (8835,2,2,1979,0), (12121,4,1,139,0), (14706,4,1,271,0)]),
  (2903, []),
  (2909, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part384_ok : Checked (Cleared 34 20386 621618713 checks part384) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part400 : List Entry := [
  (2917, [(9039,1,2,251,0), (13547,1,1,103,0)]),
  (2921, [(171,2,1,467,71), (974,4,1,419,83), (1978,0,0,0,0), (3534,6,1,487,191), (5890,5,2,1459,0), (7816,2,2,2851,0), (8773,9,2,151,0), (10887,3,1,103,0), (11875,2,1,3191,0), (11997,4,1,379,0), (15903,3,1,1483,0), (16027,5,1,139,0), (16492,5,1,163,0), (18373,2,1,883,0), (19049,1,1,1559,0)]),
  (2927, [(1081,2,9,31,0), (2151,1,5,211,0)]),
  (2939, [(3105,2,4,19,0), (11780,1,1,2971,0)]),
  (2953, [(12369,1,1,223,0), (12834,4,1,103,0), (13547,7,1,227,0)]),
  (2957, [(3998,1,3,107,0), (11495,2,1,43,0)]),
  (2963, [(8742,4,2,307,0)]),
  (2969, [(4853,4,2,3167,0), (10603,3,1,83,0)]),
  (2971, [(8740,3,1,71,43), (13547,1,1,1559,0), (17480,3,1,1367,0)]),
  (2999, [(4807,1,3,107,0), (9614,2,2,151,0)]),
  (3001, []),
  (3011, [(13547,1,1,43,0)]),
  (3013, [(5301,3,2,947,0), (5643,1,2,151,0), (6973,9,2,6599,0), (9362,7,2,3079,0), (12369,5,1,1471,0), (15599,3,1,311,0), (15903,1,1,947,0), (16399,0,0,0,0), (17727,1,1,179,0), (18791,0,0,0,0), (18924,9,1,691,0), (19437,1,1,2207,0)]),
  (3019, [(9982,4,1,179,0)]),
  (3023, [(13547,1,1,179,0)]),
  (3037, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part400_ok : Checked (Cleared 34 20386 621618713 checks part400) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part416 : List Entry := [
  (3041, [(17081,3,1,43,0)]),
  (3049, [(17422,3,1,67,0)]),
  (3053, [(2852,3,1,991,1231), (10207,1,1,103,0), (14421,3,1,743,0)]),
  (3061, []),
  (3067, []),
  (3079, [(7161,3,2,191,0), (11780,1,1,503,0)]),
  (3083, [(3496,2,3,67,0), (12369,1,1,83,0)]),
  (3089, []),
  (3097, [(7452,6,2,1087,0), (8401,6,2,691,0), (18377,3,1,3967,0), (18791,0,0,0,0)]),
  (3109, [(4408,7,1,619,151), (6745,1,2,43,0), (14421,5,1,43,0), (15553,1,1,67,0)]),
  (3119, [(3496,1,4,31,0), (8740,5,1,127,107), (13547,1,1,571,0)]),
  (3121, []),
  (3137, [(782,2,1,19,1523), (2356,17,2,79,83)]),
  (3149, [(3565,2,4,919,0), (3933,1,3,751,0), (4503,5,3,59,0), (4712,3,3,631,0), (5890,3,1,307,239), (8835,1,1,347,479), (10925,1,1,547,0), (12236,1,1,991,0), (14136,1,1,631,0)]),
  (3163, [(589,4,1,23,67), (9982,1,2,103,0), (12374,2,1,163,0), (12673,5,1,1087,0)]),
  (3167, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part416_ok : Checked (Cleared 34 20386 621618713 checks part416) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part432 : List Entry := [
  (3169, [(3105,1,2,1447,263), (8924,1,2,167,0), (17618,4,1,3803,0)]),
  (3173, [(1612,1,4,2671,71), (9292,8,2,2459,0), (14973,1,1,251,0), (17917,0,0,0,0), (18772,0,0,0,0)]),
  (3181, [(14041,3,1,487,0)]),
  (3187, [(7272,2,2,19,0), (10051,1,2,1459,0), (20102,1,1,251,0)]),
  (3191, [(17670,2,1,2879,0)]),
  (3193, [(828,5,1,83,139), (1216,3,1,163,1091), (3180,5,2,59,683), (3933,10,3,71,0), (5282,4,3,1303,0), (5681,6,1,563,151), (5827,4,2,2683,0), (7866,5,2,71,0), (7889,2,1,67,811), (8096,8,2,127,0), (8987,1,2,443,0), (9131,14,2,107,0), (10393,5,2,4463,0), (10925,3,2,83,0), (11799,7,1,311,0), (12236,2,1,107,0), (12483,2,1,839,0), (13072,1,1,139,0), (13110,1,1,79,0), (14687,6,1,1163,0), (16169,7,1,3067,0), (16468,4,1,191,0), (17784,6,1,1783,0), (17974,4,1,4283,0), (20102,1,1,283,0)]),
  (3197, [(147,1,11,107,1823), (3534,2,3,83,127), (4712,3,1,2879,467), (6417,0,0,0,0), (6479,1,2,691,0), (12388,3,1,79,0), (14121,1,1,131,0), (17670,4,1,263,0)]),
  (3203, []),
  (3209, [(18259,7,1,163,0)]),
  (3217, [(13547,4,1,647,0)]),
  (3221, [(3933,4,3,239,0), (5339,1,3,191,0), (15732,1,1,239,0)]),
  (3229, [(10602,12,2,211,0), (15903,1,1,151,0)]),
  (3251, [(7998,1,2,199,0)]),
  (3253, [(9361,2,2,547,0), (13547,1,1,139,0), (19228,8,1,227,0)]),
  (3257, [(3932,5,2,2351,1583), (8835,2,2,79,0)]),
  (3259, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part432_ok : Checked (Cleared 34 20386 621618713 checks part432) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part448 : List Entry := [
  (3271, [(1767,6,2,139,103), (13547,3,1,67,0)]),
  (3299, [(247,1,1,107,127), (494,1,1,547,131), (1976,2,2,71,139), (4538,4,3,71,0)]),
  (3301, [(9269,5,2,71,0), (14611,4,1,947,0)]),
  (3307, [(15916,6,1,967,0), (19228,3,1,223,0)]),
  (3313, [(12369,1,1,271,0)]),
  (3317, [(2162,2,3,223,151), (3059,2,4,383,0), (5396,10,1,1723,631), (5548,7,3,1039,0), (6118,1,2,383,0), (7429,1,1,179,71), (8094,7,1,83,283), (8303,1,2,127,0), (9177,4,2,43,0), (10488,6,2,479,0), (11201,5,2,523,0), (11362,2,2,359,0), (11799,2,2,71,0), (12844,8,1,23,0), (13965,7,1,359,0), (14444,2,1,263,0), (14858,1,1,251,0), (15182,4,1,79,0), (15295,9,1,1543,0), (15778,2,1,191,0), (18430,1,1,431,0), (18791,1,1,283,0)]),
  (3319, [(9196,4,1,83,31), (18538,4,1,191,0)]),
  (3323, [(1097,2,2,1063,463), (7176,2,1,251,19), (7484,7,2,1499,0), (13547,4,1,3767,0)]),
  (3329, [(6137,4,2,619,0)]),
  (3331, [(1767,2,1,223,2539), (6859,5,2,127,0)]),
  (3337, [(18791,3,1,31,0)]),
  (3343, [(5301,3,3,83,0), (13547,8,1,67,0)]),
  (3347, []),
  (3359, [(14260,4,1,347,0)]),
  (3361, []),
  (3371, [(13547,5,1,67,0), (15617,7,1,4451,0), (17670,4,1,947,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part448_ok : Checked (Cleared 34 20386 621618713 checks part448) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part464 : List Entry := [
  (3373, [(9614,1,1,67,79), (17112,1,1,271,0)]),
  (3389, [(2356,5,1,71,67), (3534,1,1,151,83)]),
  (3391, [(589,4,7,47,71), (2945,9,3,5851,1487), (8303,4,2,1667,0)]),
  (3397, [(4712,6,3,23,0), (12806,1,1,739,0), (13738,4,1,23,0), (14421,1,1,1723,0), (20026,1,1,359,0), (20102,13,1,83,0)]),
  (3401, [(1426,4,2,83,1031), (2480,19,6,19,0), (4991,3,3,4643,0), (9085,1,2,523,0), (13547,0,0,0,0), (15407,5,1,811,0), (19964,1,1,907,0)]),
  (3407, []),
  (3413, [(6080,1,3,647,0)]),
  (3433, []),
  (3449, [(10199,2,2,2347,0), (13179,3,1,163,0)]),
  (3457, [(589,4,2,71,2663), (4807,4,3,1303,0)]),
  (3461, [(6668,7,1,827,139), (13110,1,1,83,0), (17043,3,1,359,0)]),
  (3463, [(1736,4,8,19,0)]),
  (3467, [(9154,2,2,1987,0), (13547,7,1,607,0), (15314,1,1,139,0)]),
  (3469, []),
  (3473, [(3534,10,1,499,1447), (8246,1,2,79,0), (14043,0,0,0,0), (14972,4,1,71,0), (15314,1,1,179,0), (17651,1,1,439,0), (18715,1,1,179,0), (19437,3,1,83,0)]),
  (3481, [(13547,4,1,43,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part464_ok : Checked (Cleared 34 20386 621618713 checks part464) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part480 : List Entry := [
  (3491, [(13547,4,1,227,0)]),
  (3499, [(7843,1,1,719,19), (16606,1,1,151,0)]),
  (3511, [(13547,6,1,5039,0)]),
  (3517, [(9269,1,2,83,0)]),
  (3527, [(11666,5,2,71,0), (17974,2,1,5927,0)]),
  (3529, []),
  (3533, [(5301,1,1,43,251)]),
  (3539, []),
  (3541, [(13547,5,2,59,0), (19608,1,1,151,0)]),
  (3547, [(12696,2,2,43,0), (18500,11,1,3571,0)]),
  (3557, [(1976,10,7,71,0), (9177,11,1,3259,79), (16744,8,1,10639,0)]),
  (3559, [(7923,6,2,431,0), (13927,3,1,43,0)]),
  (3569, [(152,2,3,1459,167), (868,1,1,2687,263), (4807,3,3,307,0), (7889,2,2,547,0), (9614,2,2,631,0), (13547,4,2,4259,0)]),
  (3571, [(2497,2,6,167,0), (4123,1,3,227,71)]),
  (3581, []),
  (3583, [(1178,8,2,383,107), (6308,4,2,1567,23), (8246,3,2,827,0), (13547,5,1,439,67)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part480_ok : Checked (Cleared 34 20386 621618713 checks part480) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part496 : List Entry := [
  (3593, [(7130,3,1,199,83)]),
  (3607, [(13547,2,2,383,0)]),
  (3613, [(5396,2,3,79,0), (8094,19,2,107,0)]),
  (3617, [(13547,4,2,127,0)]),
  (3623, [(13547,2,2,103,0)]),
  (3629, [(4712,0,0,0,0), (12443,2,1,443,139), (14074,5,2,3931,0), (18319,5,1,131,0)]),
  (3631, []),
  (3637, [(12834,1,2,151,0), (13547,5,2,139,0)]),
  (3643, [(11799,1,2,71,0)]),
  (3659, [(7866,5,2,83,0), (8835,4,2,487,0), (14421,2,2,43,0)]),
  (3671, [(15086,5,1,107,0)]),
  (3673, [(7353,3,2,167,0), (8303,5,1,163,139), (14706,3,1,151,0)]),
  (3677, []),
  (3691, [(7564,1,2,67,0), (11799,2,1,131,67)]),
  (3697, []),
  (3701, [(16399,3,1,251,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part496_ok : Checked (Cleared 34 20386 621618713 checks part496) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part512 : List Entry := [
  (3709, [(5301,5,3,263,0), (9269,2,2,2531,0)]),
  (3713, [(1634,1,3,107,67), (4899,2,4,503,0), (9200,3,2,199,0), (13547,3,1,3163,631), (14973,1,1,19,0)]),
  (3719, []),
  (3727, [(874,3,1,3739,79), (1311,2,6,3739,631), (2622,1,3,3739,631), (4370,3,4,1063,0), (6555,2,3,1063,0), (8096,2,2,19,0)]),
  (3733, [(11362,1,1,719,103)]),
  (3739, [(893,3,1,127,311), (3572,2,3,199,83)]),
  (3749, [(1311,0,0,0,0), (5206,1,1,331,1223), (7657,6,1,131,1979), (8246,3,2,67,0), (9176,1,2,71,0), (13206,6,2,139,0), (18012,6,1,223,0)]),
  (3761, [(7130,1,3,191,0)]),
  (3767, [(13547,8,2,239,0)]),
  (3769, [(2325,2,1,71,271), (2622,8,6,383,0), (13547,2,2,107,0)]),
  (3779, []),
  (3781, [(1426,4,10,571,359), (5704,1,3,571,0), (10373,8,2,3371,0), (12439,3,2,367,0), (15996,3,1,167,0)]),
  (3793, [(4655,1,4,223,0), (11477,2,1,1423,131)]),
  (3797, [(13680,3,2,563,0)]),
  (3803, [(11482,9,1,71,83), (20102,2,1,307,0)]),
  (3821, [(7429,4,3,79,0), (14858,2,2,79,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part512_ok : Checked (Cleared 34 20386 621618713 checks part512) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part528 : List Entry := [
  (3823, [(1178,4,3,1091,379), (11362,1,2,2143,0), (13547,7,2,83,0)]),
  (3833, [(2945,2,6,163,0), (4123,4,4,467,0), (13547,15,2,107,0)]),
  (3841, [(3536,1,5,83,0), (3610,4,2,991,71), (4959,3,2,1931,71), (6417,0,0,0,0), (7657,8,1,1259,107), (11408,0,0,0,0), (11780,8,1,283,131), (14136,3,2,383,0), (14611,3,2,179,0), (17081,1,1,191,0), (17837,1,1,263,0), (17898,4,1,1123,0)]),
  (3847, [(1054,1,4,211,71), (11571,3,2,383,0), (17112,10,1,211,0)]),
  (3851, [(18848,2,1,71,0)]),
  (3853, [(6479,2,1,107,239), (8626,2,2,47,0)]),
  (3863, [(13547,4,2,1531,0)]),
  (3877, [(13870,1,1,67,263), (15903,2,2,107,0)]),
  (3881, [(15799,7,2,379,0), (16606,1,1,71,0)]),
  (3889, [(16399,1,1,547,0)]),
  (3901, [(1634,3,2,167,2251), (13547,4,2,3011,0), (16169,1,2,1223,0)]),
  (3907, []),
  (3911, [(1311,1,5,1319,283)]),
  (3917, [(4788,5,2,43,103), (5681,2,3,823,0), (11362,1,2,823,0), (17385,2,1,499,0)]),
  (3919, [(2622,5,3,251,107), (5890,2,2,307,239)]),
  (3923, [(7866,3,2,163,103), (11669,6,2,3671,0), (14674,4,2,431,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part528_ok : Checked (Cleared 34 20386 621618713 checks part528) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part544 : List Entry := [
  (3929, []),
  (3931, [(15819,4,2,19,0)]),
  (3937, [(2185,1,1,179,1667), (2622,6,7,47,0), (2983,1,3,2203,271), (4370,2,4,199,0), (5985,2,2,83,919), (7429,3,3,103,0), (7820,1,1,83,1831), (8464,3,2,743,0), (9614,1,1,739,223), (10488,5,2,79,0), (12236,1,2,1471,0), (12454,5,1,307,191), (12499,2,2,2239,0), (13452,3,2,83,0), (14168,6,2,331,0), (14421,1,2,619,0), (14725,0,0,0,0), (14858,16,2,107,0), (17043,4,1,8291,0), (19665,2,1,331,0), (19874,1,1,487,0), (20159,5,1,419,0)]),
  (3943, []),
  (3947, [(14136,4,1,47,479), (16813,5,2,19,0)]),
  (3953, [(16074,6,1,1823,251), (17825,2,1,131,0)]),
  (3967, []),
  (3989, [(10695,4,2,19,0), (17825,2,1,83,0)]),
  (4001, []),
  (4003, []),
  (4007, [(4332,2,5,1783,0)]),
  (4009, [(2418,5,5,223,107), (4712,0,0,0,0), (6417,6,1,131,467), (7361,7,3,191,0), (8763,6,2,79,0), (9982,1,2,419,0)]),
  (4013, [(3534,2,4,79,467), (7381,8,2,7039,283), (17879,3,1,67,0)]),
  (4019, [(2356,1,3,83,1091), (4712,4,4,4943,0), (6118,1,3,227,0)]),
  (4021, [(6555,2,2,419,103)]),
  (4027, [(4123,5,3,199,127), (8246,12,3,47,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part544_ok : Checked (Cleared 34 20386 621618713 checks part544) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part560 : List Entry := [
  (4049, [(2603,2,3,1759,467), (6851,1,2,67,431)]),
  (4051, [(19057,3,1,571,0)]),
  (4057, [(15314,2,2,379,0)]),
  (4061, [(226,2,10,1907,383), (1501,5,9,191,727), (1748,2,1,71,79), (1957,4,4,1439,227), (2576,5,2,47,163), (5037,3,4,571,0), (5681,5,4,1103,0), (6555,3,2,3691,787), (7353,1,2,3823,1087), (8037,3,3,439,0), (8094,2,1,3607,211), (8211,2,1,79,139), (8326,5,3,1051,0), (8349,1,1,743,283), (9614,6,2,479,0), (10051,3,2,139,0), (12521,3,2,1151,0), (13110,3,1,107,787), (13547,0,0,0,0), (14079,1,2,167,0), (16537,9,2,71,0), (17917,6,1,4903,0), (20102,5,1,67,0)]),
  (4073, [(8740,1,3,487,0), (13547,3,2,2179,0)]),
  (4079, [(20026,1,1,607,0)]),
  (4091, [(13547,5,2,2203,0)]),
  (4093, [(18791,4,1,983,0)]),
  (4099, [(13547,3,2,67,0)]),
  (4111, [(13547,12,2,67,0)]),
  (4117, [(7239,9,3,419,0), (8595,2,3,439,0), (9994,1,1,103,167), (12369,2,1,239,67), (13702,1,2,71,0), (14478,7,2,191,0), (14725,1,2,599,0), (16530,2,2,5323,0), (20026,4,1,1723,0), (20235,2,1,7159,0)]),
  (4127, [(13237,2,2,67,0), (14973,2,1,2879,83)]),
  (4129, [(6992,4,3,31,0)]),
  (4133, [(6555,3,3,1787,0), (7068,3,3,163,0)]),
  (4139, []),
  (4153, [(3059,2,3,79,71), (18560,3,2,3863,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part560_ok : Checked (Cleared 34 20386 621618713 checks part560) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part576 : List Entry := [
  (4157, [(893,1,1,71,127), (1334,1,2,1619,83), (3572,1,4,199,83), (12958,4,1,131,79), (13547,1,2,359,0)]),
  (4159, []),
  (4177, [(6517,3,3,31,0), (18202,1,2,151,0)]),
  (4189, [(4123,2,5,211,0), (5301,2,3,4507,191), (8303,13,3,127,0), (19987,2,1,19,0)]),
  (4201, [(4731,3,1,547,23), (18449,2,2,103,0)]),
  (4211, [(12958,3,1,367,167), (13547,1,2,59,0), (14421,3,1,331,179)]),
  (4217, [(2451,1,1,439,79), (7429,4,3,599,0)]),
  (4219, [(10925,1,2,127,0), (19665,1,1,2939,0)]),
  (4229, [(5363,1,1,439,71), (19190,7,2,67,0)]),
  (4231, []),
  (4237, [(10488,0,0,0,0), (11017,11,2,607,0), (11263,2,2,1663,0), (15686,1,2,599,0)]),
  (4241, [(12121,3,2,3467,0)]),
  (4243, []),
  (4253, [(12673,4,2,179,0)]),
  (4259, [(5725,4,2,3623,2311), (7130,3,1,67,43), (13202,3,2,47,0)]),
  (4261, [(13547,1,2,571,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part576_ok : Checked (Cleared 34 20386 621618713 checks part576) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part592 : List Entry := [
  (4271, [(8959,6,3,4447,0), (15314,4,1,643,127), (17043,2,2,251,0)]),
  (4273, [(17633,3,2,2267,0)]),
  (4283, [(12844,6,2,223,0)]),
  (4289, [(2812,1,3,463,103), (13547,4,2,103,0)]),
  (4297, []),
  (4309, [(437,2,10,503,79), (846,2,4,1607,1151), (1121,1,8,191,491), (1482,1,1,83,2503), (2185,6,2,59,79), (2223,3,1,1303,127), (5605,1,4,131,0), (6327,6,4,131,0), (6393,1,2,163,571), (9028,4,3,103,0), (9614,4,1,67,751), (9804,2,3,443,0), (10925,7,1,1823,467), (15295,5,2,1823,0), (16188,5,2,1303,0), (17043,1,2,3719,0), (17480,3,1,283,227), (18354,1,1,3767,271), (18791,3,2,179,0), (19343,3,2,6947,0), (19665,2,2,83,0), (20102,3,1,983,0)]),
  (4313, [(2139,5,1,107,1511), (3565,3,1,107,79), (12259,1,2,883,0), (13330,1,2,191,0), (17273,2,2,211,0)]),
  (4327, [(9557,6,2,83,127)]),
  (4337, [(12692,9,2,127,0), (17480,2,2,491,0)]),
  (4339, [(7657,5,3,2707,0), (12765,3,2,59,0), (14725,1,2,199,0)]),
  (4349, [(13547,3,2,563,0)]),
  (4357, []),
  (4363, [(20102,2,2,2111,0)]),
  (4373, [(10602,4,2,2099,0), (17792,6,2,83,0)]),
  (4391, [(7638,5,1,2551,127)]),
  (4393, [(23,0,0,0,0), (62,6,1,439,79), (1970,3,9,659,131), (4712,15,3,2111,467), (5890,5,4,1531,0), (9355,1,1,1231,1699), (11129,4,2,103,0), (17043,0,0,0,0), (18473,7,1,5923,199)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part592_ok : Checked (Cleared 34 20386 621618713 checks part592) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part608 : List Entry := [
  (4397, [(12834,2,1,127,271), (15903,1,2,227,0)]),
  (4409, []),
  (4421, [(874,1,1,59,83), (2622,2,9,47,0), (3933,9,6,83,0), (7866,7,3,311,0), (19874,1,2,71,0)]),
  (4423, [(3097,1,1,151,1571)]),
  (4429, [(11431,3,2,3767,0), (13547,3,2,83,0), (18662,0,0,0,0)]),
  (4441, []),
  (4447, [(1767,1,3,127,67), (13547,2,2,103,0)]),
  (4451, [(13547,7,2,439,0), (19665,4,2,139,0)]),
  (4457, []),
  (4463, [(16606,7,1,167,67)]),
  (4481, [(17366,9,2,103,0)]),
  (4483, [(5428,1,3,727,251)]),
  (4489, []),
  (4493, []),
  (4507, []),
  (4513, [(14725,2,2,2063,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part608_ok : Checked (Cleared 34 20386 621618713 checks part608) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part624 : List Entry := [
  (4517, [(4301,1,3,463,103), (9614,5,1,1327,1279), (14136,1,2,79,0), (14421,3,2,251,0)]),
  (4519, []),
  (4523, [(12834,1,1,683,79)]),
  (4541, [(437,0,0,0,0), (1311,0,0,0,0), (13489,1,2,4051,0), (14260,13,2,431,0), (16926,3,2,787,0), (19251,4,2,251,0)]),
  (4547, []),
  (4549, [(2852,11,3,607,2647), (3565,6,5,547,419), (10488,5,3,479,0)]),
  (4561, [(14751,3,2,727,0)]),
  (4567, [(2356,2,4,491,67), (11818,7,1,839,71)]),
  (4577, [(1767,3,6,71,191), (2340,5,6,1583,191), (2415,0,0,0,0), (3078,1,8,1123,0), (3534,3,3,883,191), (3610,1,2,1091,307), (5187,5,4,223,83), (6351,3,4,163,0), (6532,0,0,0,0), (9025,2,3,439,0), (10013,2,3,3319,0), (11780,1,2,311,0), (13072,3,2,131,0), (14453,5,2,151,0)]),
  (4583, [(2945,8,2,463,239), (18998,1,2,71,0)]),
  (4591, [(17917,6,2,199,0), (18791,7,2,431,0)]),
  (4597, [(9982,1,1,311,191)]),
  (4601, [(1127,3,4,839,307), (3658,3,4,83,2683), (9982,6,3,19,0), (13489,6,2,223,0), (13524,8,2,103,0), (13547,1,2,83,0), (15732,3,2,487,0)]),
  (4603, [(13547,4,2,43,0)]),
  (4621, [(4807,3,5,83,0)]),
  (4637, [(6118,1,2,43,227), (12958,3,2,67,0), (18354,4,1,167,83)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part624_ok : Checked (Cleared 34 20386 621618713 checks part624) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part640 : List Entry := [
  (4639, [(8835,3,3,2447,0), (12996,1,2,47,0)]),
  (4643, [(456,2,3,23,83)]),
  (4649, [(18538,16,2,139,0)]),
  (4651, [(7068,4,4,83,0)]),
  (4657, [(7314,1,1,179,967), (20033,1,1,71,83)]),
  (4661, [(13547,1,1,3343,71)]),
  (4663, [(1380,2,2,1459,103), (13547,3,2,211,0), (15903,2,2,131,0)]),
  (4673, [(15732,8,2,71,0), (18508,3,2,139,0), (19665,2,1,199,79)]),
  (4679, [(4636,4,2,3083,131), (13547,2,2,127,0)]),
  (4681, [(2385,2,2,919,983), (2622,5,1,71,359), (3059,1,1,4091,863), (3496,5,5,2719,307), (4071,2,1,347,191), (4807,3,4,79,67), (5244,7,5,43,0), (5681,5,5,179,0), (6118,2,3,271,367), (7866,3,1,1487,263), (9177,3,2,619,367), (9928,5,3,167,0), (13072,4,1,883,211), (13984,3,2,479,0), (14168,3,2,71,0), (14421,1,2,79,0), (15673,9,2,587,0), (15732,9,2,431,0), (16074,1,2,379,0), (17043,3,2,2371,0), (17081,0,0,0,0), (17480,1,1,2719,307), (18791,4,2,71,0), (19228,10,1,991,67), (20102,5,1,199,79)]),
  (4691, [(2679,2,3,503,139)]),
  (4703, [(7866,1,1,743,79)]),
  (4721, [(2622,4,1,47,271), (3059,2,2,283,103), (15755,7,2,43,0)]),
  (4723, [(5084,8,2,151,239), (5566,7,2,107,163), (18446,1,2,463,0)]),
  (4729, []),
  (4733, [(13547,2,2,439,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part640_ok : Checked (Cleared 34 20386 621618713 checks part640) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part656 : List Entry := [
  (4751, [(7130,6,2,19,751), (15295,2,1,271,2039), (18791,3,2,139,0)]),
  (4757, []),
  (4759, []),
  (4769, [(2783,2,6,307,311), (19251,6,2,347,0), (19826,3,2,727,0)]),
  (4783, [(2185,1,1,1783,83), (4370,2,1,1039,79), (16330,1,2,251,0)]),
  (4787, [(2425,2,4,67,3371)]),
  (4789, [(6555,1,1,79,3067), (13110,1,2,83,0)]),
  (4793, []),
  (4799, [(13547,7,2,8219,0)]),
  (4801, [(17549,1,2,1867,0)]),
  (4813, []),
  (4817, [(4278,3,3,67,271), (19532,3,2,71,0)]),
  (4831, []),
  (4841, [(713,7,1,43,2531), (7657,7,1,59,83), (12673,5,3,79,0), (13547,3,1,167,379), (16112,13,1,43,67), (17081,1,2,131,0), (19437,3,2,43,0)]),
  (4853, [(2945,4,2,223,79), (4123,1,5,127,263), (7049,5,4,467,0), (7068,3,3,2243,463), (9269,0,0,0,0), (11191,3,3,151,0), (11932,4,2,251,179), (16017,1,2,223,0), (18259,4,2,2683,0)]),
  (4861, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part656_ok : Checked (Cleared 34 20386 621618713 checks part656) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part672 : List Entry := [
  (4871, [(4370,1,3,151,563), (6555,4,1,179,487), (10633,2,3,619,0), (12635,1,3,71,0), (13110,2,1,179,563), (13547,1,1,199,107)]),
  (4877, []),
  (4889, [(9177,1,3,83,0), (15903,2,2,251,0), (17053,5,2,8627,0), (18354,1,2,1087,0)]),
  (4897, [(7068,2,1,3739,3559), (10810,8,3,43,0)]),
  (4903, [(846,3,5,19,1607), (7130,11,1,1327,67)]),
  (4909, [(6417,4,1,191,79), (7132,4,1,2347,1439)]),
  (4919, []),
  (4931, [(2576,7,2,67,263), (5301,4,1,43,151)]),
  (4933, [(2622,4,2,71,359)]),
  (4937, [(13547,2,2,907,0), (15252,6,2,4091,0)]),
  (4943, [(6118,1,2,79,151), (11362,5,3,131,0)]),
  (4951, [(1786,1,3,59,139), (1976,2,2,167,419)]),
  (4957, []),
  (4967, [(1251,3,2,67,479), (9982,11,1,19,67), (17917,2,1,499,191)]),
  (4969, [(13547,3,2,383,0)]),
  (4973, [(9145,2,2,163,1423), (9177,4,3,103,0), (13547,1,1,823,107), (17879,3,2,127,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part672_ok : Checked (Cleared 34 20386 621618713 checks part672) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part688 : List Entry := [
  (4987, []),
  (4993, []),
  (4997, [(2573,5,1,211,443), (2576,1,7,2287,2251), (5439,3,5,79,0), (14973,8,2,239,0), (15686,7,2,67,0)]),
  (4999, [(10887,1,2,239,23)]),
  (5003, [(8507,1,1,331,107), (13547,4,1,6203,2083)]),
  (5009, [(12338,1,1,19,547), (13547,3,3,59,0), (15732,1,2,71,0), (19282,1,1,71,131)]),
  (5011, [(8504,3,4,71,0), (9614,12,3,6199,0), (13547,3,3,79,0)]),
  (5021, []),
  (5023, []),
  (5029, [(6417,1,3,167,971), (6435,2,1,4919,131), (16986,1,2,347,0)]),
  (5039, [(8432,1,2,647,331), (15686,1,2,503,0), (17986,3,2,83,0)]),
  (5041, [(13547,1,3,2663,0), (16468,3,2,191,0)]),
  (5051, [(3211,1,2,691,67), (4278,4,1,4423,67), (6422,2,1,131,67), (7429,4,4,83,0)]),
  (5053, [(266,5,6,1931,199), (1104,3,8,263,131), (1219,15,1,131,2347), (1748,1,1,4919,359), (2375,2,2,103,1523), (4370,3,5,379,1543), (6555,1,3,67,83), (7980,1,4,491,0), (8303,2,4,83,0), (10511,1,3,2971,0), (10741,7,2,71,523), (10925,1,1,1319,307), (11799,3,3,547,0), (12198,2,2,587,83), (12642,1,1,223,491), (12977,5,3,839,0), (13889,4,2,107,0), (13984,1,1,1063,1747), (14651,4,2,83,0), (16606,1,2,83,0), (18963,1,1,743,431), (20311,1,2,179,0)]),
  (5059, []),
  (5077, [(1767,3,2,1087,83), (3933,1,2,379,67), (5520,1,2,71,179), (13547,4,3,1787,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part688_ok : Checked (Cleared 34 20386 621618713 checks part688) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part704 : List Entry := [
  (5081, [(6213,5,2,6367,131)]),
  (5087, [(989,4,2,139,131), (3534,4,1,59,479), (6479,1,5,211,0), (17061,6,2,103,0)]),
  (5099, [(10830,7,2,683,1163)]),
  (5101, [(5704,4,5,151,0), (7372,1,1,571,23), (13547,3,2,79,43)]),
  (5107, [(13547,1,3,167,0)]),
  (5113, [(1748,4,5,3623,43), (6973,3,1,103,431)]),
  (5119, []),
  (5129, [(1767,2,3,311,127), (2449,4,9,1031,307), (5828,1,1,1187,367), (8835,5,4,83,0), (16492,1,2,283,0), (17484,8,1,1103,491), (18259,1,2,331,0), (19152,2,1,263,1039), (19228,0,0,0,0)]),
  (5147, [(13547,3,1,67,47)]),
  (5149, [(2691,2,1,1091,79), (4805,6,4,79,107), (5704,4,1,439,1151), (6251,0,0,0,0), (11814,4,1,3391,211), (12834,1,3,83,0), (14136,0,0,0,0), (14801,0,0,0,0), (15996,4,2,3671,0), (16721,2,2,1231,0), (17825,3,1,227,467), (18662,4,2,239,0), (19447,7,2,223,0)]),
  (5153, [(9918,13,3,239,0), (19836,10,2,439,0)]),
  (5167, [(5681,4,1,719,167), (11362,2,1,719,227)]),
  (5171, [(299,3,2,19,2719), (8303,1,2,419,131)]),
  (5177, [(920,1,1,139,859), (1748,2,7,223,43), (2888,7,9,23,67), (6004,2,4,83,131), (6463,2,3,131,191), (8303,4,4,127,0), (8550,5,3,67,487), (9177,5,1,1327,619), (11661,4,3,79,0), (13386,1,2,3463,631), (15732,4,2,43,0), (16055,2,2,4019,0), (16682,2,2,107,0), (16815,3,2,71,0), (18753,1,2,307,0), (18791,1,2,1907,0), (19228,1,2,1879,0)]),
  (5179, []),
  (5189, [(7866,2,4,191,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part704_ok : Checked (Cleared 34 20386 621618713 checks part704) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part720 : List Entry := [
  (5197, []),
  (5209, [(6073,6,2,127,487), (12121,1,3,719,0), (14495,1,3,1163,0)]),
  (5221, [(1976,2,15,71,0), (6293,5,5,127,0), (7347,1,5,191,0), (10013,4,3,1747,0), (16910,4,1,739,191), (17271,4,2,547,0), (17765,4,2,211,0), (20178,4,2,8179,0)]),
  (5227, []),
  (5231, []),
  (5233, []),
  (5237, [(10602,4,3,347,0), (13547,1,2,1663,47), (16399,3,1,503,179), (18753,4,1,3923,131)]),
  (5261, [(13547,10,1,43,67)]),
  (5273, [(1426,1,1,67,71)]),
  (5279, [(18791,2,2,107,0)]),
  (5281, [(4991,2,7,163,0), (13547,2,3,1487,0), (17954,1,2,179,0)]),
  (5293, [(13547,7,3,787,0)]),
  (5297, [(9167,4,1,431,1063), (13547,1,1,2719,331)]),
  (5303, [(18791,1,2,59,0)]),
  (5309, [(8835,6,3,179,43), (17917,4,2,367,0)]),
  (5323, [(14858,4,3,307,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part720_ok : Checked (Cleared 34 20386 621618713 checks part720) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part736 : List Entry := [
  (5333, [(16997,2,2,1931,0)]),
  (5347, [(10526,2,1,163,139)]),
  (5351, [(13547,4,2,1471,283)]),
  (5377, [(6417,2,1,107,359), (8648,2,3,3691,1483), (12972,1,1,191,3359), (13547,0,0,0,0), (17296,1,2,3691,0), (17300,7,2,139,0), (18265,3,2,467,0)]),
  (5381, [(4712,2,7,23,0), (17986,2,2,19,0)]),
  (5387, [(1767,5,5,103,67), (13547,3,2,3919,83)]),
  (5393, [(2415,1,6,3463,331), (15635,1,3,179,0)]),
  (5399, []),
  (5407, [(1311,2,1,131,227), (10925,3,3,4519,0)]),
  (5413, [(10925,2,2,239,2411), (13547,1,3,883,0)]),
  (5417, []),
  (5419, [(3473,4,1,263,4523), (6971,1,5,659,0), (11776,3,2,859,79)]),
  (5431, [(14136,1,3,491,0)]),
  (5437, [(6118,1,4,211,71), (12236,1,2,2647,71), (14354,3,3,167,0)]),
  (5441, [(8721,2,4,127,0)]),
  (5443, [(9177,1,1,379,4451)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part736_ok : Checked (Cleared 34 20386 621618713 checks part736) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part752 : List Entry := [
  (5449, [(4154,1,1,751,139), (10108,1,4,467,0), (13547,2,1,3691,251)]),
  (5461, [(13547,4,2,5119,307), (19412,3,2,19,0)]),
  (5471, [(19586,1,2,463,0)]),
  (5477, [(17043,4,2,107,0), (17100,1,2,5927,0)]),
  (5479, [(6118,5,6,3163,0), (11891,1,1,163,643), (19550,6,1,311,443)]),
  (5483, [(13072,2,3,2539,0), (13547,1,2,347,71)]),
  (5497, [(5890,3,2,151,163), (6745,1,3,331,1091), (12958,1,1,719,3019), (13433,6,1,7963,347)]),
  (5501, []),
  (5503, []),
  (5507, [(3059,1,7,47,2087), (14674,4,2,79,863)]),
  (5519, [(18791,2,1,83,31)]),
  (5521, []),
  (5527, [(13547,3,2,179,131), (17158,1,1,67,563)]),
  (5531, [(2714,2,7,79,1291)]),
  (5549, [(2070,3,1,163,859), (2324,4,11,43,503), (2719,1,7,67,103), (4807,5,1,223,71), (5934,2,2,547,223), (6118,3,6,419,0), (6923,1,2,103,131), (7866,5,5,5147,0), (8280,1,1,67,3767), (9614,3,1,331,367), (10051,3,1,3923,1367), (11086,4,4,1427,0), (11500,1,3,211,0), (12443,5,1,67,911), (13984,3,3,5903,0), (14668,1,3,499,0), (15105,1,2,131,83), (15732,3,3,103,0), (18354,1,2,419,0), (19817,4,2,4783,0), (20007,2,1,4951,827), (20102,4,1,1091,107)]),
  (5557, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part752_ok : Checked (Cleared 34 20386 621618713 checks part752) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part768 : List Entry := [
  (5561, [(11191,2,3,4051,0), (11362,1,3,127,0)]),
  (5563, []),
  (5569, [(1748,4,3,47,523)]),
  (5573, [(3496,2,1,179,103), (10488,6,1,43,811)]),
  (5581, [(5301,5,1,107,647), (13547,1,2,167,311)]),
  (5591, [(19251,1,2,479,0), (20026,3,2,47,0)]),
  (5609, [(13547,7,3,331,0)]),
  (5623, [(10013,6,4,1123,0), (13547,8,3,107,0)]),
  (5633, [(11351,2,4,1543,0), (14807,3,3,31,0), (17756,1,2,359,0)]),
  (5639, [(13547,2,2,251,59)]),
  (5641, [(10925,1,2,83,103)]),
  (5647, [(2945,4,6,463,239)]),
  (5651, [(3268,1,2,727,151)]),
  (5653, [(3534,5,7,631,163)]),
  (5657, [(5681,12,2,1231,139), (9889,1,4,19,0), (13547,2,3,2459,0)]),
  (5659, [(7130,5,5,103,0), (7771,2,1,23,359), (11362,1,3,1163,59), (11780,7,1,151,2063)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part768_ok : Checked (Cleared 34 20386 621618713 checks part768) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part784 : List Entry := [
  (5669, [(1235,3,1,79,43), (4991,1,4,71,419)]),
  (5683, []),
  (5689, [(1482,3,3,23,1031), (4123,9,2,79,71), (5704,1,3,107,103)]),
  (5693, [(1612,1,2,47,883), (5681,3,7,179,0), (16354,11,3,167,0)]),
  (5701, [(4371,3,1,1319,359), (12673,2,1,1171,3851)]),
  (5711, [(2139,1,1,139,223), (15847,5,2,4127,199), (17081,5,3,67,0)]),
  (5717, []),
  (5737, [(6003,2,4,79,239), (10051,3,4,211,0)]),
  (5741, [(874,3,10,79,3163)]),
  (5743, []),
  (5749, [(76,4,1,67,211)]),
  (5773, [(3627,6,2,179,131), (4712,1,2,103,67), (11191,2,1,191,367), (12369,10,3,379,0), (13826,1,1,631,1051), (14158,1,1,991,283), (16445,0,0,0,0), (19038,1,1,263,1019)]),
  (5779, [(13547,1,1,367,971), (17043,2,1,83,71)]),
  (5783, [(1748,7,5,167,823), (20007,2,1,71,547)]),
  (5791, []),
  (5801, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part784_ok : Checked (Cleared 34 20386 621618713 checks part784) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part800 : List Entry := [
  (5807, []),
  (5813, []),
  (5821, [(13547,4,2,83,43), (13846,2,1,1511,71)]),
  (5827, [(7176,6,4,131,1063)]),
  (5833, [(437,0,0,0,0), (12183,3,4,139,0), (18975,1,2,2579,0), (19685,2,1,223,367)]),
  (5839, [(7199,3,6,127,0)]),
  (5843, [(15295,4,1,1163,2087), (15314,3,2,179,1459)]),
  (5849, []),
  (5851, [(14601,2,2,2371,367)]),
  (5857, []),
  (5861, [(2622,1,10,631,167), (13547,2,1,107,67)]),
  (5867, [(12121,1,4,643,0), (13547,4,3,179,0)]),
  (5869, []),
  (5879, [(4899,5,2,6959,103)]),
  (5881, [(2139,5,2,199,127), (11868,3,2,131,83), (16625,2,3,151,0)]),
  (5893, [(2356,5,3,2503,179), (4712,6,6,79,1559)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part800_ok : Checked (Cleared 34 20386 621618713 checks part800) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part816 : List Entry := [
  (5897, [(13547,7,3,67,0)]),
  (5903, [(1634,4,10,67,167)]),
  (5909, [(1081,4,1,67,2111), (3596,1,1,163,4463), (5704,1,4,971,1783), (7544,3,6,239,0), (8113,0,0,0,0), (12673,0,0,0,0), (14335,5,2,619,191), (15977,5,1,347,67), (16399,1,3,487,0), (17112,3,3,383,0)]),
  (5921, [(1643,0,0,0,0), (1748,6,6,167,823), (2185,2,1,311,79), (4106,1,1,227,139), (4465,7,3,23,359), (4484,1,9,5519,0), (6118,1,3,727,379), (7129,11,6,463,0), (7130,0,0,0,0), (7139,6,4,131,103), (7176,4,1,79,3739), (7199,6,6,19,0), (8142,1,1,127,179), (8740,2,5,419,0), (8968,2,5,491,0), (9177,1,1,163,107), (9407,3,5,307,0), (10097,7,2,443,239), (11799,10,2,571,83), (13087,4,1,107,79), (14288,4,3,71,0), (18354,2,1,67,379)]),
  (5923, [(13547,3,1,83,1451), (15314,2,3,67,0)]),
  (5927, [(3933,1,1,223,103), (9177,1,1,167,79)]),
  (5939, []),
  (5953, [(3553,5,6,787,67), (4278,1,2,811,1187), (12581,5,1,139,79)]),
  (5969, [(2185,6,9,71,131), (10050,1,2,2719,631), (12958,5,3,587,0), (13547,4,2,1907,283), (15295,3,2,2339,1879)]),
  (5977, [(186,1,2,71,47), (547,2,3,83,23), (589,7,4,103,503), (1767,3,2,571,191), (10540,9,4,79,0), (13547,2,3,379,0)]),
  (5981, [(4123,4,1,1427,71), (15376,1,3,19,0)]),
  (5987, [(3268,2,9,167,23), (4465,1,4,1787,43), (13547,4,2,83,691)]),
  (6007, [(2340,1,1,71,79), (8556,4,3,47,283), (12369,1,2,47,199)]),
  (6011, []),
  (6029, []),
  (6037, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part816_ok : Checked (Cleared 34 20386 621618713 checks part816) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part832 : List Entry := [
  (6043, [(18468,2,3,227,0)]),
  (6047, [(15580,2,3,1087,0), (17081,8,2,67,983)]),
  (6049, [(2914,3,1,1979,947), (3458,17,8,43,571), (3781,3,1,107,131), (5187,1,1,179,199), (9176,1,1,71,139), (11780,6,1,251,83), (12331,3,4,2927,0), (12764,7,1,239,151), (13950,1,2,83,863), (14136,1,1,223,367), (17081,9,1,191,859)]),
  (6053, [(7843,16,1,71,83), (8018,2,1,5623,167)]),
  (6067, []),
  (6073, [(13547,6,2,79,523), (16606,3,3,71,0), (18240,1,3,79,0)]),
  (6077, [(16606,4,3,1783,0)]),
  (6079, [(11669,4,4,3671,0), (12338,1,2,1327,3271)]),
  (6089, []),
  (6091, []),
  (6101, []),
  (6113, [(17825,2,3,283,0)]),
  (6121, [(8835,1,2,43,2063)]),
  (6131, [(19278,1,3,191,0)]),
  (6133, [(13547,2,1,2267,47)]),
  (6143, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part832_ok : Checked (Cleared 34 20386 621618713 checks part832) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part848 : List Entry := [
  (6151, []),
  (6157, [(3381,6,7,167,163), (6194,13,1,6827,67), (6727,8,2,2347,103), (13547,4,3,127,263), (14136,2,1,23,839)]),
  (6163, [(1932,4,1,1483,859)]),
  (6169, [(51,3,4,251,67), (3002,2,5,467,263), (4351,5,1,5483,1619), (4370,2,1,71,983), (4522,1,1,3911,107), (5700,5,4,131,227), (5776,1,1,2663,443), (8550,3,1,5683,151), (11962,5,4,2731,0), (12236,3,4,379,0), (12673,2,4,163,0), (13455,5,4,107,0), (14402,1,3,67,0), (15732,10,3,43,0), (16238,1,3,127,0), (17214,14,2,67,71), (17917,8,2,367,191), (18392,1,1,1091,239), (18597,3,3,739,0)]),
  (6173, []),
  (6197, []),
  (6199, [(874,1,3,47,1063), (1748,2,6,127,1871), (3914,10,3,199,179), (4278,1,2,1427,107)]),
  (6203, [(6187,2,7,151,0), (7245,4,6,251,0), (14858,7,2,3271,199)]),
  (6211, [(5704,2,2,4139,571), (6650,4,1,359,31)]),
  (6217, [(2852,3,7,79,19), (17112,3,3,127,0)]),
  (6221, [(13547,7,3,5483,139)]),
  (6229, [(13547,5,1,131,1399), (18791,1,1,103,107)]),
  (6233, [(836,3,2,67,127), (2356,1,3,199,107), (5301,4,2,1427,5167), (6479,4,1,587,3467), (15238,1,3,67,0)]),
  (6241, [(7130,3,4,2803,71), (9576,7,5,607,0), (16031,4,3,887,0)]),
  (6247, [(7130,1,2,19,719), (16859,4,3,19,0)]),
  (6257, [(4030,1,2,67,1439), (4085,9,4,31,71), (19665,4,2,2927,887)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part848_ok : Checked (Cleared 34 20386 621618713 checks part848) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part864 : List Entry := [
  (6263, [(9269,4,2,19,859)]),
  (6269, [(8142,3,2,151,2099)]),
  (6271, [(7866,2,1,191,499)]),
  (6277, [(80,1,5,2803,103), (12749,2,4,3323,0), (13205,3,4,107,0)]),
  (6287, []),
  (6289, [(4371,3,1,379,167)]),
  (6299, [(186,2,2,127,4967)]),
  (6301, [(13547,2,3,103,251), (13984,1,4,383,0)]),
  (6311, [(11799,2,1,131,223)]),
  (6313, [(1235,4,1,83,1019), (14459,1,1,1087,47), (16093,3,3,263,0), (19320,6,3,367,0)]),
  (6317, [(4807,6,6,43,383), (6118,1,1,67,191), (8165,2,5,283,167), (13547,1,4,127,0)]),
  (6323, [(14136,1,4,163,0)]),
  (6329, [(10509,2,5,23,0)]),
  (6337, []),
  (6343, [(7866,1,3,283,127)]),
  (6353, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part864_ok : Checked (Cleared 34 20386 621618713 checks part864) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part880 : List Entry := [
  (6359, [(11191,4,3,2659,883)]),
  (6361, [(13547,1,4,467,0), (17670,1,1,67,107)]),
  (6367, []),
  (6373, [(19149,5,3,83,0)]),
  (6379, [(589,1,1,71,67), (17879,3,2,4051,23)]),
  (6389, []),
  (6397, [(759,1,1,31,71)]),
  (6421, [(5704,1,1,223,239), (13547,2,4,167,0)]),
  (6427, []),
  (6449, [(4123,2,4,239,59), (10349,1,2,31,127)]),
  (6451, [(11408,3,2,191,199), (16340,3,3,83,0), (19734,3,2,367,1019)]),
  (6469, [(13547,2,1,67,191)]),
  (6473, [(10218,2,1,1811,823), (14973,7,1,79,4019)]),
  (6481, [(15048,1,4,463,0)]),
  (6491, [(2139,1,1,67,83)]),
  (6493, [(2280,3,5,439,1879), (6688,8,1,71,23), (10488,14,3,1487,607), (11191,2,5,6983,0), (13547,7,2,131,263)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part880_ok : Checked (Cleared 34 20386 621618713 checks part880) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part896 : List Entry := [
  (6509, [(1178,2,1,83,163), (2749,2,1,139,107), (4370,0,0,0,0), (4636,4,4,107,103), (10013,1,5,5179,0), (11495,4,4,7723,0), (13528,2,4,67,0), (13547,0,0,0,0), (13623,4,4,691,0), (15154,6,1,8171,67), (15903,2,1,211,2339)]),
  (6521, []),
  (6529, []),
  (6533, [(2387,4,3,227,271), (5244,8,2,191,31), (11780,5,3,571,59), (15617,1,3,67,0)]),
  (6541, [(1349,5,2,83,199), (2006,2,1,67,983), (2185,5,1,167,3539), (4370,3,2,283,1427), (5244,1,4,71,727), (6668,2,6,827,139), (8303,1,2,631,379), (9535,1,5,191,0), (10469,2,2,83,223), (10488,7,2,139,727), (10925,1,2,167,67), (11362,3,3,79,163), (12236,3,2,67,127), (13053,1,2,83,3319), (13072,1,4,79,0), (13547,0,0,0,0), (14421,6,4,127,0), (15295,9,1,79,191), (15939,4,1,599,971), (16093,2,2,151,719), (16169,2,3,2903,0), (17100,8,1,139,1951), (17434,7,3,743,0), (17848,2,1,379,1823), (17860,1,3,859,0), (18753,3,2,631,139), (18791,4,3,491,0), (19057,2,3,6199,0), (19090,5,1,131,163), (19893,4,2,4663,1559)]),
  (6547, [(12903,5,4,4027,0)]),
  (6551, [(4807,3,1,1811,971), (13547,2,1,107,79)]),
  (6553, [(2139,3,2,47,947), (20194,5,1,151,131)]),
  (6557, [(1012,2,6,419,367), (9576,1,1,2531,191), (10925,1,2,1667,3319)]),
  (6563, [(1610,3,4,191,19), (3534,7,3,67,787), (11718,7,4,1187,0)]),
  (6569, [(4123,1,2,47,419), (7613,3,1,223,883)]),
  (6571, []),
  (6577, [(13547,1,4,1879,0), (15732,6,3,59,0)]),
  (6581, [(4465,5,5,23,359), (10013,6,5,139,0), (10640,2,5,547,0)]),
  (6593, [(5244,0,0,0,0), (6463,2,8,4523,0)]),
  (6599, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part896_ok : Checked (Cleared 34 20386 621618713 checks part896) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part912 : List Entry := [
  (6607, [(16720,3,1,659,307)]),
  (6619, []),
  (6637, [(3565,4,4,6379,103), (16169,1,3,271,0)]),
  (6653, [(13547,3,4,1667,0), (15200,2,1,107,2531)]),
  (6659, [(1174,3,8,103,5119), (6365,1,2,563,307)]),
  (6661, [(3933,5,2,3643,3511), (7866,7,1,2111,3511), (11191,1,1,71,43), (11704,1,2,23,199), (12369,3,3,67,223)]),
  (6673, [(18791,3,3,71,0)]),
  (6679, [(5966,1,3,83,3347), (15580,3,1,827,251), (19266,9,1,67,71)]),
  (6689, [(4278,1,2,107,83)]),
  (6691, [(3990,3,1,643,151), (16112,1,1,71,1063)]),
  (6701, []),
  (6703, [(7144,1,2,607,31), (7638,1,5,5903,587)]),
  (6709, [(14858,2,3,191,587), (17252,1,2,2851,67)]),
  (6719, [(9085,9,3,283,523)]),
  (6733, [(19437,3,3,43,0)]),
  (6737, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part912_ok : Checked (Cleared 34 20386 621618713 checks part912) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part928 : List Entry := [
  (6761, [(5301,17,9,2243,107)]),
  (6763, [(4123,8,1,3203,23), (17360,1,1,83,107)]),
  (6779, [(1482,1,3,43,103), (2744,1,5,5039,607)]),
  (6781, [(18791,1,3,307,0)]),
  (6791, [(16492,9,2,419,1291)]),
  (6793, [(6555,3,2,3371,5179)]),
  (6803, [(4712,1,4,103,79), (9386,1,1,211,491), (13547,1,3,6203,107), (16891,7,3,619,0), (17746,6,3,103,0), (18487,5,1,599,71)]),
  (6821, [(2139,5,2,191,227), (6510,3,3,587,739), (7843,9,7,67,0), (12121,4,2,9043,3331), (13547,0,0,0,0), (13795,2,2,2731,79)]),
  (6823, [(13547,3,2,1231,727)]),
  (6827, [(3496,1,2,367,331), (6992,5,1,719,331), (18848,2,1,43,151)]),
  (6829, [(5244,5,7,3967,2579), (6992,1,1,1483,3067), (18791,2,1,139,83)]),
  (6833, [(2047,1,2,107,79), (9269,3,3,587,379), (13547,4,1,5639,163)]),
  (6841, [(18259,4,1,743,79)]),
  (6857, []),
  (6859, [(2852,1,13,607,2647), (3565,1,1,739,499), (7843,4,2,683,67), (8901,3,2,1031,883), (10207,1,1,1031,379), (13547,0,0,0,0), (16468,6,4,107,0), (16905,5,2,79,83)]),
  (6863, [(13547,2,3,211,151)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part928_ok : Checked (Cleared 34 20386 621618713 checks part928) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part944 : List Entry := [
  (6869, [(9424,2,6,2531,0), (13547,7,1,131,67)]),
  (6871, [(456,1,2,127,67)]),
  (6883, [(2139,5,6,251,239)]),
  (6889, [(13547,3,2,67,47)]),
  (6899, [(2852,6,1,419,67), (4278,4,4,419,139), (13019,3,4,167,0), (13547,4,1,643,107), (16606,1,4,83,0)]),
  (6901, [(18354,1,2,3527,1907), (18476,2,1,79,359)]),
  (6907, []),
  (6911, [(4807,7,3,1187,71), (6417,1,1,179,107), (9614,4,6,683,0)]),
  (6913, [(1251,3,5,463,127), (1786,9,2,179,131), (2346,6,6,79,43), (2622,6,7,2179,199), (2668,1,4,311,643), (2679,3,1,3803,1123), (3572,6,1,647,131), (6365,4,7,607,47), (6555,5,4,167,83), (6992,1,4,71,103), (7245,4,5,443,151), (7440,0,0,0,0), (9158,3,6,523,0), (9200,1,1,211,199), (10146,6,2,443,3019), (10716,2,3,647,151), (11799,2,4,1951,67), (11894,1,1,139,71), (12673,1,1,179,479), (15732,1,2,2179,347), (16307,2,2,907,179), (16905,2,4,967,0), (17148,1,2,179,1459), (18791,1,1,443,311), (20309,4,1,163,1627)]),
  (6917, []),
  (6947, [(11362,2,5,179,0)]),
  (6949, [(18998,1,3,1031,0)]),
  (6959, [(13547,3,4,179,0)]),
  (6961, [(10488,1,6,883,0)]),
  (6967, [(18693,1,3,19,0)]),
  (6971, [(18259,1,1,6863,631)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part944_ok : Checked (Cleared 34 20386 621618713 checks part944) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part960 : List Entry := [
  (6973, [(4278,1,1,199,1471), (7843,4,4,2039,139), (9493,3,6,499,0), (13876,1,1,83,227), (18015,6,1,7583,1619)]),
  (6977, [(8740,4,7,179,0), (17480,2,4,179,0)]),
  (6983, [(2622,1,2,1931,131), (8556,1,2,2711,67)]),
  (6991, []),
  (6997, [(12083,6,3,5099,191)]),
  (7001, []),
  (7009, [(4123,4,4,67,131), (9215,3,4,71,223), (11894,3,1,739,971), (18430,2,2,67,223), (20102,3,1,1427,31)]),
  (7013, [(13547,4,1,1151,3203), (15314,2,3,199,1723)]),
  (7019, [(8809,3,1,167,683), (13547,1,2,83,263), (19782,4,3,211,0)]),
  (7027, [(4712,3,3,47,83), (6479,1,9,223,0), (12958,4,5,967,0)]),
  (7037, [(2185,4,1,71,523), (3211,1,2,991,443), (4788,11,1,83,107), (4798,4,2,6827,1163), (7866,2,4,311,103), (12236,5,5,1831,0), (13889,4,3,127,179), (14421,5,1,1187,127), (15295,2,1,83,2203), (15732,1,2,311,103), (16112,3,4,67,0), (16813,2,4,911,0), (18031,2,1,1867,863)]),
  (7039, []),
  (7043, [(1426,1,9,167,71)]),
  (7057, [(17825,1,1,1103,139)]),
  (7061, [(520,1,8,179,131), (2631,5,3,283,179), (8835,2,4,227,191), (10013,1,1,2179,419), (10944,5,1,6079,151), (11324,1,3,599,79), (13547,0,0,0,0), (14541,5,1,67,107), (14573,1,1,131,103), (17458,1,2,311,1151), (18848,3,2,211,131), (20311,1,3,67,0)]),
  (7069, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part960_ok : Checked (Cleared 34 20386 621618713 checks part960) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part976 : List Entry := [
  (7079, []),
  (7097, [(527,1,1,251,6571), (5681,4,2,199,991), (6745,3,9,83,0), (13049,1,4,967,67), (19964,3,2,383,3623)]),
  (7103, [(13547,1,2,1699,1931)]),
  (7109, []),
  (7121, [(7843,6,1,71,659), (13984,3,4,103,0), (19228,3,2,2371,823)]),
  (7127, [(2346,21,8,9323,67)]),
  (7129, [(106,4,2,6967,2243), (8835,3,1,1307,67)]),
  (7151, [(7087,1,2,1823,71)]),
  (7153, [(3534,4,1,131,1439), (5301,5,2,1231,227), (6023,2,2,127,1223), (6479,1,9,67,0), (9424,2,1,983,239), (10140,7,1,3919,139), (11666,3,5,83,0), (12338,4,1,139,127), (12958,8,5,179,0)]),
  (7159, []),
  (7169, []),
  (7177, [(10488,1,2,3511,67), (12958,1,1,2447,71), (13547,1,1,103,1163)]),
  (7181, [(11799,1,4,83,67), (13547,3,3,67,71), (14383,1,4,1511,0), (17195,2,1,1571,163), (19437,1,2,139,163)]),
  (7187, [(3534,4,2,887,103), (4123,7,14,283,0), (8246,9,7,47,0)]),
  (7193, [(1767,7,5,163,131), (15181,3,1,151,71), (16376,8,4,43,0), (18538,3,1,19,79)]),
  (7201, [(9269,6,4,311,199), (9858,2,1,139,163), (14252,6,1,3643,83), (15479,1,1,2311,131)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part976_ok : Checked (Cleared 34 20386 621618713 checks part976) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part992 : List Entry := [
  (7207, []),
  (7211, [(456,3,1,439,547), (2185,1,3,5479,47), (15295,3,1,827,191)]),
  (7213, [(8556,1,5,79,67), (10469,2,2,691,67), (19912,3,3,127,0)]),
  (7219, [(12844,1,5,1499,0), (14858,1,4,1031,0)]),
  (7229, [(10773,2,4,983,379), (17925,4,4,107,0)]),
  (7237, [(13547,4,1,359,859)]),
  (7243, [(6365,3,1,4759,631)]),
  (7247, [(3565,2,6,1823,1499), (13547,1,5,367,0)]),
  (7253, []),
  (7277, [(11191,0,0,0,0), (19251,1,2,271,103)]),
  (7283, []),
  (7297, [(713,3,1,19,107), (13547,9,2,3343,71), (16771,2,1,1223,419)]),
  (7307, []),
  (7309, [(589,1,5,103,83), (7843,3,1,5119,139), (13547,1,4,43,163)]),
  (7313, [(14260,2,1,487,1291), (19437,9,2,127,83)]),
  (7321, [(2898,5,6,191,19), (16340,8,3,523,563)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part992_ok : Checked (Cleared 34 20386 621618713 checks part992) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1008 : List Entry := [
  (7331, [(2070,1,8,907,67), (8280,2,2,227,67), (15686,7,4,67,0)]),
  (7333, [(17112,4,1,163,563), (18791,3,4,67,0)]),
  (7349, [(13547,1,3,463,127), (17825,3,4,263,0)]),
  (7351, []),
  (7369, [(14972,4,1,167,223)]),
  (7393, [(13547,4,1,3343,211), (16261,2,3,263,103)]),
  (7409, [(76,2,3,179,251), (529,7,4,1367,71), (1748,4,3,199,227), (2185,3,3,67,283), (2622,3,1,131,107), (2967,3,2,1051,179), (4370,4,3,71,4231), (4945,2,3,167,1619), (5681,5,1,2543,223), (6532,2,1,751,3943), (6992,1,1,199,2111), (7774,1,5,127,179), (8303,1,6,431,1543), (9823,2,1,1607,479), (10127,6,2,3371,179), (11224,6,5,103,139), (14421,2,2,4079,251), (16606,2,3,419,1543), (17480,1,2,71,1031), (18791,1,2,79,1783), (19747,0,0,0,0), (19798,7,1,263,83), (20102,5,3,103,0)]),
  (7411, [(14858,4,1,1087,43)]),
  (7417, [(13547,3,3,83,1511)]),
  (7433, []),
  (7451, []),
  (7457, [(7106,3,1,983,1187)]),
  (7459, []),
  (7477, [(13547,2,1,1759,5279)]),
  (7481, [(323,1,4,4339,359), (13623,1,1,1471,83)]),
  (7487, [(11799,2,1,163,1087)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1008_ok : Checked (Cleared 34 20386 621618713 checks part1008) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1024 : List Entry := [
  (7489, [(3519,1,4,19,1087), (13547,6,5,43,0), (18848,4,4,887,0), (20102,2,1,131,1031)]),
  (7493, [(6946,1,1,3803,79), (9424,2,1,23,67), (13547,2,2,379,47)]),
  (7499, [(9652,3,1,947,919), (17158,4,1,859,683)]),
  (7507, [(5681,3,6,103,71), (7843,1,3,127,4391), (13547,4,4,1999,67)]),
  (7517, [(9331,2,1,67,127)]),
  (7523, [(13547,3,5,83,0)]),
  (7529, []),
  (7537, [(2185,1,10,239,2459), (4370,4,5,7907,2459)]),
  (7541, [(19437,4,3,179,503)]),
  (7547, [(10602,3,3,1291,103)]),
  (7549, [(874,3,4,139,1171)]),
  (7559, [(1178,1,2,67,167), (7285,1,2,691,683)]),
  (7561, [(17879,1,4,167,0)]),
  (7573, [(6137,2,5,31,499)]),
  (7577, [(2079,2,1,83,151)]),
  (7583, [(13547,3,5,67,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1024_ok : Checked (Cleared 34 20386 621618713 checks part1024) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1040 : List Entry := [
  (7589, [(11799,1,1,1103,1187)]),
  (7591, [(10695,1,2,19,439), (14145,1,5,419,0)]),
  (7597, [(13547,5,1,151,1567)]),
  (7603, [(2185,3,1,1483,743), (10925,1,6,191,0), (13547,3,1,239,67)]),
  (7607, []),
  (7613, [(8474,1,7,1627,463), (8560,1,3,199,83), (10013,2,7,659,0), (10261,0,0,0,0), (13604,16,1,5807,71), (16055,3,1,67,311), (17081,1,4,479,0), (17670,2,1,151,163)]),
  (7621, [(13432,2,1,83,67), (16359,2,4,47,0)]),
  (7639, [(3999,6,2,359,1871), (18600,3,2,283,311)]),
  (7643, []),
  (7649, []),
  (7661, [(3705,5,2,67,139), (5704,2,5,2267,71), (13547,4,1,1051,5059), (17992,1,3,631,719)]),
  (7669, [(9158,1,7,71,0), (19592,1,4,2939,0), (20102,4,1,683,83)]),
  (7673, [(7038,3,1,3187,4523), (14421,3,2,887,499)]),
  (7681, []),
  (7687, [(5681,3,1,163,239), (13547,1,4,571,163), (18848,1,3,23,67)]),
  (7691, [(9207,1,2,131,571), (10602,1,6,199,103), (14260,3,1,1223,223)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1040_ok : Checked (Cleared 34 20386 621618713 checks part1040) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1056 : List Entry := [
  (7697, [(13547,3,1,79,547)]),
  (7699, [(13547,5,4,47,107), (20102,1,4,1879,0)]),
  (7703, [(14421,2,4,823,859)]),
  (7717, [(6365,2,9,607,47), (10051,2,5,211,71), (13547,1,2,179,79), (18538,1,1,1423,599), (20102,1,4,211,0)]),
  (7723, [(18791,1,3,5023,1847)]),
  (7727, [(20102,1,3,191,167)]),
  (7729, [(2139,9,2,67,227), (3059,5,5,139,167), (19095,1,2,743,619)]),
  (7741, [(10602,1,7,67,0), (14668,2,4,167,367)]),
  (7753, [(8556,1,1,983,83), (19964,11,4,211,0)]),
  (7757, [(4123,4,2,179,883), (5890,1,8,83,499), (12098,2,3,19,2063), (13547,2,5,167,0), (14973,3,3,347,139)]),
  (7759, [(16399,2,4,83,0)]),
  (7781, [(989,8,3,103,1579), (2964,4,5,487,3203), (3914,4,2,79,263), (4807,5,1,211,1439), (8284,3,3,1319,2339), (11362,5,1,3847,79), (11818,4,5,647,1699), (12673,1,5,3191,647), (13984,3,3,419,4643), (15618,1,3,827,227), (15659,5,5,239,0), (16072,2,3,191,227), (17181,5,4,8863,0), (20102,2,2,919,563)]),
  (7789, [(2967,1,4,71,431)]),
  (7793, []),
  (7817, [(16399,1,1,263,1307), (18753,2,1,163,23)]),
  (7823, [(1311,1,3,839,1303)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1056_ok : Checked (Cleared 34 20386 621618713 checks part1056) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1072 : List Entry := [
  (7829, [(10013,5,2,283,1303)]),
  (7841, [(2356,6,6,727,719), (14949,2,2,823,79)]),
  (7849, [(3059,3,1,1031,2311), (7866,2,3,71,751), (8246,4,1,127,359), (11040,1,1,79,131), (13547,1,2,83,599), (16492,2,5,127,0), (16625,3,3,127,1459), (17236,1,4,127,0), (18354,2,2,1847,1103)]),
  (7853, [(8763,2,1,163,67), (10695,1,5,379,647), (17917,3,2,107,1039), (19964,1,1,1699,163)]),
  (7867, [(16169,1,5,251,0)]),
  (7873, [(2356,2,1,7043,347), (4807,3,1,439,883), (7866,3,3,887,691)]),
  (7877, [(1767,2,1,71,167), (5301,14,3,163,971), (13547,1,2,283,83)]),
  (7879, [(17710,3,1,971,379), (18259,3,4,3119,0)]),
  (7883, [(10013,2,2,1871,71)]),
  (7901, [(12236,2,1,107,131), (14973,2,2,67,191)]),
  (7907, [(5681,1,1,1879,2467)]),
  (7919, []),
  (7927, [(4712,5,13,2111,467), (5118,2,3,563,4079), (5890,1,3,131,1531), (13053,3,5,83,191), (13547,2,1,151,71)]),
  (7933, [(17360,2,4,1171,0)]),
  (7937, []),
  (7949, [(10137,1,4,347,4231), (13547,2,3,103,47), (17112,3,1,139,6907)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1072_ok : Checked (Cleared 34 20386 621618713 checks part1072) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1088 : List Entry := [
  (7951, [(13547,4,5,199,71)]),
  (7961, [(4278,2,4,827,1087), (7130,1,1,5399,67), (12466,7,1,6991,239), (12834,1,6,383,0), (14260,2,4,6263,571), (15313,2,2,79,487)]),
  (7963, [(19251,8,3,79,911)]),
  (7981, [(4712,2,1,83,6271), (6479,4,1,631,1423), (11001,1,2,83,307), (12540,4,3,4483,103), (13712,2,3,1667,367), (13733,1,1,79,83), (14074,6,5,1171,0), (18259,14,4,107,0), (18962,1,1,131,83), (19437,2,4,131,0), (19865,4,4,71,0)]),
  (7993, []),
  (8009, [(1178,4,1,7867,239), (6417,1,2,479,71)]),
  (8011, [(6465,3,2,7187,2963), (12312,3,3,127,163), (14539,1,4,4523,103)]),
  (8017, [(16492,7,2,991,23)]),
  (8039, [(10602,4,1,179,167)]),
  (8053, [(8455,3,5,503,179), (13547,3,2,131,467)]),
  (8059, [(13656,3,6,19,0)]),
  (8069, []),
  (8081, [(7130,1,1,191,2803), (10488,1,1,1187,127), (13547,2,1,367,107)]),
  (8087, [(7130,1,4,691,71), (13547,1,3,83,107)]),
  (8089, []),
  (8093, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1088_ok : Checked (Cleared 34 20386 621618713 checks part1088) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1104 : List Entry := [
  (8101, [(10792,6,4,263,191)]),
  (8111, [(11989,18,2,47,439)]),
  (8117, [(7657,1,7,59,83)]),
  (8123, [(8165,5,1,83,127), (13547,4,2,83,479)]),
  (8137, [(1748,1,8,43,179)]),
  (8147, [(1634,6,1,3803,563), (13547,6,1,79,311), (19570,4,1,79,1483)]),
  (8153, [(874,2,1,107,211), (2622,4,4,2683,2083), (2990,1,4,7523,179), (3496,2,1,83,571), (3933,3,6,3023,151), (5244,2,2,2683,2083), (5396,4,1,23,131), (6992,1,4,83,5527), (7429,3,4,2339,103), (7790,1,2,311,307), (7866,7,3,311,151), (8740,4,4,619,79), (9539,4,1,227,3323), (10488,1,1,2683,2083), (10944,1,1,1307,79), (11894,1,2,719,3803), (12312,2,6,2719,0), (13110,7,5,139,83), (15134,8,4,5783,1223), (15295,1,5,103,0), (15523,5,1,79,431), (15732,4,3,43,227), (17917,2,2,1123,359), (18354,3,4,311,0), (19105,2,1,3299,347), (19527,1,1,491,71), (19665,1,4,71,0)]),
  (8161, []),
  (8167, []),
  (8171, [(9890,1,2,307,263), (14229,3,1,163,131)]),
  (8179, [(4085,2,13,1543,1031), (19896,1,1,67,1499)]),
  (8189, [(1037,2,1,331,2311), (3243,1,1,6959,67), (3933,0,0,0,0), (14833,1,1,79,1663), (17089,3,5,127,0)]),
  (8191, []),
  (8201, [(16169,4,2,103,1543)]),
  (8209, [(11362,1,6,919,131), (13547,1,1,239,67)]),
  (8213, [(10695,1,2,79,439), (12388,2,2,1783,79), (12420,3,1,179,1879), (12857,0,0,0,0), (13547,1,2,3607,787)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1104_ok : Checked (Cleared 34 20386 621618713 checks part1104) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1120 : List Entry := [
  (8219, [(6072,3,1,1811,67), (17138,1,5,59,0)]),
  (8221, [(8717,1,8,2539,199), (16744,1,1,71,1439)]),
  (8231, [(3601,3,6,223,47), (8037,3,3,439,191), (15732,2,1,463,103)]),
  (8233, []),
  (8237, [(10602,3,3,79,307)]),
  (8243, [(2829,2,2,83,71), (3534,1,1,179,4643), (8740,2,7,487,71), (15295,3,2,367,67)]),
  (8257, [(589,1,1,419,431), (3762,1,2,223,67), (4389,2,1,1087,1019), (8246,2,4,2459,67), (10602,9,1,139,211), (15655,1,1,107,191), (20140,3,4,103,0)]),
  (8263, []),
  (8269, [(4692,1,1,179,7919)]),
  (8273, [(17526,3,3,1451,227)]),
  (8287, [(92,1,3,107,127), (5681,3,3,163,199)]),
  (8291, [(13547,2,2,2143,71)]),
  (8293, []),
  (8297, [(19228,1,1,419,47)]),
  (8303, [
   [(93,4,2,491,3467), (217,3,4,107,71), (470,1,1,4967,151), (1054,4,5,79,71), (1178,0,0,0,0), (1612,6,6,1823,71), (1913,1,9,5639,103), (1922,4,6,83,271), (2110,1,8,3407,83), (2157,2,7,587,127), (2573,1,1,883,5119), (2740,2,1,79,431), (2755,0,0,0,0), (2759,1,2,443,191), (3332,1,2,1259,191), (4030,1,1,4663,751), (4216,1,6,79,347), (4588,2,9,67,739), (4814,6,7,359,139), (5296,3,1,71,67), (5363,5,1,1031,67), (5425,8,3,79,71), (5549,1,1,359,859), (6278,17,1,131,1291), (6471,1,8,367,139)],
   [(6944,3,2,9343,283), (7500,2,7,127,571), (7695,0,0,0,0), (7752,0,0,0,0), (7967,2,2,167,107), (8173,3,2,67,71), (8521,8,1,107,227), (8587,2,2,947,263), (8818,5,3,10259,211), (9467,2,4,163,139), (9589,1,4,199,71), (9920,1,8,127,0), (10292,2,2,103,1319), (10580,0,0,0,0), (10634,2,2,1511,883), (11656,1,3,179,79), (11718,4,1,827,3607), (13851,0,0,0,0), (14018,6,1,499,263), (14246,1,3,1399,911), (14570,2,6,5171,0), (14584,1,1,607,3323), (14632,7,4,431,2027), (14650,10,1,12347,107), (14663,1,6,1259,0)],
   [(14900,5,1,131,3163), (15545,2,2,103,5303), (15903,0,0,0,0), (15965,3,4,139,2791), (16089,2,1,1303,179), (16168,1,2,211,1087), (17546,1,5,467,0), (18090,1,3,223,139), (18662,6,2,79,127), (18735,1,3,8963,211), (18941,1,2,71,1663), (19363,1,2,3347,1231), (19502,10,1,131,883), (20160,4,3,71,811), (20336,1,2,251,67), (20369,2,3,71,67)]].flatten),
  (8311, [(2622,3,7,131,83), (5244,3,4,8419,199), (13547,4,4,83,67)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1120_ok : Checked (Cleared 34 20386 621618713 checks part1120) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1136 : List Entry := [
  (8317, [(13547,2,3,659,71)]),
  (8329, []),
  (8341, [(713,1,2,383,79), (1748,0,0,0,0), (10258,1,8,283,0), (17462,1,5,179,0), (19251,1,2,167,71)]),
  (8353, [(18791,3,1,4567,127)]),
  (8363, [(13547,1,2,4919,227)]),
  (8369, [(9430,3,4,43,1487), (12673,5,1,1163,491)]),
  (8377, [(14136,1,2,491,2851)]),
  (8387, [(12844,3,6,23,0), (19608,6,1,47,79)]),
  (8389, [(1178,3,1,151,547), (6479,5,3,103,479)]),
  (8401, [(152,3,7,2063,163), (2934,3,4,8039,479), (3203,4,2,383,139), (3325,3,14,1187,79), (3990,7,1,1583,131), (5566,2,1,67,107), (5681,1,1,191,83), (6118,4,6,307,139), (6688,4,4,47,107), (7061,1,1,103,71), (7590,2,1,467,83), (7843,0,0,0,0), (9177,11,4,10531,139), (9545,3,4,2203,67), (10203,3,3,1867,67), (13452,8,1,811,163), (13547,0,0,0,0), (14858,4,1,239,359), (15732,4,5,3347,0), (16701,4,2,691,71), (16777,1,5,367,0), (17066,3,5,67,0), (20064,6,2,71,971)]),
  (8413, [(6479,1,9,283,331), (6992,8,2,127,3767)]),
  (8417, [(589,0,0,0,0), (2130,4,1,251,163), (6779,8,4,1319,1663), (8556,3,1,1451,83), (11229,0,0,0,0), (13547,0,0,0,0)]),
  (8419, []),
  (8423, [(3781,3,3,487,787), (4123,5,1,191,991), (13547,1,4,139,2971), (19779,4,2,283,31)]),
  (8429, [(11362,2,5,7759,2447), (13547,1,1,43,191)]),
  (8431, [(11362,1,1,199,983)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1136_ok : Checked (Cleared 34 20386 621618713 checks part1136) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1152 : List Entry := [
  (8441, [(1178,1,3,251,563), (4902,2,1,359,1607), (5301,2,2,2879,823), (7353,1,3,79,691), (7843,0,0,0,0), (8170,8,5,191,223), (11191,5,1,71,223), (12369,10,2,8087,83), (15903,1,2,67,431), (18753,5,5,4519,0)]),
  (8443, [(12958,1,1,6067,71)]),
  (8447, [(4370,3,2,3659,631), (8645,5,2,8167,3911), (8740,5,1,47,631), (13547,1,1,167,79), (20171,2,4,103,0)]),
  (8453, [(4883,1,1,71,983), (9766,1,2,199,431), (11191,6,5,211,587), (11324,3,3,103,479), (15713,9,5,223,0), (17670,1,1,487,43)]),
  (8461, [(18183,6,2,8311,139)]),
  (8467, [(4991,1,4,3739,127)]),
  (8501, [(1178,2,1,83,211)]),
  (8509, [(13547,4,1,5527,107)]),
  (8513, [(2346,11,18,9323,67), (17342,3,2,127,151)]),
  (8521, [(2622,3,1,227,199)]),
  (8527, [(2852,12,3,19,347), (20026,3,1,139,1019)]),
  (8537, [(13547,1,6,283,0), (17081,2,2,331,227)]),
  (8539, [(16261,8,3,103,71)]),
  (8543, [(1330,4,3,1151,107), (9614,6,3,367,83), (11191,3,1,67,59)]),
  (8549, [(1748,6,3,719,3307), (18021,7,1,1783,1759)]),
  (8557, [(434,1,1,2591,191), (6479,3,5,79,271), (12631,5,1,9343,263), (13175,3,3,4751,347), (13547,1,2,499,79), (15686,3,3,103,4951)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1152_ok : Checked (Cleared 34 20386 621618713 checks part1152) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1168 : List Entry := [
  (8563, [(7068,9,5,79,67)]),
  (8573, []),
  (8581, [(15035,5,2,2411,19)]),
  (8597, []),
  (8599, [(4123,5,3,379,127)]),
  (8609, [(2139,2,7,743,83), (17917,3,5,83,0)]),
  (8623, [(8510,3,10,71,0), (16795,4,4,911,19)]),
  (8627, [(5358,2,5,139,1447), (19483,2,1,283,19)]),
  (8629, [(19672,8,1,139,2551)]),
  (8641, []),
  (8647, []),
  (8663, []),
  (8669, [(13870,3,1,827,23), (16306,1,3,1483,887)]),
  (8677, []),
  (8681, [(1178,2,2,1571,647), (5149,4,4,503,71), (8740,3,7,2459,419), (15548,1,1,19,587)]),
  (8689, [(19437,7,5,1523,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1168_ok : Checked (Cleared 34 20386 621618713 checks part1168) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1184 : List Entry := [
  (8693, [(6992,1,2,599,347)]),
  (8699, [(437,1,4,83,59), (3496,3,4,71,2539), (12341,1,1,103,131)]),
  (8707, []),
  (8713, [(8835,3,2,9719,127), (15903,2,6,8111,0)]),
  (8717, [(950,4,1,419,647), (4275,4,3,5519,5011), (4712,5,1,607,1847), (5301,2,5,131,139), (6365,7,1,4751,4759), (10085,1,2,419,127), (12927,1,4,5323,607), (13222,1,1,131,151), (13984,0,0,0,0)]),
  (8719, [(6417,1,2,191,71), (13041,2,5,79,3391)]),
  (8731, [(17043,4,2,103,659)]),
  (8737, [(8740,4,1,271,383), (17480,2,1,271,127)]),
  (8741, [(5890,1,1,263,107)]),
  (8747, [(1178,5,1,1979,79), (10649,4,4,163,523)]),
  (8753, [(7182,1,7,4691,131)]),
  (8761, [(13547,1,1,271,191)]),
  (8773, [(285,1,5,659,67), (1357,6,3,103,83), (3401,2,3,83,743), (3552,2,8,211,823), (3933,1,6,8539,587), (5681,1,5,331,3559), (6808,4,2,263,83), (7429,2,1,379,199), (9177,9,3,67,131), (10810,4,1,79,103), (11362,3,3,3583,1607), (12255,3,4,67,167), (12673,1,1,2311,3803), (13452,1,2,71,1259), (14577,2,4,103,67), (16767,3,4,71,83), (17871,1,4,67,191), (18250,5,3,3943,151), (18603,2,2,271,211), (19320,1,5,271,0), (19665,2,2,263,2819)]),
  (8777, [(13547,3,1,4903,503), (19481,6,4,3343,751)]),
  (8779, []),
  (8783, [(2622,1,3,239,1451), (3059,9,1,271,499), (8277,9,3,751,1223), (17670,1,3,4591,211)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1184_ok : Checked (Cleared 34 20386 621618713 checks part1184) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1200 : List Entry := [
  (8797, [(8280,1,9,107,859), (10447,2,5,139,163), (11904,5,4,71,103), (13423,9,5,719,67)]),
  (8803, [(8303,4,2,827,67), (13547,3,1,79,379)]),
  (8807, [(8056,5,6,3467,83), (13547,2,2,67,2351)]),
  (8809, [(1178,4,2,1979,79), (1767,1,3,1327,271), (11799,0,0,0,0), (12958,1,2,5107,367), (15523,7,2,67,271), (19304,5,2,811,1039)]),
  (8819, [(744,2,1,619,271), (13547,3,3,383,107), (17480,6,3,463,4967)]),
  (8821, []),
  (8831, [(13547,4,2,5227,43), (17081,3,2,71,151)]),
  (8837, []),
  (8839, [(4123,1,3,463,151), (10488,1,2,211,151), (13547,3,3,131,2719)]),
  (8849, []),
  (8861, [(4123,1,1,103,1279), (5734,5,1,487,71), (6992,1,5,211,3527), (7657,1,8,1051,71)]),
  (8863, [(17917,5,1,379,1123)]),
  (8867, [(3105,4,2,127,131), (20026,1,5,251,0)]),
  (8873, [(2852,1,1,1439,367), (2925,7,4,139,163), (16606,0,0,0,0)]),
  (8881, []),
  (8887, [(5643,6,2,691,3083), (10013,2,1,9091,71)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1200_ok : Checked (Cleared 34 20386 621618713 checks part1200) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1216 : List Entry := [
  (8893, [(9890,2,1,167,739), (13547,2,7,743,0), (16492,5,2,487,71)]),
  (8909, [(11086,2,1,467,79), (13547,5,1,4919,6907)]),
  (8923, []),
  (8929, [(20026,4,1,2699,127)]),
  (8933, [(10792,5,5,67,1307)]),
  (8941, [(5332,1,2,991,239), (6992,4,7,43,71), (13984,2,4,43,1031)]),
  (8951, [(1577,1,2,107,227), (7843,10,7,71,83)]),
  (8963, []),
  (8969, [(16169,1,3,59,67)]),
  (8971, [(13547,4,1,491,71), (18354,7,5,607,0)]),
  (8977, [(6479,9,1,83,1907), (9424,1,2,83,283), (11191,1,1,1427,167), (14185,3,2,23,523), (18848,2,1,43,283)]),
  (8999, [(13547,1,6,239,127)]),
  (9001, [(2356,2,3,6203,647), (19665,2,1,103,67)]),
  (9007, []),
  (9011, [(13547,1,5,83,167), (20057,1,1,71,151)]),
  (9013, [(13547,4,1,10067,67), (17841,6,1,43,487)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1216_ok : Checked (Cleared 34 20386 621618713 checks part1216) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1232 : List Entry := [
  (9017, []),
  (9029, [(13984,1,1,131,79)]),
  (9041, []),
  (9043, [(3135,1,1,227,743), (4123,1,3,367,79), (13832,6,1,151,1823)]),
  (9049, [(3128,1,1,307,1667)]),
  (9059, [(2565,5,1,223,127), (6118,3,2,311,2039), (13547,1,7,199,0)]),
  (9067, [(3956,2,6,2111,487), (13547,1,3,647,2111), (19437,8,5,211,0)]),
  (9073, [(10716,4,5,439,23), (13547,6,4,659,79), (15903,1,6,23,0), (17179,4,1,71,331)]),
  (9091, [(10602,1,9,367,0), (15596,4,1,643,311)]),
  (9101, [(1364,3,2,131,79), (1978,1,6,2963,211), (7130,2,3,151,463), (7285,1,5,811,67), (12075,2,6,107,751), (16399,8,5,11059,983), (19964,2,4,139,127), (20125,3,5,491,0)]),
  (9103, []),
  (9109, [(7068,7,1,227,7351)]),
  (9127, [(7175,2,1,127,163)]),
  (9133, []),
  (9137, [(12811,2,8,8747,0), (13547,1,5,563,383), (16330,1,2,179,103)]),
  (9151, [(12768,5,6,67,331)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1232_ok : Checked (Cleared 34 20386 621618713 checks part1232) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1248 : List Entry := [
  (9157, []),
  (9161, [(4991,2,5,431,1871)]),
  (9173, [(7429,3,7,163,103), (13547,1,7,223,0), (14858,11,7,107,0), (17716,2,6,2423,0)]),
  (9181, [(9424,2,3,199,43)]),
  (9187, []),
  (9199, [(17081,1,3,3323,79), (18848,1,1,71,1063)]),
  (9203, [(4636,11,2,547,1171), (6578,2,1,223,227), (11780,11,1,179,43), (13547,1,5,43,2707)]),
  (9209, [(4278,1,2,163,107), (7657,3,4,331,131), (13547,2,4,67,71)]),
  (9221, [(13072,2,5,347,103), (16492,3,1,419,23)]),
  (9227, [(17043,2,3,79,71)]),
  (9239, [(1178,3,7,127,71), (1577,1,5,43,139), (13547,3,2,131,47)]),
  (9241, [(6417,4,1,3251,83), (11891,2,3,67,503), (14725,9,3,47,163)]),
  (9253, [(4140,5,3,71,1223), (7967,3,4,223,103), (17112,2,2,2927,151)]),
  (9257, [(8835,6,3,6263,439), (14744,4,4,1259,199), (19437,2,5,151,0)]),
  (9277, []),
  (9281, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1248_ok : Checked (Cleared 34 20386 621618713 checks part1248) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1264 : List Entry := [
  (9283, []),
  (9293, []),
  (9301, [(9177,3,2,1303,199)]),
  (9311, []),
  (9313, []),
  (9319, []),
  (9323, [(6555,6,5,1307,67), (10013,8,1,179,199), (13547,4,1,4211,1579), (17784,2,6,991,0)]),
  (9329, [(6417,1,6,739,359), (6785,3,4,631,683), (14973,2,3,367,83), (18404,1,3,439,5743), (18676,13,1,67,71)]),
  (9337, []),
  (9341, []),
  (9343, [(12121,3,1,71,359), (13547,1,2,83,227)]),
  (9349, [(4104,4,2,127,1583), (13547,1,7,439,0)]),
  (9353, [(3358,1,1,811,2207), (4836,1,12,79,5039), (5301,2,5,347,139), (8246,9,1,59,419), (10051,4,1,743,283), (12369,6,1,59,1031), (13547,1,7,587,0), (15190,1,2,19,227)]),
  (9371, [(8579,1,6,107,163), (13547,5,2,179,83)]),
  (9377, [(6532,7,3,3967,127)]),
  (9391, [(7866,1,3,251,127)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1264_ok : Checked (Cleared 34 20386 621618713 checks part1264) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1280 : List Entry := [
  (9397, []),
  (9403, [(6716,4,4,47,631), (18791,2,3,8243,47)]),
  (9413, [(646,1,2,2659,107), (3496,11,2,431,1187), (4807,1,3,83,1583), (19228,2,5,431,0)]),
  (9419, [(13547,3,6,863,67)]),
  (9421, [(989,2,1,787,503), (12388,2,2,47,103), (13547,2,4,251,107)]),
  (9431, [(16169,1,1,131,463)]),
  (9433, [(5704,2,12,167,3739), (11799,2,1,67,223)]),
  (9437, [(805,3,5,47,103)]),
  (9439, [(7353,6,5,811,167), (8303,1,1,67,563), (16606,2,2,71,79)]),
  (9461, [(6213,3,1,139,3911)]),
  (9463, [(13702,4,2,7727,131)]),
  (9467, [(9430,1,6,179,79), (10602,11,1,11003,79)]),
  (9473, [(529,3,2,211,479), (2914,5,1,1223,227)]),
  (9479, [(806,2,1,131,59), (4123,1,11,103,199), (19314,2,5,103,151)]),
  (9481, [(12874,7,3,2927,139)]),
  (9491, [(13547,1,8,227,0), (14070,1,3,827,719)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1280_ok : Checked (Cleared 34 20386 621618713 checks part1280) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1296 : List Entry := [
  (9497, [(11780,4,9,127,0), (15686,1,2,71,1187)]),
  (9511, [(3470,1,9,71,523), (10621,3,5,739,163)]),
  (9517, [(437,5,3,1619,1031), (2622,1,1,547,5431), (3059,4,3,619,523), (3266,1,1,4663,211), (6384,2,1,383,719), (6973,1,7,1231,103), (8740,6,11,263,83), (9618,3,5,383,103), (9632,14,6,419,19), (9936,4,2,179,191), (10051,3,1,947,1039), (11799,2,2,103,83), (12213,5,2,107,139), (14927,2,7,83,0), (15732,2,7,227,0), (15755,1,2,79,503), (16245,4,2,251,463), (16307,6,2,311,67), (17347,4,1,9479,1759), (18239,1,4,67,227), (18354,1,1,151,2143), (19609,2,5,79,0), (20102,6,1,163,71)]),
  (9521, [(2660,2,5,83,167), (3282,2,5,1511,19), (18791,4,2,571,823)]),
  (9533, [(10354,2,1,1327,2243), (15295,1,1,719,251)]),
  (9539, [(8835,5,2,631,6311), (11780,1,2,127,151), (19257,4,6,103,0)]),
  (9547, [(6992,3,3,47,3727)]),
  (9551, [(1311,8,2,71,7823), (2185,1,1,6563,67)]),
  (9557, [(2527,0,0,0,0), (2881,2,1,439,2887), (2990,1,1,83,683), (13133,5,1,647,7411), (14973,1,1,199,223)]),
  (9587, []),
  (9589, [(2599,3,5,727,139), (2852,3,1,2371,443), (11362,1,1,6947,107), (12369,6,1,59,1847), (14421,5,1,587,103), (20026,4,3,79,5003)]),
  (9601, [(19228,5,2,1223,47)]),
  (9613, [(8246,2,13,47,0), (12369,6,1,211,883)]),
  (9617, [(3772,3,6,1811,1283), (7037,2,4,947,83), (8740,2,3,271,383), (13547,4,2,83,523), (17480,1,2,271,127)]),
  (9619, []),
  (9623, [(15067,1,2,67,151)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1296_ok : Checked (Cleared 34 20386 621618713 checks part1296) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1312 : List Entry := [
  (9629, [(9101,1,4,151,131), (13547,3,8,1867,0)]),
  (9631, []),
  (9637, [(3534,2,1,1279,367), (4028,3,3,4159,227), (6313,1,6,71,83), (8835,2,7,103,4507), (10199,3,7,83,263), (14231,1,3,4007,647), (14260,0,0,0,0), (16834,2,6,83,0), (18259,2,3,347,2083)]),
  (9641, [(874,6,3,79,1123), (1311,4,1,79,223), (1748,3,4,79,5051), (2622,2,1,79,1123), (3059,2,1,199,1759), (4807,7,3,191,991), (5037,3,3,71,1579), (5244,1,12,79,251), (5662,2,5,659,571), (9291,1,2,1567,179), (10450,1,5,227,47), (11731,3,1,227,103), (13323,5,4,139,167), (13547,0,0,0,0), (13889,1,2,2551,79), (13984,2,8,1063,0), (14835,3,5,71,3559), (14858,1,5,3767,347), (16492,0,0,0,0), (18354,5,1,1259,163), (18791,2,4,2027,479), (19665,1,2,263,563), (19703,3,4,139,79)]),
  (9643, []),
  (9649, [(10051,1,1,191,79), (10982,1,2,283,127)]),
  (9661, []),
  (9677, [(1311,6,4,71,7823), (3059,8,1,67,283), (9177,6,5,223,79)]),
  (9679, [(589,7,2,103,3923)]),
  (9689, []),
  (9697, [(9685,4,1,419,107), (18677,1,5,199,1871)]),
  (9719, []),
  (9721, []),
  (9733, [(217,1,1,8923,347), (4278,1,1,47,251)]),
  (9739, [(12502,4,2,103,43), (13547,2,8,151,0)]),
  (9743, [(13547,2,2,1091,71)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1312_ok : Checked (Cleared 34 20386 621618713 checks part1312) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1328 : List Entry := [
  (9749, [(437,4,3,67,31), (15903,3,7,103,0)]),
  (9761, [(2185,1,3,263,131), (4370,12,2,83,827), (11362,1,2,191,79)]),
  (9767, []),
  (9769, [(5267,1,1,19,347), (12255,3,6,83,67), (14421,8,2,43,383), (16340,1,1,227,1223), (19608,7,2,211,2963)]),
  (9781, [(16492,1,7,643,0)]),
  (9787, [(8556,5,5,211,563), (19437,1,6,8243,0)]),
  (9791, [(10279,1,3,239,43), (13547,6,3,571,43)]),
  (9803, [(10488,13,1,211,83)]),
  (9811, [(3059,2,2,43,127), (11799,12,3,67,467)]),
  (9817, [(13547,2,1,211,67), (20026,12,2,379,3467)]),
  (9829, [(17043,2,7,103,0)]),
  (9833, [(2014,1,5,127,67)]),
  (9839, [(8740,9,2,179,2423), (13547,6,3,3779,263)]),
  (9851, [(936,2,2,1051,79), (7467,11,5,127,43), (8763,1,4,523,79), (13547,2,2,163,1231)]),
  (9853, [(5244,6,1,31,67), (9424,2,2,347,43)]),
  (9857, [(6251,1,1,1283,227)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1328_ok : Checked (Cleared 34 20386 621618713 checks part1328) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1344 : List Entry := [
  (9859, [(18791,4,3,3187,1259)]),
  (9869, [(10830,1,3,199,2659)]),
  (9871, [(14497,1,1,67,4091)]),
  (9883, []),
  (9887, []),
  (9901, [(4712,1,7,8527,1319), (6425,2,8,167,1931), (11020,1,1,307,107), (12958,5,1,631,67)]),
  (9907, []),
  (9913, [(2356,1,2,599,3271), (3534,5,1,367,103), (4123,5,4,191,1783), (5890,3,6,367,83), (7657,2,1,1279,907), (7733,1,1,863,179), (8878,0,0,0,0), (9393,1,3,523,6659), (9424,1,7,71,571), (10526,1,5,967,71), (10580,0,0,0,0), (11191,1,3,239,7639), (12502,4,1,839,499), (14136,2,1,271,167), (15523,6,1,107,2099), (19665,0,0,0,0)]),
  (9917, [(3128,1,6,127,79), (4278,2,1,283,1523), (16606,4,4,71,911)]),
  (9923, []),
  (9929, [(3534,1,3,47,911), (17670,2,2,103,67)]),
  (9931, [(4370,12,2,3491,883), (8246,1,1,587,71)]),
  (9937, [(1426,4,5,439,911), (1922,6,4,311,107), (4278,4,8,347,107), (4945,1,5,163,67), (9591,5,3,4391,127), (9783,1,1,599,131), (19251,5,3,3847,1187)]),
  (9941, [(16895,3,3,283,199)]),
  (9949, [(12958,4,3,107,311)]),
  (9967, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1344_ok : Checked (Cleared 34 20386 621618713 checks part1344) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1360 : List Entry := [
  (9973, [(12958,6,2,2999,151), (13547,2,2,103,179), (14880,1,1,59,271), (17480,1,2,5087,47), (17670,4,4,131,47)]),
  (10007, [(14725,3,1,67,179)]),
  (10009, [(16008,4,2,131,67)]),
  (10033, []),
  (10037, []),
  (10039, [(10602,5,4,167,439), (12806,3,3,3527,283), (15916,1,3,383,67)]),
  (10051, [
   [(651,6,2,271,1171), (806,2,7,103,967), (1098,1,1,71,7703), (1333,3,4,743,4339), (1829,6,10,163,127), (2108,4,1,1163,4451), (3379,8,2,743,331), (3601,5,3,3671,107), (3607,6,2,6131,191), (4681,4,3,223,6691), (4712,0,0,0,0), (4836,1,4,947,163), (5320,0,0,0,0), (5400,3,3,947,419), (6009,5,3,163,523), (6169,2,2,4751,439), (6293,2,1,379,167), (6422,0,0,0,0), (7139,1,4,2551,131), (7161,10,2,163,1439), (7242,1,2,79,647), (7316,2,3,9623,83), (7502,5,10,271,103), (7550,4,11,1663,4159), (7626,1,2,139,67)],
   [(8002,9,2,1439,127), (8370,1,5,2543,431), (8618,3,4,1039,1063), (8959,1,4,3911,4447), (9548,2,1,4007,2671), (9827,1,2,131,1811), (9853,3,1,479,227), (10434,2,6,3299,191), (10640,0,0,0,0), (10664,14,4,1367,2999), (10937,3,1,311,1399), (11160,3,1,139,103), (11284,2,4,79,587), (11625,2,4,71,271), (11997,7,1,2267,239), (12648,2,5,211,167), (12741,8,9,163,0), (12803,3,3,263,107), (12958,0,0,0,0), (13330,5,6,79,163), (13900,1,4,3259,971), (14105,3,1,131,419), (14258,2,7,83,67), (14652,1,2,811,1283), (14694,1,3,2111,139)],
   [(14964,4,2,79,331), (15035,10,1,467,4943), (15139,5,1,1619,359), (15221,1,2,79,151), (15307,2,8,167,0), (15376,1,4,347,691), (15694,0,0,0,0), (15727,1,2,239,107), (16984,4,1,2099,1151), (17206,2,3,227,163), (17390,2,1,223,859), (17701,2,5,5531,271), (18135,3,1,79,179), (18290,1,1,251,127), (18983,4,1,71,8147), (19065,3,1,251,79), (19289,14,1,71,3907), (19769,1,5,199,151), (20135,1,5,1423,751), (20273,0,0,0,0)]].flatten),
  (10061, []),
  (10067, [(17974,10,3,1979,79)]),
  (10069, [(14421,3,3,10271,311)]),
  (10079, []),
  (10091, [(651,1,1,647,6203), (17081,3,2,83,1087), (17918,3,4,751,331)]),
  (10093, [(7154,1,1,163,83), (18900,15,2,271,167)]),
  (10097, [(589,7,1,103,263), (1178,7,1,211,739), (3388,4,2,191,1151), (4123,1,2,103,503), (4712,3,3,127,991), (5377,1,1,311,3583), (6384,2,2,71,167), (7657,1,3,67,659), (7998,1,7,331,839), (11039,3,1,67,1663), (12369,3,3,151,811), (13547,0,0,0,0), (17195,1,1,311,163), (17860,4,4,487,311), (19057,1,2,239,4519)]),
  (10099, [(13547,4,3,127,47)]),
  (10103, [(11040,1,4,107,103), (11191,1,3,10139,59)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1360_ok : Checked (Cleared 34 20386 621618713 checks part1360) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1376 : List Entry := [
  (10111, []),
  (10117, [(18259,1,3,751,787)]),
  (10133, [(6417,1,4,179,271), (8091,1,1,19,2503), (10925,1,5,239,67), (13547,4,2,59,691)]),
  (10139, [(4332,1,3,347,43), (7567,6,4,631,383)]),
  (10141, [(4655,1,2,131,79), (9734,2,4,223,271)]),
  (10151, [(6036,1,3,67,3863), (12765,3,1,4271,151)]),
  (10159, [(14117,2,8,2539,0)]),
  (10163, [(5738,1,1,163,271), (11191,1,1,239,67)]),
  (10169, [(2356,2,10,5843,23), (8987,7,2,1511,1103), (13547,6,1,107,631), (15314,1,2,163,647)]),
  (10177, []),
  (10181, [(13547,1,1,151,991)]),
  (10189, [(589,1,2,571,191), (1926,4,2,487,71), (3363,5,2,311,127), (5735,1,3,139,239), (6479,3,1,3023,71), (7657,3,10,139,439), (8265,1,4,491,1283), (9614,0,0,0,0), (12749,13,4,1163,71), (14632,1,2,83,179), (18290,1,6,163,227), (18848,1,2,3371,79), (20026,1,6,1523,0)]),
  (10193, [(10540,2,11,79,0), (15134,2,2,163,127), (16169,2,1,71,179)]),
  (10211, [(7429,3,8,47,5479)]),
  (10223, [(2945,13,1,347,1319), (13547,1,1,179,47), (14725,9,3,2687,491)]),
  (10243, [(1302,11,1,751,179)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1376_ok : Checked (Cleared 34 20386 621618713 checks part1376) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1392 : List Entry := [
  (10247, [(7130,1,2,659,199), (13547,2,2,463,1723)]),
  (10253, [(8625,7,2,1667,863), (14288,1,8,79,0)]),
  (10259, [(12328,5,10,163,0)]),
  (10261, [(437,4,5,191,83), (513,3,2,8923,167), (779,1,2,179,107), (874,2,3,191,179), (897,1,1,199,6359), (1712,4,4,227,467), (3982,1,1,151,191), (6042,2,1,571,67), (6156,4,5,83,139), (7258,2,5,379,739), (10051,1,3,199,227), (10830,1,6,1123,1051), (11799,1,3,1231,283), (13110,1,9,587,0), (14347,1,4,523,71), (16093,1,3,643,211), (17252,2,4,283,23), (18791,3,3,139,79)]),
  (10267, [(5828,3,1,2239,367), (17174,2,1,1811,2939), (20102,4,6,3023,0)]),
  (10271, [(13547,10,4,439,3847)]),
  (10273, [(4902,4,2,83,863), (5960,3,1,107,167), (10602,5,2,7603,1979)]),
  (10277, [(874,4,19,331,67), (7429,2,1,8599,107), (10199,1,1,563,379), (12844,3,7,1663,967), (13547,4,4,2683,107), (19437,3,2,1823,23), (19964,1,2,167,199), (19966,1,2,79,19)]),
  (10289, []),
  (10301, [(10879,4,4,239,4999)]),
  (10303, [(5890,10,9,619,2399), (15641,3,4,811,191)]),
  (10313, [(14319,1,9,283,0)]),
  (10321, [(13547,4,3,571,103), (15686,1,3,83,19)]),
  (10331, [(1311,3,1,1487,3407), (7843,4,6,439,43), (10051,6,3,271,487)]),
  (10333, [(5631,1,4,7951,151)]),
  (10337, [(3496,2,14,107,599)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1392_ok : Checked (Cleared 34 20386 621618713 checks part1392) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1408 : List Entry := [
  (10343, [(13547,1,1,647,79)]),
  (10349, [(12834,3,5,163,67), (13971,2,4,179,103)]),
  (10357, []),
  (10369, []),
  (10391, [(9899,1,1,83,563)]),
  (10393, [(899,2,1,283,167), (2139,1,2,67,3347), (2852,4,2,2731,163), (12803,5,4,787,251), (13547,0,0,0,0)]),
  (10399, []),
  (10427, []),
  (10429, [(1426,7,1,5623,1019)]),
  (10433, [(5681,1,7,6907,103)]),
  (10453, [(13547,3,2,1031,71)]),
  (10457, [(539,1,1,3203,67), (5727,2,6,67,227), (6532,3,1,19,131), (7068,1,3,23,131), (14136,1,2,47,347)]),
  (10459, []),
  (10463, [(10013,3,3,67,179)]),
  (10477, []),
  (10481, [(1767,4,2,151,67), (2356,3,1,151,307), (4712,2,5,71,631), (14136,4,3,1171,79), (17825,3,1,251,4603)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1408_ok : Checked (Cleared 34 20386 621618713 checks part1408) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1424 : List Entry := [
  (10487, [(10695,1,3,103,863)]),
  (10499, []),
  (10501, []),
  (10513, [(12369,1,2,491,103)]),
  (10529, [(13547,1,2,523,1699)]),
  (10531, [(4278,2,3,79,251), (13547,3,3,67,107), (17021,1,7,83,127)]),
  (10541, [(3956,2,2,2003,3691), (8246,4,5,47,1487), (11868,7,7,199,163), (13547,1,6,179,59), (15314,3,5,479,691), (16169,1,1,151,263), (19251,3,3,47,1511)]),
  (10559, [(13547,2,1,2347,263), (20081,4,4,79,67)]),
  (10561, [(10051,3,1,83,71), (13129,2,2,5507,443)]),
  (10567, [(18848,1,2,67,3347)]),
  (10589, [(11419,15,1,103,647)]),
  (10597, []),
  (10601, [(13547,4,4,179,911)]),
  (10607, [(7613,1,3,107,4091), (8556,1,3,227,619)]),
  (10609, [(13547,6,4,1319,839), (15314,4,2,271,6199), (15824,7,7,2027,647)]),
  (10613, [(7130,1,1,463,263)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1424_ok : Checked (Cleared 34 20386 621618713 checks part1424) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1440 : List Entry := [
  (10627, [(1426,1,2,631,43), (2356,3,1,71,239), (15221,1,9,127,0)]),
  (10631, []),
  (10639, [(13547,12,4,547,487)]),
  (10649, [(2679,1,3,379,191), (3242,2,1,251,1019), (3572,1,8,10163,7331), (5358,3,3,79,127), (5890,1,1,467,7867), (7410,2,2,4159,1223), (13129,1,1,167,1327), (13338,5,2,5471,523), (14288,10,2,8831,7331), (18404,1,5,1439,127), (18848,6,3,5867,719)]),
  (10651, [(14725,2,2,383,1483)]),
  (10657, [(14421,9,3,163,79)]),
  (10663, [(1767,1,1,3923,239), (16489,5,3,103,79)]),
  (10667, []),
  (10669, [(13547,1,2,2531,443), (14576,1,1,367,127)]),
  (10687, [(4712,1,4,2879,1723), (5681,4,1,107,79), (9614,3,1,79,367), (13547,2,10,163,0)]),
  (10691, [(11868,2,1,4663,691)]),
  (10697, [(3410,3,2,139,331), (5152,1,2,83,271), (9982,6,1,443,379), (10373,4,3,227,83), (13547,0,0,0,0), (13640,2,1,199,71), (14869,1,4,2351,2203), (17595,5,6,199,83)]),
  (10709, [(1178,2,2,47,4111), (10948,4,2,2591,47)]),
  (10711, []),
  (10721, [(1311,1,6,967,10151), (7866,2,1,491,10151), (15732,1,1,491,103), (17898,1,3,163,499)]),
  (10723, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1440_ok : Checked (Cleared 34 20386 621618713 checks part1440) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1456 : List Entry := [
  (10729, [(11191,3,1,491,23), (12958,5,2,67,5107), (13965,4,3,211,107)]),
  (10733, [(17461,1,2,211,167), (19654,8,2,199,191)]),
  (10739, [(3565,1,2,907,107), (5244,3,3,223,263), (18354,5,2,4007,419)]),
  (10741, [(2945,3,4,311,719), (9576,1,2,1987,947), (9827,1,4,10487,71), (10469,3,5,163,1051), (12369,3,3,151,71), (13547,0,0,0,0), (15314,2,9,239,0), (19817,2,4,331,1151)]),
  (10753, [(4294,1,3,67,43)]),
  (10757, [(2185,5,1,463,67), (3105,1,2,991,911), (4934,3,5,167,43), (6555,3,4,211,139), (9177,5,1,467,71), (10468,1,2,1039,131), (11362,2,8,1151,251), (13202,3,2,163,599), (14145,2,4,311,79), (16169,1,6,83,151), (16606,6,1,3631,79)]),
  (10771, [(6992,1,6,83,283), (17066,2,3,631,103)]),
  (10781, []),
  (10789, [(7719,1,1,283,127), (13547,3,1,79,503)]),
  (10793, [(1767,1,5,127,1163), (2356,1,7,163,139), (10292,5,3,199,103), (13547,12,1,6203,2267)]),
  (10799, [(4123,2,1,2383,1063), (12673,1,1,571,59)]),
  (10831, []),
  (10837, []),
  (10847, [(11210,1,2,1367,167)]),
  (10849, [(2369,10,2,587,3659), (4139,5,1,599,2843), (6118,0,0,0,0), (11753,10,6,8087,199), (15985,1,1,151,1531), (18538,1,1,2659,1999), (19251,9,2,67,139)]),
  (10853, [(13547,1,2,227,347)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1456_ok : Checked (Cleared 34 20386 621618713 checks part1456) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1472 : List Entry := [
  (10859, [(9196,1,3,367,1907), (9614,5,3,2099,71)]),
  (10861, []),
  (10867, [(13547,1,7,811,2203)]),
  (10873, [(20292,3,3,10859,71)]),
  (10883, []),
  (10889, [(13490,1,6,379,499)]),
  (10891, [(1334,2,1,79,239), (15523,2,1,139,131)]),
  (10903, [(12673,1,4,107,1447)]),
  (10909, [(15531,9,2,131,2663)]),
  (10921, [(6118,2,2,223,191), (13041,11,2,5347,19)]),
  (10937, []),
  (10939, [(3864,4,3,19,347), (13547,1,3,179,103)]),
  (10949, [(4991,3,3,107,571)]),
  (10957, [(10695,7,3,5987,2447)]),
  (10973, [(5428,1,12,2683,83), (18766,1,1,263,907)]),
  (10979, [(2945,1,5,71,1103)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1472_ok : Checked (Cleared 34 20386 621618713 checks part1472) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1488 : List Entry := [
  (10981, [(7130,1,5,163,71)]),
  (10987, [(3565,5,14,523,83), (8835,1,10,71,2551), (11799,5,7,443,79), (11868,8,5,1031,863)]),
  (10993, [(18791,1,2,223,1531)]),
  (11003, []),
  (11017, [(5991,1,1,5879,127), (6042,2,1,131,151), (11818,9,4,83,8291), (12122,3,10,1999,311), (12369,7,3,827,691), (12896,1,4,1039,127), (14340,1,1,71,331), (15314,4,1,103,191), (15903,1,6,9787,227)]),
  (11021, [(2755,6,1,11503,8923), (9120,1,8,163,71)]),
  (11027, []),
  (11047, []),
  (11057, [(13547,1,6,2467,223)]),
  (11059, [(2432,2,1,131,911), (4743,1,6,4567,47), (13547,3,4,2087,1399), (16340,3,2,263,1303)]),
  (11069, [(3268,2,2,103,131), (18791,1,3,151,79)]),
  (11071, [(6417,2,1,3511,79), (8683,1,1,1423,2063), (13547,2,1,439,163), (16399,3,2,2711,683)]),
  (11083, [(13136,6,4,7963,1231)]),
  (11087, [(4959,1,8,643,631)]),
  (11093, [(92,7,2,499,67), (8180,9,11,83,19)]),
  (11113, [(11780,2,4,199,139), (13547,1,6,571,6263)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1488_ok : Checked (Cleared 34 20386 621618713 checks part1488) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1504 : List Entry := [
  (11117, []),
  (11119, [(1426,1,2,107,7559), (15295,7,4,71,7079), (19251,1,3,5231,367)]),
  (11129, [(3464,2,1,331,227), (3686,9,2,467,107), (3772,5,6,739,1811), (4294,3,3,71,379), (5221,5,7,431,19), (5244,4,2,71,127), (6164,7,4,83,811), (8303,2,1,2999,499), (8740,6,1,223,67), (9177,3,3,2267,191), (11799,2,1,3559,571), (13984,4,3,191,347), (14345,2,3,199,5939), (14725,0,0,0,0), (14858,5,1,1327,103), (15295,1,4,6079,1999), (15732,5,1,263,563), (16226,3,3,191,383), (16606,1,2,2999,83), (18696,1,3,263,379), (18745,2,1,67,191)]),
  (11131, []),
  (11149, [(651,1,4,19,67), (13547,6,2,79,179), (15219,7,2,6359,23)]),
  (11153, [(1333,8,1,1499,199), (6417,2,5,2287,491), (7990,1,3,7591,67), (8196,7,7,199,467), (14725,0,0,0,0), (19251,1,3,6703,107)]),
  (11159, [(3496,1,9,59,67), (4123,2,1,1283,719), (14421,1,4,79,43), (17670,2,2,2203,131)]),
  (11161, []),
  (11171, [(6479,3,2,3299,311), (12958,4,1,139,311), (13547,1,5,463,43)]),
  (11173, [(2185,3,4,163,131), (10013,6,2,127,43), (17825,2,3,107,439)]),
  (11177, [(13547,3,4,67,907)]),
  (11189, [(9177,1,1,1583,1511), (16006,3,1,523,43), (17081,2,1,71,47)]),
  (11191, [
   [(418,0,0,0,0), (708,3,1,4423,67), (713,0,0,0,0), (885,1,4,3559,163), (1119,1,1,5923,307), (1311,0,0,0,0), (1702,4,6,2267,2731), (1709,5,1,139,107), (1953,0,0,0,0), (2691,1,5,83,227), (2944,2,1,107,503), (3011,7,8,1783,71), (3128,3,7,1747,139), (3197,2,4,67,6607), (3243,2,4,199,863), (3496,0,0,0,0), (3657,2,2,907,1879), (3933,0,0,0,0), (4784,3,5,1051,5651), (4853,1,3,67,859), (4883,0,0,0,0), (4945,8,1,79,83), (5073,0,0,0,0), (5106,4,2,211,2731), (5290,2,5,1459,467)],
   [(5681,0,0,0,0), (5773,1,5,467,2687), (5957,3,3,227,131), (6555,0,0,0,0), (7015,1,3,3659,8627), (7153,5,1,71,2351), (7199,2,1,2843,179), (7567,6,1,131,1579), (7579,1,1,367,139), (7752,0,0,0,0), (7935,1,4,67,3023), (8113,0,0,0,0), (9062,1,1,619,1291), (9115,1,5,131,1399), (9177,0,0,0,0), (9729,3,6,443,223), (9867,2,6,311,1367), (10234,3,1,383,4007), (10488,0,0,0,0), (10856,3,2,103,263), (10925,0,0,0,0), (10930,6,1,127,151), (11109,2,2,1303,79), (11224,1,2,127,163), (11431,1,7,359,3767)],
   [(11845,2,1,83,131), (11891,1,2,787,1087), (11917,1,1,167,83), (12857,4,2,131,1571), (12975,1,1,3719,79), (13087,5,3,2239,479), (13110,0,0,0,0), (13271,1,4,107,419), (13398,1,1,83,1399), (13547,0,0,0,0), (13938,1,2,2239,331), (14007,1,2,827,751), (14110,1,2,71,131), (14466,1,2,227,83), (14562,10,2,67,139), (14605,7,5,9679,1627), (14674,1,3,271,79), (14687,0,0,0,0), (15105,0,0,0,0), (15178,2,2,227,2903), (15180,5,1,79,67), (15295,0,0,0,0), (15463,2,1,107,2671), (15801,3,1,1019,3947), (15847,2,3,1231,67)],
   [(15916,2,6,5227,503), (16236,5,1,151,2719), (16583,3,4,1103,4007), (17158,4,1,79,491), (17335,1,4,2543,503), (17518,0,0,0,0), (17636,1,1,1283,79), (17736,1,1,103,251), (17813,1,1,163,1019), (17963,1,3,83,271), (18078,3,1,83,439), (18515,1,1,151,283), (18694,3,1,2791,683), (18791,0,0,0,0), (18983,2,1,71,607), (19228,0,0,0,0), (19394,2,1,1447,139), (19665,0,0,0,0), (19872,1,2,83,491), (20010,2,2,743,167), (20125,5,2,223,1511)]].flatten),
  (11197, []),
  (11201, [(779,1,2,79,131), (7144,2,5,79,4283), (8246,1,2,587,131), (9976,1,10,103,71), (13889,3,2,8263,643), (16511,8,7,179,107)]),
  (11213, [(3565,3,1,271,359), (6156,3,5,103,743)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1504_ok : Checked (Cleared 34 20386 621618713 checks part1504) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1520 : List Entry := [
  (11233, [(6346,4,1,587,443), (12857,3,1,4967,4283), (13547,6,3,307,223)]),
  (11239, []),
  (11243, [(6555,5,1,8719,2267), (13547,1,1,7151,71)]),
  (11251, [(13547,7,9,811,331)]),
  (11257, []),
  (11261, [(6555,1,2,811,2879), (7429,8,1,331,1223)]),
  (11269, [(1817,4,6,71,263), (7657,1,1,167,2027), (18538,1,1,127,19)]),
  (11273, []),
  (11279, []),
  (11287, [(4991,1,2,983,263), (16376,3,9,43,0)]),
  (11293, [(1178,3,10,71,439), (1978,0,0,0,0), (2542,4,2,227,691), (2843,5,5,2287,907), (4636,1,12,547,1171), (6479,2,1,1583,103), (6783,8,13,383,139), (7657,6,1,83,619), (14136,3,7,179,211), (16302,1,6,223,5471), (20026,3,4,419,71)]),
  (11299, [(9424,2,4,1871,79), (13547,1,2,607,967)]),
  (11309, [(5320,3,2,67,127), (13547,1,3,131,103)]),
  (11311, [(5814,6,1,167,3547), (10013,6,3,1931,907), (14559,6,5,7591,139)]),
  (11317, [(2116,2,2,83,8287), (13547,3,4,331,1231)]),
  (11321, [(1012,3,1,2239,83), (3036,1,5,2239,67), (8556,1,6,79,739)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1520_ok : Checked (Cleared 34 20386 621618713 checks part1520) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1536 : List Entry := [
  (11329, [(2185,1,8,139,127)]),
  (11351, [(3260,5,2,547,359)]),
  (11353, []),
  (11369, []),
  (11377, [(7,1,1,179,107), (1216,4,1,919,127), (2109,4,4,127,1231), (3040,3,11,167,79), (4370,1,5,4951,8707), (5474,3,1,239,79), (6080,2,6,83,2267), (7011,8,12,263,191), (7928,1,3,127,1303), (7942,1,2,67,211), (8740,2,6,191,179), (9633,4,5,23,5399), (11362,2,1,523,4231), (12236,1,3,331,107), (13091,1,1,79,167), (13110,1,3,479,3631), (13167,1,1,547,859), (14022,4,6,263,191), (16663,5,1,131,1447), (17480,1,3,191,179), (17687,10,1,271,971), (17993,2,2,179,743), (18886,4,5,191,251), (19399,1,2,67,547)]),
  (11381, [(7773,1,1,67,1171), (8901,1,4,103,971), (10621,0,0,0,0), (11155,3,1,227,1811), (11191,0,0,0,0), (11362,0,0,0,0), (13685,1,9,1367,227)]),
  (11383, []),
  (11393, [(1748,2,2,251,683), (3059,3,4,1871,71), (13547,1,1,227,107)]),
  (11399, [(10849,3,4,79,379)]),
  (11411, [(1426,7,3,79,619), (15371,1,1,103,727)]),
  (11423, [(16568,2,5,251,491)]),
  (11437, [(3496,4,3,227,5147)]),
  (11443, [(8280,3,1,127,347)]),
  (11447, [(713,7,4,7331,19), (2945,2,11,1783,991), (5589,1,1,419,127), (10925,4,3,107,67)]),
  (11449, [(7429,2,4,139,103), (14858,1,2,139,103)]),
  (11467, [(9177,2,1,311,71), (12673,8,4,223,43)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1536_ok : Checked (Cleared 34 20386 621618713 checks part1536) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1552 : List Entry := [
  (11471, [(8151,2,1,983,23)]),
  (11477, [(2185,0,0,0,0), (2945,3,11,347,1319), (5301,2,3,103,179), (8531,3,1,1483,131), (9424,2,8,131,263), (14725,7,5,2687,491)]),
  (11483, [(9361,2,8,19,223), (14725,1,4,1627,631)]),
  (11489, [(13547,2,1,1223,67)]),
  (11491, []),
  (11497, [(5681,9,1,227,3847), (17043,3,3,227,463)]),
  (11503, [(20102,1,1,139,43)]),
  (11519, [(1276,4,1,223,67), (4712,2,1,43,191), (13547,3,6,163,151), (16492,4,2,859,107)]),
  (11527, [(11638,1,4,563,79)]),
  (11533, [(3565,8,1,191,523), (4807,0,0,0,0), (16422,4,4,659,5179)]),
  (11537, [(4123,1,2,67,359), (6944,4,7,103,9343), (9920,2,5,271,1087), (13547,2,1,127,7507), (15686,1,7,10259,467), (16207,1,6,7591,1787), (18584,1,1,71,9187)]),
  (11549, [(1748,3,1,439,3659), (4278,2,1,5011,599)]),
  (11551, [(12369,2,2,1283,79)]),
  (11569, [(2738,16,2,4127,127), (2945,7,2,1051,1571), (4959,6,2,263,151), (5320,4,2,967,367), (6479,1,6,83,463), (7068,3,6,4583,83), (7657,9,2,2663,307), (8284,1,2,743,619), (17214,6,1,3467,131)]),
  (11573, [(10621,2,4,1319,467), (13547,1,3,83,659)]),
  (11579, [(7843,2,2,367,79), (12863,3,1,103,1231)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1552_ok : Checked (Cleared 34 20386 621618713 checks part1552) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1568 : List Entry := [
  (11587, []),
  (11593, []),
  (11597, [(9082,5,2,383,67), (18354,2,1,1319,163)]),
  (11617, [(17860,2,6,487,311)]),
  (11621, [(18791,3,1,67,47)]),
  (11633, []),
  (11653, [(11191,1,3,491,23), (13547,3,11,3191,0)]),
  (11657, [(4370,10,2,199,43), (5589,3,3,107,163), (8835,6,1,71,431), (10695,5,6,191,239), (10925,3,14,71,0)]),
  (11677, [(16399,6,9,79,0)]),
  (11681, [(5301,4,1,83,179), (16701,4,2,379,103)]),
  (11689, [(11960,5,6,6719,83), (13547,3,3,359,503), (16910,2,3,359,739), (17575,1,1,1831,43)]),
  (11699, [(10051,3,3,503,523)]),
  (11701, [(13547,1,3,587,127)]),
  (11717, [(3933,2,2,131,139)]),
  (11719, [(9614,7,3,103,47), (14706,3,2,3767,347)]),
  (11731, [(13547,5,2,131,71)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1568_ok : Checked (Cleared 34 20386 621618713 checks part1568) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1584 : List Entry := [
  (11741, [(3933,1,4,67,739), (4712,1,1,379,127), (13547,4,1,43,8419), (17043,2,1,271,811)]),
  (11743, [(12351,1,1,71,1291), (19251,4,1,139,607)]),
  (11749, [(1311,1,2,179,83), (4465,8,2,199,83), (5244,2,1,71,2111), (6251,6,2,223,1723), (6411,3,2,487,839), (6946,1,1,1123,67), (7847,1,2,107,179), (7866,5,13,43,1459), (8740,7,1,479,167), (9729,3,6,907,79), (10051,3,4,9511,79), (11799,9,3,83,1567), (12211,5,2,7507,1759), (12236,3,1,211,131), (12426,3,4,5099,179), (12502,3,1,223,1723), (14421,2,1,79,139), (15295,1,2,563,1303), (15732,4,7,223,599), (17480,4,5,83,1367), (17898,1,4,2843,2531), (18791,3,4,367,83), (19228,3,2,163,1163), (19581,7,3,83,547)]),
  (11761, [(897,4,1,103,163), (8303,0,0,0,0), (8556,5,5,191,1103), (9016,3,5,11399,191), (9982,2,6,983,379), (13087,2,6,311,83), (13764,2,3,1619,127), (16606,0,0,0,0), (17980,1,4,1039,367), (18400,6,3,983,1447), (19437,0,0,0,0)]),
  (11777, []),
  (11779, [(13547,1,1,587,1367), (18468,3,3,199,103), (19589,6,1,3187,719)]),
  (11783, []),
  (11789, [(2438,3,1,31,83), (10051,7,2,6991,71)]),
  (11797, [(2415,1,1,139,67), (3000,5,2,199,43), (4800,6,3,6079,4943), (10925,1,5,383,83), (14078,8,1,67,439), (14835,1,4,347,127)]),
  (11801, []),
  (11807, [(5301,5,2,67,3931)]),
  (11813, [(13547,5,12,67,0)]),
  (11821, []),
  (11827, [(114,4,6,67,47)]),
  (11831, [(3496,2,3,71,2887), (16399,11,5,211,4463), (17480,11,3,911,227)]),
  (11833, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1584_ok : Checked (Cleared 34 20386 621618713 checks part1584) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1600 : List Entry := [
  (11839, [(11191,5,2,139,2003), (15686,2,4,127,79)]),
  (11857, []),
  (11863, [(10602,6,1,227,79), (16074,1,7,4027,379)]),
  (11867, [(7410,11,1,743,83), (14288,1,7,79,43)]),
  (11873, [(874,1,2,5303,1523), (4370,2,5,7691,359), (7239,3,5,263,239), (7498,3,1,491,71), (7581,2,2,103,5807), (8626,1,2,191,1483), (8740,1,3,7691,167), (9614,8,5,1871,1747), (10488,1,3,523,439), (11457,2,1,131,139), (13547,0,0,0,0), (14478,2,6,6299,563), (14747,2,2,67,127), (14858,4,4,191,1511), (14991,9,6,131,127), (15276,7,1,683,823)]),
  (11887, [(5301,1,7,1031,163)]),
  (11897, [(10146,4,4,479,443), (15318,1,11,22699,0)]),
  (11903, []),
  (11909, [(18791,13,1,619,127)]),
  (11923, [(14136,2,2,883,191)]),
  (11927, [(13547,1,2,167,43)]),
  (11929, [(5776,1,5,107,179), (13731,3,3,107,3499)]),
  (11933, []),
  (11939, [(16492,9,1,107,23)]),
  (11941, [(12673,1,5,571,787)]),
  (11953, [(10263,1,2,23,127), (13330,1,2,191,1307), (15314,1,1,251,1667)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1600_ok : Checked (Cleared 34 20386 621618713 checks part1600) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1616 : List Entry := [
  (11959, [(6510,8,1,19,10459), (13547,5,3,1831,223)]),
  (11969, [(13547,2,1,647,487)]),
  (11971, [(9259,4,1,619,443), (15295,3,8,223,167)]),
  (11981, [(2622,2,5,2411,1759), (5244,1,3,2411,4703), (6992,1,1,8219,263), (10602,1,4,23,563), (13361,3,1,383,67), (13984,3,3,211,107)]),
  (11987, [(13547,3,10,379,71), (20286,3,3,491,311)]),
  (11989, [(342,0,0,0,0), (1173,5,2,1103,1783), (4186,8,1,79,727), (5819,6,5,139,311), (11638,3,7,139,71), (12673,0,0,0,0), (15162,0,0,0,0), (16123,4,2,719,1367), (19964,1,1,2087,1259)]),
  (11993, [(6164,0,0,0,0)]),
  (12007, [(9576,7,5,191,179), (16606,6,3,1019,1427)]),
  (12011, []),
  (12029, [(798,2,1,919,971), (1463,2,2,139,1291), (4123,8,1,103,2803), (11324,6,1,487,1931), (14725,2,1,307,79), (14877,6,1,263,179), (15314,1,4,83,79), (16492,2,1,103,167), (19722,3,5,71,487)]),
  (12037, []),
  (12041, [(13547,1,3,43,439), (18968,1,5,71,1231)]),
  (12043, []),
  (12049, []),
  (12071, []),
  (12073, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1616_ok : Checked (Cleared 34 20386 621618713 checks part1616) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1632 : List Entry := [
  (12097, [(2774,1,1,239,79), (9937,2,4,151,139), (13547,1,5,463,1451)]),
  (12101, [(8441,1,5,167,4079), (20026,6,1,383,4751)]),
  (12107, [(21,2,2,347,419), (13240,1,10,683,163), (13547,3,3,347,283)]),
  (12109, [(1767,8,6,1279,43), (2147,2,3,163,1291), (7866,1,9,691,139)]),
  (12113, [(5957,9,2,2347,31), (11730,6,3,107,16651)]),
  (12119, []),
  (12143, [(14973,2,2,499,607)]),
  (12149, []),
  (12157, [(5434,4,2,83,431), (14214,2,6,71,131)]),
  (12161, []),
  (12163, [(5890,1,4,83,103), (11229,1,4,263,1783)]),
  (12167, [(7657,4,8,67,307), (8246,4,2,127,211), (9500,2,5,83,139), (12427,16,6,499,67), (14085,3,1,127,79), (16454,2,8,7247,107), (18259,3,5,4099,271), (20026,3,1,1871,1063), (20121,1,1,239,1259)]),
  (12169, [(3565,3,1,79,131)]),
  (12197, [(1330,3,6,419,191)]),
  (12203, []),
  (12211, [(237,4,3,43,71), (11191,1,2,251,131), (13547,1,5,43,71), (16054,2,2,59,647)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1632_ok : Checked (Cleared 34 20386 621618713 checks part1632) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1648 : List Entry := [
  (12217, [(1449,10,3,4703,4663), (2852,5,1,3851,139), (8405,1,13,83,167), (8694,3,3,211,71), (12462,1,1,79,263), (13225,1,5,283,211), (13547,0,0,0,0), (16813,4,2,83,311), (17670,0,0,0,0)]),
  (12227, [(3933,1,6,43,107), (7130,5,2,67,1151)]),
  (12239, []),
  (12241, [(5339,3,2,971,8699), (10998,1,1,4519,131), (13547,3,2,2647,347), (16732,13,5,491,127)]),
  (12251, [(13547,6,1,3083,79), (15593,2,1,223,1163)]),
  (12253, [(8556,1,6,19,599), (12834,3,1,79,1039)]),
  (12263, [(4883,1,1,263,9431), (9039,3,1,311,227)]),
  (12269, [(12958,4,2,4451,479), (13547,2,13,223,0)]),
  (12277, [(10602,3,2,311,4483)]),
  (12281, [(13319,6,2,103,2819)]),
  (12289, []),
  (12293, [(2883,6,3,4951,199), (7130,1,2,5407,571), (7254,1,7,827,919), (8119,2,5,83,2971), (13547,0,0,0,0), (19757,6,9,599,0)]),
  (12301, []),
  (12323, []),
  (12329, [(3565,1,2,3547,103)]),
  (12343, [(5244,5,1,71,8831), (15732,5,1,2663,1423)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1648_ok : Checked (Cleared 34 20386 621618713 checks part1648) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1664 : List Entry := [
  (12347, []),
  (12361, [(1767,6,1,2423,431), (2356,1,4,3671,347), (2415,1,1,379,79), (10602,1,3,2423,4231), (13547,7,1,103,107), (17975,6,3,167,503)]),
  (12373, [(13547,3,2,179,5227)]),
  (12377, [(10925,1,7,67,659), (11178,2,1,107,131), (11362,5,4,107,227), (11799,2,3,163,1123), (13547,1,3,271,787), (17670,3,2,167,467), (18791,8,2,107,31), (19251,3,9,479,0)]),
  (12379, []),
  (12391, [(6479,1,2,4591,23), (7130,13,1,223,83), (12369,4,2,83,719)]),
  (12401, []),
  (12409, [(13547,2,1,823,79)]),
  (12413, [(13547,1,2,127,571)]),
  (12421, [(5586,4,3,491,307), (20212,3,1,911,2971)]),
  (12433, [(13547,1,3,199,1783), (18837,7,2,131,283)]),
  (12437, [(5168,1,10,2011,563), (13547,3,6,79,103)]),
  (12449, []),
  (12451, [(19684,1,3,191,1787), (20119,6,3,1543,8039)]),
  (12457, []),
  (12473, [(9975,1,7,131,71)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1664_ok : Checked (Cleared 34 20386 621618713 checks part1664) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1680 : List Entry := [
  (12479, [(589,3,3,631,107), (1178,4,2,12391,251), (17936,1,2,3491,43)]),
  (12487, []),
  (12491, [(8246,6,4,691,2131)]),
  (12497, [(4495,5,5,79,83)]),
  (12503, [(10051,4,3,3391,71), (14726,2,7,4051,163)]),
  (12511, [(7429,1,5,1019,71), (11780,2,2,71,619)]),
  (12517, [(6327,4,6,79,23), (11191,11,1,239,43)]),
  (12521, [(5704,3,7,199,1087), (7130,3,2,2243,103), (9279,1,1,919,167), (10695,2,4,2243,2351), (10925,0,0,0,0), (13547,0,0,0,0), (19530,2,4,6563,103)]),
  (12527, [(874,7,3,79,283), (3496,3,3,8779,9463)]),
  (12533, [(2641,3,1,4139,227), (14744,3,2,1307,3067)]),
  (12539, [(13547,3,8,1063,491), (16910,1,4,151,2339)]),
  (12541, []),
  (12547, [(13547,10,1,1559,631), (18791,1,4,383,5179)]),
  (12553, [(4180,5,2,307,199), (9215,8,4,43,2207), (15295,3,5,1951,211), (16399,1,2,103,211)]),
  (12569, [(17917,2,3,5323,71)]),
  (12577, [(6118,1,1,67,139), (9177,2,12,59,1747), (13547,2,1,2143,331)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1680_ok : Checked (Cleared 34 20386 621618713 checks part1680) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1696 : List Entry := [
  (12581, [(7733,1,4,563,151), (9424,2,3,359,7219), (9974,3,6,67,367), (10602,2,4,10091,151), (11253,7,5,107,1283), (12958,1,1,3167,67), (13852,6,9,167,3407), (14250,1,8,107,1283), (18259,1,1,7103,103)]),
  (12583, [(19757,1,4,79,151)]),
  (12589, [(5911,2,1,131,127)]),
  (12601, [(4712,9,14,59,223), (5957,5,8,283,31), (11780,4,1,127,103), (18791,1,3,503,1151)]),
  (12611, [(2185,7,1,43,367), (4370,4,5,151,1019), (5244,4,7,179,239)]),
  (12613, [(13547,1,1,1531,71), (18837,1,1,883,223), (19798,2,3,3203,67)]),
  (12619, []),
  (12637, []),
  (12641, [(18354,1,4,131,199)]),
  (12647, [(8303,2,3,307,47), (13547,2,8,1583,347)]),
  (12653, [(6476,1,15,479,71), (12121,1,8,251,503)]),
  (12659, [(14858,3,4,823,103)]),
  (12671, [(2737,2,1,10067,167)]),
  (12689, []),
  (12697, [(15295,1,1,43,83)]),
  (12703, [(4278,2,2,1531,71), (7410,8,4,743,83), (9021,2,4,1091,463), (13547,1,7,4639,863), (18228,2,1,79,331)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1696_ok : Checked (Cleared 34 20386 621618713 checks part1696) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1712 : List Entry := [
  (12709, [(16131,3,2,227,367)]),
  (12713, [(2622,1,4,1283,971), (10120,1,7,1847,47)]),
  (12721, [(5187,3,1,131,211)]),
  (12737, [(11868,3,1,83,223), (14173,3,2,139,1723), (15617,1,1,71,1151), (16700,1,6,563,23)]),
  (12739, [(5611,2,1,2087,103)]),
  (12743, [(1178,2,2,419,131), (4370,1,1,191,1487), (8740,4,2,563,571), (13524,2,1,83,227), (18791,1,1,1759,67)]),
  (12757, [(1311,1,5,79,47), (11270,2,8,5167,2423)]),
  (12763, [(989,1,6,71,631), (13547,12,2,347,4243), (16606,4,3,1559,251)]),
  (12781, [(2166,1,2,983,71), (9557,9,1,107,359), (14421,4,1,1663,1103)]),
  (12791, []),
  (12797, []),
  (12799, [(8029,5,1,587,71)]),
  (12809, []),
  (12821, [(5662,2,1,379,787)]),
  (12823, [(15523,2,6,103,79)]),
  (12829, [(13984,7,7,43,3931)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1712_ok : Checked (Cleared 34 20386 621618713 checks part1712) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1728 : List Entry := [
  (12841, []),
  (12853, [(7429,4,2,83,479)]),
  (12877, [(7866,1,4,167,2659)]),
  (12889, [(95,4,1,1499,23), (5681,1,6,1427,743), (13547,6,4,7247,79), (15996,1,1,103,1319)]),
  (12893, [(13984,7,4,199,911), (19251,3,2,59,1523)]),
  (12899, [(6118,4,2,383,59)]),
  (12907, []),
  (12911, [(7429,5,1,1559,59), (12673,4,1,139,127), (13794,6,1,67,47), (15732,9,4,47,79)]),
  (12917, [(713,1,8,563,1583)]),
  (12919, []),
  (12923, [(5320,3,2,211,2531), (7619,6,5,619,8311)]),
  (12941, [(17372,3,2,547,167), (18259,1,4,367,79)]),
  (12949, [(209,1,2,223,127), (1672,3,8,151,3767), (2945,2,5,263,379), (7638,3,2,71,1087), (11191,2,1,67,107), (11894,3,5,379,739), (14078,9,6,2251,9091), (15314,6,2,467,191), (18259,2,1,6043,499), (18290,9,4,107,67)]),
  (12953, [(19596,4,4,19,227)]),
  (12959, [(837,1,4,479,311)]),
  (12967, [(11191,2,1,179,223), (11875,8,2,3823,5107)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1728_ok : Checked (Cleared 34 20386 621618713 checks part1728) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1744 : List Entry := [
  (12973, [(2945,3,2,419,151)]),
  (12977, [(3790,3,4,83,1471), (5310,1,6,3499,199), (6118,0,0,0,0), (7848,1,1,127,859), (7951,3,2,10903,359), (12834,8,1,2383,179), (13547,0,0,0,0), (13674,4,8,83,1999), (16319,1,6,191,283), (19918,6,3,1723,71)]),
  (12979, []),
  (12983, []),
  (12989, [(874,7,1,347,2027), (950,12,2,151,79), (3496,2,1,107,103), (3667,1,2,131,4447), (5078,3,4,727,139), (5719,3,1,107,2351), (6859,1,2,1483,263), (7315,3,1,103,587), (7334,1,1,199,4447), (9671,11,2,223,283), (11523,1,1,307,67), (11799,9,2,487,1447), (11985,1,1,907,11003), (13736,1,4,67,2687), (15295,8,1,13711,523), (16169,4,1,1223,1283), (17043,10,1,131,631), (17480,5,2,331,83), (17708,1,1,3167,167), (17735,1,1,1307,3463), (17974,2,1,10987,179), (18791,2,10,83,0)]),
  (13001, [(13547,3,1,79,311), (15203,1,3,79,1951)]),
  (13003, [(1426,2,4,103,227)]),
  (13007, []),
  (13009, [(5890,6,2,5119,1187), (9269,1,3,67,491), (13547,2,2,12583,71)]),
  (13033, [(16606,1,7,5023,727)]),
  (13037, [(7866,1,6,419,547), (9177,8,1,127,79), (13547,3,6,467,67)]),
  (13043, [(15283,3,3,79,227)]),
  (13049, [(13547,1,4,3527,107)]),
  (13063, [(1817,3,4,19,839), (14706,1,3,1879,131), (17081,2,1,347,43)]),
  (13081, [(7904,4,1,23,79)]),
  (13093, [(6707,1,6,467,79), (7099,2,2,839,10159)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1744_ok : Checked (Cleared 34 20386 621618713 checks part1744) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1760 : List Entry := [
  (13099, [(12673,3,1,811,379), (19133,2,2,31,223)]),
  (13103, [(4991,1,1,659,83), (5890,4,1,131,239)]),
  (13109, [(11153,4,2,347,191)]),
  (13121, []),
  (13127, [(13547,1,12,223,271)]),
  (13129, [(3876,0,0,0,0), (4517,2,2,311,167), (11362,0,0,0,0), (15748,2,2,3407,1171)]),
  (13133, [(1178,3,2,4327,127), (3629,6,2,127,499), (4370,0,0,0,0), (6194,3,4,331,439), (6796,5,1,191,4643), (7157,1,1,307,283), (7258,3,1,127,499), (10602,2,1,1663,547), (17062,4,1,79,283), (17081,5,3,647,643)]),
  (13147, [(4278,7,1,271,7559), (13395,2,3,103,7759), (13547,4,5,103,191), (17670,3,9,2039,43)]),
  (13151, [(10580,3,2,83,199), (13547,1,2,103,71)]),
  (13157, [(3875,2,1,19,619), (13547,1,4,43,251), (17480,1,6,479,683)]),
  (13159, [(15068,3,3,139,1231)]),
  (13163, [(1178,1,1,23,563), (6479,1,2,3299,79)]),
  (13171, [(13547,4,3,5591,43)]),
  (13177, [(12369,10,1,379,2591)]),
  (13183, [(1053,3,3,103,5647), (19964,3,3,19,179)]),
  (13187, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1760_ok : Checked (Cleared 34 20386 621618713 checks part1760) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1776 : List Entry := [
  (13193, [(2208,2,3,107,647)]),
  (13201, [(14858,7,6,263,67), (18868,2,2,1019,491)]),
  (13217, [(2356,3,1,23,179), (5690,2,5,4447,71), (14973,1,3,431,367), (18791,3,1,367,991)]),
  (13219, [(13547,2,3,367,971)]),
  (13229, [(5890,3,4,103,239), (11799,1,4,103,8707)]),
  (13241, []),
  (13249, [(7847,3,4,79,67), (15694,2,2,9787,67)]),
  (13259, [(4864,3,9,23,71)]),
  (13267, [(9614,2,1,151,71)]),
  (13291, [(20026,1,1,1307,271)]),
  (13297, [(11247,4,3,787,311), (17917,17,2,131,43)]),
  (13301, [(7866,2,1,67,2903), (11799,7,4,443,4987), (13547,1,1,239,67), (14167,1,11,331,2539)]),
  (13309, [(11129,1,2,463,631)]),
  (13313, []),
  (13319, [(4427,0,0,0,0), (5704,2,4,3259,5623), (7073,2,4,3307,79), (8556,6,7,67,79)]),
  (13327, [(11780,1,3,223,83), (15593,6,3,239,811), (15732,1,2,7079,211)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1776_ok : Checked (Cleared 34 20386 621618713 checks part1776) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1792 : List Entry := [
  (13331, [(13965,1,3,67,71)]),
  (13333, []),
  (13337, [(611,4,3,79,2003), (874,5,1,1279,79), (1222,2,3,79,503), (2185,1,7,8167,443), (6110,2,1,1031,7927)]),
  (13339, [(47,2,3,911,67)]),
  (13361, [(95,2,2,67,1103), (285,3,12,331,271), (1596,3,8,263,379), (1668,2,1,103,79), (1957,1,4,3319,127), (3933,6,2,383,883), (5681,5,4,167,67), (6118,2,4,79,3911), (6330,3,2,151,4391), (6555,1,3,67,683), (8303,3,1,9839,103), (10488,2,12,83,79), (10718,1,1,5851,967), (10810,2,1,263,8123), (10925,3,9,71,103), (12236,1,2,79,3911), (12673,2,2,491,139), (13034,6,2,43,3299), (13243,2,5,211,3119), (14364,1,1,239,1283), (14858,3,3,13463,163), (15548,1,1,1051,563), (17480,1,1,151,127)]),
  (13367, [(10602,3,4,43,9739)]),
  (13373, [(4898,2,4,163,127), (9424,2,1,5003,607), (13547,3,1,1039,71), (17917,2,8,271,107), (19334,2,11,67,0)]),
  (13381, []),
  (13393, [(4921,2,1,347,67), (6693,1,1,907,5903)]),
  (13397, [(8878,1,4,503,3863)]),
  (13399, [(19228,4,1,12823,131)]),
  (13411, [(2622,2,1,1619,7331), (11191,1,3,443,107)]),
  (13417, [(5474,1,6,1471,1759)]),
  (13421, [(3933,1,7,479,191), (13547,1,2,1783,643)]),
  (13441, [(7285,1,3,2179,71)]),
  (13451, [(7222,5,8,179,9203)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1792_ok : Checked (Cleared 34 20386 621618713 checks part1792) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1808 : List Entry := [
  (13457, [(11293,1,1,3767,5851), (17898,1,1,971,271)]),
  (13463, [(7429,4,1,283,307), (13547,1,1,811,4519), (15903,1,1,307,1567), (16492,6,2,59,467)]),
  (13469, []),
  (13471, [(7843,6,2,947,563), (10075,3,2,79,311), (11149,2,3,811,71), (13547,0,0,0,0), (16279,2,4,1483,107), (16997,6,3,3191,127)]),
  (13477, [(1767,2,7,47,1031), (2945,2,5,127,503), (5890,1,4,127,4079), (6992,3,6,2207,199), (15276,3,1,211,659), (17670,3,3,71,4363)]),
  (13487, [(2185,4,2,6827,379), (6324,3,7,443,67), (6417,1,1,4099,331), (6555,6,1,107,3907), (14007,1,3,19,79)]),
  (13493, []),
  (13499, []),
  (13501, [(2736,2,1,163,79), (6678,3,6,179,8563), (7068,1,1,151,839), (8544,4,1,67,479), (12388,3,2,1223,2411), (14174,4,1,331,1171), (16244,2,8,1291,491), (16709,3,1,307,83), (18471,1,5,599,547)]),
  (13513, [(437,1,1,83,283), (589,2,12,131,43), (18791,5,4,167,47)]),
  (13523, []),
  (13529, []),
  (13537, [(6498,1,1,131,79), (14858,2,7,191,107)]),
  (13547, [
   [(21,2,1,5879,4091), (70,1,1,131,107), (76,0,0,0,0), (86,3,8,151,139), (138,0,0,0,0), (139,4,1,1039,283), (143,1,2,859,83), (162,1,4,3739,151), (181,1,3,359,563), (186,0,0,0,0), (188,2,1,191,5843), (206,13,2,967,3943), (209,0,0,0,0), (261,3,8,2903,1619), (274,1,3,3719,79), (285,0,0,0,0), (310,0,0,0,0), (322,0,0,0,0), (358,1,2,107,131), (401,2,4,919,691), (402,4,1,383,1559), (418,0,0,0,0), (425,3,1,7103,499), (430,1,8,571,83), (437,0,0,0,0)],
   [(446,2,2,1087,2711), (452,3,1,8731,83), (463,1,2,131,107), (489,1,2,167,131), (519,4,2,71,6067), (538,4,1,7523,3167), (543,1,1,263,563), (556,1,1,1039,607), (611,7,4,71,83), (618,5,1,6343,83), (629,2,3,139,1303), (661,4,4,71,67), (697,5,1,12823,1123), (698,7,6,103,719), (712,3,1,7883,107), (723,5,16,83,2207), (728,5,2,2347,383), (734,6,5,823,347), (741,0,0,0,0), (752,2,11,211,67), (771,5,4,67,4943), (801,1,2,10711,10223), (817,0,0,0,0), (836,0,0,0,0), (838,5,2,67,127)],
   [(844,4,3,1279,827), (846,4,2,379,271), (870,3,1,179,647), (874,0,0,0,0), (900,3,1,1759,599), (912,0,0,0,0), (917,5,4,223,151), (919,3,13,383,107), (932,2,1,79,7547), (937,9,3,263,647), (940,1,3,71,251), (955,1,6,1031,431), (1041,1,1,67,127), (1042,1,5,83,163), (1045,0,0,0,0), (1053,6,3,1487,4547), (1089,1,1,5279,7151), (1104,0,0,0,0), (1109,2,1,71,131), (1121,0,0,0,0), (1128,2,1,307,1511), (1147,0,0,0,0), (1201,1,2,4603,79), (1218,3,10,67,383), (1222,4,2,13463,83)],
   [(1246,1,5,331,631), (1250,7,7,71,139), (1254,0,0,0,0), (1287,6,1,127,619), (1313,2,5,379,223), (1319,3,2,251,107), (1323,4,5,1579,9787), (1324,1,2,167,7583), (1342,1,2,631,167), (1366,1,2,71,983), (1428,1,1,107,307), (1431,3,3,127,7927), (1433,2,2,4919,971), (1465,6,3,199,163), (1496,1,1,467,439), (1502,7,1,331,131), (1551,4,5,383,2971), (1575,2,1,127,859), (1582,4,3,103,503), (1600,2,2,83,127), (1605,5,1,3347,11299), (1634,0,0,0,0), (1643,0,0,0,0), (1648,4,2,223,599), (1663,2,3,179,67)],
   [(1674,0,0,0,0), (1691,0,0,0,0), (1699,2,6,563,1511), (1711,1,8,67,211), (1720,4,2,659,83), (1736,0,0,0,0), (1753,1,2,127,1747), (1760,2,2,67,1559), (1763,3,6,139,83), (1779,2,1,523,3271), (1809,1,1,311,103), (1833,3,2,167,79), (1840,0,0,0,0), (1878,4,3,3391,107), (1906,3,1,2719,619), (1908,1,1,331,4363), (1935,1,1,823,347), (1951,2,4,419,1087), (1956,2,1,127,199), (1981,2,2,263,127), (2018,1,2,8599,227), (2021,2,4,179,1307), (2024,0,0,0,0), (2050,1,1,1667,10667), (2061,3,2,2083,131)],
   [(2086,4,1,67,79), (2091,3,2,11783,1579), (2097,1,1,1279,1103), (2107,1,1,463,191), (2134,1,5,127,331), (2136,1,2,7883,151), (2141,8,4,71,79), (2166,0,0,0,0), (2183,1,1,983,167), (2209,3,8,1483,599), (2227,6,2,503,263), (2233,5,7,107,3163), (2263,0,0,0,0), (2274,12,7,991,311), (2322,13,6,67,6287), (2343,9,3,223,331), (2394,0,0,0,0), (2399,9,4,743,5507), (2437,4,4,263,83), (2444,2,1,13463,83), (2451,0,0,0,0), (2452,12,1,463,547), (2467,3,2,71,83), (2472,5,2,1663,227), (2510,19,1,19,67)],
   [(2546,0,0,0,0), (2564,2,11,67,859), (2613,6,1,1151,263), (2614,1,7,163,991), (2676,2,2,347,367), (2682,4,5,971,2411), (2718,2,1,127,79), (2723,1,3,103,79), (2752,2,1,103,71), (2755,0,0,0,0), (2766,7,3,743,103), (2773,3,1,163,139), (2817,4,2,7951,107), (2822,3,4,71,1259), (2841,17,3,43,107), (2859,1,1,191,83), (2865,3,2,83,431), (2891,1,1,79,2267), (2895,4,4,1531,467), (2933,1,4,1627,683), (2938,6,2,127,71), (2940,1,3,163,9931), (2989,8,1,131,3083), (3000,2,3,167,71), (3026,2,2,71,383)],
   [(3032,1,2,103,1811), (3053,1,4,311,103), (3059,0,0,0,0), (3095,2,3,179,163), (3123,3,5,79,359), (3142,2,3,359,71), (3168,1,4,239,79), (3172,1,7,9787,1279), (3196,2,2,367,239), (3198,5,2,1171,67), (3204,1,3,139,67), (3225,3,4,7523,499), (3241,1,1,191,523), (3271,2,1,331,79), (3297,4,1,4787,179), (3308,5,5,3019,311), (3311,2,6,1171,199), (3314,5,1,6571,67), (3345,1,1,131,1399), (3363,0,0,0,0), (3381,0,0,0,0), (3407,1,8,239,599), (3413,4,2,1879,79), (3431,3,3,139,2791), (3449,1,1,83,463)],
   [(3454,5,1,71,127), (3477,0,0,0,0), (3499,4,5,379,3967), (3523,1,1,79,83), (3572,0,0,0,0), (3579,1,11,859,1627), (3590,3,2,127,2351), (3626,2,5,191,263), (3669,2,2,1231,251), (3684,1,1,179,2027), (3732,7,3,379,131), (3781,0,0,0,0), (3800,0,0,0,0), (3856,1,2,103,11551), (3861,2,2,127,71), (3873,11,5,239,5227), (3903,1,1,3371,79), (3904,2,1,67,9923), (3927,4,2,71,1759), (3933,0,0,0,0), (3946,3,1,331,199), (4002,0,0,0,0), (4021,4,1,79,83), (4039,1,6,127,2879), (4045,1,2,1663,79)],
   [(4071,0,0,0,0), (4082,2,3,2063,463), (4112,1,1,547,223), (4118,1,1,3023,67), (4119,4,12,1979,127), (4155,1,1,79,2239), (4157,3,2,1511,131), (4162,2,2,71,199), (4180,0,0,0,0), (4185,0,0,0,0), (4204,3,3,4019,191), (4223,7,1,223,7243), (4228,3,2,751,1627), (4230,4,7,67,179), (4248,4,2,307,2011), (4300,1,3,607,499), (4303,2,1,271,1103), (4316,1,2,139,3643), (4327,5,3,1291,467), (4370,0,0,0,0), (4400,1,3,179,479), (4410,4,2,1399,9931), (4415,4,4,139,1847), (4421,2,2,4451,8123), (4458,1,2,67,103)],
   [(4463,6,1,4003,4007), (4472,11,7,1231,2371), (4488,1,4,263,271), (4494,9,1,12143,599), (4505,2,3,83,1567), (4531,0,0,0,0), (4536,3,6,1279,307), (4561,1,2,71,103), (4585,1,3,223,911), (4587,4,1,1499,67), (4598,0,0,0,0), (4617,0,0,0,0), (4634,2,1,223,7951), (4635,3,4,67,1307), (4671,2,1,83,107), (4693,0,0,0,0), (4703,1,2,71,151), (4740,1,1,419,71), (4770,4,1,223,9199), (4794,1,2,887,907), (4800,5,4,5171,6079), (4813,15,9,67,2551), (4838,8,1,223,463), (4859,3,9,283,1171), (4880,1,7,211,79)],
   [(4886,1,2,103,1171), (4888,1,2,13463,503), (4912,4,8,947,83), (4916,1,1,71,499), (4935,1,3,1459,79), (4974,1,1,2287,947), (5010,4,3,9883,907), (5011,1,1,139,859), (5022,0,0,0,0), (5047,3,1,2111,163), (5053,0,0,0,0), (5074,7,2,79,67), (5083,0,0,0,0), (5084,0,0,0,0), (5095,5,1,151,71), (5126,5,6,67,1787), (5144,1,6,1483,499), (5151,1,2,191,79), (5182,1,2,79,271), (5217,4,4,179,67), (5219,2,6,163,107), (5224,2,4,103,2083), (5225,0,0,0,0), (5236,3,3,71,223), (5262,1,8,67,167)],
   [(5292,1,3,1579,1319), (5303,2,4,223,71), (5322,1,3,1583,331), (5335,2,1,83,5939), (5365,4,5,83,3187), (5384,1,6,1667,827), (5402,1,2,4463,1123), (5408,2,1,239,2423), (5428,0,0,0,0), (5445,2,1,67,179), (5470,3,1,1259,1307), (5475,3,5,919,151), (5520,0,0,0,0), (5525,2,1,1279,67), (5590,10,2,79,11587), (5593,2,4,79,139), (5612,0,0,0,0), (5617,1,3,5791,311), (5643,0,0,0,0), (5647,2,5,239,79), (5685,5,3,227,9631), (5690,1,1,83,167), (5705,6,1,643,331), (5716,2,4,151,263), (5741,8,1,179,107)],
   [(5762,4,6,1511,4111), (5778,5,2,131,71), (5789,4,2,2531,211), (5791,1,2,4931,127), (5802,1,1,2179,4447), (5821,1,3,383,367), (5826,3,1,107,103), (5833,0,0,0,0), (5851,4,1,811,571), (5875,3,3,71,239), (5882,1,2,4651,431), (5920,4,2,2011,71), (5925,1,6,359,239), (5948,3,4,347,163), (5950,8,5,127,1439), (5977,3,7,1423,67), (5993,2,5,4447,263), (6029,1,3,107,163), (6060,1,4,2579,179), (6066,1,2,67,523), (6092,1,1,5011,211), (6103,4,8,571,919), (6110,1,2,1031,7927), (6118,0,0,0,0), (6178,2,2,503,79)],
   [(6183,1,2,2083,563), (6202,2,2,2539,83), (6206,3,2,1543,2963), (6244,6,2,3719,739), (6245,15,2,167,1871), (6269,5,1,223,8623), (6275,1,2,239,71), (6324,0,0,0,0), (6410,7,10,107,503), (6416,1,6,379,139), (6421,6,3,2383,11551), (6441,0,0,0,0), (6460,0,0,0,0), (6479,0,0,0,0), (6483,4,3,71,131), (6507,2,6,167,631), (6515,2,1,2111,71), (6582,11,6,587,131), (6588,4,1,191,311), (6608,2,2,227,907), (6619,2,1,379,1999), (6650,0,0,0,0), (6655,1,1,487,12703), (6656,3,2,71,487), (6674,2,2,167,12659)],
   [(6692,5,1,2699,167), (6760,1,1,619,83), (6765,6,1,107,12011), (6794,5,4,443,71), (6797,4,3,1151,223), (6823,1,11,503,139), (6833,1,6,71,139), (6834,2,3,919,71), (6859,0,0,0,0), (6864,2,1,223,7499), (6883,5,1,523,127), (6907,5,3,151,107), (6935,0,0,0,0), (6937,1,2,67,443), (6954,0,0,0,0), (6980,1,4,271,251), (6982,2,4,199,9587), (6995,2,2,83,1039), (7000,4,1,223,1747), (7006,0,0,0,0), (7009,2,1,523,83), (7031,3,3,239,12611), (7042,1,1,1187,787), (7068,0,0,0,0), (7073,2,1,71,191)],
   [(7095,5,3,211,83), (7105,3,1,883,6067), (7144,0,0,0,0), (7165,4,1,271,103), (7172,4,1,4019,1511), (7210,6,1,79,311), (7215,2,3,71,251), (7245,0,0,0,0), (7246,5,2,3847,10487), (7257,3,4,439,1423), (7267,1,1,83,67), (7283,4,6,3911,11087), (7350,1,2,83,271), (7382,3,1,67,3319), (7386,1,1,9431,743), (7387,2,2,103,347), (7423,5,1,379,839), (7449,3,5,67,139), (7455,1,1,887,191), (7466,1,2,8039,179), (7473,1,1,67,2099), (7541,1,2,227,1567), (7562,0,0,0,0), (7590,0,0,0,0), (7611,11,4,1459,479)],
   [(7621,1,2,1151,271), (7632,11,2,2707,107), (7637,2,6,191,7823), (7638,0,0,0,0), (7687,2,2,503,67), (7711,4,1,1759,5743), (7762,3,2,83,619), (7773,5,4,5107,1571), (7799,1,6,131,179), (7805,1,2,1487,4723), (7821,8,2,71,67), (7823,6,1,4799,691), (7826,2,1,271,239), (7847,0,0,0,0), (7872,6,2,71,563), (7885,0,0,0,0), (7896,8,1,79,151), (7915,4,2,67,683), (7932,1,1,379,79), (7945,10,2,191,83), (7961,0,0,0,0), (7969,1,5,71,6659), (7971,2,8,9923,6827), (7998,0,0,0,0), (8014,1,4,83,151)],
   [(8039,5,4,1823,127), (8044,5,1,1543,2503), (8063,2,1,7727,283), (8087,5,2,811,131), (8108,2,3,103,439), (8124,2,1,3539,1523), (8149,2,5,1439,359), (8154,1,6,919,83), (8160,6,1,7307,3359), (8180,1,19,83,19), (8186,3,3,67,131), (8197,1,1,331,1559), (8222,1,12,227,223), (8227,0,0,0,0), (8270,2,2,3019,311), (8272,6,1,127,67), (8299,2,4,2083,67), (8326,0,0,0,0), (8345,4,5,12487,251), (8363,2,3,1931,67), (8369,6,6,71,67), (8395,0,0,0,0), (8437,1,4,2719,2683), (8441,0,0,0,0), (8457,4,6,11491,263)],
   [(8462,8,7,227,631), (8481,5,3,1447,607), (8500,1,1,79,151), (8505,1,6,167,8731), (8514,2,1,379,691), (8528,1,1,331,347), (8530,4,2,1063,8707), (8573,3,2,71,811), (8603,1,7,487,563), (8629,1,1,1523,283), (8640,2,4,13219,71), (8677,5,1,67,6899), (8739,2,2,107,199), (8781,6,2,727,3407), (8782,6,1,887,239), (8812,2,3,131,3371), (8818,7,4,1051,547), (8829,2,5,103,71), (8843,3,3,1171,103), (8930,0,0,0,0), (8953,1,1,883,151), (8958,3,4,1283,9811), (8977,1,2,251,1667), (9001,14,1,103,83), (9006,0,0,0,0)],
   [(9016,0,0,0,0), (9027,4,2,211,67), (9052,0,0,0,0), (9095,4,1,811,251), (9125,4,2,503,163), (9162,1,1,191,1867), (9186,2,2,2143,71), (9193,6,2,83,1291), (9231,1,1,947,131), (9236,1,3,619,271), (9254,6,6,151,127), (9259,1,1,83,1663), (9267,4,2,1171,283), (9278,2,1,9007,6967), (9288,5,2,3023,163), (9304,4,4,5851,67), (9334,2,1,10007,619), (9360,1,4,1543,6067), (9371,1,4,131,67), (9374,4,6,163,67), (9377,4,7,3907,431), (9405,0,0,0,0), (9407,0,0,0,0), (9408,3,3,139,199), (9444,14,1,523,443)],
   [(9450,1,6,991,227), (9487,2,1,71,2143), (9517,0,0,0,0), (9549,1,5,4271,131), (9562,8,1,251,179), (9567,1,4,2447,79), (9632,3,3,739,487), (9635,4,3,239,139), (9642,2,1,151,1427), (9659,3,2,1579,131), (9661,14,1,139,607), (9672,0,0,0,0), (9685,1,3,79,12487), (9708,3,1,3511,151), (9747,0,0,0,0), (9752,0,0,0,0), (9783,2,7,163,383), (9794,3,1,67,10859), (9804,0,0,0,0), (9815,1,7,71,131), (9820,3,1,179,7411), (9823,0,0,0,0), (9826,2,3,13063,3719), (9844,0,0,0,0), (9863,1,3,347,379)],
   [(9868,4,7,127,139), (9919,9,1,83,12119), (9924,6,2,131,307), (9962,1,2,1871,10039), (9967,1,2,2647,71), (9992,1,3,919,2003), (10003,3,2,83,719), (10009,4,1,4219,311), (10019,1,6,67,9839), (10040,7,1,739,431), (10051,0,0,0,0), (10134,2,6,263,499), (10175,1,4,167,67), (10181,2,3,167,947), (10207,6,1,647,71), (10218,5,5,67,179), (10222,0,0,0,0), (10225,1,1,10463,5479), (10248,4,6,499,107), (10286,6,2,71,79), (10291,3,5,691,103), (10293,1,1,139,2791), (10298,0,0,0,0), (10317,0,0,0,0), (10336,0,0,0,0)],
   [(10342,1,1,167,107), (10363,2,2,3547,127), (10366,1,1,211,167), (10384,2,3,131,71), (10416,0,0,0,0), (10452,5,3,227,643), (10458,2,4,211,139), (10463,9,1,2287,151), (10502,1,10,2207,67), (10526,0,0,0,0), (10535,2,2,2543,71), (10549,3,7,79,383), (10551,1,3,103,1039), (10557,0,0,0,0), (10578,4,1,79,83), (10594,2,3,1487,103), (10599,4,7,191,127), (10624,2,4,4999,2383), (10630,1,2,107,139), (10661,8,1,71,83), (10669,2,1,211,1571), (10697,0,0,0,0), (10723,2,2,1259,1187), (10734,1,1,251,211), (10807,1,4,631,211)],
   [(10836,1,2,83,67), (10865,3,3,79,263), (10876,2,3,487,1439), (10906,0,0,0,0), (10922,4,1,11527,1663), (10925,0,0,0,0), (10932,5,6,83,599), (10944,0,0,0,0), (10949,1,2,79,107), (10974,0,0,0,0), (10999,1,1,211,2411), (11022,1,1,71,911), (11024,1,1,67,859), (11037,8,2,4723,67), (11042,1,1,9931,1163), (11048,7,10,71,751), (11085,1,2,83,3079), (11110,3,1,739,199), (11147,8,4,6779,79), (11183,1,1,383,5903), (11189,1,5,743,467), (11214,3,4,10859,127), (11252,3,1,179,139), (11257,1,3,2887,223), (11280,1,3,563,331)],
   [(11287,6,1,1307,67), (11324,0,0,0,0), (11335,3,4,67,2287), (11355,2,2,547,1447), (11366,4,3,6607,523), (11398,2,3,631,199), (11419,0,0,0,0), (11428,3,2,367,4943), (11457,0,0,0,0), (11471,2,1,139,223), (11496,3,3,503,1627), (11512,1,3,10711,67), (11515,3,4,1291,67), (11538,7,6,131,223), (11581,1,4,79,4919), (11630,1,1,719,2143), (11632,1,1,211,1499), (11643,2,13,83,227), (11656,0,0,0,0), (11664,6,4,67,443), (11682,2,1,6359,599), (11721,1,9,223,67), (11729,1,3,131,79), (11753,0,0,0,0), (11768,3,4,71,467)],
   [(11773,1,3,307,10111), (11779,2,2,5879,227), (11804,3,2,67,1787), (11809,2,5,83,79), (11815,4,7,443,83), (11825,2,1,131,10223), (11841,6,2,191,67), (11847,2,1,1319,6911), (11868,0,0,0,0), (11884,10,2,1327,71), (11898,4,2,1123,347), (11914,0,0,0,0), (11938,1,10,5807,991), (11945,1,2,71,79), (11957,2,1,199,67), (11987,8,2,619,5011), (11988,3,6,131,383), (12003,3,11,647,907), (12011,1,5,239,383), (12024,5,1,9103,67), (12040,1,1,127,79), (12056,2,1,107,163), (12061,4,4,2087,1483), (12086,3,1,439,139), (12105,3,1,3527,199)],
   [(12129,1,5,271,239), (12147,3,7,179,83), (12166,1,2,5119,547), (12196,2,16,1979,151), (12202,3,6,2099,719), (12220,2,1,431,7927), (12222,2,2,1867,163), (12228,1,2,2591,271), (12239,1,1,139,883), (12246,3,1,107,463), (12288,9,8,127,503), (12314,4,2,271,223), (12316,4,3,79,67), (12338,0,0,0,0), (12340,2,2,2339,79), (12363,3,1,251,223), (12380,2,2,3347,283), (12400,0,0,0,0), (12405,1,2,103,2207), (12407,0,0,0,0), (12411,6,4,4027,79), (12437,7,2,359,139), (12499,1,1,487,1783), (12504,3,1,14759,12211), (12523,2,2,1423,71)],
   [(12525,3,6,439,5639), (12541,3,2,67,131), (12542,3,4,263,347), (12546,6,15,223,151), (12547,2,1,67,1259), (12556,1,1,107,5483), (12578,0,0,0,0), (12599,4,5,827,79), (12615,8,5,7759,163), (12651,2,3,431,67), (12664,1,3,911,3191), (12718,1,1,3803,2879), (12719,0,0,0,0), (12737,2,1,227,2939), (12744,2,1,3163,727), (12755,4,4,139,131), (12761,1,1,1283,67), (12823,4,6,10799,2659), (12824,2,3,71,3727), (12828,1,1,83,67), (12836,1,2,223,179), (12871,1,1,3559,163), (12946,8,1,487,383), (12953,2,1,1483,1667), (12965,5,2,67,787)],
   [(12970,1,1,11887,4943), (12995,0,0,0,0), (13000,2,8,139,283), (13019,1,6,947,271), (13026,12,4,127,199), (13043,2,4,163,79), (13063,8,1,239,3527), (13094,6,1,83,307), (13106,2,1,14011,127), (13115,1,8,587,263), (13131,2,1,7687,1499), (13136,1,9,7963,1231), (13137,2,1,83,1187), (13142,1,1,1319,179), (13167,0,0,0,0), (13168,1,4,67,1283), (13184,8,2,1319,751), (13204,6,3,163,883), (13228,4,6,71,103), (13254,1,3,1759,67), (13301,1,2,131,307), (13308,1,1,307,1811), (13309,7,3,10499,79), (13327,1,2,1031,131), (13330,0,0,0,0)],
   [(13345,1,1,1103,103), (13346,2,3,907,823), (13402,10,1,491,71), (13413,3,1,491,4451), (13419,3,2,467,103), (13445,1,1,239,107), (13486,5,3,311,83), (13490,0,0,0,0), (13512,3,2,463,283), (13518,2,1,479,3467), (13529,1,6,179,167), (13536,5,2,71,263), (13538,1,2,103,127), (13555,1,3,191,127), (13559,3,4,191,83), (13591,5,2,271,1787), (13602,4,2,251,6883), (13604,0,0,0,0), (13622,3,4,2551,2287), (13655,3,3,83,151), (13677,1,3,5527,307), (13680,0,0,0,0), (13684,1,3,239,103), (13703,2,3,5503,311), (13726,5,4,283,67)],
   [(13727,12,8,1051,607), (13747,2,2,71,9419), (13774,10,5,251,5087), (13789,4,2,7487,4019), (13794,0,0,0,0), (13813,0,0,0,0), (13870,0,0,0,0), (13883,12,5,103,263), (13886,3,6,467,107), (13889,0,0,0,0), (13935,1,2,3851,499), (13941,1,2,6427,331), (13966,1,1,947,739), (14004,1,2,71,83), (14008,1,4,827,127), (14009,4,8,71,6311), (14027,1,5,347,443), (14032,4,1,151,139), (14051,3,5,991,83), (14090,1,2,2003,359), (14118,3,5,2803,251), (14126,3,6,103,283), (14149,3,4,67,79), (14150,1,3,151,83), (14187,1,3,163,2311)],
   [(14193,0,0,0,0), (14223,2,3,223,443), (14233,7,1,991,2351), (14260,0,0,0,0), (14267,1,5,79,347), (14285,2,7,487,67), (14288,0,0,0,0), (14290,2,2,607,4283), (14316,6,3,631,83), (14328,1,2,4463,191), (14333,6,7,71,3823), (14384,0,0,0,0), (14389,5,1,307,151), (14405,1,3,83,103), (14408,2,1,4987,107), (14421,0,0,0,0), (14448,1,1,1103,263), (14494,2,3,103,79), (14497,0,0,0,0), (14505,1,2,547,7351), (14525,2,1,331,823), (14563,8,6,191,3187), (14577,1,3,283,1171), (14591,3,6,647,911), (14593,1,1,631,223)],
   [(14599,2,8,71,347), (14617,1,1,1427,251), (14620,1,1,223,1667), (14636,2,2,307,3251), (14641,3,6,103,1847), (14666,4,1,643,439), (14687,0,0,0,0), (14703,4,3,547,179), (14706,0,0,0,0), (14735,5,5,79,1559), (14739,3,2,131,3719), (14740,6,1,283,10903), (14765,2,1,3919,1831), (14776,1,5,67,307), (14782,0,0,0,0), (14826,1,2,2791,599), (14858,0,0,0,0), (14878,5,1,239,3359), (14907,8,1,13327,4507), (14918,3,4,239,383), (14948,4,2,127,503), (14974,3,1,8923,263), (14986,1,3,83,2399), (14993,4,1,83,103), (15007,2,6,227,239)],
   [(15033,4,1,199,547), (15066,0,0,0,0), (15079,4,2,163,71), (15084,2,2,13883,6863), (15115,2,8,223,167), (15136,1,1,79,2347), (15152,1,13,83,199), (15163,5,2,3359,179), (15188,1,1,1559,1979), (15189,4,2,13967,127), (15210,2,2,4519,283), (15231,1,4,107,8059), (15249,0,0,0,0), (15256,6,1,71,359), (15298,1,3,2903,751), (15299,6,6,491,1303), (15314,0,0,0,0), (15322,2,4,2683,4003), (15329,3,3,587,1307), (15330,3,8,283,79), (15351,1,8,863,131), (15367,2,4,787,167), (15372,4,1,331,419), (15387,0,0,0,0), (15395,5,1,167,499)],
   [(15408,4,4,83,1327), (15409,0,0,0,0), (15416,6,6,67,71), (15419,4,3,67,179), (15437,7,1,211,79), (15440,6,4,1291,431), (15470,6,6,191,607), (15507,1,5,3583,9743), (15513,1,1,67,271), (15550,2,1,9631,307), (15576,3,1,14071,4903), (15580,0,0,0,0), (15596,1,2,127,331), (15623,2,6,4999,499), (15625,1,3,439,7411), (15674,2,1,367,71), (15679,6,2,571,6079), (15698,3,1,263,8431), (15701,1,2,103,479), (15705,2,5,79,331), (15738,2,3,199,1487), (15771,8,1,163,883), (15795,2,2,2447,431), (15821,4,1,67,2411), (15837,1,3,9551,79)],
   [(15845,6,2,251,2131), (15846,0,0,0,0), (15864,2,7,307,367), (15867,9,3,103,67), (15881,2,6,719,503), (15883,5,4,499,83), (15889,7,8,2339,6563), (15910,5,1,163,67), (15919,2,4,139,1063), (15926,1,1,79,1307), (15956,2,3,271,179), (15962,0,0,0,0), (15980,1,5,107,619), (15998,0,0,0,0), (15999,1,6,3163,619), (16006,2,1,10079,179), (16030,4,3,3191,9151), (16048,2,1,1103,1051), (16055,0,0,0,0), (16066,2,2,359,419), (16082,6,4,83,211), (16092,3,2,67,227), (16098,2,4,67,887), (16103,5,6,2687,8467), (16128,3,2,251,211)],
   [(16139,3,1,163,83), (16208,2,6,83,67), (16264,0,0,0,0), (16288,3,6,379,83), (16311,3,3,83,79), (16354,1,13,167,0), (16429,4,2,1163,191), (16454,0,0,0,0), (16478,2,7,307,3527), (16479,1,6,79,839), (16541,1,5,499,83), (16546,4,2,163,227), (16588,2,4,151,379), (16589,2,2,887,331), (16612,1,2,127,103), (16620,2,1,659,163), (16631,1,2,71,2239), (16638,2,3,11923,823), (16687,1,7,139,1103), (16693,1,3,443,359), (16706,2,2,83,167), (16717,1,1,151,467), (16724,6,3,179,139), (16756,6,2,67,347), (16760,2,7,103,179)],
   [(16797,6,4,139,2111), (16803,1,1,331,83), (16847,3,1,107,103), (16865,4,3,251,1031), (16870,1,1,1163,563), (16899,2,4,223,227), (16908,1,1,839,239), (16913,1,1,6451,4463), (16985,2,1,443,3467), (16988,0,0,0,0), (17007,1,8,271,1523), (17012,1,6,5683,67), (17042,11,2,17827,1103), (17061,1,4,83,103), (17062,0,0,0,0), (17085,2,1,107,307), (17100,0,0,0,0), (17135,0,0,0,0), (17136,1,3,443,3307), (17148,1,3,199,10331), (17157,0,0,0,0), (17173,2,4,331,827), (17176,0,0,0,0), (17178,4,10,4987,239), (17179,1,3,3547,107)],
   [(17184,1,1,191,467), (17210,2,1,211,643), (17216,3,2,103,587), (17221,6,1,599,547), (17246,1,4,103,1231), (17252,0,0,0,0), (17270,1,6,71,311), (17272,3,1,563,163), (17277,2,2,227,727), (17296,0,0,0,0), (17319,0,0,0,0), (17320,2,6,3391,463), (17350,2,1,479,2447), (17364,1,12,5351,0), (17372,2,3,547,167), (17388,0,0,0,0), (17393,1,3,83,107), (17437,2,4,5039,127), (17444,2,3,163,2027), (17455,8,5,79,107), (17491,12,1,179,79), (17534,5,4,107,503), (17550,4,1,3079,83), (17571,5,5,139,443), (17575,0,0,0,0)],
   [(17578,6,1,431,191), (17597,2,7,239,499), (17651,0,0,0,0), (17700,3,8,67,79), (17726,2,4,139,107), (17759,2,3,79,647), (17768,1,1,8707,547), (17769,1,1,367,191), (17792,5,4,4451,83), (17811,1,8,587,283), (17836,2,2,239,5039), (17867,5,1,71,263), (17888,3,6,83,1987), (17904,3,2,151,107), (17910,2,3,491,71), (17915,6,5,131,179), (17947,2,3,151,223), (17954,1,1,2467,1667), (17977,6,4,179,1447), (17983,1,2,227,127), (18020,1,1,6703,1163), (18027,2,2,467,179), (18050,0,0,0,0), (18069,0,0,0,0), (18072,9,2,9491,67)],
   [(18074,3,6,811,4679), (18087,3,1,71,163), (18088,0,0,0,0), (18093,3,6,347,739), (18103,7,1,127,239), (18113,2,2,131,5303), (18124,0,0,0,0), (18160,3,2,283,683), (18168,2,3,251,643), (18189,3,1,1031,2207), (18192,5,4,163,211), (18210,1,3,227,443), (18229,3,1,71,431), (18265,2,1,211,463), (18275,5,2,199,139), (18278,0,0,0,0), (18302,6,2,9547,1999), (18328,2,4,647,239), (18358,1,5,167,7867), (18370,3,6,67,139), (18375,1,8,79,263), (18401,2,1,491,131), (18426,7,2,4363,499), (18447,4,5,4219,479), (18463,2,1,863,83)],
   [(18474,4,1,103,107), (18499,3,4,2099,163), (18500,1,11,3571,0), (18511,2,11,103,0), (18536,3,5,631,283), (18547,4,3,107,67), (18567,1,1,419,127), (18576,3,1,127,163), (18605,3,10,463,167), (18610,2,4,367,6247), (18619,1,1,71,139), (18633,1,1,139,251), (18635,1,1,491,2111), (18641,3,3,311,179), (18659,3,4,151,139), (18662,0,0,0,0), (18678,4,7,607,2207), (18714,1,6,2687,263), (18745,0,0,0,0), (18772,0,0,0,0), (18777,5,4,3767,251), (18782,3,5,227,83), (18800,3,3,131,607), (18868,1,4,607,223), (18887,8,5,223,251)],
   [(18891,1,2,227,887), (18892,2,1,491,6907), (18934,1,7,131,3967), (18949,3,3,179,67), (18960,7,2,251,131), (18977,2,1,139,379), (19009,3,1,227,107), (19016,2,3,1571,67), (19053,1,1,83,223), (19082,4,1,107,71), (19089,4,6,271,67), (19101,2,2,127,179), (19106,7,1,151,191), (19126,1,1,491,67), (19157,5,4,1531,1723), (19168,6,1,67,1327), (19200,2,1,443,6079), (19202,1,1,1451,127), (19230,4,8,499,71), (19254,4,5,2543,191), (19267,3,5,1511,523), (19273,1,10,571,167), (19278,8,2,107,67), (19293,5,1,1607,83), (19310,6,7,1091,67)],
   [(19340,1,3,4231,1223), (19341,2,2,10007,443), (19364,3,6,12347,1019), (19390,2,5,5531,1699), (19393,4,2,127,103), (19458,0,0,0,0), (19463,3,1,227,823), (19479,1,2,263,67), (19482,2,2,127,83), (19508,16,1,523,71), (19512,1,2,103,5119), (19549,1,11,883,0), (19555,3,1,79,571), (19581,4,3,367,227), (19592,0,0,0,0), (19599,2,2,283,103), (19622,2,2,647,1783), (19627,0,0,0,0), (19654,0,0,0,0), (19665,0,0,0,0), (19667,1,1,67,199), (19672,2,7,139,2551), (19685,0,0,0,0), (19691,7,4,983,1303), (19696,2,6,6311,2503)],
   [(19716,0,0,0,0), (19721,12,1,79,71), (19740,3,9,223,587), (19747,0,0,0,0), (19758,2,1,1451,107), (19769,3,1,643,1723), (19780,0,0,0,0), (19790,6,3,1667,1571), (19813,2,6,79,131), (19857,4,1,463,619), (19863,2,1,127,67), (19900,1,1,859,1987), (19909,3,2,4211,5683), (19921,1,2,3067,1283), (19925,2,2,251,367), (19931,0,0,0,0), (19952,1,7,911,199), (19968,1,10,71,0), (20022,8,4,211,179), (20026,0,0,0,0), (20048,3,1,607,3823), (20060,1,3,379,139), (20071,3,4,431,71), (20072,1,2,211,839), (20098,6,1,2423,79)],
   [(20108,1,5,491,4507), (20134,2,3,5323,367), (20140,0,0,0,0), (20145,5,2,83,1063), (20189,2,5,863,71), (20210,4,3,211,163), (20263,0,0,0,0), (20275,2,6,83,347), (20286,0,0,0,0), (20296,2,8,10831,719), (20306,2,3,1523,2887), (20323,1,1,71,3583), (20330,0,0,0,0), (20348,8,1,107,4271), (20372,2,1,3271,83)]].flatten),
  (13553, [(13547,6,2,167,179)]),
  (13561, [(2852,2,4,67,3271), (13547,9,2,127,43), (17043,2,1,211,2099)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1808_ok : Checked (Cleared 34 20386 621618713 checks part1808) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1824 : List Entry := [
  (13567, []),
  (13577, []),
  (13589, [(14012,5,3,251,691)]),
  (13591, [(14260,2,5,12487,67)]),
  (13597, [(1767,3,1,331,179)]),
  (13609, [(874,2,2,211,1187), (1265,6,3,19,71), (2714,1,1,9319,503), (5014,5,2,1787,151), (6555,1,1,1231,151), (6992,2,1,251,2971), (7866,4,3,131,179), (8303,1,5,67,139), (11799,1,2,9871,179), (12331,7,7,503,127), (13110,5,1,6791,1451), (13680,1,1,379,1091), (15732,2,4,131,1031), (16473,1,2,223,239), (16682,0,0,0,0), (16777,12,2,23,191), (18354,4,9,59,283)]),
  (13613, [(8170,5,1,103,631), (12502,2,1,367,71), (13547,1,2,2467,79), (14136,3,2,131,967), (14421,2,4,1187,179), (14988,1,1,383,619)]),
  (13619, [(17575,1,3,167,67)]),
  (13627, [(10450,2,1,739,659), (13091,8,2,103,2663), (13547,1,1,199,251)]),
  (13633, [(10511,2,3,103,179), (13547,1,1,223,67)]),
  (13649, [(2945,1,2,11423,23), (17974,3,4,167,131)]),
  (13661, [(1457,2,3,431,179), (8600,1,6,479,2683), (12121,3,7,71,227), (18791,0,0,0,0)]),
  (13669, [(7543,3,2,71,31), (13547,4,2,131,751)]),
  (13679, [(1178,4,6,47,251), (17081,4,1,23,3739)]),
  (13681, [(8418,1,5,83,71), (13110,3,1,347,199), (14421,4,6,367,47), (19527,4,2,1427,191)]),
  (13687, [(17917,8,12,10079,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1824_ok : Checked (Cleared 34 20386 621618713 checks part1824) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1840 : List Entry := [
  (13691, []),
  (13693, [(1328,2,1,419,79), (5518,2,3,419,191)]),
  (13697, [(8740,2,2,1039,2851), (13110,2,3,739,139)]),
  (13709, [(2064,6,1,4127,643)]),
  (13711, [(4838,7,2,223,463), (13547,8,4,167,487), (19665,1,1,211,43)]),
  (13721, [(5130,2,3,1511,883), (5681,1,1,311,67), (13471,2,1,79,131), (13547,2,2,719,79)]),
  (13723, [(13547,3,1,751,211)]),
  (13729, [(5890,4,1,223,107), (8487,2,3,79,331), (9614,7,1,107,383)]),
  (13733, [(874,5,1,967,1567), (989,1,1,139,6011), (2242,8,1,251,383), (2907,1,1,79,179), (3572,1,1,863,83), (3667,3,3,2207,199), (4725,1,1,751,1459), (4997,1,4,8179,23), (5567,4,1,2311,239), (5681,6,1,271,1223), (7448,1,3,1123,199), (7809,4,11,1307,499), (7843,0,0,0,0), (10051,2,1,1579,499), (10764,3,2,9067,499), (11172,1,2,9371,199), (12293,3,4,67,283), (12654,14,1,43,107), (16530,2,4,67,739), (18354,4,7,151,1427), (19296,2,8,83,2719)]),
  (13751, [(3260,4,5,383,1627), (20026,2,5,3583,4679)]),
  (13757, [(9269,1,1,4567,167), (13547,6,1,6703,1163)]),
  (13759, [(16399,1,1,1699,607)]),
  (13763, [(3059,1,1,47,7927), (6555,1,4,67,251), (17271,1,2,151,11783), (18259,1,7,3391,107)]),
  (13777, [(2356,13,10,307,4483), (2679,2,5,131,547), (3895,1,1,859,11783), (5890,3,4,71,4483), (8300,1,4,67,3803), (10106,1,2,571,1019), (11780,7,2,167,4483), (18259,6,5,151,211)]),
  (13781, [(16739,1,2,2707,3323)]),
  (13789, [(13547,1,2,1607,4519)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1840_ok : Checked (Cleared 34 20386 621618713 checks part1840) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1856 : List Entry := [
  (13799, [(13547,3,1,991,71)]),
  (13807, [(6262,3,2,311,19), (10925,5,3,191,139), (19964,2,4,179,1103)]),
  (13813, [(10672,3,5,311,1867)]),
  (13829, [(6479,1,3,83,239), (13110,7,1,2267,331), (13547,2,2,463,71), (19665,1,1,139,131)]),
  (13831, [(18791,3,8,127,251)]),
  (13841, [(9424,1,1,43,179), (16492,5,2,307,1319)]),
  (13859, [(12236,2,1,571,10399), (12276,7,1,1307,359), (13547,3,1,79,107), (13984,5,6,199,911)]),
  (13861, [(13243,1,1,151,2423)]),
  (13873, [(12121,3,3,67,8179)]),
  (13877, [(13547,1,8,827,71), (17442,9,3,311,223)]),
  (13879, [(13547,1,2,3019,79), (17595,6,9,367,1979), (18411,2,5,127,599)]),
  (13883, []),
  (13901, [(14725,5,1,1999,1783)]),
  (13903, [(4487,2,1,827,2879)]),
  (13907, [(4807,1,1,107,67)]),
  (13913, [(7682,2,6,751,83), (12834,1,7,19,211), (16625,2,1,239,331)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1856_ok : Checked (Cleared 34 20386 621618713 checks part1856) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1872 : List Entry := [
  (13921, []),
  (13927, [(155,8,3,991,271), (3841,3,1,71,467), (11408,3,4,263,71)]),
  (13931, [(943,11,3,431,3307), (2185,2,2,151,743), (3059,17,1,83,131), (13547,1,6,43,103), (15295,5,6,4919,107), (15686,5,3,2467,19)]),
  (13933, [(18677,2,12,59,0), (19095,2,6,4679,479)]),
  (13961, [(3724,3,2,283,107), (4685,4,2,739,7883), (7557,2,1,1579,127), (11628,1,1,1303,2287), (12369,1,1,8443,131), (13414,2,3,83,6967), (13585,3,1,599,2459), (14136,4,4,619,1423)]),
  (13963, []),
  (13967, [(713,2,3,347,107), (1767,4,7,79,631), (2356,2,2,71,1279), (8284,1,5,5347,1831), (13547,2,5,151,1091)]),
  (13997, [(7866,2,4,347,491)]),
  (13999, [(17112,1,1,659,1451)]),
  (14009, [(12236,9,2,167,239)]),
  (14011, [(9269,8,1,1423,199), (19228,1,12,107,0)]),
  (14017, [(2128,3,1,479,47), (3534,3,3,71,6899), (10013,4,4,431,67), (17480,2,2,719,67)]),
  (14029, [(20102,2,2,643,2711)]),
  (14033, [(9614,5,1,367,419), (10764,3,3,2063,1279), (16123,2,1,83,107)]),
  (14041, [(1426,2,2,151,131), (8335,1,2,83,167), (9453,3,4,419,571), (14973,3,4,487,103), (18724,4,1,4723,467)]),
  (14051, [(3335,2,2,479,607)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1872_ok : Checked (Cleared 34 20386 621618713 checks part1872) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1888 : List Entry := [
  (14057, [(9269,2,2,13883,83)]),
  (14071, [(13547,6,6,139,271)]),
  (14081, []),
  (14083, [(7749,6,2,163,191), (9861,3,3,67,311), (13547,3,1,419,71), (14595,1,3,743,347)]),
  (14087, [(5092,3,2,71,5503), (13547,8,1,2347,1063), (20140,1,2,1487,127)]),
  (14101, [(6479,1,4,7243,347), (7657,6,4,43,3803), (10718,1,6,71,199)]),
  (14107, [(4427,2,4,283,367), (16760,1,8,103,179)]),
  (14117, [(2116,2,1,571,127), (6665,9,2,79,5399), (9804,0,0,0,0), (12121,5,3,3203,827), (16652,5,3,2459,1499), (16716,3,3,131,1151)]),
  (14129, [(13547,2,1,103,211)]),
  (14137, [(13113,3,5,1619,239)]),
  (14141, [(13547,1,3,1931,47)]),
  (14143, [(1311,3,4,223,1259)]),
  (14149, [(12236,1,1,367,6959), (12834,1,1,919,239)]),
  (14153, [(4123,2,1,2503,599), (7843,9,2,263,103), (14973,1,2,71,139)]),
  (14159, [(12213,20,1,103,227), (13908,1,2,311,2063)]),
  (14173, [(1878,1,4,3343,7951), (17518,1,2,71,139)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1888_ok : Checked (Cleared 34 20386 621618713 checks part1888) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1904 : List Entry := [
  (14177, [(17825,3,3,67,239)]),
  (14197, [(5681,2,9,83,71), (13528,2,5,239,191), (13547,1,1,59,919), (16492,4,2,47,347)]),
  (14207, [(20119,2,2,547,1283)]),
  (14221, []),
  (14233, [(4123,1,2,443,1471), (11408,1,4,311,431), (13547,1,2,199,587), (16169,1,6,4051,83), (19251,1,4,5851,4051)]),
  (14237, [(418,5,7,1583,331), (589,11,2,563,751), (2852,0,0,0,0), (3192,3,4,2459,283), (11408,0,0,0,0)]),
  (14243, []),
  (14249, [(12834,1,1,6367,5927), (14858,2,1,79,179)]),
  (14251, [(13547,4,2,103,419)]),
  (14269, [(4371,5,3,283,107), (5485,7,10,443,2027), (5704,1,3,1579,1223), (7130,2,5,8467,8803)]),
  (14281, [(2945,1,1,4463,83), (12236,3,13,211,83), (13547,1,3,151,71)]),
  (14293, []),
  (14303, [(13376,1,1,163,2143), (13547,4,1,359,67)]),
  (14317, [(1935,4,7,47,7523), (2322,3,16,67,6287)]),
  (14321, [(11419,1,1,331,179)]),
  (14323, [(6014,6,8,139,151)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1904_ok : Checked (Cleared 34 20386 621618713 checks part1904) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1920 : List Entry := [
  (14327, [(13547,3,7,211,9403)]),
  (14341, [(1767,9,7,71,79), (19836,1,3,23,1879)]),
  (14347, [(3496,2,1,211,107), (6992,1,1,211,439), (19964,7,2,1979,499)]),
  (14353, [(228,1,1,107,67), (437,3,1,8999,1831), (529,2,2,487,163), (1679,1,2,2039,307), (1748,3,7,647,239), (4370,2,4,4231,307), (4991,0,0,0,0), (6555,1,3,443,131), (7866,3,1,947,67), (9614,3,1,139,211), (9937,4,1,563,107), (9975,6,2,503,127), (10488,2,6,859,1303), (10735,1,1,17747,3659), (10925,2,18,227,491), (14053,1,4,11699,239), (14927,3,3,199,1187), (15691,6,4,347,131), (15732,5,4,379,1303), (16749,1,1,139,619), (17062,2,2,139,6271), (17917,1,2,491,71), (20026,0,0,0,0)]),
  (14369, [(6574,1,3,139,6199)]),
  (14383, [(8556,1,7,251,179), (10695,1,1,727,67), (12259,2,1,71,643), (16182,3,6,139,167), (16492,0,0,0,0), (19665,0,0,0,0)]),
  (14387, [(10695,5,1,383,367)]),
  (14389, [(11408,1,1,479,7151), (20026,1,1,251,2591)]),
  (14401, [(7657,2,1,479,191), (17089,1,1,2411,19)]),
  (14407, []),
  (14411, [(1813,1,2,79,43), (19871,2,3,379,8231)]),
  (14419, []),
  (14423, []),
  (14429, [(8835,5,1,67,907), (12857,1,3,79,383), (13547,4,1,139,3187), (15808,3,1,811,83)]),
  (14431, [(13547,2,4,239,4967)]),
  (14437, [(12369,4,5,331,8999)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1920_ok : Checked (Cleared 34 20386 621618713 checks part1920) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1936 : List Entry := [
  (14447, [(5244,2,1,71,31), (8556,2,4,367,5927)]),
  (14449, [(437,1,7,599,1223), (15128,4,1,10627,199)]),
  (14459, [(7378,10,6,263,127), (8878,5,7,67,223), (11913,0,0,0,0), (19021,3,2,331,71)]),
  (14461, [(9709,2,1,179,1091), (14315,1,1,3331,67)]),
  (14477, [(437,2,2,71,67), (874,1,1,71,67), (920,6,10,571,79), (1311,1,1,239,4943), (3496,5,5,331,2179), (4465,3,1,83,107), (5244,4,8,311,859), (5612,5,1,223,83), (7258,7,4,223,643), (7410,2,7,2791,503), (8284,1,1,127,919), (8740,2,2,331,2179), (9500,5,1,67,2143), (10488,2,4,311,859), (10925,4,5,431,79), (11799,1,1,107,823), (11891,2,8,67,503), (13585,1,2,379,307), (13832,1,4,107,151), (14145,2,1,179,503), (16376,3,5,1987,79), (17480,1,1,331,2179), (18032,2,2,811,379), (18791,5,2,71,163), (20102,2,1,83,79)]),
  (14479, [(2717,1,1,67,31), (10833,11,1,67,863), (18492,1,2,251,83), (19504,3,9,107,199)]),
  (14489, [(8797,1,3,103,283), (17081,5,1,887,359)]),
  (14503, [(12857,3,1,1367,71), (17480,2,1,179,12919)]),
  (14513, [(1807,2,1,367,347), (2432,4,1,1907,1667), (3344,3,1,79,14251), (5890,6,2,3607,1979), (6016,4,3,283,383), (7030,1,2,79,67), (10057,2,2,907,3911), (10106,1,2,131,619), (10545,3,1,9511,2939), (10583,1,6,251,8831), (11229,1,6,71,691), (14915,2,1,4159,131), (19437,1,4,227,239), (20220,4,2,71,547)]),
  (14519, []),
  (14533, [(6555,8,1,5791,383), (12121,3,5,263,307), (13110,4,6,5791,47), (16074,4,1,751,787)]),
  (14537, [(1786,7,1,59,251), (12673,1,6,1091,151)]),
  (14543, [(5518,2,1,263,163), (19251,1,11,14207,907), (19481,1,3,131,19)]),
  (14549, [(1311,3,1,31,1283), (1748,5,2,103,67), (4997,5,1,227,491), (13547,10,5,43,307), (18069,1,5,71,151), (18354,2,1,607,71)]),
  (14551, []),
  (14557, [(8892,1,1,199,347)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1936_ok : Checked (Cleared 34 20386 621618713 checks part1936) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1952 : List Entry := [
  (14561, [(1976,2,5,43,311)]),
  (14563, [(257,1,1,307,23)]),
  (14591, [(1159,2,2,67,659), (3534,3,6,2879,179), (8678,4,2,4591,79), (13547,8,2,739,467)]),
  (14593, [(13547,2,1,1163,47)]),
  (14611, [(310,3,3,139,1103)]),
  (14617, [(1426,1,1,1787,3251), (6913,5,1,7703,467), (7728,1,2,67,139), (13547,1,5,439,2707), (17043,1,4,599,11587), (19228,5,13,12619,0)]),
  (14621, []),
  (14627, [(4807,1,2,103,13883), (6992,1,1,83,439), (9614,4,1,67,13883), (10757,1,2,12227,71), (19228,2,3,67,683)]),
  (14629, [(13547,1,1,131,1451)]),
  (14633, [(5681,4,1,359,1031), (10137,8,5,523,167), (19152,1,5,131,1951)]),
  (14639, [(4574,1,2,11159,127)]),
  (14653, []),
  (14657, [(13547,8,1,659,163)]),
  (14669, [(1957,4,3,479,163)]),
  (14683, [(152,1,2,5059,167), (9177,1,1,83,227), (10488,5,15,239,127), (13547,2,1,107,163)]),
  (14687, [(682,8,2,263,79), (12121,1,3,1559,83), (20325,3,3,12211,419)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1952_ok : Checked (Cleared 34 20386 621618713 checks part1952) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1968 : List Entry := [
  (14699, [(5239,2,3,719,271)]),
  (14713, []),
  (14717, []),
  (14723, [(13547,1,2,271,6911)]),
  (14731, [(3059,8,2,563,8839), (15200,1,1,191,823)]),
  (14737, [(13547,1,4,3719,67)]),
  (14741, []),
  (14747, []),
  (14753, [(2622,4,1,67,1451), (6371,6,3,67,107), (8556,1,1,7639,1823), (9641,4,5,191,19), (11799,1,3,347,3643)]),
  (14759, [(18753,3,3,211,43)]),
  (14767, [(9177,2,2,419,3727), (19665,2,1,83,59)]),
  (14771, []),
  (14779, []),
  (14783, [(6545,2,2,2699,127)]),
  (14789, [(6634,2,1,3191,3347), (7600,1,2,4139,2467), (8835,1,2,811,223), (9424,5,2,5683,163), (11191,1,1,103,4723), (11735,1,5,211,607), (12958,4,6,3571,107), (13795,8,1,359,163), (14459,1,2,383,3539), (14706,3,2,463,227), (17081,11,1,1879,67), (18259,9,4,947,251)]),
  (14797, [(437,1,6,43,1223)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1968_ok : Checked (Cleared 34 20386 621618713 checks part1968) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part1984 : List Entry := [
  (14809, [(6992,3,5,1163,743), (13547,2,1,4759,1039), (13984,2,5,67,6047), (14136,5,3,79,3803), (19228,1,3,12619,1031), (20026,1,2,167,179)]),
  (14813, [(19182,3,2,67,163)]),
  (14821, [(2185,1,2,271,11519), (4370,1,1,859,11519)]),
  (14827, [(817,4,2,3019,1319), (11191,6,1,107,47), (17043,2,3,211,1619)]),
  (14831, [(8835,5,1,67,2087), (12369,3,1,419,499)]),
  (14843, [(589,5,3,107,163), (2231,8,1,251,131), (11153,3,1,127,199)]),
  (14849, [(437,2,10,239,563), (1656,5,9,3331,1259), (1710,1,3,103,1187), (1957,1,1,1091,1019), (2109,3,2,563,71), (2185,1,2,1759,563), (2679,3,1,6067,131), (4731,1,2,107,227), (4997,7,2,103,787), (5014,2,1,131,1019), (6992,3,3,167,127), (7475,2,1,139,79), (7695,3,3,467,991), (8050,9,1,7951,131), (9177,1,1,83,12163), (10488,1,1,967,151), (10925,1,2,571,67), (10986,4,3,67,719), (11362,4,4,83,3391), (11761,4,2,59,1447), (14858,5,5,79,547), (16905,4,1,283,163), (17480,3,1,71,443), (17537,7,8,251,163), (17894,3,14,607,0), (18924,2,3,2447,467), (20102,1,1,1879,131)]),
  (14851, [(4465,7,1,67,131), (7657,1,4,859,107), (11088,1,3,67,227)]),
  (14857, [(16875,1,5,5179,271), (20102,1,1,743,43)]),
  (14867, [(5377,5,2,467,727), (10602,14,9,631,2131)]),
  (14869, []),
  (14873, [(7130,6,4,4339,103)]),
  (14879, [(2926,1,2,43,283)]),
  (14881, [(1515,9,2,239,7243), (2831,4,1,331,587), (5301,3,1,1427,431), (6099,2,1,787,2099), (9424,3,2,463,9619), (11480,1,2,211,2467), (13547,0,0,0,0), (15903,1,1,1427,491), (17038,8,3,1823,307), (17631,6,3,251,67)]),
  (14887, [(1178,3,4,47,79), (13547,3,5,83,43)]),
  (14891, [(8246,7,2,67,1723), (10051,2,5,211,239)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part1984_ok : Checked (Cleared 34 20386 621618713 checks part1984) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2000 : List Entry := [
  (14897, [(12255,10,1,167,47), (17081,4,2,103,131), (20056,7,5,419,151)]),
  (14921, [(3933,7,2,2083,907), (4278,3,1,1459,19), (14858,1,2,59,139), (16399,3,10,67,139), (19734,1,1,3907,83)]),
  (14923, []),
  (14929, [(13547,1,1,139,107), (14421,2,2,3559,127)]),
  (14939, [(7429,2,6,47,4691), (14858,1,3,47,4691)]),
  (14941, [(13547,1,4,607,479)]),
  (14947, [(13547,3,4,383,47)]),
  (14951, [(13547,4,3,83,43)]),
  (14953, [(5704,2,1,151,5479), (5934,7,1,15643,419), (15996,3,11,131,647), (17825,5,9,107,199)]),
  (14957, [(2047,8,1,2843,743), (6578,1,4,2267,659), (11935,1,6,859,83)]),
  (14969, [(589,1,1,211,443)]),
  (14981, []),
  (14983, [(10488,1,3,79,6091)]),
  (15013, [(3534,1,1,163,103), (13547,1,2,151,47)]),
  (15017, []),
  (15031, [(3534,2,1,67,239), (6992,10,2,71,43), (8303,3,6,3691,2939), (9798,7,2,691,199)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2000_ok : Checked (Cleared 34 20386 621618713 checks part2000) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2016 : List Entry := [
  (15053, [(14725,2,1,23,179)]),
  (15061, [(4397,2,6,71,191)]),
  (15073, [(13547,2,2,379,263)]),
  (15077, [(3082,1,2,103,359), (8740,2,2,71,1487), (8804,1,1,107,1063)]),
  (15083, [(4712,3,7,151,83)]),
  (15089, [(18354,3,3,271,103)]),
  (15091, [(15732,1,3,71,1523)]),
  (15097, [(1311,3,3,787,251), (1832,4,5,67,83), (2622,6,4,167,83), (3743,5,15,1091,107), (3772,1,6,631,911), (4807,5,1,47,179), (5244,3,2,167,83), (5378,1,5,167,103), (7429,1,2,5443,227), (7619,4,1,43,199), (9728,5,1,1367,131), (10488,7,1,179,83), (11799,3,1,491,223), (12255,3,2,347,223), (13984,5,2,131,607), (13999,2,5,127,19), (17480,2,4,1187,5827), (19133,1,3,71,1291)]),
  (15101, [(667,1,4,1151,12491), (6403,1,2,71,467)]),
  (15107, [(8901,1,7,79,151), (20016,1,4,2063,199)]),
  (15121, []),
  (15131, [(13129,2,1,251,2011)]),
  (15137, [(13547,1,8,43,227)]),
  (15139, [(7144,1,2,2999,1423), (13984,2,12,43,3931), (17993,8,4,2819,179), (18791,2,2,131,599), (19855,1,10,179,283)]),
  (15143, [(7912,2,5,131,191), (9269,13,6,16979,479), (11868,7,3,4271,2659), (13915,5,1,7159,743), (17917,0,0,0,0), (20220,3,3,71,547)]),
  (15149, [(8625,1,1,71,827), (13547,5,1,10079,2239)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2016_ok : Checked (Cleared 34 20386 621618713 checks part2016) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2032 : List Entry := [
  (15157, [(6479,1,2,83,67), (7161,2,4,71,151), (8265,1,4,127,2027), (11191,6,2,71,7919), (11476,1,3,223,191), (14725,3,10,383,367), (15314,1,2,5107,131), (17081,2,2,331,787), (18352,2,3,251,191), (19171,6,1,727,1831)]),
  (15161, [(3287,2,14,19391,683), (3964,2,1,71,107), (12293,3,2,1823,1511)]),
  (15173, [(2185,4,1,1039,1987), (12901,1,3,251,2843), (15295,3,3,571,607)]),
  (15187, [(18469,1,2,127,43)]),
  (15193, [(9607,4,4,3671,127), (17917,1,2,227,107)]),
  (15199, []),
  (15209, [(7533,2,1,199,691)]),
  (15217, [(7781,3,2,3331,2503)]),
  (15221, [(437,1,6,179,9059), (2185,1,3,139,199), (3059,4,4,2927,1439), (3243,7,6,71,67), (3496,4,3,167,2087), (3819,2,4,167,739), (6118,2,2,2927,1439), (6992,2,3,167,211), (7866,5,1,643,1291), (8303,5,7,7691,227), (10925,5,1,307,10259), (11362,1,2,67,103), (12027,7,3,199,383), (16150,1,9,1571,647), (17138,2,1,67,131), (18354,5,7,719,367), (19114,1,2,211,2731), (19513,1,5,227,43)]),
  (15227, [(19021,1,6,1607,131)]),
  (15233, [(7544,3,5,151,839)]),
  (15241, [(13547,4,1,131,67)]),
  (15259, [(1311,1,1,103,523)]),
  (15263, [(12059,4,4,739,4007), (17457,3,1,107,6151)]),
  (15269, [(3572,1,2,607,251), (7068,1,1,499,131), (11362,1,1,1759,103)]),
  (15271, [(10165,2,1,6343,499), (10602,3,2,43,883), (13547,4,3,4127,431)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2032_ok : Checked (Cleared 34 20386 621618713 checks part2032) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2048 : List Entry := [
  (15277, [(5611,3,1,467,71)]),
  (15287, [(17081,1,4,547,151)]),
  (15289, [(8556,7,2,139,127), (13547,2,6,167,179)]),
  (15299, []),
  (15307, [(6417,4,2,223,827), (7130,2,2,2731,71)]),
  (15313, [(7038,1,6,83,13463)]),
  (15319, [(16169,1,4,67,7759)]),
  (15329, [(6293,9,3,1063,3019), (11780,4,3,347,127)]),
  (15331, []),
  (15349, [(6947,1,4,227,71)]),
  (15359, [(9016,1,1,151,103), (13547,6,5,3671,8999)]),
  (15361, [(13547,9,1,151,71), (18468,1,3,83,647)]),
  (15371, [(212,3,1,139,67), (1164,1,9,743,719), (2139,7,1,3011,6199), (4991,2,3,83,1051), (7794,7,4,8819,823), (9269,2,3,491,947), (9292,2,6,71,5563), (19326,3,2,3119,127), (19437,0,0,0,0)]),
  (15373, []),
  (15377, [(4807,1,7,271,151), (5681,1,2,179,1787), (17324,6,3,79,743), (19437,6,2,659,1451)]),
  (15383, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2048_ok : Checked (Cleared 34 20386 621618713 checks part2048) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2064 : List Entry := [
  (15391, [(9614,3,1,691,43), (14421,2,3,691,1187)]),
  (15401, [(437,2,3,227,6299), (874,1,2,227,3631), (10792,7,3,103,179), (17081,7,1,1163,139), (18596,3,2,331,971)]),
  (15409, [(6555,0,0,0,0), (7657,0,0,0,0), (8213,7,2,223,4723)]),
  (15413, [(6479,1,1,227,103), (12939,8,5,139,4231)]),
  (15427, []),
  (15437, [(279,1,1,479,367), (10108,3,1,6007,67), (13547,11,1,67,1091), (14629,3,1,839,5923), (15162,2,2,6007,131)]),
  (15439, [(13984,1,7,271,139)]),
  (15443, [(13502,3,2,743,103)]),
  (15451, [(13034,1,7,43,3299), (15903,5,5,787,47), (17917,1,1,3203,751)]),
  (15461, [(17917,3,3,83,787)]),
  (15467, []),
  (15469, [(529,1,6,1619,503), (3933,3,11,191,563), (4301,2,1,2111,1039), (5244,1,4,71,67), (6555,2,1,139,4079), (9712,1,2,251,131), (11715,4,2,251,223), (13528,3,4,10211,71), (14964,6,6,47,79), (15295,10,1,727,643), (15466,2,5,83,43), (17005,4,1,331,491), (17390,1,1,103,571), (17480,1,4,811,463), (17917,3,4,1471,191), (18354,1,1,107,2999), (18791,1,4,1439,107)]),
  (15473, [(18259,3,2,23,1031)]),
  (15493, [(1311,2,7,167,787), (2622,1,9,167,83), (8037,3,8,151,5399), (15686,2,1,7211,5507)]),
  (15497, [(13547,2,6,4483,59), (18538,1,2,659,1951)]),
  (15511, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2064_ok : Checked (Cleared 34 20386 621618713 checks part2064) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2080 : List Entry := [
  (15517, [(6555,2,3,79,43), (13547,1,1,3907,3823)]),
  (15523, [(2139,4,1,263,223), (2944,1,4,1619,131), (4991,1,1,79,1087), (6563,9,2,1259,5923), (7006,2,3,4871,1471), (7383,2,1,7927,311), (8588,0,0,0,0), (10109,3,4,367,71), (10266,4,4,1579,1847), (14720,1,1,103,659), (14973,4,2,383,443), (15655,1,3,823,383), (16027,1,1,227,479), (16399,1,1,2719,379), (17176,0,0,0,0), (19259,2,3,787,139), (19514,2,3,103,127), (19964,1,8,67,191)]),
  (15527, [(5681,8,4,3823,271), (13547,1,3,127,223)]),
  (15541, [(114,3,2,683,9887), (12949,5,1,2791,79), (19665,3,4,223,83)]),
  (15551, []),
  (15553, []),
  (15557, [(7657,5,3,227,191), (8587,2,5,227,19), (13547,1,1,83,79), (17174,1,9,227,1171)]),
  (15559, [(7042,1,3,227,131), (10488,5,2,71,139)]),
  (15569, [(16123,7,1,107,251)]),
  (15581, []),
  (15583, []),
  (15593, [(874,3,3,631,1511), (1387,1,3,491,83), (1978,2,2,307,191), (2185,2,1,251,359), (2622,1,1,631,1511), (4370,1,1,251,139), (6044,2,1,191,643), (7061,1,4,2803,907), (8740,2,4,2683,823), (8835,0,0,0,0), (9177,3,2,719,67), (10051,2,1,163,223), (10810,1,1,1031,167), (11546,4,3,383,263), (11799,3,2,971,107), (12236,1,1,167,151), (12650,1,2,1151,11411), (13110,3,4,103,563), (14858,2,1,131,71), (16169,1,3,71,2647), (17670,0,0,0,0), (17848,3,2,103,223), (17917,1,1,83,12919), (18354,5,1,179,67), (18791,3,4,139,787), (19693,2,11,71,139), (20102,1,2,163,283)]),
  (15599, [(138,6,1,127,1979), (7041,1,9,131,83), (14156,5,3,823,5531), (14674,8,5,431,191)]),
  (15601, [(897,3,5,1559,47), (7866,1,1,3727,179)]),
  (15607, [(3534,1,2,43,191), (13547,2,3,1499,307)]),
  (15619, [(13110,3,2,43,683)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2080_ok : Checked (Cleared 34 20386 621618713 checks part2080) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2096 : List Entry := [
  (15629, [(7429,2,6,59,1619), (14858,1,3,59,1619), (15846,1,1,4127,659)]),
  (15637, [(1247,3,2,127,743), (4557,2,13,83,2447), (5016,0,0,0,0), (8016,5,2,227,359), (10013,0,0,0,0), (11063,6,1,467,2111), (13547,0,0,0,0)]),
  (15641, []),
  (15643, [(1311,1,9,739,787)]),
  (15647, [(4712,2,4,43,211), (20140,1,2,467,1511)]),
  (15649, [(2983,8,2,8647,127), (3534,1,1,79,67), (12369,3,2,8387,103)]),
  (15661, []),
  (15667, [(10317,3,9,2339,83), (19437,1,7,79,419)]),
  (15671, [(15134,4,2,103,311)]),
  (15679, [(19665,1,1,71,127)]),
  (15683, [(9315,3,1,179,523), (13547,1,4,463,599), (13908,7,8,7451,79)]),
  (15709, [(8246,5,2,151,11047), (8835,1,3,71,2063), (9120,2,3,67,2659), (12179,1,1,347,103), (18848,5,6,1039,347)]),
  (15713, [(6859,0,0,0,0), (7346,1,5,307,10687), (7905,9,3,83,523), (13547,0,0,0,0), (17112,1,7,83,191), (18216,5,1,191,131)]),
  (15721, [(8303,1,6,523,43)]),
  (15727, []),
  (15731, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2096_ok : Checked (Cleared 34 20386 621618713 checks part2096) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2112 : List Entry := [
  (15733, []),
  (15737, [(10108,2,3,2687,2087)]),
  (15739, []),
  (15749, [(7258,2,1,79,3571), (12844,1,3,191,523), (17328,1,3,151,1699)]),
  (15751, [(2438,1,5,223,1543), (2852,3,3,6047,631), (4046,2,1,179,3083), (6095,2,2,2683,1543), (16008,8,6,419,131), (19251,2,4,491,83), (19665,0,0,0,0)]),
  (15761, [(13547,5,1,499,479)]),
  (15767, [(4784,5,3,223,1171), (9424,1,2,547,163), (20171,2,1,7639,1087)]),
  (15773, [(5301,3,1,11131,1063)]),
  (15781, [(6876,4,3,1979,2939), (11799,5,5,71,103), (13547,1,3,127,499)]),
  (15787, [(589,2,1,1831,499), (3059,4,4,5519,103), (7106,1,1,1627,607), (10659,3,2,467,239), (13547,5,1,2711,71), (19513,2,1,607,367)]),
  (15791, [(14260,9,1,43,71)]),
  (15797, [(3956,1,3,487,211), (17081,1,1,491,107)]),
  (15803, [(13547,1,2,223,179)]),
  (15809, []),
  (15817, []),
  (15823, [(4712,7,2,7307,67), (9424,5,1,107,67), (9842,1,9,151,43), (13547,1,3,43,71)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2112_ok : Checked (Cleared 34 20386 621618713 checks part2112) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2128 : List Entry := [
  (15833, [(855,2,3,43,127), (2356,1,2,6131,163)]),
  (15853, [(11408,3,2,167,79), (14725,5,2,727,43)]),
  (15859, []),
  (15877, [(2139,5,1,179,3011), (3933,1,1,211,131), (10051,1,1,83,587)]),
  (15881, [(11191,2,6,107,2039)]),
  (15887, [(8835,1,3,3259,23), (14973,10,6,103,107)]),
  (15889, [(13547,1,1,83,331), (16169,3,3,131,431)]),
  (15893, [(472,2,1,71,1583), (665,1,3,131,439), (4123,2,4,307,7151), (4712,3,1,79,271), (15903,4,2,907,503), (16492,1,1,419,7151), (18259,15,9,7583,271)]),
  (15901, [(6479,4,2,1163,167), (9462,4,2,79,47)]),
  (15907, []),
  (15913, []),
  (15919, [(15732,5,5,191,383), (16151,8,3,71,83), (17239,2,7,991,107)]),
  (15923, [(8924,2,2,1163,59), (10602,1,5,179,23)]),
  (15937, [(10695,5,5,863,239), (13984,4,1,691,439)]),
  (15941, [(5681,0,0,0,0), (13547,0,0,0,0), (14260,2,2,2371,179), (17825,1,1,251,67)]),
  (15959, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2128_ok : Checked (Cleared 34 20386 621618713 checks part2128) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2144 : List Entry := [
  (15971, []),
  (15973, [(7843,4,1,523,43)]),
  (15989, [(8246,1,1,131,83), (9424,1,1,2963,179), (13547,3,9,83,107), (14467,2,1,151,71)]),
  (15991, [(5773,1,3,2099,103)]),
  (16001, [(2139,3,3,179,3011)]),
  (16007, [(13602,1,2,71,8803)]),
  (16013, [(4650,5,1,79,19)]),
  (16033, []),
  (16057, []),
  (16061, [(12996,4,1,631,103)]),
  (16063, []),
  (16067, [(14136,2,4,499,2963)]),
  (16069, [(7522,2,2,43,251), (9177,2,2,3499,223), (18354,1,1,3499,223)]),
  (16073, [(6479,1,3,2843,311), (13547,3,2,3671,59)]),
  (16087, [(17480,1,1,431,179)]),
  (16091, [(437,3,2,439,587), (1083,6,3,463,3851), (16492,4,1,79,571)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2144_ok : Checked (Cleared 34 20386 621618713 checks part2144) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2160 : List Entry := [
  (16097, [(5359,1,3,239,491), (15686,6,2,839,1063)]),
  (16103, [(3496,1,1,71,1291), (4370,1,4,859,127), (13547,6,6,1279,607)]),
  (16111, [(10169,1,2,79,19), (13547,2,1,547,311)]),
  (16117, [(13547,1,5,1259,2671)]),
  (16123, [(399,14,3,2843,283), (798,7,3,2843,311), (3971,4,1,347,79), (13471,3,1,2063,83), (14725,1,4,367,127), (15004,7,5,14831,787), (15314,3,3,251,383), (17461,3,2,1259,1759), (17917,0,0,0,0), (17993,5,4,10567,3083), (18259,8,2,139,103), (18848,3,1,151,631), (18930,2,1,3407,199)]),
  (16127, [(11191,1,11,239,43)]),
  (16129, []),
  (16139, [(2014,2,6,79,83), (5890,10,1,311,47)]),
  (16141, [(4712,1,1,1307,151), (8597,4,5,223,307), (13547,2,2,367,43), (19532,9,1,71,4079)]),
  (16157, [(7006,2,6,199,263), (13547,4,2,647,283)]),
  (16183, [(20378,1,3,2131,103)]),
  (16187, [(13547,7,3,79,2383)]),
  (16189, []),
  (16193, []),
  (16207, [(3906,1,1,1747,1487), (11408,8,7,479,179), (13547,0,0,0,0), (15186,8,3,4651,2399), (18791,0,0,0,0), (19251,9,2,331,103)]),
  (16213, [(798,5,3,71,223), (1330,1,2,883,2551), (3818,1,1,571,79), (4807,1,3,547,487), (5244,4,1,167,619), (6118,4,2,131,431), (7144,6,2,4451,8999), (8508,4,6,839,1627), (8740,1,5,191,59), (8947,5,1,347,11807), (9614,7,2,8363,263), (10051,1,3,11831,311), (11500,2,1,827,67), (12236,2,1,131,431), (12427,6,16,499,67), (14421,3,1,139,487), (15295,1,6,2207,6367), (16169,1,5,79,67), (17043,2,3,151,2551), (18791,1,12,223,79), (19035,2,2,71,1699), (19228,5,1,383,263), (19665,5,1,127,7727), (20102,5,3,499,107)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2160_ok : Checked (Cleared 34 20386 621618713 checks part2160) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2176 : List Entry := [
  (16217, [(6479,1,2,43,983)]),
  (16223, [(2774,3,1,8423,223), (6821,7,7,6763,131), (13547,1,4,127,2203)]),
  (16229, [(13547,2,3,163,139), (18791,1,1,487,2131), (20242,1,4,83,251)]),
  (16231, [(874,2,3,3727,83)]),
  (16249, [(4712,2,8,43,443), (13547,1,1,223,67)]),
  (16253, [(3059,2,1,47,4591), (6118,1,3,47,71), (9177,5,2,787,71), (18354,5,1,83,71)]),
  (16267, []),
  (16273, []),
  (16283, [(4805,1,4,167,283), (6624,3,1,71,10847), (14415,3,4,10211,71), (15295,0,0,0,0), (18156,1,5,9463,199), (18791,0,0,0,0)]),
  (16297, [(57,1,4,659,167), (9517,3,8,83,71), (12958,3,4,439,47), (17917,1,1,523,151)]),
  (16301, [(13547,1,1,227,431)]),
  (16307, [(741,3,2,151,4871), (1045,3,1,227,6323), (1364,2,2,1291,167), (2139,0,0,0,0), (5301,2,4,107,14083), (5814,3,5,1619,751), (14136,1,10,179,67), (15314,6,2,1951,163), (17423,3,3,223,6163), (19437,1,4,151,691)]),
  (16309, [(1291,2,7,383,19), (5681,1,4,1579,67), (12121,1,2,1019,2179)]),
  (16319, [(8132,1,2,1571,67)]),
  (16321, [(15996,5,2,127,107)]),
  (16333, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2176_ok : Checked (Cleared 34 20386 621618713 checks part2176) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2192 : List Entry := [
  (16339, [(741,6,7,607,1871), (12273,1,3,71,79), (18557,2,1,503,359)]),
  (16349, []),
  (16361, [(2783,1,1,67,643)]),
  (16363, [(494,4,1,23,1783), (7296,2,1,139,59)]),
  (16369, [(4278,6,4,191,3299), (6555,2,2,347,43), (13547,2,6,743,311)]),
  (16381, [(8740,1,3,487,8971), (15903,2,5,283,839), (17112,1,1,271,5987), (17480,1,4,151,5119)]),
  (16397, [(6417,2,2,983,4019), (11868,5,2,71,151), (15824,6,5,263,10651), (16169,0,0,0,0)]),
  (16399, [
   [(38,1,4,251,3947), (146,2,1,131,71), (318,3,1,503,1907), (380,2,2,263,9151), (418,1,6,443,163), (513,1,1,211,199), (551,2,1,79,587), (570,4,1,419,139), (608,1,2,11783,683), (1083,4,4,4079,463), (1121,4,1,131,7207), (1126,1,1,431,139), (1178,0,0,0,0), (1197,4,5,383,2423), (1368,3,1,79,307), (1588,1,5,67,1667), (1634,1,3,12211,79), (1929,9,1,139,367), (2071,1,1,139,9343), (2204,1,2,107,10247), (2489,1,1,1439,71), (2603,1,3,79,223), (2622,0,0,0,0), (2679,5,2,83,607), (2755,2,3,83,271)],
   [(2831,5,1,127,3863), (2869,1,3,1223,1259), (3057,7,1,2207,71), (3153,3,2,4159,1303), (3534,0,0,0,0), (3648,1,8,1487,83), (3724,1,2,3607,151), (3933,0,0,0,0), (4047,1,9,2351,79), (4085,4,5,10163,647), (4123,0,0,0,0), (4188,1,2,1091,163), (4237,1,1,107,263), (4522,1,1,211,4651), (4569,5,2,911,107), (4655,4,6,2531,2267), (4839,9,6,227,5167), (4885,1,1,6883,739), (5054,2,2,79,1979), (5168,2,14,107,199), (5206,1,2,67,311), (5269,3,3,647,331), (5320,4,3,83,467), (5358,3,1,163,607), (5584,3,3,71,79)],
   [(6023,2,2,967,223), (6099,4,7,131,2143), (6118,0,0,0,0), (6175,1,4,607,307), (6289,1,1,379,907), (6571,9,4,71,67), (6783,1,3,163,691), (6786,3,1,12899,239), (7106,1,1,79,83), (7144,3,4,4447,251), (7296,2,4,1087,83), (7316,0,0,0,0), (7429,0,0,0,0), (7562,8,1,311,127), (7809,2,1,8563,223), (7866,0,0,0,0), (7869,4,2,691,83), (8207,1,2,659,107), (8227,1,3,599,179), (8569,1,1,1483,3271), (8737,1,1,2039,71), (8760,4,7,1063,167), (8881,1,1,6491,6883), (8930,6,2,67,439), (8982,5,1,10559,211)],
   [(9343,9,3,1811,6763), (9348,1,5,947,6983), (9538,4,2,10639,523), (9595,4,6,1583,83), (9603,1,7,103,67), (10051,0,0,0,0), (10412,3,1,71,311), (10615,4,1,103,503), (10659,1,4,467,239), (10678,1,1,7039,3911), (10684,4,4,131,107), (10773,3,3,83,1459), (10792,6,4,823,67), (11134,2,1,163,139), (11381,4,2,127,1811), (11647,1,4,1811,107), (11696,1,1,211,79), (11799,0,0,0,0), (11894,3,5,5023,5851), (11951,1,4,131,367), (12057,3,1,1279,691), (12502,3,6,1567,5171), (12562,1,1,1423,107), (12692,2,1,2339,2087), (12779,4,10,71,1163)],
   [(12863,2,2,1163,103), (12900,1,1,479,311), (12920,1,13,9007,83), (12923,4,5,587,6719), (13034,2,1,2963,307), (13547,0,0,0,0), (13594,3,1,1223,131), (13623,2,3,1171,499), (13737,14,8,199,463), (13946,2,2,379,67), (13984,0,0,0,0), (14136,0,0,0,0), (14250,1,1,12547,2591), (14326,2,4,251,647), (14397,4,10,271,103), (14421,0,0,0,0), (14483,4,1,71,331), (14497,1,2,11719,223), (14953,1,2,367,431), (15143,1,3,2267,79), (15371,1,14,103,239), (15523,1,1,4919,211), (15561,2,2,79,7499), (15732,0,0,0,0), (15789,1,3,619,1087)],
   [(16074,1,5,163,1259), (16131,1,2,179,139), (16226,2,1,3907,5347), (16302,6,4,419,131), (16378,3,2,79,4423), (16492,0,0,0,0), (16649,1,9,107,103), (16730,1,1,67,1303), (16750,3,2,3923,79), (16777,9,2,491,103), (16821,1,5,359,67), (17157,3,2,71,1579), (17195,4,2,3259,107), (17309,3,3,1031,743), (17518,3,2,103,2447), (18196,1,4,2579,1627), (18221,4,4,151,1723), (18335,5,2,227,359), (18525,2,2,83,5527), (18639,2,3,467,1279), (19057,3,1,227,139), (19228,0,0,0,0), (19257,5,6,7907,103), (19456,1,1,1019,1619), (19570,3,1,12911,167)],
   [(19608,1,1,347,1483), (19646,2,3,1063,79), (19686,4,2,1667,499), (20007,1,2,859,911), (20102,0,0,0,0), (20121,10,7,71,1999), (20178,4,5,263,491)]].flatten),
  (16411, []),
  (16417, [(8307,2,2,659,19), (8556,3,4,10007,151)]),
  (16421, [(13547,7,4,523,2423)]),
  (16427, []),
  (16433, [(18042,3,4,487,3299)]),
  (16447, [(590,1,8,67,211)]),
  (16451, [(1147,2,4,67,127), (2774,1,3,23,71), (6821,1,1,467,479), (13642,4,1,659,811)]),
  (16453, [(10097,9,5,263,1867)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2192_ok : Checked (Cleared 34 20386 621618713 checks part2192) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2208 : List Entry := [
  (16469, [(10013,1,3,47,3079), (10602,4,2,2423,479), (13547,1,4,9743,379), (15732,1,3,151,883), (19902,1,8,419,9227), (20026,5,4,83,263)]),
  (16477, []),
  (16481, []),
  (16487, [(1311,1,6,1823,43), (5244,2,4,103,211), (11290,2,2,127,331), (13547,3,2,83,263)]),
  (16493, [(19684,1,2,127,79), (20332,7,1,107,619)]),
  (16517, []),
  (16519, [(18354,3,2,6871,827)]),
  (16529, [(11408,7,8,479,179), (13547,4,1,10891,107)]),
  (16537, [(1140,4,7,131,683), (1159,2,8,523,83), (1710,1,7,127,1811), (2872,4,7,10607,251), (5700,6,5,139,1999), (7068,2,1,4243,8647), (8550,4,4,139,1031), (11191,1,10,1699,3083), (12730,1,1,179,271), (15903,9,3,823,131), (16549,3,5,587,127), (18135,4,2,191,5003), (19399,4,1,1399,691)]),
  (16547, [(3629,4,2,15383,71)]),
  (16553, [(13547,1,1,83,1283)]),
  (16561, [(589,2,2,67,947), (17081,7,1,67,619)]),
  (16567, []),
  (16573, [(6555,1,1,71,131), (6992,2,1,739,5531), (10488,3,1,7583,4783), (13110,5,1,47,67)]),
  (16603, [(806,8,1,47,79), (4991,1,2,71,211), (13547,2,11,1471,59), (15903,1,1,467,43)]),
  (16607, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2208_ok : Checked (Cleared 34 20386 621618713 checks part2208) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2224 : List Entry := [
  (16619, [(9269,1,7,127,1831), (13547,1,4,787,67)]),
  (16631, [(18662,1,4,6311,127)]),
  (16633, [(7153,2,5,67,367), (18791,6,2,5227,491)]),
  (16637, [(7210,1,1,71,1019)]),
  (16649, []),
  (16651, [(1767,3,2,47,419), (5890,2,2,127,103)]),
  (16657, [(17081,1,7,9883,71), (18216,1,15,167,743)]),
  (16661, [(3565,4,3,1699,67)]),
  (16663, [(2852,2,9,103,1307), (7820,3,1,647,67), (9982,2,1,71,251), (11997,1,5,311,83), (14229,4,2,1187,71)]),
  (16669, [(13547,3,1,179,4567)]),
  (16673, [(10488,1,5,163,4327), (10846,3,2,1531,383), (13547,4,2,167,751), (13984,3,4,43,83), (17879,2,1,383,10391)]),
  (16691, []),
  (16693, [(6864,2,1,47,463), (9360,1,7,659,127)]),
  (16697, [(13547,1,3,151,43), (19987,3,1,83,1523)]),
  (16699, [(9424,1,5,23,163), (13547,3,1,131,15679)]),
  (16703, [(15770,1,1,307,367)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2224_ok : Checked (Cleared 34 20386 621618713 checks part2224) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2240 : List Entry := [
  (16721, [(1178,2,3,1019,67), (1767,1,2,311,67), (2584,4,1,1627,139), (2622,0,0,0,0), (4650,1,10,107,1031), (6638,2,1,1091,191), (7068,5,1,71,2099), (8432,1,2,439,127), (11331,2,1,367,12323), (13547,0,0,0,0), (15841,2,3,359,4127), (17670,1,2,263,5939), (18259,1,9,3659,1663)]),
  (16729, [(5332,1,2,907,347)]),
  (16739, [(342,0,0,0,0), (2990,4,5,167,659), (6939,3,1,1063,827), (10465,1,3,419,83), (18354,0,0,0,0)]),
  (16741, [(17480,6,1,823,79), (19228,7,1,4591,67)]),
  (16747, [(4807,1,1,7283,263), (9614,1,4,271,1039), (12811,2,2,1627,379)]),
  (16759, [(13547,3,2,743,47)]),
  (16763, [(7130,3,2,859,79), (13547,1,2,139,9587)]),
  (16777, [(3726,5,2,367,239), (5244,0,0,0,0), (6786,1,3,12899,239), (7130,1,1,1811,1511), (10488,0,0,0,0), (16647,6,2,71,83), (17043,0,0,0,0), (18423,9,7,179,107)]),
  (16787, [(13547,2,5,67,607)]),
  (16789, [(13547,1,5,367,79)]),
  (16811, [(18791,7,1,251,1663)]),
  (16817, [(20102,5,2,12391,911)]),
  (16823, [(13547,1,4,571,5879)]),
  (16829, [(7429,9,1,43,1699), (14766,2,1,71,139)]),
  (16831, []),
  (16843, [(1311,3,3,71,5683)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2240_ok : Checked (Cleared 34 20386 621618713 checks part2240) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2256 : List Entry := [
  (16853, [(1426,4,11,151,4099), (3726,1,10,71,107), (4864,0,0,0,0)]),
  (16859, [(6422,3,8,79,10223), (11067,2,13,5003,19), (11191,5,4,13859,67), (11439,7,1,199,107), (11563,2,4,103,571), (12896,3,2,883,7591), (13547,0,0,0,0), (15903,10,4,131,2971), (20064,3,2,227,163)]),
  (16871, [(9982,1,1,79,271), (15295,6,3,331,71)]),
  (16873, [(1767,2,1,131,59), (14858,2,3,127,71), (18639,2,5,431,1459)]),
  (16879, [(9253,6,1,79,1423), (13547,2,4,2243,331), (15674,4,3,107,139), (18848,2,8,7351,179)]),
  (16883, [(8901,5,2,71,19)]),
  (16889, [(5586,4,4,1871,263), (6707,3,2,179,227), (13547,2,12,367,107)]),
  (16901, [(3956,2,2,239,83), (4674,1,7,431,239), (19285,8,4,131,4507)]),
  (16903, [(7068,1,7,1951,619), (13547,6,8,1031,179), (17670,2,8,163,6659)]),
  (16921, [(17993,1,1,1627,1187), (18791,3,1,67,419)]),
  (16927, [(5668,2,1,8287,3623)]),
  (16931, [(4807,3,1,1823,47), (9595,2,8,1583,83)]),
  (16937, [(13547,1,7,167,311)]),
  (16943, [(1081,3,5,443,5923), (18791,2,1,67,1051)]),
  (16957, [(437,6,3,431,127), (1919,1,1,787,71), (2185,2,1,1327,587), (3059,3,11,887,43), (4429,1,1,107,67), (4807,2,5,103,2351), (6118,12,9,347,191), (6555,1,1,331,3463), (6992,1,1,2683,607), (8740,1,5,139,8623), (9614,1,9,103,1087), (10184,2,5,227,311), (10925,1,4,199,8623), (12236,6,6,347,71), (12391,1,2,1087,107), (13630,1,1,71,127), (13984,1,4,367,2459), (15099,3,1,139,587), (18354,4,3,347,191), (19228,2,8,8731,107)]),
  (16963, [(9177,4,2,47,71)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2256_ok : Checked (Cleared 34 20386 621618713 checks part2256) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2272 : List Entry := [
  (16967, [(874,0,0,0,0), (1426,5,1,9043,5387), (1748,0,0,0,0), (4370,0,0,0,0), (5358,0,0,0,0), (7595,2,3,71,2311), (7657,0,0,0,0), (7998,3,8,71,683), (8246,0,0,0,0), (9755,5,8,191,359), (9982,4,5,1531,919), (11997,2,3,71,331), (12400,3,1,71,863), (15249,6,1,199,127), (15314,0,0,0,0), (16192,1,1,103,71), (16378,0,0,0,0), (16399,2,3,71,8167), (17112,3,1,11251,1279), (17480,0,0,0,0), (17646,2,2,1747,439), (20194,3,5,223,491), (20355,6,1,223,1399)]),
  (16969, [(12972,3,1,2039,7331)]),
  (16979, [(12710,4,3,127,4139)]),
  (16981, [(8556,1,1,743,83), (13547,2,1,67,9491), (18829,1,3,79,10463)]),
  (16987, [(7657,5,6,419,10303)]),
  (16993, []),
  (16997, [(1463,4,4,79,683), (2945,1,1,607,2683), (10944,1,1,1019,10271), (13547,0,0,0,0), (15333,1,4,71,163)]),
  (17011, [(8835,2,6,83,1487), (9177,2,11,1871,79), (13547,6,4,307,727)]),
  (17021, [(8056,1,3,151,211)]),
  (17027, [(627,5,4,443,2663), (7068,2,2,739,67), (16378,4,2,9511,103)]),
  (17029, [(5014,1,1,5531,2411)]),
  (17033, [(4123,16,4,67,59), (4807,1,6,59,1031)]),
  (17041, [(7843,1,5,787,587), (10051,1,6,131,9463), (13338,10,2,43,2083)]),
  (17047, [(8809,6,2,139,2539), (13547,3,2,11027,7219)]),
  (17053, [(3059,2,1,487,439), (13547,5,1,15199,67)]),
  (17077, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2272_ok : Checked (Cleared 34 20386 621618713 checks part2272) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2288 : List Entry := [
  (17089, [(456,3,2,383,263), (589,3,8,1019,1123), (2356,1,2,71,1123), (3648,6,8,16931,2459), (11685,4,1,7583,107), (11780,3,2,271,103), (12958,3,2,127,107), (14136,5,1,631,467), (14353,2,1,1559,2683), (17043,0,0,0,0), (18569,1,5,151,359), (19171,2,2,2671,67), (20083,5,4,67,239)]),
  (17093, []),
  (17099, [(13547,1,1,6607,211)]),
  (17107, [(11724,1,1,479,223), (13271,4,1,1999,191)]),
  (17117, [(11362,1,1,631,1427), (13547,2,1,239,67)]),
  (17123, []),
  (17137, [(589,1,1,1747,7927), (1767,5,2,167,1663), (2622,2,1,683,1087)]),
  (17159, [(437,1,1,2311,79)]),
  (17161, [(2806,5,1,14243,47), (13395,3,1,79,107)]),
  (17167, []),
  (17183, [(1634,2,1,127,23)]),
  (17189, [(9982,5,6,107,547), (13547,2,2,67,83)]),
  (17191, [(510,1,1,8623,107), (13671,18,1,419,107), (15048,4,4,227,571), (19530,1,2,79,71)]),
  (17201, [(13409,2,5,1103,151), (14260,2,4,139,599), (16606,1,2,163,239)]),
  (17203, [(1748,4,1,2131,631), (3496,2,4,2131,5647), (8533,10,4,19,947)]),
  (17207, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2288_ok : Checked (Cleared 34 20386 621618713 checks part2288) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2304 : List Entry := [
  (17209, [(13547,1,5,199,43)]),
  (17231, [(15640,3,1,1663,127)]),
  (17233, [(7130,1,7,619,83), (9982,3,5,179,83), (10157,4,2,107,439), (13547,0,0,0,0), (17845,2,8,79,103), (20243,1,1,347,467)]),
  (17239, [(1311,2,3,167,5399), (13547,1,9,127,163), (18791,1,1,79,271)]),
  (17249, [(2783,5,1,379,10259), (8303,4,2,71,1759)]),
  (17257, [(13547,2,2,7019,307)]),
  (17273, [(744,2,1,491,103), (1767,2,2,523,10091), (2356,2,1,71,839), (5092,2,2,263,2011), (10943,3,4,211,283), (12027,1,9,199,383), (12522,1,5,71,139), (13167,1,7,83,1427), (13547,0,0,0,0)]),
  (17291, [(11780,4,1,71,79), (13133,4,1,1319,1031)]),
  (17293, [(7038,2,3,443,16223), (13547,2,1,167,1091)]),
  (17299, [(5681,1,3,347,631), (15542,7,2,439,71)]),
  (17309, [(1426,3,2,1907,71), (2139,2,2,1907,3967), (4991,1,1,67,863), (5529,0,0,0,0), (6072,6,1,1511,107), (6603,7,2,103,4231), (9248,3,2,151,1091), (14973,2,5,383,2803), (20102,0,0,0,0)]),
  (17317, [(13110,7,4,163,6311), (13547,1,1,1319,431), (20102,3,7,983,83)]),
  (17321, [(2983,2,1,151,191), (6877,1,3,2423,131)]),
  (17327, [(2622,1,4,79,4651), (5529,1,3,71,739), (18883,3,1,71,487), (20102,1,1,4603,71)]),
  (17333, [(4393,1,6,887,211), (13547,4,2,127,503), (17195,2,5,67,2767)]),
  (17341, [(5301,5,2,3079,151), (8625,1,4,79,4547), (9331,3,3,311,251), (9614,5,3,10067,83), (20336,5,6,179,271)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2304_ok : Checked (Cleared 34 20386 621618713 checks part2304) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2320 : List Entry := [
  (17351, [(16606,8,2,1831,463)]),
  (17359, []),
  (17377, [(7866,1,4,563,347), (13547,3,5,83,379)]),
  (17383, [(4712,1,5,131,347)]),
  (17387, [(10602,1,1,47,467), (13547,1,4,12203,2399)]),
  (17389, [(1767,6,4,67,1123), (13547,2,4,103,47), (14421,1,2,67,311)]),
  (17393, [(2139,1,1,199,5059), (5605,1,3,71,83), (6992,1,6,3671,1151), (10013,1,2,2351,71), (13547,4,2,227,467)]),
  (17401, [(3676,1,2,163,4751), (5842,5,3,599,431), (13547,5,1,163,9719), (17050,2,3,139,3779)]),
  (17411, [(8246,2,2,191,13399), (8521,3,1,5639,2851), (11438,1,1,11251,79), (11780,2,15,139,239), (14260,0,0,0,0), (14322,2,3,1259,383), (14725,1,2,71,79), (17670,3,3,643,751)]),
  (17417, [(6042,8,1,239,251), (6279,4,8,499,631), (12236,2,6,12911,199), (16853,4,1,691,3947)]),
  (17419, [(13547,1,5,347,1279), (14915,2,2,47,463)]),
  (17431, [(12121,1,4,107,599)]),
  (17441, [(2231,4,2,2411,419), (11780,6,1,359,139), (13547,2,1,151,71)]),
  (17443, [(5819,5,2,83,2339)]),
  (17449, [(5890,1,3,547,127), (10948,11,1,163,59)]),
  (17453, [
   [(247,8,6,6563,7607), (874,2,1,67,103), (987,1,3,239,79), (1311,1,1,283,211), (1748,1,6,67,2267), (2622,1,4,13627,2267), (3496,13,3,127,2267), (3933,9,3,223,2663), (4902,4,7,2731,179), (5244,12,2,1987,2267), (5589,1,1,887,379), (5681,1,4,311,12479), (5719,1,4,3299,191), (5776,1,3,2143,1871), (6969,2,5,2543,19), (6992,7,5,5527,4051), (7124,1,2,2083,5591), (7467,1,3,79,103), (7613,9,3,163,839), (7866,7,7,227,83), (7958,2,5,499,83), (8740,5,4,2251,4051), (8873,1,5,131,3463), (9637,3,2,1399,523), (10488,6,1,1987,2267)],
   [(12972,3,1,643,127), (13110,5,5,13159,127), (13984,9,4,71,43), (15732,4,6,1987,10831), (16257,2,5,139,6883), (16606,1,1,15107,107), (16813,1,6,523,83), (16999,5,8,167,71), (17518,3,3,151,139), (17657,3,2,79,163), (17917,1,6,4231,383), (18791,3,1,331,83), (19186,1,2,487,127), (19665,4,5,14543,2591)]].flatten)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2320_ok : Checked (Cleared 34 20386 621618713 checks part2320) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2336 : List Entry := [
  (17461, [(4554,2,5,107,67), (6417,1,1,2251,239), (8556,1,3,271,199)]),
  (17467, []),
  (17471, []),
  (17477, []),
  (17483, [(12496,4,2,251,103)]),
  (17489, []),
  (17491, []),
  (17497, [(17081,3,1,67,179)]),
  (17503, [(3363,2,1,2963,719), (6262,3,6,163,191), (7068,7,1,467,787), (9890,0,0,0,0), (10564,3,11,4099,1979), (10602,12,7,59,179), (11533,5,3,1567,263), (15314,3,4,67,191), (15618,7,5,547,139), (15759,7,6,83,863)]),
  (17509, [(11191,1,1,6899,47), (13547,1,3,3307,127)]),
  (17513, [(5966,2,4,79,71), (13547,14,2,223,79), (14858,5,2,263,1879), (14973,1,8,71,4799), (19320,6,1,67,43)]),
  (17519, [(16625,4,2,1607,127)]),
  (17539, [(2489,4,1,67,71), (4025,1,2,331,19), (13547,1,2,499,263)]),
  (17551, [(5875,1,5,131,1871), (6118,1,2,43,16567), (7429,2,1,307,2843), (8556,1,1,199,1123), (10279,3,2,7699,5927), (10366,1,6,607,271)]),
  (17569, []),
  (17573, [(9614,3,11,727,347)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2336_ok : Checked (Cleared 34 20386 621618713 checks part2336) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2352 : List Entry := [
  (17579, [(3534,3,3,139,191), (7659,1,4,643,2687)]),
  (17581, []),
  (17597, [(13889,3,11,1823,331)]),
  (17599, [(3334,2,3,199,131), (13547,3,1,227,107)]),
  (17609, []),
  (17617, [(3565,12,3,3803,1783), (13727,2,18,1051,607)]),
  (17621, [(13547,1,3,3011,6359)]),
  (17623, [(2945,2,1,683,2347)]),
  (17627, []),
  (17651, [(5121,1,9,199,271), (12190,11,5,643,139), (13501,2,2,179,107), (13547,0,0,0,0)]),
  (17653, [(13547,1,1,463,67)]),
  (17657, [(10925,2,1,2383,103), (13547,2,2,2579,43)]),
  (17659, [(12958,4,2,2999,199), (13547,2,5,5171,13007)]),
  (17669, [(13547,6,2,1499,2659)]),
  (17681, [(4867,6,2,4523,83)]),
  (17683, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2352_ok : Checked (Cleared 34 20386 621618713 checks part2352) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2368 : List Entry := [
  (17687, [(1995,1,3,71,1699), (4085,2,1,79,823), (7277,1,1,7243,911), (9579,1,5,419,571), (10602,7,10,79,631), (12958,4,1,5987,127), (14415,6,3,1291,523), (19189,12,4,9227,2287), (19988,2,5,151,67)]),
  (17701, [(874,3,1,3631,83), (1748,6,3,67,163), (2185,6,1,439,6967), (2438,2,3,79,263), (2576,5,4,563,379), (2622,1,1,3631,331), (3648,6,2,563,727), (5605,3,1,367,83), (5865,1,1,67,6091), (6593,3,3,8179,379), (7866,2,1,1759,787), (8213,1,3,227,223), (8227,1,2,10979,79), (8740,2,4,131,251), (11153,2,1,2083,67), (12213,10,11,103,227), (12483,5,1,8543,71), (12673,1,1,17491,191), (13509,1,1,151,1451), (15238,3,5,2879,587), (16454,4,1,467,79), (16644,2,1,127,83), (17917,3,1,1663,199), (18791,2,1,79,67)]),
  (17707, [(12673,1,3,83,491)]),
  (17713, [(8835,9,1,4567,563)]),
  (17729, [(10621,11,3,127,463)]),
  (17737, [(8835,5,3,2179,751), (9614,2,1,2719,1987), (20102,2,1,67,43)]),
  (17747, [(9269,3,16,16979,479), (13547,1,2,127,631)]),
  (17749, [(1463,6,3,2083,127), (13547,1,1,103,13327)]),
  (17761, [(713,2,1,83,239), (18791,3,11,619,127)]),
  (17779, [(3472,6,3,691,4919), (3534,1,7,443,211), (7315,3,1,1663,223), (9248,3,3,227,107), (10199,1,1,16787,443), (10602,7,3,983,167), (17670,2,3,79,151), (20102,0,0,0,0)]),
  (17783, [(3534,7,5,59,191), (10051,2,2,227,59), (16568,2,1,163,131)]),
  (17789, [(7068,2,1,47,107), (8170,1,1,1699,131), (13110,3,1,907,1579), (13570,5,1,3659,191), (19665,2,6,907,2423)]),
  (17791, [(6992,1,1,31,227), (10488,4,7,43,67), (13547,1,1,6619,4799), (17480,5,2,131,79)]),
  (17803, [(3565,10,5,3803,1783), (9269,2,1,4679,131), (11291,1,6,911,2383), (12443,1,3,271,1667), (16100,6,5,523,2011), (18050,0,0,0,0)]),
  (17807, [(11191,1,1,491,223)]),
  (17813, [(4278,15,7,131,19), (6441,2,1,107,223), (8246,2,2,103,307), (9062,3,3,1279,71), (14858,1,3,9323,223)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2368_ok : Checked (Cleared 34 20386 621618713 checks part2368) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2384 : List Entry := [
  (17821, [(2185,1,7,1663,7507), (10925,3,3,5647,43), (17043,1,1,439,167)]),
  (17827, []),
  (17837, []),
  (17839, [(18354,1,5,1987,2971)]),
  (17851, []),
  (17863, []),
  (17869, [(437,3,1,491,103), (5681,1,8,127,103)]),
  (17879, [(3565,2,1,139,163), (4042,2,5,911,167), (4508,1,1,659,499), (10472,2,1,1063,367), (13781,2,4,127,283), (17484,4,3,67,1231)]),
  (17881, [(8835,4,1,103,7823), (16169,4,3,271,607)]),
  (17891, [(19228,6,3,2551,179)]),
  (17903, [(18848,1,2,47,5651)]),
  (17909, [(14497,1,5,107,751), (16378,3,4,7019,167)]),
  (17911, []),
  (17921, [(2527,2,1,607,1847), (5244,3,2,67,107)]),
  (17923, [(7129,2,2,3863,179), (10488,3,4,31,463), (11101,4,3,23,103)]),
  (17929, [(17112,1,1,163,19)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2384_ok : Checked (Cleared 34 20386 621618713 checks part2384) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2400 : List Entry := [
  (17933, []),
  (17939, []),
  (17957, [(8132,3,3,199,1871), (17670,1,1,227,127), (19389,1,5,311,83)]),
  (17959, []),
  (17971, []),
  (17977, [(16585,4,1,1523,1063), (17271,1,1,4799,83), (17329,1,3,79,1483)]),
  (17981, [(12236,2,3,2647,239)]),
  (17987, []),
  (17989, [(10879,2,3,463,19), (14136,4,2,1279,4159)]),
  (17993, [(713,4,1,167,139), (2102,1,2,5003,107), (3933,0,0,0,0), (7410,0,0,0,0), (12710,2,1,163,227), (13547,0,0,0,0)]),
  (18001, [(4209,1,1,103,139), (9706,1,1,571,1699)]),
  (18013, []),
  (18017, [(9920,2,4,6823,79), (11985,7,1,163,2791), (13547,1,3,59,127), (15162,2,10,31,239), (19458,7,3,647,59)]),
  (18041, [(11362,5,3,1487,347)]),
  (18043, [(8512,1,1,3491,191)]),
  (18047, [(8645,3,1,367,47), (14973,2,2,4999,863)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2400_ok : Checked (Cleared 34 20386 621618713 checks part2400) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2416 : List Entry := [
  (18049, []),
  (18059, []),
  (18061, []),
  (18077, [(11191,1,1,131,167)]),
  (18089, []),
  (18097, [(13547,3,1,1019,79), (14260,3,1,79,4451)]),
  (18101, [(6042,1,2,139,811), (8246,1,2,571,163), (8379,1,2,107,127), (13604,3,5,11923,2287), (13965,1,6,139,383), (18848,3,1,2971,2003), (20026,1,4,3251,71)]),
  (18107, [(3013,7,2,163,199), (7590,2,2,547,199), (11408,1,1,191,431)]),
  (18113, [(11362,1,1,719,6151), (13547,1,5,347,191), (17366,3,13,599,23)]),
  (18119, [(3979,1,2,307,1163), (10051,2,3,2143,571)]),
  (18121, [(11932,2,2,359,211), (13547,1,2,131,71)]),
  (18127, [(17480,1,1,719,379)]),
  (18131, [(874,7,2,383,103), (11392,2,5,139,239)]),
  (18133, [(13547,1,3,167,43)]),
  (18143, [(1767,3,4,71,263), (9614,9,1,487,43), (14260,4,3,179,811)]),
  (18149, [(8681,1,1,743,71)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2416_ok : Checked (Cleared 34 20386 621618713 checks part2416) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2432 : List Entry := [
  (18157, [(15156,1,1,11827,419), (18791,5,1,151,1999)]),
  (18169, []),
  (18181, []),
  (18191, [(1178,3,2,43,3659)]),
  (18197, [(3243,1,2,347,491), (4370,7,3,14251,383), (5244,2,6,79,379), (5681,4,1,487,271), (6969,2,8,5323,83), (7636,3,6,103,139), (8303,8,2,83,251), (8594,13,5,179,71), (9614,4,4,131,3323), (10488,1,3,79,379), (10735,4,6,71,107), (11362,2,2,487,839), (12627,1,1,3539,103), (14789,2,2,251,331), (15571,6,2,719,227), (16813,2,1,263,5059), (18791,6,1,271,131), (18905,2,7,1759,2383), (19304,2,3,331,823), (20286,5,7,47,491)]),
  (18199, []),
  (18209, []),
  (18211, []),
  (18217, [(15640,4,2,2707,191)]),
  (18223, [(4294,1,3,367,2239)]),
  (18229, []),
  (18233, [(13547,1,1,43,13831), (19000,2,5,863,79)]),
  (18251, [(19437,2,2,1103,83)]),
  (18253, [(11210,4,5,67,43)]),
  (18257, [(5704,3,2,163,131), (13547,1,3,367,71), (16008,11,1,43,79), (17081,1,2,1063,47)]),
  (18259, [
   [(23,3,3,71,239), (437,0,0,0,0), (782,4,2,307,71), (797,1,1,107,227), (920,11,3,1543,67), (1150,1,2,263,79), (1558,0,0,0,0), (2029,1,4,367,103), (2139,0,0,0,0), (2511,0,0,0,0), (2530,2,9,211,11699), (2806,2,5,107,499), (2944,6,2,443,2503), (3107,1,2,271,263), (3174,3,5,823,127), (3220,1,1,859,283), (3924,4,3,151,359), (3956,3,7,1531,71), (4163,6,8,67,2039), (4366,10,6,587,5563), (4692,3,1,359,139), (4807,0,0,0,0), (4968,1,8,71,67), (5598,1,5,17903,12983), (6080,0,0,0,0)],
   [(6415,2,4,2423,1399), (6923,4,2,1087,83), (7493,4,4,919,419), (7705,1,2,1879,151), (7912,3,4,5147,419), (8349,2,2,83,4079), (8531,0,0,0,0), (8648,11,2,127,199), (8725,2,6,79,163), (8878,6,2,10103,167), (8906,5,6,439,103), (9455,0,0,0,0), (9637,1,3,1327,211), (9729,3,1,367,71), (9959,1,4,1871,8447), (10412,0,0,0,0), (10714,1,1,1399,271), (10879,8,9,743,71), (11946,1,3,3527,419), (12121,0,0,0,0), (12995,1,1,107,71), (13064,1,1,4523,1951), (13409,2,2,431,887), (13685,6,8,167,3371), (13841,3,1,5807,263)],
   [(13912,3,3,103,4871), (14216,3,2,599,367), (14283,1,1,383,139), (14766,1,2,71,479), (14835,4,3,839,3343), (14904,4,11,307,1427), (15042,5,3,7951,6883), (15073,1,3,179,2143), (15602,1,3,139,131), (15609,3,5,83,2731), (15824,3,2,179,419), (15847,1,17,151,43), (16004,4,1,151,83), (16376,2,1,523,6047), (17066,2,3,1319,7547), (17480,0,0,0,0), (17733,8,1,127,10631), (17852,5,3,479,347), (18120,5,1,4391,163), (18354,0,0,0,0), (18538,0,0,0,0), (18582,0,0,0,0), (19178,3,5,83,67), (19228,0,0,0,0), (19619,1,2,211,127)]].flatten)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2432_ok : Checked (Cleared 34 20386 621618713 checks part2432) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2448 : List Entry := [
  (18269, [(18525,9,1,2399,223)]),
  (18287, [(19608,10,2,131,79)]),
  (18289, [(2967,4,2,71,67)]),
  (18301, []),
  (18307, [(915,5,2,947,563), (7843,2,3,5563,383)]),
  (18311, [(13547,6,1,43,191)]),
  (18313, []),
  (18329, [(13547,1,4,811,47)]),
  (18331, [(1767,3,3,2659,307), (3552,1,2,263,103), (8949,1,5,431,151), (13213,2,1,463,719)]),
  (18341, []),
  (18349, [(2356,4,1,163,107), (3680,1,5,103,211), (7068,4,2,743,67), (11780,5,7,10039,83), (12834,2,2,3259,3607), (13547,2,1,7351,211)]),
  (18353, [(17081,1,1,103,367)]),
  (18367, []),
  (18371, [(589,5,8,223,727), (19437,1,6,743,71)]),
  (18373, [(4922,7,2,151,307), (6256,3,4,1087,2179), (10602,0,0,0,0), (12834,1,2,263,331), (15181,0,0,0,0), (17949,2,2,331,71), (19596,6,2,131,2887), (19964,5,1,83,127)]),
  (18379, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2448_ok : Checked (Cleared 34 20386 621618713 checks part2448) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2464 : List Entry := [
  (18397, [(16422,2,7,491,79)]),
  (18401, [(14725,3,2,67,431)]),
  (18413, []),
  (18427, [(9177,6,6,6199,2339), (10488,3,8,563,619), (13547,1,4,6311,7019)]),
  (18433, []),
  (18437, []),
  (18439, [(6151,1,2,211,1567)]),
  (18443, [(644,3,1,1327,71), (4807,4,2,151,383)]),
  (18449, [(2852,3,1,227,443), (9982,1,5,179,467), (13984,0,0,0,0), (15686,2,10,5647,79)]),
  (18451, [(5451,3,5,419,2971), (20026,4,6,947,191)]),
  (18457, [(5738,2,8,463,5711), (13547,1,1,179,67), (19251,2,3,683,331)]),
  (18461, [(9614,5,4,2719,719), (12834,2,1,5227,359), (13452,2,1,8803,223), (17081,3,4,83,67)]),
  (18481, []),
  (18493, [(3496,2,4,67,107), (7771,2,4,79,1171), (8740,1,2,1451,79)]),
  (18503, [(13547,1,3,467,43), (18538,8,1,3847,223), (19551,12,1,2659,439)]),
  (18509, [(3496,1,1,3539,211), (16340,2,2,6571,643), (17825,3,1,199,107)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2464_ok : Checked (Cleared 34 20386 621618713 checks part2464) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2480 : List Entry := [
  (18517, [(2451,1,5,223,1759), (12420,1,3,79,67), (13547,1,2,271,43)]),
  (18521, [(5301,5,1,127,151), (13547,4,1,271,1499), (19798,5,2,419,5743)]),
  (18523, [(1311,1,2,14407,151)]),
  (18533, []),
  (18539, []),
  (18541, [(12834,2,8,3331,331)]),
  (18553, [(874,2,4,47,83), (1426,4,2,619,107), (7429,2,11,79,7027), (10534,1,1,211,1471)]),
  (18563, [(2139,2,1,107,719), (3299,1,1,3407,271), (10695,3,1,887,1279), (11408,5,1,547,67), (18693,9,6,127,11027)]),
  (18569, [(2014,4,3,1907,67), (2679,5,1,71,283), (6450,2,2,211,131), (6536,1,1,127,8951), (7629,1,2,883,131), (9614,3,8,571,11743), (10925,4,3,43,67), (12604,3,3,1423,14827), (13452,1,4,283,163), (14060,4,1,251,83), (14863,3,1,491,71), (16606,2,6,131,127), (17043,1,1,4507,10067), (17296,2,1,523,163), (17480,1,6,83,167), (17917,1,2,1871,1303), (18088,1,1,251,103), (19665,1,3,227,1667), (20240,7,2,19,67)]),
  (18583, [(6821,6,2,10723,83)]),
  (18587, [(19251,2,2,167,3119)]),
  (18593, [(1121,2,1,419,6823), (15272,4,1,163,1223)]),
  (18607, [(1178,1,6,2711,199), (1444,4,4,491,71), (1798,1,4,83,2803), (4495,2,1,251,131), (8835,4,3,691,83), (11571,1,2,4643,1571), (11780,3,5,691,79), (13490,2,2,331,67), (15903,3,10,103,431), (16492,1,9,2179,271), (16682,2,4,131,523), (17951,2,6,439,2083), (19251,0,0,0,0), (20150,1,1,3539,307)]),
  (18617, []),
  (18637, []),
  (18653, [(1166,2,3,1531,127), (1767,3,5,1759,67), (3906,1,6,151,163), (4991,0,0,0,0), (8835,5,1,223,67), (9424,2,2,103,79), (10664,3,3,151,139), (13547,0,0,0,0), (15675,1,2,79,1327), (17290,2,3,643,79), (20197,5,5,131,1787)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2480_ok : Checked (Cleared 34 20386 621618713 checks part2480) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2496 : List Entry := [
  (18661, [(18354,1,2,15739,199)]),
  (18671, [(13547,2,5,359,43)]),
  (18673, [(1235,2,2,647,347), (7843,5,2,17099,631), (9269,4,4,4943,211)]),
  (18677, [(1863,1,2,419,5387), (5374,3,2,383,79), (8556,1,1,67,607), (11362,0,0,0,0), (13547,0,0,0,0), (13846,8,4,139,83), (15732,0,0,0,0)]),
  (18679, []),
  (18691, []),
  (18701, [(713,3,1,67,71), (16606,1,2,31,103)]),
  (18713, []),
  (18719, [(12673,1,1,67,8039), (13547,3,1,467,71)]),
  (18731, [(13547,3,3,2339,139)]),
  (18743, [(12502,2,12,151,71), (13547,5,1,271,191), (15295,6,5,83,227)]),
  (18749, [(14725,2,2,12007,239), (20026,5,1,179,311)]),
  (18757, [(7958,1,1,227,67), (18791,1,4,283,131)]),
  (18773, [(4712,1,2,131,127)]),
  (18787, [(5244,4,8,607,1063), (17158,6,3,647,167)]),
  (18791, [
   [(31,5,2,8123,347), (247,0,0,0,0), (313,6,1,79,491), (335,1,2,163,751), (432,3,1,139,11159), (496,1,1,1783,3919), (527,2,2,131,487), (558,1,4,283,251), (589,0,0,0,0), (620,1,3,1039,67), (714,3,2,83,71), (806,1,1,2659,163), (868,6,4,9203,3391), (961,9,1,2143,4831), (1112,1,3,311,79), (1199,1,9,71,1543), (1263,7,1,1399,307), (1395,1,4,83,5783), (1426,0,0,0,0), (1457,2,2,331,5743), (1620,4,1,4231,1423), (1860,5,1,163,67), (1871,4,6,1051,71), (1953,3,1,2239,1663), (2046,6,7,523,67)],
   [(2108,4,3,1987,83), (2232,3,1,467,251), (2263,2,2,479,227), (2325,1,2,4639,1231), (2343,5,2,1579,211), (2356,0,0,0,0), (2387,3,2,659,1627), (2732,4,10,211,67), (2790,1,2,271,5783), (2914,1,1,331,5743), (2985,3,1,599,251), (3196,19,1,19,7079), (3218,3,2,347,2131), (3441,2,1,3671,199), (3487,1,1,4691,71), (3509,1,2,419,6779), (3534,0,0,0,0), (3603,1,2,271,167), (3689,2,3,6883,103), (3782,3,1,751,607), (3863,4,4,12527,131), (3875,2,2,8011,1307), (3995,3,1,1999,9203), (4146,4,2,83,67), (4157,2,3,1499,227)],
   [(4185,1,7,2267,1483), (4402,8,4,79,139), (4503,0,0,0,0), (4712,0,0,0,0), (4867,3,1,823,3943), (4929,10,5,1187,71), (4956,7,3,439,14327), (4960,4,6,683,1667), (4991,0,0,0,0), (5053,1,7,911,599), (5208,1,6,9203,71), (5270,2,13,967,12671), (5334,1,8,1879,151), (5431,4,1,67,199), (5525,2,2,431,467), (5615,2,3,523,79), (5647,3,14,347,571), (5664,14,2,691,283), (5859,1,1,2239,163), (5868,1,1,17351,307), (5890,0,0,0,0), (6101,1,1,151,79), (6355,1,6,839,331), (6392,13,2,67,647), (6414,2,2,251,523)],
   [(6448,1,1,67,17159), (6479,0,0,0,0), (6480,1,4,4231,263), (6486,0,0,0,0), (6510,2,1,18127,2543), (6665,0,0,0,0), (6696,1,1,467,491), (6746,1,2,191,2083), (6758,11,3,2551,827), (6789,2,1,2039,307), (7040,6,2,727,79), (7285,4,1,487,311), (7316,1,2,1447,1103), (7450,10,3,163,1259), (7739,6,1,79,139), (7812,2,3,79,3967), (7843,0,0,0,0), (7874,3,1,227,103), (7936,4,4,3863,379), (8122,2,5,107,17291), (8184,3,2,83,1087), (8228,1,2,71,10151), (8587,2,3,71,283), (8711,1,2,5591,12611), (8742,7,1,71,2803)],
   [(8751,1,3,79,1223), (8768,4,5,691,83), (8773,6,1,1867,3947), (8890,2,6,223,503), (8951,5,1,191,9319), (8984,5,2,107,103), (9253,0,0,0,0), (9269,0,0,0,0), (9283,5,3,8807,1319), (9331,0,0,0,0), (9362,4,8,419,227), (9363,1,4,83,311), (9424,0,0,0,0), (9517,2,2,1511,211), (9548,1,12,227,13931), (9579,3,1,499,503), (9641,1,2,1063,887), (9672,2,13,10531,379), (9703,2,6,83,863), (9729,0,0,0,0), (10168,2,1,599,67), (10230,4,2,311,463), (10236,3,6,14759,1367), (10695,0,0,0,0), (10722,2,2,1223,1579)],
   [(10757,1,1,191,9859), (10850,1,3,983,6271), (10873,1,7,7027,523), (10898,1,2,3307,13159), (10974,1,2,179,199), (10992,3,3,199,107), (11005,1,2,1811,1699), (11098,3,1,211,4243), (11381,0,0,0,0), (11430,1,1,911,3643), (11583,2,2,211,67), (11859,3,2,307,79), (12072,3,2,283,223), (12136,1,1,383,10667), (12183,5,6,179,443), (12245,1,1,307,67), (12255,0,0,0,0), (12276,1,2,523,151), (12307,5,10,911,107), (12431,3,5,719,103), (12512,0,0,0,0), (12524,2,2,991,2383), (12586,4,1,151,787), (12806,0,0,0,0), (12925,3,1,9311,151)],
   [(13082,2,2,8563,383), (13119,3,3,983,6047), (13216,4,1,3359,883), (13435,1,2,491,191), (13473,1,4,307,10243), (13505,6,1,331,311), (13547,0,0,0,0), (13605,4,2,67,367), (13609,2,1,67,107), (13671,1,2,211,127), (13764,2,1,971,79), (13789,2,1,1871,199), (13875,5,1,211,283), (13886,1,1,79,167), (13888,2,5,127,6827), (14012,2,1,7591,271), (14074,4,1,67,2791), (14313,4,6,4231,67), (14601,1,2,823,5507), (14836,1,5,251,439), (14955,1,7,4483,127), (15049,1,1,619,2287), (15063,5,3,163,131), (15066,1,3,199,211), (15128,6,1,127,1579)],
   [(15159,2,3,79,67), (15190,2,1,71,131), (15252,1,1,379,239), (15376,1,1,439,2467), (15395,3,3,487,17351), (15438,1,2,10463,883), (15500,2,4,827,151), (15614,1,4,151,2543), (15808,0,0,0,0), (16027,2,2,2671,83), (16058,4,2,443,211), (16090,2,11,199,1231), (16488,2,1,199,17299), (16575,2,1,107,199), (16585,1,2,227,587), (16678,1,1,191,2087), (16740,7,4,83,223), (16833,1,3,67,79), (16864,1,1,139,1583), (16895,6,1,631,1747), (16957,5,2,11503,151), (16988,1,1,4583,283), (17051,3,4,983,139), (17174,1,3,71,14419), (17179,4,1,3643,6311)],
   [(17196,5,5,151,9739), (17317,2,1,127,6131), (17484,4,3,163,1543), (17600,1,4,71,83), (17625,1,3,647,1871), (17719,3,5,443,1171), (17838,1,6,67,239), (17932,14,3,71,463), (18011,1,4,167,131), (18073,1,2,79,1303), (18166,5,1,12343,443), (18259,0,0,0,0), (18290,5,3,83,479), (18321,4,2,1307,811), (18414,2,2,103,107), (18497,5,2,223,127), (18680,7,4,1231,283), (18863,1,1,79,5099), (18910,1,1,67,2311), (18918,2,2,691,547), (18979,4,3,211,367), (18982,5,6,523,71), (19169,3,5,727,79), (19371,1,2,2339,14083), (19499,5,3,103,751)],
   [(19561,1,3,107,1123), (19592,1,2,271,727), (19623,4,1,10091,983), (19716,4,14,307,67), (19747,5,6,139,10223), (19749,3,1,211,67), (19824,4,2,691,67), (19840,1,11,683,131), (19902,1,2,127,103), (20079,0,0,0,0)]].flatten)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2496_ok : Checked (Cleared 34 20386 621618713 checks part2496) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2512 : List Entry := [
  (18793, [(2622,1,5,311,31), (5510,1,3,83,71), (11362,1,1,6091,6151), (13115,1,1,251,167)]),
  (18797, [(16169,10,2,467,971), (20349,1,6,127,107)]),
  (18803, [(12926,1,2,2707,131), (13547,2,7,1451,179)]),
  (18817, [(1691,6,4,347,311), (2070,2,1,6547,127), (2093,1,14,79,431), (2736,3,3,479,227), (3105,2,4,503,3079), (5244,1,7,1543,271), (5681,1,1,947,2683), (5871,5,1,263,107), (7429,2,4,443,307), (8360,1,4,107,1187), (13572,2,3,367,6091), (14231,4,7,59,71), (14536,4,2,67,167), (16169,1,4,103,587), (17366,4,1,43,1279), (17670,0,0,0,0), (18316,2,4,71,431), (18791,1,2,4003,179), (19619,1,6,67,47)]),
  (18829, [(3534,0,0,0,0), (5146,1,2,103,1483), (9269,3,1,83,163), (13547,0,0,0,0), (18166,7,1,163,347)]),
  (18839, [(13547,1,2,827,131)]),
  (18841, [(19437,1,2,18211,71)]),
  (18859, [(6200,1,3,107,19)]),
  (18869, [(6555,7,1,10151,107), (13110,7,5,163,127)]),
  (18877, [(12236,2,1,211,103)]),
  (18881, []),
  (18883, [(494,3,2,71,103), (2945,3,1,79,103), (4541,3,1,71,2683), (5852,1,1,67,1427), (5890,2,5,311,227), (7068,1,6,1907,607), (12369,3,1,263,167), (13547,0,0,0,0), (14056,2,5,127,5791), (14136,2,3,18131,607), (16036,1,1,67,83), (17765,8,1,491,311), (17917,0,0,0,0), (18259,2,4,383,1979), (19437,1,12,1811,71)]),
  (18899, [(3629,1,2,263,1607), (13110,1,9,83,67)]),
  (18911, [(13206,1,1,139,2963)]),
  (18913, [(13547,3,8,1087,227)]),
  (18917, [(621,2,2,19,127), (2736,4,1,83,71)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2512_ok : Checked (Cleared 34 20386 621618713 checks part2512) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2528 : List Entry := [
  (18919, [(17081,1,1,283,311), (17963,2,1,911,107), (19136,1,1,59,1091), (20349,6,7,359,491)]),
  (18929, [(2356,1,3,283,103), (4123,1,2,6379,839), (7486,5,3,13763,67), (8246,9,1,311,839), (9206,1,2,103,199), (10013,3,1,271,4583), (10773,1,6,491,331), (11115,5,1,907,1447), (15371,4,1,1367,443), (16492,6,1,1487,131), (17309,2,1,283,599)]),
  (18943, [(7647,6,3,151,167), (13888,1,6,379,131), (18321,3,8,727,439)]),
  (18947, []),
  (18959, []),
  (18961, [(589,1,2,47,547), (2945,3,8,5059,103), (7429,10,3,103,167)]),
  (18973, [(8587,2,2,83,131), (15067,1,5,883,467)]),
  (18979, [(6560,3,2,71,8443)]),
  (19001, [(13547,4,3,4451,107)]),
  (19009, [(10902,5,4,6367,727)]),
  (19013, [(589,2,1,14783,131)]),
  (19021, [(298,3,1,127,67), (5521,4,1,103,16363), (5797,1,3,4079,251), (6840,1,1,103,283), (7068,3,2,3359,191), (9101,4,2,6211,971), (10051,0,0,0,0), (11000,12,1,47,883), (16967,1,3,83,139), (16988,1,6,67,103), (18848,5,2,83,139), (19437,2,5,199,4751), (20102,0,0,0,0)]),
  (19031, [(931,8,4,227,251)]),
  (19037, [(19228,3,1,1747,67)]),
  (19049, [(13547,4,4,151,71)]),
  (19051, [(1311,7,10,2099,103), (11799,3,5,43,1303), (13547,1,4,607,79)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2528_ok : Checked (Cleared 34 20386 621618713 checks part2528) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2544 : List Entry := [
  (19067, [(1197,1,3,2411,743), (2242,1,2,71,103), (4743,9,2,7243,1607), (6448,2,5,647,6491), (7068,1,2,2711,2707), (8153,3,2,103,1123), (8378,1,4,3511,179), (10013,1,6,79,2671), (12958,2,1,179,787), (19344,2,10,419,67)]),
  (19069, [(14136,6,6,4919,239)]),
  (19073, [(6417,2,4,107,71)]),
  (19079, [(10051,1,8,1019,79)]),
  (19081, [(1748,1,3,199,211), (3059,7,1,3863,131), (6118,8,4,167,1867), (6417,1,1,1471,907), (13547,4,4,131,47)]),
  (19087, [(12847,4,3,8647,59)]),
  (19121, []),
  (19139, [(9193,1,1,19,139), (14973,3,1,251,7963)]),
  (19141, [(13547,3,2,1187,59)]),
  (19153, [(18259,6,3,6263,5323), (18538,1,5,439,19)]),
  (19157, [(3420,1,1,379,67), (5700,2,5,383,107), (13547,2,4,127,379), (13984,3,2,1259,439)]),
  (19163, [(7912,3,5,71,107)]),
  (19171, [(4278,3,2,347,13691), (13915,1,11,71,163)]),
  (19177, [(4807,3,2,79,347), (8170,2,1,191,9283), (12014,1,3,499,643), (16340,1,3,191,8663)]),
  (19181, []),
  (19183, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2544_ok : Checked (Cleared 34 20386 621618713 checks part2544) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2560 : List Entry := [
  (19189, [(1520,6,10,107,67), (1748,1,5,367,79), (2413,2,1,7027,239), (3059,1,1,139,71), (4109,1,5,271,191), (6422,3,1,6163,223), (8683,1,1,167,163), (8740,4,1,8123,79), (10488,1,4,1171,3067), (10557,1,1,727,79), (10963,5,6,67,79), (13262,1,5,191,1723), (13547,0,0,0,0), (13662,2,2,1559,5147), (14858,11,6,103,263), (14877,3,1,67,163), (15111,4,7,239,823), (15295,1,1,5807,491), (16777,1,5,79,523), (17043,6,2,2179,71), (17822,7,2,17839,151), (18354,2,3,83,643)]),
  (19207, [(3648,1,4,19163,563), (11985,3,5,163,2791), (13423,4,1,67,227)]),
  (19211, [(5415,4,1,83,967), (6851,2,6,43,107)]),
  (19213, [(8740,4,1,151,9007), (11856,3,1,71,83), (13547,2,4,199,7699), (17112,4,3,1123,71)]),
  (19219, [(4807,3,4,463,71), (8866,1,4,43,79)]),
  (19231, [(20102,4,7,367,47)]),
  (19237, [(874,4,3,271,4219), (13628,2,3,1163,811)]),
  (19241, [(9424,1,1,547,1091), (13547,1,1,151,1459), (20102,1,4,503,1499)]),
  (19247, [(6479,0,0,0,0), (8556,2,1,307,71), (10837,2,2,2131,619)]),
  (19249, []),
  (19259, []),
  (19267, [(13547,4,8,83,4679)]),
  (19273, [(4807,2,5,67,107), (16606,3,5,1151,211)]),
  (19289, [(17568,2,4,271,359)]),
  (19297, [(1729,3,3,8447,883), (6536,4,3,271,71), (11594,2,3,563,547), (16682,2,3,3019,131), (17081,1,6,83,67)]),
  (19301, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2560_ok : Checked (Cleared 34 20386 621618713 checks part2560) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2576 : List Entry := [
  (19309, [(9936,1,1,167,2663), (17860,2,11,107,2011)]),
  (19319, [(6555,9,2,191,443)]),
  (19321, [(4161,7,15,163,47), (13547,3,3,79,127)]),
  (19333, []),
  (19361, [(713,8,4,311,67), (3956,1,6,4003,167), (10051,0,0,0,0), (15065,1,1,71,179), (18290,1,3,79,71)]),
  (19373, [(13547,1,1,12503,971)]),
  (19379, []),
  (19381, [(6118,2,1,3851,103), (13547,2,2,2803,1847)]),
  (19387, [(12121,2,2,263,307), (13547,1,1,463,47)]),
  (19391, [(186,1,3,1619,199), (19251,1,2,79,359)]),
  (19399, [(7277,0,0,0,0), (7677,1,1,419,443), (9890,4,2,379,2711), (18032,3,1,263,367), (18538,4,2,71,1951)]),
  (19403, [(342,1,2,479,71), (5244,4,6,17203,139), (13547,1,6,619,163)]),
  (19417, [(323,1,1,823,1559), (6726,2,1,839,79), (9614,6,1,347,211), (13452,1,2,839,4111)]),
  (19421, []),
  (19423, [(2185,3,3,127,1607), (10491,1,3,331,1103), (14260,5,1,9043,19)]),
  (19427, [(18791,1,1,1303,139)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2576_ok : Checked (Cleared 34 20386 621618713 checks part2576) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2592 : List Entry := [
  (19429, []),
  (19433, []),
  (19441, []),
  (19447, [(13478,3,3,199,191), (13547,2,8,167,43), (18290,1,7,3343,487)]),
  (19457, [(10602,5,1,227,607), (11115,4,1,283,23), (13291,4,1,503,179), (18791,1,6,9439,479)]),
  (19463, [(5700,1,7,79,127), (6789,1,6,83,223), (13110,4,1,239,103)]),
  (19469, [(3312,1,5,223,67), (14858,10,4,15031,31), (17265,8,1,47,71), (18791,5,5,491,163)]),
  (19471, [(6479,2,3,131,23)]),
  (19477, [(5129,4,7,12739,439), (13547,4,6,43,4211)]),
  (19483, [(11742,1,1,83,619), (11989,1,2,419,59), (16169,8,1,13259,263)]),
  (19489, []),
  (19501, [(2852,1,4,191,67), (3572,5,3,79,83), (7144,3,2,263,151), (9671,1,1,571,3347), (13547,1,2,347,283)]),
  (19507, [(15295,1,1,467,83)]),
  (19529, [(3059,2,5,43,191), (6555,9,3,839,727), (9177,4,2,127,5527), (17765,1,6,16111,1523)]),
  (19531, [(9517,2,4,67,151), (15686,3,1,79,239)]),
  (19541, [(2622,3,3,59,107), (13110,5,2,79,5347)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2592_ok : Checked (Cleared 34 20386 621618713 checks part2592) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2608 : List Entry := [
  (19543, [(12958,6,1,443,79)]),
  (19553, [(3197,2,7,43,131), (17112,7,2,467,919), (19189,2,2,83,3631)]),
  (19559, []),
  (19561, [(2219,6,1,103,71), (2967,1,5,83,79), (3196,9,11,19,7079), (3995,2,2,1619,163), (5428,4,2,199,503), (6392,8,7,67,647), (6897,3,4,751,2251), (8038,1,4,107,167), (8717,2,1,103,383), (10925,2,2,71,83), (10971,4,2,463,571), (17043,4,6,107,71), (19665,6,5,127,6131), (20102,1,2,367,71)]),
  (19571, [(589,10,1,4691,607), (5704,1,1,151,179), (7866,2,1,199,83), (13110,1,1,2179,487), (17227,1,2,431,4591)]),
  (19577, []),
  (19583, []),
  (19589, [(12852,1,5,6827,151), (17112,6,6,127,1051)]),
  (19597, [(13547,1,5,199,71), (18791,2,2,79,2423)]),
  (19603, []),
  (19609, [(9614,2,1,151,823)]),
  (19619, [(329,1,5,379,251), (3515,1,3,127,107), (4921,3,12,491,443), (5301,2,1,1663,9067), (6346,1,2,163,887), (7144,3,1,419,2287), (7316,3,1,67,431), (7440,3,7,163,79), (8417,1,1,71,463), (8835,1,1,587,2131), (15314,1,5,199,71)]),
  (19627, [(3680,2,10,13159,17027), (9982,1,4,79,8807), (13156,5,4,131,151), (14168,1,6,16979,107)]),
  (19661, [(13547,2,3,67,1783), (18167,2,1,6547,4363)]),
  (19673, []),
  (19681, [(13547,1,2,239,59), (17480,3,1,5003,2687)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2608_ok : Checked (Cleared 34 20386 621618713 checks part2608) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2624 : List Entry := [
  (19687, [(2790,1,1,1039,947), (6479,2,2,107,47)]),
  (19693, [(8246,5,7,727,2351), (13547,1,2,43,1231)]),
  (19697, [(15295,5,3,271,83), (15985,3,4,227,307)]),
  (19699, [(3658,4,3,179,107), (6650,1,1,3163,2003), (9145,1,2,2311,131)]),
  (19709, []),
  (19711, [(8987,3,3,71,1039), (9272,1,3,491,163), (9842,2,3,83,103), (11590,4,4,199,6871), (15903,3,1,1231,179), (18848,2,2,739,3863)]),
  (19717, [(12340,1,4,19,71), (19513,3,5,223,1187)]),
  (19727, [(15996,1,1,71,67)]),
  (19739, [(5187,1,2,151,983), (20102,5,2,67,311)]),
  (19741, [(11362,0,0,0,0), (15784,1,7,3163,79), (19773,4,1,6091,503)]),
  (19751, [(8246,1,1,5179,727), (13547,3,5,1907,1459)]),
  (19753, []),
  (19757, [(1938,1,1,67,419), (2584,3,3,107,379), (3534,1,3,79,151), (10354,1,2,5023,67), (13547,0,0,0,0), (14725,2,2,17419,631), (15504,1,5,1471,79), (17670,4,2,67,131), (17708,7,2,131,163), (19228,0,0,0,0)]),
  (19759, [(532,2,1,463,311), (13547,1,4,719,71), (19251,5,2,79,19)]),
  (19763, [(9424,3,3,71,163), (11780,5,8,83,67), (18147,1,5,83,491)]),
  (19777, [(16967,1,1,571,43)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2624_ok : Checked (Cleared 34 20386 621618713 checks part2624) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2640 : List Entry := [
  (19781, [(6463,1,1,103,12647), (7163,7,2,191,367), (7843,1,2,907,16103), (14973,4,9,47,67)]),
  (19793, [(2139,5,7,2371,211), (4280,9,1,523,23)]),
  (19801, []),
  (19813, [(13547,3,2,211,587), (17480,4,2,131,79)]),
  (19819, [(589,2,3,71,283), (2299,5,5,547,23), (13386,2,7,79,127)]),
  (19829, [(6555,4,2,1583,887), (16606,5,6,47,83)]),
  (19837, []),
  (19841, [(5890,1,2,1427,163)]),
  (19843, []),
  (19849, [(2983,1,1,67,239), (3644,7,3,271,367), (4123,1,3,191,103), (9318,6,6,691,719), (11153,1,14,2063,67), (12710,2,1,9767,283), (16112,1,1,1283,67), (18202,1,2,7079,107), (18445,2,3,271,2663)]),
  (19853, []),
  (19861, [(12407,2,4,1259,1663), (18755,4,5,4679,1951)]),
  (19867, [(1173,3,7,263,43), (14260,1,4,6343,71)]),
  (19889, [(1767,2,1,587,1291), (2356,5,6,67,239), (14136,2,1,5683,239), (14260,6,2,8819,1543)]),
  (19891, [(13547,3,3,179,191), (15314,3,2,167,83)]),
  (19909, [(11096,1,3,1367,71), (13547,4,2,83,727), (14260,1,1,479,71), (17100,4,1,5711,71)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2640_ok : Checked (Cleared 34 20386 621618713 checks part2640) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2656 : List Entry := [
  (19913, []),
  (19919, []),
  (19927, []),
  (19931, [(2852,2,7,167,1559), (5131,4,4,2851,547), (7843,3,4,223,103), (9982,1,1,419,367), (10506,1,5,67,163), (13547,0,0,0,0), (18791,0,0,0,0)]),
  (19933, [(2185,9,6,12983,331), (3590,2,1,3319,71), (3961,6,2,23,587), (4157,2,2,67,2591), (4218,5,2,523,67), (4347,5,2,163,6379), (4439,2,2,2267,199), (5301,0,0,0,0), (6669,3,1,2819,607), (7429,1,6,79,307), (9614,7,4,619,1499), (10602,0,0,0,0), (11131,3,2,607,487), (11210,1,1,1279,251), (12972,1,6,15683,3463), (13110,8,1,5563,331), (13148,4,6,223,83), (15416,1,1,67,191), (15466,7,1,107,127), (15732,1,3,83,139), (16169,2,4,179,691), (18791,1,2,103,7283)]),
  (19937, [(13547,5,2,47,131), (14012,1,5,167,71), (18979,1,2,467,163)]),
  (19949, []),
  (19961, [(11362,4,1,251,43), (12189,2,7,271,251), (17043,13,6,5851,3671), (19671,2,2,139,7523)]),
  (19963, [(8740,1,2,607,223)]),
  (19969, [(6992,0,0,0,0), (14260,15,1,1291,1031), (15686,1,1,127,15391), (16399,1,4,103,79), (19251,1,2,383,8147), (19866,5,3,1951,1699)]),
  (19973, [(868,1,1,431,4903)]),
  (19979, [(2635,2,1,1543,167), (6417,2,2,379,3119), (7905,3,7,571,199), (8740,4,1,2791,79), (14136,5,4,7159,103), (15371,3,2,3719,4523)]),
  (19991, [(8723,2,10,19,431), (13547,1,3,6763,1483)]),
  (19993, []),
  (19997, [(2852,1,8,167,1559), (8987,1,4,503,4091)]),
  (20011, [(12369,4,3,139,131), (14136,3,5,71,587), (16492,3,3,139,4951)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2656_ok : Checked (Cleared 34 20386 621618713 checks part2656) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2672 : List Entry := [
  (20021, [(13547,3,2,67,3299)]),
  (20023, [(3818,10,3,1223,311), (12741,2,2,107,3607)]),
  (20029, []),
  (20047, []),
  (20051, [(18791,3,5,5059,331)]),
  (20057, [(2185,2,2,691,563), (4047,1,3,12799,283), (5548,2,9,227,43), (6118,1,2,367,103), (6555,2,2,307,67), (8165,1,1,7307,863), (9671,1,1,79,971), (10051,1,2,1487,311), (11362,4,3,67,4091), (12144,2,6,359,71), (13053,1,3,1439,2467), (14060,1,2,239,191), (14421,4,4,83,179), (15732,3,5,79,107), (16161,3,1,947,151), (17020,4,4,1259,643), (17917,5,4,5011,67)]),
  (20063, [(6555,1,3,71,347), (13110,4,3,211,1531)]),
  (20071, []),
  (20081, [(3496,1,2,443,79), (4218,5,4,23,1303), (6479,1,1,631,3083), (13570,1,1,439,191), (13984,6,1,47,83), (16399,1,6,71,103), (16813,0,0,0,0)]),
  (20089, []),
  (20093, [(8740,1,1,239,67), (13509,1,3,191,163)]),
  (20101, [(13547,2,6,359,311), (17917,2,2,443,1487)]),
  (20107, []),
  (20113, [(570,4,3,167,359), (17085,2,1,6199,71), (17917,6,2,199,47), (20026,7,2,13499,571)]),
  (20117, []),
  (20123, [(14212,2,2,1307,823)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2672_ok : Checked (Cleared 34 20386 621618713 checks part2672) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2688 : List Entry := [
  (20129, [(2914,2,4,907,223), (13547,1,3,307,479)]),
  (20143, [(13547,1,2,271,47)]),
  (20147, [(13547,1,3,151,499), (14663,2,9,1447,19)]),
  (20149, [(13547,4,2,239,131), (19665,1,2,103,1283)]),
  (20159, [(6785,1,3,8011,1223), (13547,0,0,0,0)]),
  (20161, [(10051,4,2,607,71), (13547,4,2,359,83)]),
  (20171, [(589,3,4,5147,107), (1178,5,2,827,107), (4123,1,2,79,271), (6840,4,3,2819,67), (8449,1,1,487,167), (10602,10,1,307,127), (12255,2,5,419,127), (17613,1,2,5591,859), (17993,2,2,6599,1327), (18941,2,1,5623,107)]),
  (20173, []),
  (20177, [(19504,6,2,251,199)]),
  (20183, [(11362,7,3,239,59), (18039,10,1,5779,1063)]),
  (20197, [(2139,2,1,751,1171), (17641,3,3,15091,139)]),
  (20201, [(4712,1,9,883,43)]),
  (20219, [(57,1,1,79,467)]),
  (20231, [(874,3,1,619,1171)]),
  (20233, [(7130,3,1,727,599)]),
  (20249, [(1748,2,5,71,43), (4991,4,2,431,811), (17043,3,10,547,83)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2688_ok : Checked (Cleared 34 20386 621618713 checks part2688) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2704 : List Entry := [
  (20257, [(619,6,5,5807,17099), (12558,5,3,5431,503), (14725,1,2,563,719), (15500,6,1,7963,19), (17917,2,4,1499,131)]),
  (20261, [(4186,1,6,4139,67), (4826,2,1,7499,8563), (13547,6,1,863,907), (17917,1,3,107,43)]),
  (20263, [(589,1,2,547,1319), (1085,2,1,19991,811), (2356,4,1,523,79), (11191,3,2,11491,9067), (12236,0,0,0,0), (17930,7,3,739,5011)]),
  (20269, [(13547,4,1,443,67)]),
  (20287, [(17290,6,1,2851,2711), (19406,3,2,347,83)]),
  (20297, [(4807,2,2,1171,59), (11362,3,2,14759,1907)]),
  (20309, [(663,1,5,4079,239), (4030,9,1,2243,107), (4945,0,0,0,0), (10621,1,13,127,463), (11191,3,1,4759,83), (19570,1,2,8171,743)]),
  (20311, [(3534,0,0,0,0), (4140,2,2,499,211), (10029,1,9,1151,67), (10850,3,2,67,8783), (14834,5,2,71,103), (18791,0,0,0,0)]),
  (20323, [(8246,4,1,239,167)]),
  (20327, [(1853,3,8,4099,23), (10602,5,3,223,2239)]),
  (20333, [(2139,2,1,1063,971), (16588,1,2,79,71), (20102,1,2,191,3559)]),
  (20341, [(5681,6,3,2879,47), (15066,2,1,131,67)]),
  (20347, [(13547,4,1,167,17123), (16307,1,1,7243,71)]),
  (20353, [(4991,3,1,71,191), (13547,1,2,127,2707), (14319,1,1,7607,8563)]),
  (20357, []),
  (20359, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2704_ok : Checked (Cleared 34 20386 621618713 checks part2704) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2720 : List Entry := [
  (20369, [(3667,5,6,131,83)]),
  (20389, [(19902,4,4,163,131)]),
  (20393, [(9614,4,2,503,163)]),
  (20399, []),
  (20401, [(2914,1,1,107,2243), (3895,1,7,151,431), (6479,8,7,131,67), (12578,1,1,383,10567), (13547,0,0,0,0), (14853,1,2,199,367), (15998,1,3,271,163), (18848,5,2,1283,127)]),
  (20407, []),
  (20411, [(13547,2,2,2459,131)]),
  (20429, [(494,2,8,71,103), (943,2,2,79,151), (3971,5,2,43,10799), (4902,2,2,167,71), (5014,3,2,107,811), (6251,3,1,67,79), (6532,2,5,191,59), (6555,4,5,16487,6311), (6992,4,2,71,523), (7866,2,1,239,103), (9804,1,1,167,71), (10298,5,2,1367,71), (10396,7,1,47,1427), (11362,1,2,1307,151), (12312,3,2,179,823), (12502,4,1,463,71), (12673,4,4,1483,227), (14288,6,4,83,127), (15200,4,1,283,71), (15295,2,1,1259,499), (15732,1,8,239,8923), (17319,1,6,167,5443), (19228,3,2,5987,5303), (20286,3,1,6131,7907)]),
  (20431, [(8740,1,1,15887,347)]),
  (20437, [(2622,2,1,307,4259), (5244,1,1,307,4783)]),
  (20441, []),
  (20443, [(4991,3,4,4831,1151)]),
  (20473, []),
  (20477, [(17012,1,1,1123,1531), (18791,2,1,691,991)]),
  (20479, []),
  (20483, [(13547,4,4,2087,211)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2720_ok : Checked (Cleared 34 20386 621618713 checks part2720) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2736 : List Entry := [
  (20497, [(4278,1,1,131,5303), (5681,1,4,43,643)]),
  (20507, [(4712,1,3,23,199), (6479,1,4,1487,79)]),
  (20509, [(19646,1,2,31,67)]),
  (20521, [(4048,2,4,5039,71), (10602,2,6,103,43), (13547,4,1,691,331)]),
  (20533, [(15295,3,4,3539,47)]),
  (20539, [
   [(31,3,9,67,1187), (186,2,3,79,883), (240,4,4,1087,4799), (336,4,1,251,563), (341,1,12,367,71), (401,2,4,467,271), (465,1,1,191,311), (481,5,3,6427,167), (589,0,0,0,0), (868,2,2,151,13859), (1082,1,1,1523,83), (1147,1,1,1447,11471), (1250,8,1,2099,223), (1302,6,13,2039,127), (1333,5,1,103,271), (1364,1,3,139,71), (1488,9,1,251,659), (1519,3,1,199,431), (1680,1,3,179,11743), (1763,4,3,83,107), (1798,8,1,8527,5791), (1975,5,2,67,71), (2108,1,17,2351,2143), (2201,1,2,107,83), (2211,2,1,139,5623)],
   [(2325,2,3,787,79), (2342,4,2,2887,79), (2482,8,3,107,103), (2624,3,6,107,79), (2635,2,2,79,463), (2641,0,0,0,0), (2697,5,1,359,4903), (2839,1,7,2003,67), (2852,0,0,0,0), (2936,3,2,419,383), (2976,5,1,331,2531), (3131,1,2,907,1039), (3286,3,1,103,2711), (3303,4,4,151,131), (3317,1,1,83,8863), (3379,2,2,1031,439), (3472,1,1,103,3079), (3585,3,3,163,1747), (3658,4,3,67,3919), (3999,2,4,2819,599), (4084,1,3,431,4783), (4185,3,2,67,4519), (4325,1,1,223,2311), (4340,4,1,6199,383), (4464,3,2,251,6043)],
   [(4557,1,1,199,7151), (4619,1,10,283,2131), (4761,0,0,0,0), (4858,1,3,191,1039), (4991,0,0,0,0), (5146,6,2,8719,67), (5206,0,0,0,0), (5208,6,6,67,4091), (5286,9,1,907,283), (5301,0,0,0,0), (5486,2,2,359,3191), (5507,1,1,79,2531), (5518,1,1,107,3947), (5673,1,2,139,3023), (5722,4,3,71,79), (5952,3,1,1823,167), (6167,1,2,599,491), (6247,4,11,13183,1283), (6438,1,1,131,479), (6447,1,3,1327,1399), (6634,7,3,10499,359), (6674,0,0,0,0), (6683,5,2,16007,83), (6851,1,3,439,487), (6944,6,7,1459,79)],
   [(6969,0,0,0,0), (7068,0,0,0,0), (7130,0,0,0,0), (7285,0,0,0,0), (7399,4,2,1063,599), (7657,0,0,0,0), (7741,1,3,199,67), (7930,1,3,547,311), (7947,3,1,127,67), (7998,1,2,2819,599), (8184,1,1,631,347), (8248,5,1,127,7687), (8339,1,2,223,1091), (8360,0,0,0,0), (8425,8,2,227,79), (8463,1,2,83,127), (8556,0,0,0,0), (8618,2,2,827,263), (8773,4,1,1151,359), (8866,4,2,167,251), (8889,1,1,443,131), (9145,9,3,5903,2311), (9190,2,2,127,587), (9331,3,3,179,479), (9517,4,5,13999,439)],
   [(9663,2,7,6211,311), (9672,3,1,103,5867), (9951,9,1,20047,251), (10044,3,3,9007,83), (10075,2,2,887,607), (10106,1,1,131,311), (10235,0,0,0,0), (10312,1,1,2179,139), (10450,0,0,0,0), (10478,1,2,67,1367), (10624,2,1,3511,71), (10633,1,1,127,1471), (10695,0,0,0,0), (10811,0,0,0,0), (10849,0,0,0,0), (11005,5,4,383,4483), (11051,1,1,499,103), (11112,3,5,3251,79), (11222,2,2,127,743), (11252,1,1,12911,5387), (11308,4,7,83,127), (11439,6,5,67,103), (11656,0,0,0,0), (11742,0,0,0,0), (11772,7,1,191,103)],
   [(11774,3,1,223,683), (11868,0,0,0,0), (11997,3,6,191,839), (12204,3,1,21227,83), (12213,0,0,0,0), (12338,1,3,1487,167), (12372,11,5,967,2287), (12462,7,3,167,15791), (12555,1,3,67,211), (12617,1,3,79,83), (12772,4,1,4663,239), (12989,1,1,4363,127), (13118,4,6,151,683), (13144,2,1,1787,479), (13230,3,5,67,211), (13295,4,1,859,79), (13299,1,2,503,587), (13330,1,2,347,167), (13333,3,4,71,107), (13547,0,0,0,0), (13613,3,2,15427,419), (13671,8,11,419,107), (13931,2,1,2371,10459), (13950,4,1,3347,199), (14043,2,2,2687,383)],
   [(14105,1,2,3779,10159), (14191,0,0,0,0), (14294,1,3,2767,3191), (14574,6,1,12823,1039), (14632,1,5,67,103), (14663,1,6,211,199), (14835,0,0,0,0), (14892,2,6,15139,67), (14896,0,0,0,0), (15004,5,3,3631,14251), (15128,5,5,251,199), (15221,3,7,331,6491), (15323,1,2,5659,71), (15438,2,11,8719,331), (15531,5,2,4271,67), (15535,5,2,139,79), (15655,3,3,5519,223), (15853,6,1,179,67), (15965,7,5,307,2939), (15996,3,1,263,599), (16057,2,2,131,163), (16182,1,4,83,691), (16461,5,3,5903,17707), (16709,1,2,67,163), (16814,3,2,14627,71)],
   [(16988,3,1,1091,151), (17245,1,1,67,79), (17329,2,4,79,4451), (17360,1,5,6199,971), (17457,0,0,0,0), (17794,1,5,571,17483), (17923,1,6,4051,2239), (17949,1,3,10567,1291), (18042,4,1,4523,211), (18100,3,4,263,563), (18104,4,8,199,443), (18321,3,1,499,131), (18476,10,5,443,523), (18631,1,1,1567,5659), (18662,2,3,163,67), (18736,3,1,103,251), (19061,2,5,607,103), (19220,4,1,167,79), (19437,0,0,0,0), (19444,6,2,2843,131), (19479,3,1,79,167), (19509,7,2,1283,167), (19530,3,1,107,14551), (19654,6,2,79,71), (19697,5,4,199,227)],
   [(19901,1,6,283,419), (20026,0,0,0,0)]].flatten),
  (20543, [(6992,1,1,191,563), (11362,2,4,59,71)]),
  (20549, [(3764,4,4,271,67), (9614,2,2,43,3011), (13547,2,4,1031,107), (17480,1,2,5087,1063), (19228,1,1,43,3011)]),
  (20551, [(15035,1,7,967,659)]),
  (20563, [(8786,1,3,107,103), (9291,1,1,1811,2111)]),
  (20569, [(19760,1,1,199,43)]),
  (20593, []),
  (20597, [(2139,2,3,83,1579), (4807,3,1,107,47), (5842,4,3,83,19), (14421,1,4,107,127)]),
  (20599, [(12673,1,10,131,163), (14611,3,5,1303,211), (17043,1,1,4027,83)]),
  (20611, [(8464,2,1,547,71), (17825,1,1,103,79)]),
  (20627, [(2356,1,6,283,67), (13547,2,2,107,1279), (18285,1,6,19,2039), (18600,5,1,683,6599)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2736_ok : Checked (Cleared 34 20386 621618713 checks part2736) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2752 : List Entry := [
  (20633, [(589,4,3,1487,571), (2945,2,3,71,1319), (7176,2,4,83,739), (13547,1,2,103,283)]),
  (20639, [(18791,1,2,199,2347), (19817,1,1,6427,67)]),
  (20641, [(4617,7,5,479,6491)]),
  (20653, [(437,0,0,0,0), (11270,6,1,17047,439), (11408,1,1,103,911), (11966,2,3,331,367), (13547,0,0,0,0), (13687,4,4,71,1607)]),
  (20663, [(13547,1,1,643,911)]),
  (20681, [(14136,1,4,283,1163)]),
  (20693, [(5244,1,6,191,79)]),
  (20701, [(138,2,3,103,419), (2852,3,1,1039,19), (9367,6,3,1163,4519), (12121,1,1,103,1987), (13547,5,1,179,3803)]),
  (20707, [(5487,8,1,6151,19), (15249,3,3,16487,223)]),
  (20717, [(12369,8,4,5231,131)]),
  (20719, [(1629,2,1,19379,419)]),
  (20729, [(7836,1,1,139,223), (19964,4,1,3767,139)]),
  (20731, [(15387,5,1,991,43), (16492,12,3,191,1607)]),
  (20743, []),
  (20747, [(8303,1,2,131,379), (16606,7,1,6067,379), (20336,1,2,151,1483)]),
  (20749, [(11647,2,8,7019,1699)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2752_ok : Checked (Cleared 34 20386 621618713 checks part2752) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2768 : List Entry := [
  (20753, [(4324,1,3,7727,251), (4807,9,1,11311,191), (5890,4,5,43,2731)]),
  (20759, [(6954,2,3,1667,1487), (17940,2,1,13063,431)]),
  (20767, [(1426,1,3,107,71), (3565,3,4,347,5227), (13144,2,2,179,71)]),
  (20771, []),
  (20773, [(15479,6,2,379,2671), (18477,2,1,223,67)]),
  (20777, [(8835,2,1,151,239)]),
  (20789, [(7084,1,1,12391,107)]),
  (20807, [(15781,1,3,907,67)]),
  (20809, [(4560,3,3,439,179), (4590,1,1,7039,883), (13547,7,1,9187,107)]),
  (20821, [(4370,1,1,131,15971), (6004,4,1,1951,71), (6555,4,1,43,83), (10672,4,6,79,7759), (13110,2,7,43,79), (13547,9,2,139,4447)]),
  (20833, [(3059,1,2,2087,191), (12958,3,4,1303,47)]),
  (20837, []),
  (20843, [(5822,1,1,67,599), (8740,0,0,0,0), (14260,4,2,2003,811), (17825,1,3,151,347)]),
  (20849, [(5472,5,1,3803,79), (14573,11,3,67,83), (20102,6,1,79,3343)]),
  (20857, [(3097,8,5,43,1307)]),
  (20861, [(1767,1,3,307,751), (2945,8,1,283,79), (3572,2,9,71,619), (5358,7,3,211,6791), (6669,6,1,167,3947), (7144,1,7,71,2551), (9443,1,2,211,2203), (12901,1,5,659,239), (13547,0,0,0,0)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2768_ok : Checked (Cleared 34 20386 621618713 checks part2768) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2784 : List Entry := [
  (20873, []),
  (20879, [(3243,3,2,11903,71), (16169,2,2,179,10739), (17112,1,2,199,107)]),
  (20887, []),
  (20897, [(3534,2,3,71,163)]),
  (20899, [(13547,1,1,43,71), (14725,3,3,83,479), (17670,1,1,151,13187)]),
  (20903, [(4351,1,3,647,71), (11191,2,5,283,11587), (13547,1,2,4003,599)]),
  (20921, [(11362,1,3,359,17939)]),
  (20929, []),
  (20939, []),
  (20941, [(8246,2,2,631,439), (8556,4,4,139,1259), (9177,5,8,359,1511), (10787,3,4,19,2647), (13547,2,1,67,79), (19964,3,4,683,151)]),
  (20947, [(1333,2,6,983,107), (9331,2,5,139,167)]),
  (20953, [(1178,2,3,6131,3767), (4712,1,1,4139,571), (5301,2,2,103,223), (6696,1,1,2243,67), (10044,1,1,8599,127), (12065,4,1,1031,587), (14345,2,4,2999,79), (16309,1,3,191,79)]),
  (20957, [(4807,0,0,0,0), (5547,6,1,271,67), (11495,0,0,0,0), (13490,0,0,0,0), (17825,5,1,83,139)]),
  (20959, [(14421,3,2,127,907)]),
  (20963, [(14973,4,2,14243,691)]),
  (20981, [(2622,2,1,1811,271), (11191,2,1,283,179)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2784_ok : Checked (Cleared 34 20386 621618713 checks part2784) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2800 : List Entry := [
  (20983, []),
  (20989, []),
  (21001, [(13547,2,1,67,263)]),
  (21011, []),
  (21013, [(2945,4,3,167,23), (10716,2,2,67,79)]),
  (21017, [(10925,1,1,7559,307), (13547,3,3,491,107), (14061,4,2,479,107)]),
  (21019, [(4209,1,1,163,79), (10602,9,1,10247,167)]),
  (21023, [(6107,2,5,211,19), (12236,1,2,4259,743), (13547,3,1,359,107), (15824,1,6,1499,83), (19343,2,1,83,4327)]),
  (21031, [(2481,3,1,71,20543)]),
  (21059, []),
  (21061, [(2356,3,3,67,59), (16399,1,1,191,19)]),
  (21067, [(19437,3,1,1667,467)]),
  (21071, [(6417,1,1,163,211), (7130,4,2,6619,223), (11408,1,4,6551,5179), (15686,9,1,139,311), (16399,2,1,239,659), (18834,1,1,5563,607), (19565,6,2,67,2551), (20378,3,4,1559,631)]),
  (21089, [(13547,4,3,563,18919)]),
  (21101, []),
  (21107, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2800_ok : Checked (Cleared 34 20386 621618713 checks part2800) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2816 : List Entry := [
  (21113, [(4712,5,1,659,167), (6156,3,1,3547,151), (9039,1,3,787,503), (10051,4,2,131,79)]),
  (21121, [(6897,5,2,43,71), (15409,2,5,3911,79)]),
  (21137, [(2945,1,1,6871,151), (3534,2,1,691,3023), (9196,3,4,107,2671), (11780,5,3,12539,683), (18259,2,1,14771,227), (19114,5,1,2699,71)]),
  (21139, [(13547,1,6,167,443)]),
  (21143, []),
  (21149, [(6808,1,3,19,139), (20026,2,1,79,43)]),
  (21157, []),
  (21163, [(6479,1,2,691,547)]),
  (21169, []),
  (21173, [(437,1,2,163,1571), (2415,1,1,619,103), (5405,2,2,1091,163), (6187,2,5,599,1459), (7011,6,1,13759,67), (8303,1,1,131,479), (10051,3,1,1019,263), (10925,6,1,67,79), (14421,1,3,659,11731), (15295,1,9,283,2971), (17347,1,4,467,67), (19228,1,2,491,139), (19665,3,1,191,383)]),
  (21179, [(13547,1,2,131,751), (17670,5,1,3659,1039)]),
  (21181, [(2945,3,1,107,23), (4048,9,3,163,103), (12958,5,1,67,1039)]),
  (21187, []),
  (21191, []),
  (21193, [(1748,2,2,503,907), (5244,1,1,487,139), (5301,2,2,139,631)]),
  (21209, [(3059,14,1,59,863), (9177,5,6,4871,2267), (10695,2,1,223,71)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2816_ok : Checked (Cleared 34 20386 621618713 checks part2816) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2832 : List Entry := [
  (21211, [(13547,1,3,139,839)]),
  (21221, [(12958,5,1,103,79)]),
  (21223, [(1656,1,3,83,719), (2254,2,1,71,971), (13547,0,0,0,0)]),
  (21227, [(7130,6,1,107,67), (13547,1,2,151,443)]),
  (21247, [(9424,1,6,43,227)]),
  (21269, [(5084,7,4,263,2719), (13547,2,2,67,43), (17366,2,3,67,131), (17794,2,2,263,4091)]),
  (21277, []),
  (21283, [(14136,1,1,179,199), (19437,8,6,43,1319)]),
  (21293, []),
  (21299, [(505,2,2,8179,79), (713,3,3,1619,103), (1515,6,2,151,311), (2139,1,1,1619,103), (2852,5,3,19543,599), (4278,3,1,67,359), (5980,2,4,2591,79), (8556,4,1,79,599), (9486,5,6,1319,227), (13547,0,0,0,0), (14260,1,1,19543,223), (16744,1,4,3863,83), (17112,2,1,79,71), (19008,1,7,2459,139), (19608,0,0,0,0), (20150,3,5,12043,71)]),
  (21313, [(10013,3,1,223,67), (16606,3,5,67,383)]),
  (21317, [(589,1,4,103,131)]),
  (21319, [(11661,1,4,167,83), (18538,2,2,271,43)]),
  (21323, [(7980,1,1,23,251)]),
  (21337, [(1426,1,1,127,3923), (5301,0,0,0,0), (6572,11,1,127,139)]),
  (21341, [(10051,5,1,127,79), (18791,2,1,71,131)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2832_ok : Checked (Cleared 34 20386 621618713 checks part2832) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2848 : List Entry := [
  (21347, [(8556,4,1,47,127)]),
  (21353, []),
  (21367, [(1121,2,3,107,79), (3230,2,13,1879,163), (5301,3,5,311,163), (5339,2,4,3271,223), (5377,5,1,307,83), (7866,0,0,0,0), (9424,6,2,2999,3343), (10393,1,7,83,607), (11780,7,2,379,443), (13414,4,5,379,5531), (15029,3,1,83,2767), (16017,3,6,71,7919), (19836,5,1,827,967), (20212,4,2,1999,6367)]),
  (21377, []),
  (21379, [(11852,1,1,67,79), (17112,4,12,811,251)]),
  (21383, [(8763,2,5,379,827)]),
  (21391, [(13593,6,2,823,167)]),
  (21397, [(13547,1,2,199,619)]),
  (21401, [(15732,1,10,31,16691)]),
  (21407, [(4526,1,2,71,139)]),
  (21409, [(1311,1,1,103,547)]),
  (21419, [(13547,2,3,239,191), (20263,3,2,139,19543)]),
  (21421, [(2185,2,5,2531,1151), (2432,4,4,1723,271), (3040,1,4,191,79), (3173,1,3,971,2351), (3971,1,1,347,467), (4370,1,7,2531,467), (6992,1,4,163,631), (9589,1,3,283,599), (9614,2,1,151,263), (12604,1,4,83,11831), (12917,2,3,2803,227), (16307,1,4,983,3923), (17917,2,1,3163,7723), (17993,1,15,907,2027), (18354,1,1,179,223), (19380,1,1,163,3019), (20079,1,1,1627,67), (20102,8,1,307,20947)]),
  (21433, [(3565,1,5,12391,83), (12673,7,3,127,67)]),
  (21451, [(6067,2,3,3719,67), (15655,4,1,4751,67), (16399,5,3,71,103), (16492,0,0,0,0), (17271,0,0,0,0)]),
  (21457, [(874,2,6,1319,911), (2185,3,3,839,283), (4370,4,4,691,179), (13547,1,1,103,18979)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2848_ok : Checked (Cleared 34 20386 621618713 checks part2848) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2864 : List Entry := [
  (21467, []),
  (21481, []),
  (21487, []),
  (21491, [(13338,1,1,127,227)]),
  (21493, [(10032,4,1,1723,1319), (13547,4,4,1783,887)]),
  (21499, [(16756,1,2,19,131)]),
  (21503, [(13482,1,3,3343,1487)]),
  (21517, [(8618,1,1,127,3943)]),
  (21521, []),
  (21523, [(12617,5,2,19,71), (13547,1,1,563,2939)]),
  (21529, [(14018,5,2,1399,1499)]),
  (21551, [(4309,9,1,3571,1483), (6498,10,2,547,1279), (10526,6,1,239,199), (11352,2,1,263,431), (15466,1,1,9511,5099), (18972,1,3,8387,479), (19057,1,4,379,139)]),
  (21557, [(16169,1,6,71,151)]),
  (21559, []),
  (21563, [(5320,2,8,47,83), (13547,7,1,191,107)]),
  (21569, [(10520,2,1,12071,71), (11362,3,1,811,571)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2864_ok : Checked (Cleared 34 20386 621618713 checks part2864) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2880 : List Entry := [
  (21577, []),
  (21587, []),
  (21589, [(13547,1,5,2663,599)]),
  (21599, []),
  (21601, [(13547,1,1,139,479)]),
  (21611, [(17670,2,1,1867,43)]),
  (21613, [(12236,2,3,1847,13903), (13547,1,2,167,43), (18259,3,1,8039,283), (19228,3,5,107,103)]),
  (21617, [(19912,2,7,743,3251)]),
  (21629, [(5766,5,2,19,139), (6665,0,0,0,0), (13547,3,1,67,887), (15686,1,7,4591,919), (17081,2,2,103,907), (18791,0,0,0,0)]),
  (21643, [(1178,2,2,367,1979), (6479,2,1,14731,167), (8153,1,3,599,11927), (9672,4,3,67,239), (11191,2,2,3539,131), (12312,3,3,191,263), (12958,1,2,14731,307), (15770,2,1,103,79), (19787,2,2,103,179), (20306,8,5,787,503)]),
  (21647, []),
  (21649, [(13547,3,14,863,811)]),
  (21653, [(4278,2,3,1783,2551), (5510,3,5,2011,83), (6479,10,2,47,16547), (8809,2,3,151,739), (13547,1,2,1259,691), (17112,7,1,547,151)]),
  (21661, []),
  (21673, [(483,1,4,347,3559)]),
  (21683, [(14288,2,8,83,127)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2880_ok : Checked (Cleared 34 20386 621618713 checks part2880) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2896 : List Entry := [
  (21701, [(1014,4,2,223,599), (8835,1,1,5099,971), (10624,1,3,743,3511)]),
  (21713, [(13823,2,2,1483,71), (15314,2,1,2851,191), (16629,3,2,1531,9587)]),
  (21727, []),
  (21731, [(437,3,3,307,1223), (2242,2,6,751,107), (3458,1,4,83,5099), (3876,8,3,163,151), (5434,1,4,1039,8731), (5681,2,2,8011,491), (6555,2,3,71,67), (6992,3,1,79,1699), (7015,3,1,191,14747), (8474,3,1,283,71), (9177,6,3,18119,419), (9690,5,4,547,67), (11282,3,1,359,139), (12236,5,2,199,3943), (14288,3,2,347,67), (14528,1,3,499,67), (14896,2,1,587,139), (15318,7,1,307,1559), (15485,2,1,103,107), (15962,1,1,139,7211), (17043,1,1,107,83), (18791,2,6,739,199), (19228,1,2,83,691), (19665,7,1,719,67)]),
  (21733, []),
  (21737, [(8303,2,2,307,239)]),
  (21739, [(1045,1,4,1583,43), (20026,4,2,439,191)]),
  (21751, [(13623,1,1,67,2963)]),
  (21757, []),
  (21761, [(868,3,2,179,199), (6479,1,1,523,71), (13224,1,1,1103,71), (13547,6,6,22691,223)]),
  (21767, [(1265,3,1,719,919)]),
  (21773, []),
  (21781, [(95,1,2,11699,283), (2666,3,3,1187,439), (7657,3,8,139,503), (8987,4,10,1087,107), (14725,1,4,71,67), (15999,4,1,107,9343), (17252,2,5,883,863), (17879,1,6,107,67)]),
  (21787, [(1501,6,6,103,67), (2138,1,4,11411,43), (13547,2,2,947,179), (15010,2,1,599,71)]),
  (21797, [(12065,3,1,43,743), (19437,1,1,9587,379)]),
  (21799, [(13547,1,1,1531,191), (17391,1,2,71,79)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2896_ok : Checked (Cleared 34 20386 621618713 checks part2896) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2912 : List Entry := [
  (21803, []),
  (21817, [(10602,1,1,131,79), (12369,1,1,47,499)]),
  (21821, [(11293,3,2,271,71)]),
  (21829, []),
  (21839, []),
  (21841, [(13547,3,1,379,547)]),
  (21851, [(6118,1,10,43,131), (19114,7,2,251,659)]),
  (21859, [(12236,2,1,31,211), (18867,5,2,239,43)]),
  (21863, [(10051,1,1,107,631), (13547,5,3,67,251)]),
  (21869, [(5704,2,3,6079,71), (9982,3,1,6619,1103), (10649,1,2,71,199), (16376,2,4,1451,107)]),
  (21871, [(19596,4,2,8527,2423)]),
  (21877, [(2869,2,11,14627,79)]),
  (21881, [(12650,1,1,47,107)]),
  (21893, [(5336,4,5,1627,1871)]),
  (21907, [(1610,9,5,739,5023), (11935,4,1,79,1567), (14467,4,5,919,263), (15686,1,8,107,271)]),
  (21911, [(11362,7,1,15187,179), (11594,6,3,19,383)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2912_ok : Checked (Cleared 34 20386 621618713 checks part2912) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2928 : List Entry := [
  (21919, [(6707,8,1,443,107), (7378,3,3,211,1559), (8968,2,3,191,83), (10013,1,3,7019,179), (11191,7,2,151,79), (12369,6,3,751,71), (13299,1,2,431,1459), (14136,4,1,15727,479), (15371,4,6,191,643), (16492,2,2,4463,8803)]),
  (21929, []),
  (21937, [(16008,1,11,43,79), (18848,1,1,23,15959)]),
  (21943, [(17043,1,2,9491,59)]),
  (21949, [(2108,2,4,139,83), (7130,5,1,347,3331), (8303,7,1,2539,4027), (11780,3,1,1459,967), (19251,4,10,43,71)]),
  (21961, [(18745,2,3,619,1667)]),
  (21977, [(13547,1,4,743,4423), (19589,4,6,2767,167)]),
  (21979, [(2622,4,3,839,2063), (3059,1,2,7687,191), (3749,2,4,4211,1447), (5015,3,2,83,347), (5244,2,3,839,79), (6279,1,2,347,139), (7011,1,2,607,863), (8170,3,4,1327,83), (11178,4,3,19,467), (12673,1,2,1459,139), (13300,8,8,587,643), (16853,3,6,2939,6967), (19481,3,5,307,211)]),
  (21991, [(15903,6,3,71,127)]),
  (21997, [(3534,5,7,103,151), (9614,3,6,1187,311), (19228,2,3,67,311)]),
  (22003, []),
  (22013, [(16169,7,4,179,727), (16492,1,1,751,163)]),
  (22027, []),
  (22031, [(722,1,3,10223,59)]),
  (22037, [(6555,3,6,4211,139), (15732,1,2,571,3767), (19665,1,2,4211,139)]),
  (22039, [(8835,1,1,79,47)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2928_ok : Checked (Cleared 34 20386 621618713 checks part2928) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2944 : List Entry := [
  (22051, []),
  (22063, []),
  (22067, []),
  (22073, []),
  (22079, []),
  (22081, [(13547,1,2,13219,139), (16492,2,1,431,439)]),
  (22091, [(13547,2,2,1459,59)]),
  (22093, [(3565,5,2,811,271), (18584,2,1,1327,79), (19251,6,3,19,379)]),
  (22097, [(1444,0,0,0,0), (9393,1,8,311,10463), (16514,4,1,1399,887), (17825,2,1,4567,83)]),
  (22103, [
   [(38,1,2,431,211), (102,1,11,307,227), (185,1,3,283,71), (285,1,10,4919,7039), (380,1,4,1663,3823), (414,0,0,0,0), (665,2,4,307,83), (893,1,4,21559,571), (1045,2,2,107,103), (1150,0,0,0,0), (1254,1,3,151,19447), (1406,8,1,1787,4019), (1501,6,3,191,307), (1653,6,1,1231,5591), (1824,1,1,103,6691), (1919,13,5,47,20071), (1954,5,1,191,5987), (2017,1,1,139,691), (2064,1,7,1259,5387), (2166,1,6,283,1579), (2318,5,6,227,379), (2375,3,1,167,67), (2421,3,2,1907,271), (2527,2,2,71,1571), (2676,1,4,4211,199)],
   [(2679,1,2,647,1291), (3040,5,1,487,71), (3078,2,4,107,131), (3287,2,3,607,223), (3401,2,9,83,5387), (3496,0,0,0,0), (3572,2,1,4639,571), (3716,1,8,1123,11071), (3800,2,2,131,587), (3952,1,6,167,443), (4066,4,3,83,1783), (4247,0,0,0,0), (4275,2,8,139,67), (4294,2,2,383,283), (4370,0,0,0,0), (4617,1,1,503,331), (4693,9,1,4363,179), (4807,0,0,0,0), (4884,3,4,2851,1583), (4905,11,4,283,1163), (5187,3,5,223,359), (5362,9,5,79,103), (5529,5,3,859,163), (5643,2,2,79,67), (5738,1,1,103,71)],
   [(5928,4,1,127,199), (5952,0,0,0,0), (5961,3,4,367,307), (6023,1,3,2179,1223), (6251,2,3,271,587), (6403,1,1,71,3271), (6517,6,3,15527,367), (6536,1,7,67,79), (6764,3,4,79,1367), (6916,1,2,19211,67), (6992,0,0,0,0), (7372,10,4,643,103), (7429,0,0,0,0), (7638,4,1,107,14503), (7657,0,0,0,0), (7793,1,3,167,1999), (8037,4,4,239,211), (8170,1,2,359,431), (8303,0,0,0,0), (8409,5,1,71,1787), (8759,6,4,191,3119), (8919,3,1,6907,14251), (8968,3,1,67,83), (9424,0,0,0,0), (9571,3,1,67,211)],
   [(9652,1,10,103,179), (9671,4,2,107,283), (9823,6,1,499,131), (9917,1,1,347,9931), (10051,0,0,0,0), (10161,3,7,79,751), (10317,1,3,14419,167), (10320,1,2,419,139), (10363,2,3,251,643), (10618,1,2,1163,107), (10754,1,6,4111,12347), (10849,2,2,20879,151), (11210,1,8,547,263), (11248,1,3,1787,79), (11276,4,1,107,71), (11286,1,1,79,67), (11438,2,1,863,3499), (11571,2,2,383,139), (11647,1,6,127,271), (11742,4,2,3463,331), (11970,1,9,683,10427), (12015,1,1,599,883), (12122,4,1,1451,83), (12189,1,3,8627,691), (12274,4,2,359,127)],
   [(12331,2,6,307,199), (12388,4,4,6007,139), (12464,5,3,79,827), (12529,1,2,83,6299), (12540,2,2,1459,6451), (12768,1,1,6803,191), (12787,1,2,79,103), (12811,0,0,0,0), (12847,2,2,311,223), (12863,1,3,1171,2243), (12894,3,3,571,71), (13262,9,1,79,239), (13410,4,1,5827,251), (13509,5,2,4759,4231), (13661,3,1,223,251), (13680,2,4,1759,491), (13803,3,1,443,311), (13889,3,1,191,8263), (13908,8,1,463,379), (13909,5,2,311,199), (14117,5,2,167,563), (14326,2,1,4027,7331), (14573,7,7,67,83), (14782,3,2,1103,1559), (14896,1,1,379,127)],
   [(14934,2,1,163,7703), (15010,1,2,599,71), (15333,2,6,10039,307), (15447,1,1,67,2351), (15732,0,0,0,0), (15937,5,4,2311,83), (16112,3,1,251,211), (16340,1,1,11783,431), (16359,2,2,179,71), (16399,0,0,0,0), (16606,0,0,0,0), (16755,2,6,2399,67), (16853,2,1,487,83), (17005,1,3,1579,103), (17347,3,6,211,239), (17366,2,6,71,3083), (17480,0,0,0,0), (17540,3,1,431,103), (17587,2,1,3671,6971), (17636,3,2,71,67), (17746,5,1,647,103), (17898,1,10,347,127), (17974,2,1,563,2467), (18126,1,2,571,787), (18259,0,0,0,0)],
   [(18601,8,1,0,227), (18623,4,7,71,79), (18791,0,0,0,0), (18867,4,2,9679,2063), (18924,8,1,0,67), (18981,5,7,163,479), (19019,2,7,191,127), (19239,8,1,0,307), (19380,4,7,1847,167), (19418,1,5,83,139), (19475,4,5,71,691), (19760,2,2,179,223), (19798,1,5,223,13523), (20025,4,1,127,827), (20102,0,0,0,0), (20140,3,1,83,1019), (20163,1,3,1579,127)]].flatten),
  (22109, []),
  (22111, []),
  (22123, [(13547,3,3,379,1627)]),
  (22129, [(5943,1,3,479,59)]),
  (22133, []),
  (22147, [(8740,5,1,107,1063), (14725,5,6,11159,379), (17480,4,9,1439,127)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2944_ok : Checked (Cleared 34 20386 621618713 checks part2944) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2960 : List Entry := [
  (22153, [(3496,5,3,199,11551), (7843,2,5,19,4423)]),
  (22157, [(18183,2,1,6359,103), (18791,1,4,4463,167), (19895,3,11,103,571)]),
  (22159, []),
  (22171, [(6992,1,6,3119,1019), (9424,3,5,4591,1399), (13547,1,4,17623,211), (17043,2,2,7643,71)]),
  (22177, [(9177,4,3,83,211), (14079,2,4,1307,23)]),
  (22189, [(12121,1,4,71,19)]),
  (22193, [(16169,1,1,787,883)]),
  (22229, [(589,1,2,4547,479), (10051,5,1,47,6323)]),
  (22241, [(3255,3,18,1291,331), (8246,2,1,107,2243), (11362,0,0,0,0), (11761,5,2,643,1399), (12255,4,1,107,21943), (13547,0,0,0,0), (14136,2,1,83,307), (14653,3,1,83,1279), (17081,1,1,659,179)]),
  (22247, []),
  (22249, [(1984,4,7,139,12107), (20212,1,1,83,79)]),
  (22259, [(4123,2,2,103,23), (7486,1,8,23,163), (17784,1,1,20963,127), (19826,2,1,1499,1171)]),
  (22271, [(2017,2,3,8747,139), (3496,3,3,191,859), (10488,1,1,191,859)]),
  (22273, [(17480,4,3,71,227)]),
  (22277, [(77,11,2,71,19), (10695,1,4,307,15683), (16606,5,2,151,571)]),
  (22279, [(10726,9,3,67,199)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2960_ok : Checked (Cleared 34 20386 621618713 checks part2960) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2976 : List Entry := [
  (22283, [(13547,1,5,463,43)]),
  (22289, [(46,1,2,71,103), (703,3,7,179,59), (874,2,11,167,191), (3059,1,1,1291,491), (3496,1,7,239,127), (3818,1,3,331,107), (5681,3,5,67,431), (6118,1,2,163,67), (6555,2,4,71,59), (6992,4,5,83,16363), (7665,1,4,1051,19), (10621,1,2,83,13163), (10925,2,11,307,1087), (12126,1,2,947,547), (14972,6,2,17387,331), (15428,2,2,271,1103), (15504,3,4,2791,163), (17202,1,3,163,7523), (18791,2,2,21943,211), (19665,3,6,79,331), (19964,0,0,0,0)]),
  (22291, [(1364,3,2,79,67), (14339,3,7,71,107)]),
  (22303, [(1823,2,3,239,263), (19757,1,3,1627,5851)]),
  (22307, [(13461,1,1,1871,179)]),
  (22333, [(2052,3,1,3023,67), (2945,1,3,107,127), (4123,7,1,3739,331), (5177,1,3,3163,4987), (11191,2,1,271,223), (13072,6,1,151,83), (14136,4,3,2027,191), (15314,1,2,83,79), (16492,4,1,107,487), (16720,2,5,107,10739), (18493,4,11,131,647)]),
  (22343, [(10051,1,1,439,283)]),
  (22349, [(437,8,2,479,83)]),
  (22357, [(3287,3,3,23,191)]),
  (22361, []),
  (22367, [(3914,1,7,83,7211)]),
  (22369, [(11381,2,2,683,239), (12236,3,3,12119,1579)]),
  (22381, [(16454,2,2,47,359), (17825,2,1,263,1223)]),
  (22391, [(6555,2,6,683,127), (9595,5,1,43,103), (9614,2,4,431,107), (13547,1,6,563,151)]),
  (22397, [(345,3,5,71,311), (7429,4,4,131,887), (13547,2,2,199,4583)]),
  (22409, [(3097,2,1,151,131)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2976_ok : Checked (Cleared 34 20386 621618713 checks part2976) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part2992 : List Entry := [
  (22433, [(667,3,7,103,1259)]),
  (22439, [(4278,1,4,6983,151), (9269,5,4,163,887), (12627,2,18,167,43)]),
  (22441, []),
  (22447, [(779,2,4,23,599)]),
  (22453, [(13547,1,1,3719,311)]),
  (22469, [(2185,1,3,1619,587), (13547,2,4,9007,6011)]),
  (22471, [(1178,3,4,743,79), (2728,3,1,67,151), (6441,1,3,179,17027), (7728,0,0,0,0), (9690,4,6,227,167), (10013,3,5,151,107), (11780,3,1,71,251), (12369,6,2,6067,331), (12501,1,8,167,12763), (12711,1,9,887,71), (15314,1,4,1627,283), (16647,1,4,3019,67), (19654,3,2,79,3083)]),
  (22481, [(10881,2,1,1823,103), (20026,7,1,0,271)]),
  (22483, []),
  (22489, [(920,2,3,151,139), (4991,1,2,67,9803), (11191,1,2,503,1759), (13984,1,2,6491,487)]),
  (22493, []),
  (22501, [(2128,1,3,79,307)]),
  (22511, [(7657,1,3,199,47)]),
  (22513, [(6118,2,1,631,83), (9614,11,1,71,3847), (10881,1,2,16111,71), (11036,2,3,13679,739), (13452,3,4,79,2999), (14725,5,1,107,151)]),
  (22531, [(13471,2,1,1559,2791)]),
  (22537, [(779,3,4,67,2027), (1311,5,1,71,263), (1748,2,2,131,83), (2185,3,3,71,167), (4554,4,2,67,811), (4864,3,2,7699,167), (5415,2,6,79,227), (6555,1,1,71,167), (6923,6,2,19,571), (8303,8,9,167,43), (8512,3,7,13907,547), (8740,10,3,239,151), (10051,3,4,211,79), (12179,5,2,43,11467), (13129,3,2,9227,431), (17081,0,0,0,0), (17917,2,1,127,191), (17974,3,4,739,6007), (18791,2,3,71,12391), (20102,2,2,991,79)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part2992_ok : Checked (Cleared 34 20386 621618713 checks part2992) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part3008 : List Entry := [
  (22541, [(5054,1,4,107,443)]),
  (22543, []),
  (22549, [(15732,1,2,47,67)]),
  (22553, [(3534,0,0,0,0), (3565,4,1,683,419), (7046,1,1,859,3371), (14834,5,6,15647,383), (19933,7,3,0,131)]),
  (22567, []),
  (22571, [(8556,5,1,19,811), (11805,1,2,211,587), (16169,1,1,983,1151)]),
  (22573, [(17484,1,1,127,1487), (18104,2,1,163,211)]),
  (22577, [(18791,1,1,79,127)]),
  (22597, [(13547,3,6,1579,83)]),
  (22609, [(437,0,0,0,0), (4309,1,5,107,131), (6213,1,4,191,2251), (9424,2,1,71,811), (12369,5,2,271,463), (12958,3,1,103,199), (15267,2,2,659,79), (15500,1,3,9103,2999), (18696,1,1,223,107), (18941,1,1,151,4831)]),
  (22613, [(16796,2,4,631,71)]),
  (22619, [(2852,1,1,4723,19)]),
  (22621, [(14858,1,2,2539,3319)]),
  (22637, [(5681,1,2,107,71), (13547,2,2,167,139), (14136,3,1,2843,67)]),
  (22639, [(17081,3,2,4447,971)]),
  (22643, [(3059,2,1,167,379)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part3008_ok : Checked (Cleared 34 20386 621618713 checks part3008) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part3024 : List Entry := [
  (22651, [(1679,1,3,4651,911), (4818,2,5,131,14683), (13547,5,1,487,2579)]),
  (22657, []),
  (22667, [(3588,3,1,547,311), (7657,0,0,0,0), (7912,1,5,71,547), (20194,4,3,8963,103)]),
  (22669, [(8303,2,1,83,227), (18583,3,7,23,67)]),
  (22679, [(10811,11,1,0,3671), (18791,2,6,71,1291)]),
  (22691, [(6417,2,1,19,239), (10621,1,1,1231,2099), (13113,1,5,3323,83)]),
  (22697, [(4774,3,2,2683,83), (20178,2,1,691,103)]),
  (22699, [(13547,3,1,6659,859)]),
  (22709, [(12351,1,5,83,103)]),
  (22717, []),
  (22721, []),
  (22723, [(1881,4,5,1423,47), (1999,2,1,107,151), (2185,3,2,223,1847), (3381,1,2,367,719), (3648,2,2,683,2087), (3864,1,1,239,211), (3933,1,1,1823,439), (4807,5,2,3931,199), (6118,2,3,647,4679), (8113,1,2,131,67), (9937,3,1,71,191), (10488,1,1,1931,8219), (11020,5,1,383,487), (11362,2,4,191,1951), (11684,1,2,223,71), (12255,2,3,67,2543), (12673,8,2,3011,443), (13524,5,4,1579,83), (14421,3,1,83,139), (16169,6,1,4099,179), (16967,7,1,0,2423), (18164,5,1,15727,20047), (18791,7,3,0,719), (19133,1,4,4099,359), (20355,1,5,83,263)]),
  (22727, [(5106,1,11,67,79), (13547,8,2,103,79)]),
  (22733, [(2108,1,2,199,71), (8740,3,5,79,2347)]),
  (22739, []),
  (22741, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part3024_ok : Checked (Cleared 34 20386 621618713 checks part3024) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part3040 : List Entry := [
  (22747, [
   [(341,1,3,67,919), (456,1,3,619,71), (570,2,1,607,359), (912,5,2,79,263), (1531,2,1,9931,4723), (1581,4,1,443,71), (1767,2,4,107,179), (1957,2,2,2203,839), (3534,1,2,107,179), (4712,1,3,4507,5783), (5890,2,1,127,67), (6448,6,1,79,479), (7992,5,5,1103,643), (8246,8,2,16063,139), (9486,5,5,10091,67), (10013,1,1,1759,16519), (10602,1,1,1999,3271), (11141,1,2,227,307), (11532,8,1,83,1987), (11780,1,4,127,131), (12958,9,2,0,331), (13547,0,0,0,0), (14632,2,1,1031,131), (14725,8,1,0,223), (14996,0,0,0,0)],
   [(15314,3,8,83,107), (15903,3,1,467,7247), (16302,3,4,2039,1567), (16739,1,2,179,439), (18544,4,1,71,683), (18563,2,2,8171,107), (18715,5,1,103,83), (19399,6,3,0,127), (19437,1,12,191,103), (19779,3,5,71,179)]].flatten),
  (22751, [(17518,2,2,71,263)]),
  (22769, []),
  (22777, [(6555,2,1,431,419), (12958,5,2,827,23), (15295,3,11,379,211), (18354,2,2,947,15331)]),
  (22783, [(2679,2,1,223,823)]),
  (22787, []),
  (22793, [(259,3,4,71,67), (3534,12,1,443,13619), (3627,4,4,67,107), (5301,1,2,5303,283), (6612,4,2,607,107), (8094,3,1,727,443), (8835,1,4,2011,67), (14136,3,3,443,83), (15782,1,5,491,1103), (18462,1,2,751,71)]),
  (22801, [(2584,6,2,1367,23), (13547,5,3,67,47), (16834,4,4,7219,223)]),
  (22807, [(17081,3,4,5711,311)]),
  (22811, []),
  (22817, [(5290,1,2,1823,47), (13547,2,2,67,43)]),
  (22819, [(713,2,1,311,71), (3266,7,1,383,3299), (3534,0,0,0,0), (4807,0,0,0,0), (5773,1,1,79,67), (6417,6,2,263,1123), (6479,0,0,0,0), (6882,2,2,223,787), (7068,0,0,0,0), (17296,2,7,191,283)]),
  (22853, []),
  (22859, [(14858,3,4,523,3191)]),
  (22861, [(13547,1,1,83,503)]),
  (22871, [(3097,1,2,107,311), (11129,1,4,127,20183), (13547,2,3,3779,367)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part3040_ok : Checked (Cleared 34 20386 621618713 checks part3040) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part3056 : List Entry := [
  (22877, [(19228,1,1,2963,1291), (20159,6,8,0,131)]),
  (22889, [(3059,1,1,2719,43), (6118,2,7,2111,211), (13547,6,2,863,7411)]),
  (22901, [(7528,1,2,43,79)]),
  (22907, [(19627,1,3,647,167)]),
  (22909, [(184,1,5,139,179), (1311,1,3,647,1951), (1976,5,2,9623,211), (2622,2,5,83,947), (3496,5,6,131,251), (4807,5,3,2699,71), (5320,1,3,103,191), (6026,10,6,167,6491), (6042,2,4,211,3491), (6992,3,3,103,251), (7429,7,1,1279,8191), (7866,2,7,827,607), (9039,5,4,619,6491), (9310,1,12,67,1531), (9614,6,7,59,83), (10488,2,2,103,251), (12236,5,2,1087,6959), (13984,2,6,6967,271), (15295,2,1,491,151), (15732,1,10,827,127), (17342,3,1,1699,1619), (18791,1,1,1103,379), (19114,2,1,7639,523), (19608,2,16,151,199)]),
  (22921, []),
  (22931, [(837,1,3,131,67), (1140,2,1,811,71), (2470,3,1,1487,659), (3667,1,2,347,827), (5301,1,4,2731,67), (6169,5,2,163,211), (7068,5,2,19219,367), (8835,1,4,14519,8419), (10849,4,2,163,103), (14663,1,4,79,139), (15654,1,15,83,14779), (16292,5,4,139,107), (16492,1,1,15527,17851), (17360,2,3,811,6907), (19437,2,2,127,2083)]),
  (22937, [(4712,1,3,907,839)]),
  (22943, []),
  (22961, [(13547,3,4,83,2179), (15314,1,2,463,5711), (18848,1,2,179,59)]),
  (22963, [(6042,4,2,43,367)]),
  (22969, [(13547,2,3,647,139), (14136,1,11,151,23)]),
  (22973, [(9177,3,1,1291,1471)]),
  (22993, [(13547,3,3,67,523)]),
  (23003, [(10448,4,2,839,2551)]),
  (23011, [(8835,3,1,71,1667), (9982,5,7,18143,1231), (16492,1,4,2459,307)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part3056_ok : Checked (Cleared 34 20386 621618713 checks part3056) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part3072 : List Entry := [
  (23017, []),
  (23021, [(13777,4,1,223,2791)]),
  (23027, [(5301,1,2,3463,211), (8835,1,4,271,83), (13547,1,4,83,2503), (13702,4,4,211,67)]),
  (23029, []),
  (23033, [(1691,1,3,907,431), (3059,7,1,67,13291), (3496,2,2,4447,10267), (4370,13,2,167,127), (6118,6,1,463,9403), (8360,2,2,227,79), (9016,7,1,239,439), (9591,3,5,599,6551), (9656,4,1,3119,167), (10925,1,1,3583,5059), (12673,1,2,263,103), (15732,2,2,71,211), (15770,5,2,4019,307), (16606,4,4,2083,67), (17043,1,4,223,419), (17112,0,0,0,0), (18620,1,5,131,17659), (19136,1,2,239,283)]),
  (23039, [(437,7,9,367,487), (11753,1,3,107,2003), (12328,3,2,79,151)]),
  (23041, [(7429,1,6,6143,151), (7638,1,1,787,127)]),
  (23047, [(437,0,0,0,0), (713,2,1,191,67), (874,0,0,0,0), (1357,5,5,83,5051), (6340,2,3,10487,239), (7426,4,2,1019,131)]),
  (23053, [(2185,5,4,211,83), (4712,2,1,43,1019), (20102,5,1,0,103)]),
  (23057, [(3404,2,2,251,12263), (7130,1,4,131,3671), (7268,2,1,2467,2699), (15295,7,3,0,9343), (17480,2,1,1663,2543)]),
  (23059, []),
  (23063, [(3534,1,2,1879,3163), (4807,2,5,1063,18191), (13547,3,5,59,367)]),
  (23071, [(4123,2,1,79,727), (15295,6,2,179,43)]),
  (23077, [(1900,1,1,1279,2819), (7843,7,1,10487,191), (9006,3,2,67,43), (13547,2,9,907,67), (18538,1,2,43,1823)]),
  (23081, []),
  (23087, [(7429,2,4,1607,983), (13547,7,3,107,3079), (14858,1,2,1607,983)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part3072_ok : Checked (Cleared 34 20386 621618713 checks part3072) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part3088 : List Entry := [
  (23099, [(18791,3,1,139,883)]),
  (23117, [(713,1,1,4723,79), (15732,2,2,71,1423)]),
  (23123, [(1311,0,0,0,0), (8556,1,3,79,883), (8804,1,2,3011,107), (15190,3,5,199,251), (17533,2,6,659,131), (18791,0,0,0,0)]),
  (23131, [(17822,2,2,9907,3907), (18538,1,8,8087,167)]),
  (23143, [(14858,4,1,5483,1523)]),
  (23159, [(161,2,3,79,719), (3496,4,3,199,307), (5244,4,2,83,307), (7897,5,2,83,79), (10488,2,1,83,307), (13547,1,1,283,163)]),
  (23167, []),
  (23173, [(9424,1,2,71,239)]),
  (23189, [(10925,3,4,311,9743), (13547,3,4,211,503)]),
  (23197, [(10925,5,6,71,4079), (13547,1,1,227,431)]),
  (23201, [(1178,1,2,59,263), (13357,2,8,479,811), (13547,3,2,1523,71), (14559,1,2,1579,239), (16445,2,1,631,107)]),
  (23203, [(9821,5,8,223,103), (10672,2,1,227,3823), (13547,1,4,443,311)]),
  (23207, [(817,13,3,71,1571), (1767,2,3,10159,67), (1862,2,9,107,67), (5586,2,3,127,67), (6479,4,1,22639,643), (8113,2,2,12619,823), (8974,2,2,67,131), (9490,6,1,503,467), (13547,0,0,0,0), (15466,2,1,383,151), (19855,1,6,239,127)]),
  (23209, []),
  (23213, [(6403,3,1,1307,23), (12046,2,6,43,1327)]),
  (23227, [(16399,1,1,211,19), (18848,2,1,311,271)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part3088_ok : Checked (Cleared 34 20386 621618713 checks part3088) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part3104 : List Entry := [
  (23237, [(3703,1,1,523,239), (8246,0,0,0,0), (16399,2,1,3499,9739)]),
  (23249, []),
  (23251, [(5890,1,5,131,6247), (13547,2,2,863,79)]),
  (23269, [(11362,2,2,6451,263), (13547,1,7,139,43)]),
  (23279, [(1081,1,5,151,83)]),
  (23281, [(817,2,1,5531,67), (2148,3,7,587,131), (4370,4,3,251,163), (5522,2,1,331,1579), (6444,1,4,587,211), (7296,4,2,463,12967), (9025,4,1,67,151), (9368,6,2,179,7723), (12673,1,3,3323,479), (13570,2,1,347,107), (13699,5,1,47,487), (17043,6,2,0,239), (17582,4,6,47,127), (19665,1,4,139,79), (19688,2,1,163,83)]),
  (23291, [(11191,2,3,743,23)]),
  (23293, [(7094,1,2,311,1367), (13091,7,4,0,211)]),
  (23297, []),
  (23299, [(2356,13,1,43,179), (3534,3,1,491,1531), (3999,4,4,71,79), (4636,1,12,71,263), (7222,0,0,0,0), (7817,2,1,19867,107), (8289,3,10,103,2591), (12369,3,1,239,2659), (17081,3,2,1399,251), (19285,1,7,307,179)]),
  (23311, []),
  (23321, []),
  (23327, [(2945,1,1,199,43), (15686,2,7,151,179)]),
  (23333, [(7429,3,4,1427,2803), (10925,1,1,1459,2243)]),
  (23339, [(10695,6,1,19,71), (20026,3,1,1367,8291)]),
  (23351, [(589,0,0,0,0), (6118,0,0,0,0), (6479,0,0,0,0), (8487,8,3,8963,167), (9177,0,0,0,0), (10164,4,1,67,139), (14260,6,1,0,839), (14973,1,1,2011,3851), (18354,0,0,0,0), (19837,2,1,5179,8147)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part3104_ok : Checked (Cleared 34 20386 621618713 checks part3104) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part3120 : List Entry := [
  (23357, [(10051,1,4,839,1831)]),
  (23369, [(5301,1,5,103,79)]),
  (23371, []),
  (23381, [(7843,1,5,5743,19), (13547,1,6,719,71)]),
  (23389, [(1426,3,2,1627,5011), (4278,1,6,1627,67), (9112,4,2,211,71)]),
  (23399, [(12958,2,2,191,10687), (16750,5,4,0,127)]),
  (23417, []),
  (23431, [(1449,7,2,1783,1723)]),
  (23437, [(1302,1,5,139,71), (2356,1,2,163,17659), (5776,13,1,83,547), (7429,0,0,0,0), (8246,10,2,0,587), (12059,5,2,16823,71), (12369,5,8,683,71), (12738,3,3,167,1867), (18259,1,9,107,631), (18538,0,0,0,0), (19532,5,1,0,83)]),
  (23447, [(5704,5,2,131,19)]),
  (23449, [(4745,2,1,263,79), (18791,5,1,0,239)]),
  (23453, [(4807,2,7,2143,283), (7874,1,5,5303,331), (10879,1,2,307,71), (13547,1,1,83,683), (14030,1,2,107,719), (14554,1,1,67,23), (14896,1,2,571,79), (20026,4,1,0,887), (20178,2,2,83,211)]),
  (23459, [(16606,5,3,0,2347)]),
  (23467, [(971,5,3,379,67), (1472,2,5,83,383), (1748,3,3,599,6679), (2208,1,4,727,239), (3230,6,1,311,967), (3933,1,6,179,17939), (6627,3,3,4007,79), (7372,5,1,3943,283), (7847,5,2,131,79), (8493,2,1,67,523), (10718,2,1,79,631), (11609,3,2,139,5659), (12673,7,2,0,1231), (12972,1,1,1303,21107), (13179,5,1,107,16363), (15732,1,4,683,4591), (16123,2,2,211,311), (16169,2,1,79,383), (17043,3,1,107,1759), (17457,3,3,199,1511), (17765,3,4,827,16607), (17802,1,4,79,199), (17917,1,4,16843,167), (18791,2,4,827,311)]),
  (23473, [(6593,2,2,2351,6007), (9424,1,4,43,379)]),
  (23483, [(879,5,1,103,367), (2480,1,3,331,5531), (2945,1,2,1039,67), (3469,3,4,211,139), (3534,1,1,311,18787), (4142,2,2,191,223), (7657,1,1,22367,739), (8835,1,3,71,103), (9253,2,1,103,827), (9331,1,4,11731,79), (11191,2,1,6343,127), (14725,6,3,0,1423), (15751,1,2,67,3083), (17005,3,3,4679,1483)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part3120_ok : Checked (Cleared 34 20386 621618713 checks part3120) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part3136 : List Entry := [
  (23489, [(10868,2,1,167,191), (14136,6,3,0,79)]),
  (23497, [(437,1,2,107,211), (4123,6,2,223,3407)]),
  (23501, []),
  (23503, [(1240,2,1,271,131), (4960,2,1,4651,2579), (6293,5,3,15187,1039), (17670,0,0,0,0), (18879,4,1,0,1039)]),
  (23509, []),
  (23521, [(10469,1,5,443,67), (20026,2,1,331,23)]),
  (23531, [(13547,4,6,2731,1291)]),
  (23537, []),
  (23539, [(13547,6,6,0,12203)]),
  (23549, [(5377,1,4,179,5407)]),
  (23557, [(15847,1,2,211,18691)]),
  (23561, []),
  (23563, [(13547,1,2,43,1103)]),
  (23567, [(11647,2,3,139,43)]),
  (23581, [(12369,2,1,67,59), (13547,1,2,367,191)]),
  (23591, [(893,1,1,10499,83), (3933,8,1,227,1123), (5888,3,1,163,479), (6118,6,3,751,499), (6187,2,1,991,1171), (9291,2,2,919,3331), (10051,1,1,131,18119), (11362,2,3,647,71), (12912,1,4,1123,631), (13851,6,1,0,71), (14630,1,2,2903,271), (15732,2,2,227,359), (16302,5,3,0,751), (19342,3,12,1231,79), (19357,3,1,311,79)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part3136_ok : Checked (Cleared 34 20386 621618713 checks part3136) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part3152 : List Entry := [
  (23593, []),
  (23599, [(4991,6,1,127,4483), (6118,2,1,1483,6827), (12236,1,1,1483,283)]),
  (23603, [(11685,1,1,43,1523), (19747,1,7,211,151)]),
  (23609, [(7130,2,2,191,991), (11799,1,3,1163,607)]),
  (23623, [(12236,2,4,47,827), (14601,4,1,59,911), (15732,2,1,7547,1223)]),
  (23627, [(342,5,4,4127,239), (9044,8,1,0,79)]),
  (23629, [(5681,3,10,67,367), (14858,5,2,0,467)]),
  (23633, [(4389,1,5,163,47), (16986,5,3,0,227)]),
  (23641, [(3933,1,4,21283,7043), (8277,1,7,863,5527), (11799,1,5,167,131)]),
  (23663, []),
  (23669, [(1426,3,7,1747,1627), (13547,2,3,947,103)]),
  (23671, [(7866,1,1,31,139), (13547,1,7,1259,8527)]),
  (23677, [(10602,2,1,23,191)]),
  (23687, [(7866,5,1,131,107)]),
  (23689, []),
  (23713, [(1767,2,2,211,263), (10602,4,1,67,79), (12692,1,4,127,1051), (15097,5,2,0,79), (17670,3,7,359,719)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part3152_ok : Checked (Cleared 34 20386 621618713 checks part3152) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part3168 : List Entry := [
  (23719, [(4805,1,2,367,71), (8246,3,1,47,107)]),
  (23731, [(2668,4,1,523,83), (4922,3,1,151,67), (11408,2,1,67,107), (13547,0,0,0,0), (14720,1,1,283,311), (16445,1,2,1451,359)]),
  (23741, [(2489,2,3,499,827), (15190,1,4,22751,331), (16606,2,2,2647,79), (20258,4,7,0,67)]),
  (23743, []),
  (23747, [(12236,2,1,67,71), (12426,2,1,167,1531)]),
  (23753, [(7462,2,1,503,14843), (11191,2,3,83,47)]),
  (23759, [(2793,6,2,1123,83), (3439,7,5,311,359), (3658,5,1,587,71), (3705,9,5,463,1087), (9424,1,1,2083,191), (11191,4,4,71,6911), (14725,1,2,683,5639), (15903,3,3,311,139)]),
  (23761, [(437,2,5,127,1031), (8835,2,2,79,43), (13547,5,3,0,503)]),
  (23767, [(17329,1,4,163,199)]),
  (23773, [(6118,1,5,47,107), (11086,3,1,619,211)]),
  (23789, [(17480,4,7,0,67), (18848,2,4,43,18587)]),
  (23801, [(4209,8,1,223,83)]),
  (23813, []),
  (23819, []),
  (23827, [(2356,2,2,47,1123), (19646,3,5,0,67)]),
  (23831, [(15257,3,3,127,223)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part3168_ok : Checked (Cleared 34 20386 621618713 checks part3168) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part3184 : List Entry := [
  (23833, [(8556,2,3,131,1259), (13547,5,1,0,331)]),
  (23839, [(2622,1,5,71,1187), (3933,1,9,107,4679), (4826,1,9,139,199), (5335,2,1,83,1231), (5776,5,3,5351,2927), (7239,3,1,79,6691), (7429,3,3,971,827), (7636,8,6,0,59), (7942,1,1,67,167), (8303,4,1,8663,79), (8740,1,1,571,223), (9614,4,3,3767,8263), (11844,2,2,311,179), (13395,2,4,179,23), (13547,0,0,0,0), (13984,5,1,0,439), (14840,2,1,479,283), (15893,3,1,223,787), (17461,1,1,71,167), (18354,2,9,5003,67), (19228,2,2,3767,9403)]),
  (23857, [(13547,1,5,83,71), (17549,2,2,227,499)]),
  (23861, [(15314,1,3,163,12143)]),
  (23869, [(15065,2,4,9239,12343), (20026,1,4,211,991)]),
  (23873, [(17233,1,1,5683,191)]),
  (23879, [(11362,1,7,3643,811), (11687,5,2,0,67), (13547,3,2,167,2027), (18848,3,1,0,547)]),
  (23887, [(6118,6,2,283,239), (13225,5,2,0,71)]),
  (23893, [(10982,2,1,107,151), (13547,1,3,383,127), (15507,4,3,0,131), (19038,1,2,67,71)]),
  (23897, [(874,0,0,0,0), (1311,0,0,0,0), (4123,3,8,191,467), (4712,5,2,83,139), (10013,2,2,571,131), (11438,3,1,3083,4639), (12958,2,1,2179,239), (14136,4,3,0,1063)]),
  (23899, [(4522,2,1,2671,83), (11305,1,2,367,683), (11408,4,1,103,79), (18848,3,1,0,1283)]),
  (23909, [(9614,3,4,211,6947)]),
  (23911, [(15485,1,5,431,43)]),
  (23917, [(18791,3,7,0,11131)]),
  (23921, [(2139,3,1,863,83), (4805,2,1,67,107), (7084,1,2,683,263), (7866,0,0,0,0), (9729,1,5,5407,167), (10602,0,0,0,0)]),
  (23929, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part3184_ok : Checked (Cleared 34 20386 621618713 checks part3184) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part3200 : List Entry := [
  (23957, [(1748,6,1,167,607), (3496,3,2,167,443), (13547,3,3,83,439), (13984,1,7,223,2531), (15409,1,1,83,443)]),
  (23963, [(437,5,4,263,487), (5692,8,1,107,911), (7980,3,3,131,307), (10051,1,3,83,5779), (10488,3,5,479,1567), (10741,3,4,167,271), (12236,5,2,0,2267), (12673,2,3,239,11807), (12768,5,1,0,151), (15180,4,1,0,827), (15311,3,1,22783,79), (15580,2,4,127,43), (16339,1,2,463,71), (17480,2,1,2287,179), (18335,2,1,1439,83), (18354,1,4,103,691), (19458,3,4,0,19727)]),
  (23971, [(7068,4,1,1931,251), (17670,1,1,10859,6947), (18791,1,2,1451,347)]),
  (23977, [(13547,3,3,1867,311), (14260,1,8,5099,2591), (19665,1,1,499,83)]),
  (23981, [(8740,1,2,211,463), (12857,2,1,12647,443), (13547,2,3,103,43)]),
  (23993, [(7866,1,3,239,5683), (9269,2,3,107,271), (13110,1,2,71,139), (14557,3,2,2971,491), (18848,1,1,1091,191), (19665,1,2,13499,947)]),
  (24001, [(13547,4,3,0,223)]),
  (24007, [(3515,8,1,3067,103), (10013,1,4,43,419), (12958,4,2,0,131)]),
  (24019, []),
  (24023, [(17518,2,9,547,1459)]),
  (24029, []),
  (24043, []),
  (24049, [(2783,4,5,19759,5791), (8556,2,5,6043,1303), (14136,4,1,0,103), (16353,1,2,911,4283), (18446,2,1,571,839)]),
  (24053, [(13547,2,2,163,43)]),
  (24061, [(13547,1,6,131,311)]),
  (24071, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part3200_ok : Checked (Cleared 34 20386 621618713 checks part3200) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part3216 : List Entry := [
  (24077, [(6365,2,4,19031,487), (18259,3,9,0,1187)]),
  (24083, [(3857,2,5,139,2311), (13273,2,2,191,1303), (13547,2,3,67,1471)]),
  (24091, [(13110,3,3,347,127), (13547,2,1,15607,191)]),
  (24097, []),
  (24103, [(2945,4,1,21407,5051)]),
  (24107, [(10602,1,5,7499,967)]),
  (24109, []),
  (24113, []),
  (24121, [(11408,2,2,571,79), (15485,1,2,2767,59)]),
  (24127, [(1178,1,1,967,11027), (1612,1,1,1427,827), (4030,1,3,919,67), (5282,1,2,16007,1559), (6992,0,0,0,0), (8151,2,1,647,1091), (8804,2,10,223,2683), (9424,2,1,487,167), (10393,5,1,0,71), (11780,4,2,0,1499), (13547,0,0,0,0), (15903,3,2,0,2671), (17081,2,4,4967,163)]),
  (24133, [(15686,1,1,2731,587), (18791,2,1,199,67)]),
  (24137, [(9424,5,3,0,179)]),
  (24151, [(6049,1,6,307,83), (18259,1,1,13259,271)]),
  (24169, []),
  (24173, [(8246,3,3,251,127), (9241,5,8,0,2099), (12958,1,1,2003,439), (17081,3,4,0,1667)]),
  (24179, [(8303,1,5,67,167)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part3216_ok : Checked (Cleared 34 20386 621618713 checks part3216) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part3232 : List Entry := [
  (24181, [(10013,1,5,10687,107)]),
  (24187, [(4807,0,0,0,0), (8556,5,1,0,83), (9269,4,2,1871,151), (17315,3,2,0,367)]),
  (24197, [(8303,1,10,263,79), (9196,2,4,199,103)]),
  (24203, [(16929,3,2,0,271)]),
  (24209, [(4807,3,7,83,2459), (8648,3,1,5431,211), (9269,2,2,491,13799), (13547,1,8,2851,3011), (17081,3,2,0,7151)]),
  (24223, [(4876,2,2,643,131), (13547,2,10,103,71)]),
  (24229, [(2945,3,2,71,23), (13984,3,4,0,1367)]),
  (24239, [(13395,3,3,0,1427)]),
  (24247, [(4139,1,1,83,179), (9272,1,1,11839,107), (9424,1,3,43,163)]),
  (24251, [(11020,3,1,1087,23)]),
  (24253, []),
  (24257, [(8930,5,2,0,499)]),
  (24263, [(123,2,2,359,79), (713,3,1,379,139), (9982,4,1,0,67), (12834,3,1,0,2243), (13547,0,0,0,0), (16583,2,2,67,5119)]),
  (24281, [(437,2,1,739,563), (1748,2,2,127,79), (3496,1,1,127,79), (15903,1,1,71,2083)]),
  (24289, [(1311,3,4,463,1459), (11270,2,1,103,719), (20274,1,2,103,67)]),
  (24301, [(2436,1,2,271,67), (4991,2,1,1523,263), (7037,4,1,18043,239)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part3232_ok : Checked (Cleared 34 20386 621618713 checks part3232) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part3248 : List Entry := [
  (24317, [(18658,2,9,0,5227), (19747,1,1,67,383)]),
  (24329, [(1426,4,5,479,167)]),
  (24337, [(13547,1,2,43,71)]),
  (24359, []),
  (24371, [(17319,2,2,0,83)]),
  (24373, []),
  (24377, [(1767,0,0,0,0), (2438,2,7,191,131), (6486,1,1,3319,4751), (13547,0,0,0,0), (18288,2,3,0,139), (19665,0,0,0,0)]),
  (24379, [(13547,1,3,4987,151), (15732,2,6,0,19687), (19665,1,12,3119,743)]),
  (24391, [(19412,2,1,0,15271), (20332,2,2,0,383)]),
  (24397, [
   [(38,12,3,127,163), (1995,1,2,227,491), (2622,1,2,547,523), (2850,4,1,983,283), (3363,1,2,83,5347), (5567,2,4,79,239), (5911,5,2,0,167), (6118,1,1,251,139), (6555,1,3,431,883), (6992,3,2,15727,83), (9177,1,2,163,1471), (9295,4,5,0,15767), (10013,0,0,0,0), (10051,1,1,67,5531), (11799,2,1,563,22279), (13984,3,1,0,83), (14421,2,2,0,10099), (15824,2,2,0,1051), (16606,2,3,0,16447), (16777,1,4,12323,127), (17043,2,1,0,307), (17480,2,4,0,79), (17871,2,3,0,347), (17917,2,2,0,107), (18677,2,3,0,223)],
   [(18791,2,2,0,1231), (18998,1,9,127,5407), (19228,2,1,0,67), (20064,2,3,0,191), (20178,2,5,0,107), (20254,2,1,0,71)]].flatten),
  (24403, [(3337,1,3,2671,239), (3724,3,10,2551,8999), (5890,5,2,0,1319), (6479,3,2,83,67), (7809,2,2,131,107), (8835,1,1,263,127), (10602,3,4,0,739), (11952,1,4,439,211), (12369,1,1,1723,71), (13034,3,1,0,4871), (14535,1,3,11827,883), (18848,2,2,0,7103), (19437,1,1,83,167)]),
  (24407, [(13547,3,12,0,479)]),
  (24413, []),
  (24419, [(2300,2,2,1583,191)]),
  (24421, [(11248,3,1,0,43), (13547,2,1,2843,503)]),
  (24439, [(6324,1,1,1367,607), (15971,2,3,0,1051), (17974,2,8,0,227)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part3248_ok : Checked (Cleared 34 20386 621618713 checks part3248) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part3264 : List Entry := [
  (24443, [(11904,3,4,0,19), (12673,3,5,0,607), (13547,2,14,0,683)]),
  (24449, [(589,1,3,1567,503), (1178,5,2,1867,587), (2356,7,1,2503,587), (3876,3,1,12143,107), (10507,3,5,0,67), (10881,3,4,0,163), (12369,3,1,0,199), (14725,2,3,0,263)]),
  (24469, [(20254,1,4,13523,107)]),
  (24473, [(16169,2,4,0,419)]),
  (24481, [(6486,1,3,191,19), (19437,1,1,3691,71)]),
  (24491, [(2852,1,3,983,239), (15709,2,1,0,307), (16077,2,1,0,199), (16727,2,9,0,647)]),
  (24499, [(13547,2,3,0,1483)]),
  (24509, [(3059,3,1,443,127), (19380,2,5,0,2203)]),
  (24517, [(5662,2,1,191,103), (7383,4,1,0,4019), (15686,2,3,0,139)]),
  (24527, [(13547,2,3,0,503)]),
  (24529, [(713,1,1,227,359), (5819,3,2,67,139)]),
  (24533, [(6923,4,2,0,67)]),
  (24547, [(1333,4,1,131,1187), (7068,3,2,0,1439), (9614,3,1,0,823), (13547,1,6,103,83), (14136,2,1,0,1439), (15295,2,5,0,103)]),
  (24551, [(589,3,4,499,443)]),
  (24553, [(8246,3,2,0,307), (16617,1,1,2003,439), (17204,1,2,19,18539)]),
  (24569, [(7866,3,3,0,347), (9177,3,5,0,43), (13547,2,2,0,43), (17636,2,3,0,283), (18354,2,9,0,223)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part3264_ok : Checked (Cleared 34 20386 621618713 checks part3264) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part3280 : List Entry := [
  (24571, [(13547,2,7,0,2339)]),
  (24581, [(2852,2,1,20071,71)]),
  (24587, [(1767,10,4,79,13751), (3264,2,1,67,4051), (5567,2,3,2347,2339), (11115,1,4,103,251), (11229,2,6,0,4523), (12692,1,1,67,107), (13547,0,0,0,0), (15086,2,1,0,83), (15903,2,5,0,7823), (16492,2,3,0,1091)]),
  (24589, []),
  (24593, []),
  (24611, [(3534,2,1,83,479), (13110,1,4,2039,43), (13547,2,1,0,2371)]),
  (24613, [(3496,4,4,6659,523), (13547,2,3,0,199)]),
  (24617, [(4256,3,1,2531,1319)]),
  (24623, [(13547,1,2,9319,43), (16492,1,3,103,283)]),
  (24631, [(15903,1,1,2243,479), (18952,1,7,0,71)]),
  (24637, [(16018,1,5,0,131)]),
  (24643, [(1234,3,5,823,271), (1679,1,1,739,131), (3968,1,6,2027,103), (4991,2,5,6043,67), (6665,1,4,4987,967), (10212,2,1,0,103), (12169,2,1,0,103), (13547,0,0,0,0), (15295,0,0,0,0)]),
  (24659, [(6923,2,2,359,163)]),
  (24671, [(11191,2,2,0,347), (13547,1,1,127,251), (16399,1,1,0,19)]),
  (24677, [(11191,1,1,103,67)]),
  (24683, [(403,2,5,1511,1879)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part3280_ok : Checked (Cleared 34 20386 621618713 checks part3280) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part3296 : List Entry := [
  (24691, [(8618,2,1,0,1063)]),
  (24697, [(6168,1,3,3307,23), (7068,2,1,0,103), (12825,1,1,0,12043), (17043,1,9,0,2531), (17670,1,2,0,2791)]),
  (24707, [(1909,5,4,127,167), (2166,6,2,0,71), (3059,4,3,0,659), (3363,2,4,167,107), (3887,1,5,167,139), (4370,2,2,619,331), (4534,2,1,211,523), (4807,1,4,3299,9043), (5244,2,3,499,131), (6251,2,1,0,67), (6555,2,3,0,127), (6650,2,7,0,3491), (6726,1,2,167,107), (8096,1,2,947,5743), (8303,1,1,9127,23227), (8968,2,3,0,127), (11500,1,2,587,167), (11628,2,2,0,103), (12711,1,3,0,131), (15732,1,1,0,131), (16349,1,2,0,2683)]),
  (24709, [(8569,1,1,3931,179)]),
  (24719, [(3565,4,4,0,307), (5681,0,0,0,0), (10520,2,5,0,107), (13764,1,3,0,6299), (15065,1,2,0,107), (17043,0,0,0,0), (19034,1,2,0,491), (19038,0,0,0,0)]),
  (24721, [(10070,1,2,23,191), (10925,2,2,0,631)]),
  (24733, []),
  (24749, [(7144,2,3,0,3083), (10714,1,4,0,83)]),
  (24757, [(2139,5,3,0,419), (2648,3,2,2851,727), (4495,3,2,0,12547), (7084,2,2,0,1039), (8246,0,0,0,0), (8303,0,0,0,0), (9982,1,3,0,463), (13547,0,0,0,0), (14282,1,1,0,2347), (17533,1,2,0,263), (20367,1,3,0,983)]),
  (24763, [(8246,2,5,0,43)]),
  (24767, [(3036,3,5,0,479), (10120,1,5,0,271), (13846,1,1,0,239), (17043,1,2,0,227)]),
  (24781, []),
  (24793, []),
  (24799, [(10013,1,2,0,6199), (13547,1,2,0,587)]),
  (24809, [(11799,1,6,0,907), (19665,1,1,0,503)]),
  (24821, [(12958,1,1,0,43), (13547,1,4,0,1163)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part3296_ok : Checked (Cleared 34 20386 621618713 checks part3296) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def part3312 : List Entry := [
  (24833, [(7843,1,2,0,683)]),
  (24841, [(13908,1,6,0,127)]),
  (24847, [(12581,1,2,0,2287), (13547,1,1,0,739), (14098,1,2,0,43), (18791,1,1,0,107), (18848,1,6,0,251)]),
  (24851, [(1311,4,4,0,419), (8303,1,8,0,2699)]),
  (24859, []),
  (24863, [(494,3,1,9283,719), (1767,3,1,0,103), (2232,1,1,163,2203), (2356,2,4,0,659), (2508,2,3,0,1867), (2945,2,1,0,12323), (3131,2,3,0,127), (3211,1,2,331,20551), (4266,1,4,0,83), (4294,1,7,0,13187), (4674,1,1,0,139), (5016,1,2,0,167), (6422,1,1,0,20551), (6479,1,3,0,67), (8284,1,5,0,71), (8959,1,1,0,811), (9310,1,2,0,1931), (9671,1,1,0,179), (10032,1,1,0,167), (10735,1,5,0,107), (13423,1,1,0,79), (13547,0,0,0,0), (14562,1,10,0,139), (14915,1,8,0,83), (15314,1,1,0,18427), (16492,1,2,0,1559), (16568,1,5,0,131), (19931,1,2,0,1283)]),
  (24877, [(13547,1,3,0,263)]),
  (24881, [(12787,1,1,0,467)]),
  (24889, [(10601,1,2,0,127), (12673,1,1,0,8443), (16606,1,1,0,179)]),
  (24907, [(9424,1,2,0,2083)]),
  (24917, [(8029,1,11,0,523), (19895,1,5,0,9239)]),
  (24919, [(3553,1,2,0,3631), (13547,1,2,0,503), (16435,1,1,0,14071)]),
  (24923, [(10488,1,3,0,547), (17112,1,1,0,211)])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
def part3312_ok : Checked (Cleared 34 20386 621618713 checks part3312) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
noncomputable def cert : List Entry := [part0, part16, part32, part48, part64, part80, part96, part112, part128, part144, part160, part176, part192, part208, part224, part240, part256, part272, part288, part304, part320, part336, part352, part368, part384, part400, part416, part432, part448, part464, part480, part496, part512, part528, part544, part560, part576, part592, part608, part624, part640, part656, part672, part688, part704, part720, part736, part752, part768, part784, part800, part816, part832, part848, part864, part880, part896, part912, part928, part944, part960, part976, part992, part1008, part1024, part1040, part1056, part1072, part1088, part1104, part1120, part1136, part1152, part1168, part1184, part1200, part1216, part1232, part1248, part1264, part1280, part1296, part1312, part1328, part1344, part1360, part1376, part1392, part1408, part1424, part1440, part1456, part1472, part1488, part1504, part1520, part1536, part1552, part1568, part1584, part1600, part1616, part1632, part1648, part1664, part1680, part1696, part1712, part1728, part1744, part1760, part1776, part1792, part1808, part1824, part1840, part1856, part1872, part1888, part1904, part1920, part1936, part1952, part1968, part1984, part2000, part2016, part2032, part2048, part2064, part2080, part2096, part2112, part2128, part2144, part2160, part2176, part2192, part2208, part2224, part2240, part2256, part2272, part2288, part2304, part2320, part2336, part2352, part2368, part2384, part2400, part2416, part2432, part2448, part2464, part2480, part2496, part2512, part2528, part2544, part2560, part2576, part2592, part2608, part2624, part2640, part2656, part2672, part2688, part2704, part2720, part2736, part2752, part2768, part2784, part2800, part2816, part2832, part2848, part2864, part2880, part2896, part2912, part2928, part2944, part2960, part2976, part2992, part3008, part3024, part3040, part3056, part3072, part3088, part3104, part3120, part3136, part3152, part3168, part3184, part3200, part3216, part3232, part3248, part3264, part3280, part3296, part3312].flatten

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem covered : covers 24932 bad cert := by unfold covers; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem cert_ok : Cleared 34 20386 621618713 checks cert := by
  unfold Cleared
  simp only [cert,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,Bool.and_eq_true]
  exact ⟨part0_ok.proof, part16_ok.proof, part32_ok.proof, part48_ok.proof, part64_ok.proof, part80_ok.proof, part96_ok.proof, part112_ok.proof, part128_ok.proof, part144_ok.proof, part160_ok.proof, part176_ok.proof, part192_ok.proof, part208_ok.proof, part224_ok.proof, part240_ok.proof, part256_ok.proof, part272_ok.proof, part288_ok.proof, part304_ok.proof, part320_ok.proof, part336_ok.proof, part352_ok.proof, part368_ok.proof, part384_ok.proof, part400_ok.proof, part416_ok.proof, part432_ok.proof, part448_ok.proof, part464_ok.proof, part480_ok.proof, part496_ok.proof, part512_ok.proof, part528_ok.proof, part544_ok.proof, part560_ok.proof, part576_ok.proof, part592_ok.proof, part608_ok.proof, part624_ok.proof, part640_ok.proof, part656_ok.proof, part672_ok.proof, part688_ok.proof, part704_ok.proof, part720_ok.proof, part736_ok.proof, part752_ok.proof, part768_ok.proof, part784_ok.proof, part800_ok.proof, part816_ok.proof, part832_ok.proof, part848_ok.proof, part864_ok.proof, part880_ok.proof, part896_ok.proof, part912_ok.proof, part928_ok.proof, part944_ok.proof, part960_ok.proof, part976_ok.proof, part992_ok.proof, part1008_ok.proof, part1024_ok.proof, part1040_ok.proof, part1056_ok.proof, part1072_ok.proof, part1088_ok.proof, part1104_ok.proof, part1120_ok.proof, part1136_ok.proof, part1152_ok.proof, part1168_ok.proof, part1184_ok.proof, part1200_ok.proof, part1216_ok.proof, part1232_ok.proof, part1248_ok.proof, part1264_ok.proof, part1280_ok.proof, part1296_ok.proof, part1312_ok.proof, part1328_ok.proof, part1344_ok.proof, part1360_ok.proof, part1376_ok.proof, part1392_ok.proof, part1408_ok.proof, part1424_ok.proof, part1440_ok.proof, part1456_ok.proof, part1472_ok.proof, part1488_ok.proof, part1504_ok.proof, part1520_ok.proof, part1536_ok.proof, part1552_ok.proof, part1568_ok.proof, part1584_ok.proof, part1600_ok.proof, part1616_ok.proof, part1632_ok.proof, part1648_ok.proof, part1664_ok.proof, part1680_ok.proof, part1696_ok.proof, part1712_ok.proof, part1728_ok.proof, part1744_ok.proof, part1760_ok.proof, part1776_ok.proof, part1792_ok.proof, part1808_ok.proof, part1824_ok.proof, part1840_ok.proof, part1856_ok.proof, part1872_ok.proof, part1888_ok.proof, part1904_ok.proof, part1920_ok.proof, part1936_ok.proof, part1952_ok.proof, part1968_ok.proof, part1984_ok.proof, part2000_ok.proof, part2016_ok.proof, part2032_ok.proof, part2048_ok.proof, part2064_ok.proof, part2080_ok.proof, part2096_ok.proof, part2112_ok.proof, part2128_ok.proof, part2144_ok.proof, part2160_ok.proof, part2176_ok.proof, part2192_ok.proof, part2208_ok.proof, part2224_ok.proof, part2240_ok.proof, part2256_ok.proof, part2272_ok.proof, part2288_ok.proof, part2304_ok.proof, part2320_ok.proof, part2336_ok.proof, part2352_ok.proof, part2368_ok.proof, part2384_ok.proof, part2400_ok.proof, part2416_ok.proof, part2432_ok.proof, part2448_ok.proof, part2464_ok.proof, part2480_ok.proof, part2496_ok.proof, part2512_ok.proof, part2528_ok.proof, part2544_ok.proof, part2560_ok.proof, part2576_ok.proof, part2592_ok.proof, part2608_ok.proof, part2624_ok.proof, part2640_ok.proof, part2656_ok.proof, part2672_ok.proof, part2688_ok.proof, part2704_ok.proof, part2720_ok.proof, part2736_ok.proof, part2752_ok.proof, part2768_ok.proof, part2784_ok.proof, part2800_ok.proof, part2816_ok.proof, part2832_ok.proof, part2848_ok.proof, part2864_ok.proof, part2880_ok.proof, part2896_ok.proof, part2912_ok.proof, part2928_ok.proof, part2944_ok.proof, part2960_ok.proof, part2976_ok.proof, part2992_ok.proof, part3008_ok.proof, part3024_ok.proof, part3040_ok.proof, part3056_ok.proof, part3072_ok.proof, part3088_ok.proof, part3104_ok.proof, part3120_ok.proof, part3136_ok.proof, part3152_ok.proof, part3168_ok.proof, part3184_ok.proof, part3200_ok.proof, part3216_ok.proof, part3232_ok.proof, part3248_ok.proof, part3264_ok.proof, part3280_ok.proof, part3296_ok.proof, part3312_ok.proof,trivial⟩

theorem exclude : Forbidden 34 621618713 :=
  certified (by decide) (by decide) (by decide) (by decide) bad bad_ok checks check_valid cert covered cert_ok

end AxisSquare.Range34
namespace AxisSquare

def cap (n : ℕ) := if n ≤ 27 then 1184129 else if n ≤ 33 then 33344305 else 621618713

def PositiveRun (n L d : ℕ) : Prop := ∀ i < n, i*d ≤ L ∧ Positive (L - i*d)

/-- These public endpoint and step pairs come from OEIS A093365 and A093366.
    Their minimality is unnecessary. The coordinates explicitly verify attainability. -/

theorem ap27 : PositiveRun 27 1184129 42504 := by
  intro i hi
  interval_cases i
  · exact ⟨by decide,473,980,by decide,by decide,by decide⟩
  · exact ⟨by decide,56,1067,by decide,by decide,by decide⟩
  · exact ⟨by decide,140,1039,by decide,by decide,by decide⟩
  · exact ⟨by decide,704,749,by decide,by decide,by decide⟩
  · exact ⟨by decide,8,1007,by decide,by decide,by decide⟩
  · exact ⟨by decide,547,820,by decide,by decide,by decide⟩
  · exact ⟨by decide,151,952,by decide,by decide,by decide⟩
  · exact ⟨by decide,176,925,by decide,by decide,by decide⟩
  · exact ⟨by decide,71,916,by decide,by decide,by decide⟩
  · exact ⟨by decide,77,892,by decide,by decide,by decide⟩
  · exact ⟨by decide,308,815,by decide,by decide,by decide⟩
  · exact ⟨by decide,133,836,by decide,by decide,by decide⟩
  · exact ⟨by decide,41,820,by decide,by decide,by decide⟩
  · exact ⟨by decide,539,584,by decide,by decide,by decide⟩
  · exact ⟨by decide,28,767,by decide,by decide,by decide⟩
  · exact ⟨by decide,188,715,by decide,by decide,by decide⟩
  · exact ⟨by decide,217,676,by decide,by decide,by decide⟩
  · exact ⟨by decide,280,619,by decide,by decide,by decide⟩
  · exact ⟨by decide,199,616,by decide,by decide,by decide⟩
  · exact ⟨by decide,28,613,by decide,by decide,by decide⟩
  · exact ⟨by decide,143,560,by decide,by decide,by decide⟩
  · exact ⟨by decide,32,539,by decide,by decide,by decide⟩
  · exact ⟨by decide,55,496,by decide,by decide,by decide⟩
  · exact ⟨by decide,56,451,by decide,by decide,by decide⟩
  · exact ⟨by decide,148,377,by decide,by decide,by decide⟩
  · exact ⟨by decide,77,340,by decide,by decide,by decide⟩
  · exact ⟨by decide,8,281,by decide,by decide,by decide⟩

theorem ap33 : PositiveRun 33 33344305 825132 := by
  intro i hi
  interval_cases i
  · exact ⟨by decide,1692,5521,by decide,by decide,by decide⟩
  · exact ⟨by decide,1087,5598,by decide,by decide,by decide⟩
  · exact ⟨by decide,2595,4996,by decide,by decide,by decide⟩
  · exact ⟨by decide,1395,5378,by decide,by decide,by decide⟩
  · exact ⟨by decide,156,5479,by decide,by decide,by decide⟩
  · exact ⟨by decide,1198,5271,by decide,by decide,by decide⟩
  · exact ⟨by decide,77,5328,by decide,by decide,by decide⟩
  · exact ⟨by decide,2059,4830,by decide,by decide,by decide⟩
  · exact ⟨by decide,343,5160,by decide,by decide,by decide⟩
  · exact ⟨by decide,1274,4929,by decide,by decide,by decide⟩
  · exact ⟨by decide,2091,4552,by decide,by decide,by decide⟩
  · exact ⟨by decide,1027,4818,by decide,by decide,by decide⟩
  · exact ⟨by decide,2345,4236,by decide,by decide,by decide⟩
  · exact ⟨by decide,758,4695,by decide,by decide,by decide⟩
  · exact ⟨by decide,604,4629,by decide,by decide,by decide⟩
  · exact ⟨by decide,581,4542,by decide,by decide,by decide⟩
  · exact ⟨by decide,7,4488,by decide,by decide,by decide⟩
  · exact ⟨by decide,2015,3906,by decide,by decide,by decide⟩
  · exact ⟨by decide,923,4200,by decide,by decide,by decide⟩
  · exact ⟨by decide,691,4146,by decide,by decide,by decide⟩
  · exact ⟨by decide,84,4103,by decide,by decide,by decide⟩
  · exact ⟨by decide,23,4002,by decide,by decide,by decide⟩
  · exact ⟨by decide,2576,2925,by decide,by decide,by decide⟩
  · exact ⟨by decide,2485,2862,by decide,by decide,by decide⟩
  · exact ⟨by decide,1076,3519,by decide,by decide,by decide⟩
  · exact ⟨by decide,1233,3346,by decide,by decide,by decide⟩
  · exact ⟨by decide,1252,3213,by decide,by decide,by decide⟩
  · exact ⟨by decide,1750,2829,by decide,by decide,by decide⟩
  · exact ⟨by decide,1353,2900,by decide,by decide,by decide⟩
  · exact ⟨by decide,946,2919,by decide,by decide,by decide⟩
  · exact ⟨by decide,131,2928,by decide,by decide,by decide⟩
  · exact ⟨by decide,362,2763,by decide,by decide,by decide⟩
  · exact ⟨by decide,1041,2420,by decide,by decide,by decide⟩

theorem ap37 : PositiveRun 37 621618713 12921216 := by
  intro i hi
  interval_cases i
  · exact ⟨by decide,10373,22672,by decide,by decide,by decide⟩
  · exact ⟨by decide,7771,23416,by decide,by decide,by decide⟩
  · exact ⟨by decide,4859,23920,by decide,by decide,by decide⟩
  · exact ⟨by decide,1211,24112,by decide,by decide,by decide⟩
  · exact ⟨by decide,9520,21893,by decide,by decide,by decide⟩
  · exact ⟨by decide,3013,23408,by decide,by decide,by decide⟩
  · exact ⟨by decide,7909,21944,by decide,by decide,by decide⟩
  · exact ⟨by decide,4901,22520,by decide,by decide,by decide⟩
  · exact ⟨by decide,643,22756,by decide,by decide,by decide⟩
  · exact ⟨by decide,4675,21988,by decide,by decide,by decide⟩
  · exact ⟨by decide,2552,22043,by decide,by decide,by decide⟩
  · exact ⟨by decide,7144,20699,by decide,by decide,by decide⟩
  · exact ⟨by decide,9155,19564,by decide,by decide,by decide⟩
  · exact ⟨by decide,5891,20468,by decide,by decide,by decide⟩
  · exact ⟨by decide,2300,20867,by decide,by decide,by decide⟩
  · exact ⟨by decide,512,20677,by decide,by decide,by decide⟩
  · exact ⟨by decide,2464,20219,by decide,by decide,by decide⟩
  · exact ⟨by decide,4004,19645,by decide,by decide,by decide⟩
  · exact ⟨by decide,1240,19685,by decide,by decide,by decide⟩
  · exact ⟨by decide,1595,19328,by decide,by decide,by decide⟩
  · exact ⟨by decide,5627,18208,by decide,by decide,by decide⟩
  · exact ⟨by decide,8924,16451,by decide,by decide,by decide⟩
  · exact ⟨by decide,1981,18260,by decide,by decide,by decide⟩
  · exact ⟨by decide,3704,17627,by decide,by decide,by decide⟩
  · exact ⟨by decide,5827,16660,by decide,by decide,by decide⟩
  · exact ⟨by decide,6397,16052,by decide,by decide,by decide⟩
  · exact ⟨by decide,4669,16244,by decide,by decide,by decide⟩
  · exact ⟨by decide,6875,15016,by decide,by decide,by decide⟩
  · exact ⟨by decide,1469,16052,by decide,by decide,by decide⟩
  · exact ⟨by decide,440,15707,by decide,by decide,by decide⟩
  · exact ⟨by decide,1403,15232,by decide,by decide,by decide⟩
  · exact ⟨by decide,4669,14116,by decide,by decide,by decide⟩
  · exact ⟨by decide,451,14420,by decide,by decide,by decide⟩
  · exact ⟨by decide,5629,12788,by decide,by decide,by decide⟩
  · exact ⟨by decide,2437,13280,by decide,by decide,by decide⟩
  · exact ⟨by decide,253,13012,by decide,by decide,by decide⟩
  · exact ⟨by decide,3856,11899,by decide,by decide,by decide⟩

theorem reachable {n : ℕ} (hi : n ≤ 37) :
    ∃ d : ℕ, 0 < d ∧ PositiveRun n (cap n) d := by
  unfold cap
  split_ifs with h k
  · exact ⟨42504, by decide, fun i e => ap27 i (lt_of_lt_of_le e h)⟩
  · exact ⟨825132, by decide, fun i e => ap33 i (lt_of_lt_of_le e k)⟩
  · exact ⟨12921216, by decide, fun i e => ap37 i (lt_of_lt_of_le e hi)⟩

theorem excluded {n : ℕ} (lo : 22 ≤ n) (hi : n ≤ 37) : Forbidden n (cap n) := by
  unfold cap
  split_ifs with h k
  · exact cut (by decide) lo Range22.exclude
  · exact cut (by decide) (by omega) Range28.exclude
  · exact cut (by decide) (by omega) Range34.exclude

/-- An arithmetic progression of 22 through 37 sums of two squares, of step
    divisible by four, cannot be optimal if it contains an odd square with
    root coprime to the step and without a positive representation.
    In fact we can strictly lower the endpoint and make both coordinates positive. -/
theorem every_failure_beaten {n L d : ℕ} (lo : 22 ≤ n) (hi : n ≤ 37)
    (hd : 0 < d) (hf : 4 ∣ d) (ap : Run n L d)
    (t j : ℕ) (hj : j < n) (ht : t % 2 = 1) (cp : t.Coprime d)
    (eq : L - j*d = t^2) (neg : ¬ Positive (t^2)) :
    ∃ M e : ℕ, M < L ∧ 0 < e ∧ PositiveRun n M e := by
  have large : cap n < L := by
    by_contra! h
    exact neg (excluded lo hi L d h hd hf ap t j hj ht cp eq)
  obtain ⟨e,he,r⟩ := reachable hi
  exact ⟨cap n,e,large,he,r⟩

end AxisSquare

theorem OMA.solution : OMA.R_oeis_a398604_R1_H2_R1.H1 := by
  intro n L d t j lo hi hd hf ap hj ht cp eq neg
  obtain ⟨M,D,hlt,hpos,run⟩ :=
    AxisSquare.every_failure_beaten lo hi hd hf ap t j hj ht cp eq neg
  refine ⟨M,D,hpos,?_,Or.inl hlt⟩
  intro i hi
  obtain ⟨bound,a,b,_,_,e⟩ := run i hi
  exact ⟨bound,a,b,e⟩
