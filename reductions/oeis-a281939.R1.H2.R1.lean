import OMAReductions.R_oeis_a281939_R1

-- Reduction oeis-a281939.R1.H2.R1 of step oeis-a281939.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a281939_R1_H2_R1

open OMA.S_oeis_a281939

/-- For even primitive inputs, a square times a modulus on which minus five
is a square. The last test excludes a short interval of nearby squares. -/
def H1 : Prop :=
  ∀ n : ℕ, 524288 ≤ n → n % 2 = 0 → n % 16 ≠ 0 →
    ∃ (t u s d : ℕ) (k : ℤ),
      10*n = 5*t^4 + u^4 + s^2*d ∧ n ≤ u^4 ∧
      (d%4 = 1 ∨ d%8 = 6) ∧ (d : ℤ) ∣ k^2+5 ∧
      ∀ j : ℤ, j^2 ≤ d → ((d : ℤ)-j^2)%5=0 →
        5*(t : ℤ)^4 ≤ (s : ℤ)^2*((d : ℤ)-j^2)

/-- For odd inputs a divisor congruent to three modulo four will allow
the two compositions to have opposite parities in the second slot. -/
def H2 : Prop :=
  ∀ n : ℕ, 524288 ≤ n → n % 2 = 1 →
    ∃ (t u s a b : ℕ) (k : ℤ),
      10*n = 5*t^4 + u^4 + s^2*(a*b) ∧ n ≤ u^4 ∧
      s%2 = 1 ∧ a%4 = 3 ∧ b%4 = 3 ∧ (2*a*b : ℤ) ∣ k^2+5 ∧
      ∀ j : ℤ, j^2 ≤ ↑(a*b) → ((↑(a*b) : ℤ)-j^2)%5=0 →
        5*(t : ℤ)^4 ≤ (s : ℤ)^2*((↑(a*b) : ℤ)-j^2)

theorem count_pos {n x y z : ℕ} {w : ℤ} (h : P n x y z w) : 0 < a n := by
  let T := {t : ℕ × ℕ × ℕ × ℤ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}
  have hf : T.Finite := by
    refine (((Set.finite_Iic n).prod ((Set.finite_Iic n).prod
      ((Set.finite_Iic n).prod (Set.finite_Icc (-(n : ℤ)) (n : ℤ)))))).subset ?_
    rintro ⟨i, j, k, l⟩ ⟨_, _, he⟩
    change (i : ℤ)^2 + (j : ℤ)^2 + (k : ℤ)^2 + l^2 = (n : ℤ) at he
    have small (v : ℤ) : v ≤ v^2 := by
      by_cases hv : v ≤ 0
      · exact hv.trans (sq_nonneg v)
      nlinarith [show 1 ≤ v by omega]
    have one := small i
    have two := small j
    have three := small k
    have four := small l
    have five := small (-l)
    rw [neg_sq] at five
    change i ≤ n ∧ j ≤ n ∧ k ≤ n ∧ - (n : ℤ) ≤ l ∧ l ≤ n
    have q := sq_nonneg l
    omega
  exact (Set.ncard_pos hf).mpr ⟨(x, y, z, w), h⟩

theorem lift16 {n x y z : ℕ} {w : ℤ} (h : P n x y z w) :
    P (16*n) (4*x) (4*y) (4*z) (4*w) := by
  obtain ⟨⟨t,ht⟩, ⟨u,hu⟩, h⟩ := h
  refine ⟨⟨2*t, ?_⟩, ⟨2*u, ?_⟩, ?_⟩ <;> push_cast <;> linarith


-- Here v = x+y, t² = x-y, u² = 3z+w and r = z-3w.
-- The two parity constraints and a sign choice modulo 5 invert this change.
theorem recover {n t u r v : ℤ}
    (he : r^2 + 5*v^2 + 5*t^4 + u^4 = 10*n)
    (hv : t^2 ≤ v) (hr : 0 ≤ r + 3*u^2)
    (hp : (v - t^2) % 2 = 0) (hd : (r + 3*u^2) % 10 = 0) :
    ∃ (x y z : ℕ) (w : ℤ), P n.toNat x y z w := by
  let y := (v - t^2) / 2
  let z := (r + 3*u^2) / 10
  let w := u^2 - 3*z
  have h1 : v = 2*y+t^2 := by unfold y; omega
  have h2 : r = 10*z-3*u^2 := by unfold z; omega
  have hy : 0 ≤ y := by unfold y; omega
  have hx : 0 ≤ y+t^2 := add_nonneg hy (sq_nonneg _)
  have hz : 0 ≤ z := by unfold z; omega
  have eq : (y+t^2)^2 + y^2 + z^2 + w^2 = n := by
    unfold w
    rw [h1,h2] at he
    linarith
  have hn : 0 ≤ n := by rw [← eq]; positivity
  refine ⟨(y+t^2).toNat, y.toNat, z.toNat, w, ?_⟩
  unfold P
  rw [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy, Int.toNat_of_nonneg hz, Int.toNat_of_nonneg hn]
  exact ⟨⟨t, by ring⟩, ⟨u, by unfold w; ring⟩, eq⟩

-- The lower bound on u ensures that either sign of r gives z nonnegative.
theorem orient {n t u r v : ℤ}
    (he : r^2 + 5*v^2 + 5*t^4 + u^4 = 10*n)
    (hv : t^4 ≤ v^2) (hu : n ≤ u^4)
    (hp : (v - t^2) % 2 = 0) (hq : (r-u^2) % 2 = 0) :
    ∃ (x y z : ℕ) (w : ℤ), P n.toNat x y z w := by
  have ht : t^2 ≤ |v| := by
    nlinarith [sq_abs v, abs_nonneg v, sq_nonneg t]
  have hp' : (|v| - t^2) % 2 = 0 := by
    rcases le_total 0 v with h | h
    · rw [abs_of_nonneg h]; exact hp
    · rw [abs_of_nonpos h]; omega
  have hr : r^2 ≤ (3*u^2)^2 := by nlinarith [sq_nonneg v, sq_nonneg (t^2)]
  have hr1 : 0 ≤ r + 3*u^2 := by nlinarith [sq_nonneg u]
  have hr2 : 0 ≤ -r + 3*u^2 := by nlinarith [sq_nonneg u]
  have h5 : (5:ℤ) ∣ (r+3*u^2)*(r-3*u^2) := by
    refine ⟨2*n - v^2 - t^4 - 2*u^4, ?_⟩
    linarith
  rcases (show Prime (5 : ℤ) by norm_num).dvd_or_dvd h5 with h|h
  · exact recover (r := r) (v := |v|) (by rwa [sq_abs]) ht hr1 hp' (by omega)
  · exact recover (r := -r) (v := |v|) (by rwa [neg_sq,sq_abs]) ht hr2 hp' (by omega)

theorem residue (x : ℤ) :
    (x^2 % 8 = 1 ∧ x % 2 = 1) ∨ ((x^2 % 8 = 0 ∨ x^2 % 8 = 4) ∧ x % 2 = 0) := by
  rw [sq, Int.mul_emod]
  have h1 : 0 ≤ x%8 := by omega
  have h2 : x%8 < 8 := by omega
  interval_cases h : x%8 <;> norm_num <;> omega

theorem box_bound (n : ℕ) :
    n < ((2*n).sqrt + 1) * ((n/2).sqrt + 1) := by
  have h1 := Nat.lt_succ_sqrt' (2*n)
  have h2 := Nat.lt_succ_sqrt' (n/2)
  simp only [Nat.succ_eq_add_one] at h1 h2
  have hq : n < 2*((n/2).sqrt + 1)^2 := by omega
  by_contra! h
  have hl := Nat.mul_le_mul h h
  have h3 : 0 < ((n/2).sqrt + 1)^2 := by positivity
  have hex := Nat.mul_lt_mul_of_pos_right h1 (Nat.mul_pos (by decide : 0 < 2) h3)
  nlinarith

-- Pigeonhole i-kj modulo d in a rectangle of sides just above
-- sqrt(2d) and sqrt(d/2). The difference has norm strictly below 5d.
theorem short_norm {d : ℕ} (hd : 0 < d) (k : ℤ) (hk : (d : ℤ) ∣ k^2 + 5) :
    ∃ a b : ℤ, (d : ℤ) ∣ a^2 + 5*b^2 ∧ 0 < a^2 + 5*b^2 ∧ a^2 + 5*b^2 < 5*d := by
  have : NeZero d := ⟨hd.ne'⟩
  let L := (2*d).sqrt
  let U := (d/2).sqrt
  let F : Fin (L+1) × Fin (U+1) → ZMod d :=
    fun x => (x.1.val : ZMod d) - (k : ZMod d) * x.2.val
  obtain ⟨⟨i,j⟩, ⟨s,t⟩, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt F
    (by rw [ZMod.card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact box_bound d)
  let a := (i.val : ℤ) - s.val
  let b := (j.val : ℤ) - t.val
  refine ⟨a,b,?_,?_,?_⟩
  · have H := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr hk
    push_cast at H
    change (i.val : ZMod d) - (k : ZMod d)*j.val = (s.val : ZMod d) - (k : ZMod d)*t.val at he
    have eq : (a : ZMod d) = (k : ZMod d)*b := by
      unfold a b
      push_cast
      linear_combination he
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp
    push_cast
    rw [eq]
    linear_combination (b : ZMod d)^2 * H
  · by_contra! h
    have ha : a = 0 := by nlinarith [sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a]
    unfold a at ha
    unfold b at hb
    exact hne (Prod.ext (Fin.ext (show i.val = s.val by omega)) (Fin.ext (show j.val = t.val by omega)))
  · have ha : a^2 ≤ (L : ℤ)^2 := by
      have h1 : 0 ≤ (L : ℤ) - a := by unfold a; omega
      have h2 : 0 ≤ (L : ℤ) + a := by unfold a; omega
      nlinarith [mul_nonneg h1 h2]
    have hb : b^2 ≤ (U : ℤ)^2 := by
      have h1 : 0 ≤ (U : ℤ) - b := by unfold b; omega
      have h2 : 0 ≤ (U : ℤ) + b := by unfold b; omega
      nlinarith [mul_nonneg h1 h2]
    have hl : (L : ℤ) * L ≤ 2*d := by exact_mod_cast Nat.sqrt_le (2*d)
    have hu : 2*((U : ℤ) * U) ≤ d := by
      exact_mod_cast (show 2 * (U*U) ≤ d from by have h : U*U ≤ d/2 := Nat.sqrt_le _; omega)
    linarith

theorem halve {a b d : ℤ} (hj : a^2 + 5*b^2 = 4*d) :
    (a/2)^2 + 5*(b/2)^2 = d := by
  have hab : a % 2 = 0 ∧ b % 2 = 0 := by
    rcases residue a with ha|ha <;> rcases residue b with hb|hb <;> omega
  have h1 : a = 2*(a/2) := by omega
  have h2 : b = 2*(b/2) := by omega
  rw [h1,h2] at hj
  linarith

-- Residues rule out multiples 2 and 3. At 4, both coordinates are even.
theorem principal {d : ℕ} (hd : 0 < d) (h : d%4 = 1 ∨ d%8 = 6)
    (k : ℤ) (hk : (d : ℤ) ∣ k^2 + 5) :
    ∃ a b : ℤ, a^2 + 5*b^2 = d := by
  obtain ⟨a,b,⟨j,hj⟩,hpos,hlt⟩ := short_norm hd k hk
  have hj1 : 1 ≤ j := by
    by_contra! hh
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg d) (show j ≤ 0 by omega)]
  have hj2 : j < 5 := by
    by_contra! hh
    nlinarith
  interval_cases j
  · exact ⟨a,b,by linarith⟩
  · rcases h with h|h
    · rcases residue a with ha|ha <;> rcases residue b with hb|hb <;> omega
    · have hx := halve (a := a) (b := b) (d := (d : ℤ)/2) (by omega)
      rcases residue (a/2) with ha|ha <;> rcases residue (b/2) with hb|hb <;> omega
  · rcases residue a with ha|ha <;> rcases residue b with hb|hb <;> omega
  · exact ⟨a/2,b/2,halve (by linarith)⟩

theorem odd_mul {x : ℤ} (h : x % 2 = 1) (y : ℤ) :
    (x*y) % 2 = y % 2 := by
  rw [Int.mul_emod,h,one_mul,Int.emod_emod]

-- Both factors give an odd pair of norm twice the factor. Compose
-- with either conjugate, then halve. The second coordinates differ
-- by the odd product y*u, so we can prescribe the required parity.
theorem choose_pair {a b : ℕ} (ha : a%4 = 3) (hb : b%4 = 3)
    {k : ℤ} (hk : (2*a*b : ℤ) ∣ k^2+5) (t : ℤ) :
    ∃ r v : ℤ, r^2 + 5*v^2 = (a : ℤ)*b ∧ (v-t^2)%2=0 := by
  have hA : 0 < 2*a := by omega
  have hB : 0 < 2*b := by omega
  have hd1 : (↑(2*a) : ℤ) ∣ k^2+5 := by
    push_cast
    exact dvd_trans (dvd_mul_right _ _) hk
  have hd2 : (↑(2*b) : ℤ) ∣ k^2+5 := by
    push_cast
    apply dvd_trans _ hk
    exact ⟨a,by ring⟩
  obtain ⟨x,y,hxy⟩ := principal hA (Or.inr (by omega)) k hd1
  obtain ⟨u,w,huw⟩ := principal hB (Or.inr (by omega)) k hd2
  push_cast at hxy huw
  have oddxy : x%2 = 1 ∧ y%2 = 1 := by
    rcases residue x with h|h <;> rcases residue y with g|g <;> omega
  have odduw : u%2 = 1 ∧ w%2 = 1 := by
    rcases residue u with h|h <;> rcases residue w with g|g <;> omega
  have h1 := odd_mul oddxy.1 u
  have h2 := odd_mul oddxy.2 w
  have h3 := odd_mul oddxy.1 w
  have h4 := odd_mul oddxy.2 u
  have e : (x^2+5*y^2)*(u^2+5*w^2) = 4*((a : ℤ)*b) := by rw [hxy,huw]; ring
  by_cases h : ((x*w+y*u)/2-t^2)%2=0
  · refine ⟨(x*u-5*(y*w))/2,(x*w+y*u)/2,?_,h⟩
    have hr : 2*((x*u-5*(y*w))/2) = x*u-5*(y*w) := by omega
    have hv : 2*((x*w+y*u)/2) = x*w+y*u := by omega
    have eq : (2*((x*u-5*(y*w))/2))^2 + 5*(2*((x*w+y*u)/2))^2 = 4*((a : ℤ)*b) := by
      rw [hr,hv]
      linarith
    linarith
  · refine ⟨(x*u+5*(y*w))/2,(x*w-y*u)/2,?_,by omega⟩
    have hr : 2*((x*u+5*(y*w))/2) = x*u+5*(y*w) := by omega
    have hv : 2*((x*w-y*u)/2) = x*w-y*u := by omega
    have eq : (2*((x*u+5*(y*w))/2))^2 + 5*(2*((x*w-y*u)/2))^2 = 4*((a : ℤ)*b) := by
      rw [hr,hv]
      linarith
    linarith

theorem fourth_mod (x : ℤ) : x^4 % 4 = x^2 % 2 := by
  rw [show x^4=(x^2)^2 by ring]
  rcases residue (x^2) with h|h <;> omega

theorem parities {n t u r v : ℤ}
    (he : r^2 + 5*v^2 + 5*t^4 + u^4 = 10*n)
    (hp : n%2=0 ∨ (v-t^2)%2=0) :
    (v-t^2)%2=0 ∧ (r-u^2)%2=0 := by
  have ht := fourth_mod t
  have hu := fourth_mod u
  rcases residue r with hr|hr <;> rcases residue v with hv|hv <;> omega

-- The short interval test bounds every first coordinate of a norm
-- representation. Only the largest admissible square needs testing.
theorem from_norm {n t u s d : ℕ} {r v : ℤ}
    (he : 10*n = 5*t^4 + u^4 + s^2*d)
    (hu : n ≤ u^4)
    (hgap : ∀ j : ℤ, j^2 ≤ d → ((d : ℤ)-j^2)%5=0 →
      5*(t : ℤ)^4 ≤ (s : ℤ)^2*((d : ℤ)-j^2))
    (hnorm : r^2 + 5*v^2 = d)
    (hp : n%2=0 ∨ ((s : ℤ)*v-(t : ℤ)^2)%2=0) :
    ∃ (x y z : ℕ) (w : ℤ), P n x y z w := by
  have hval : 10*(n : ℤ) = 5*(t : ℤ)^4 + (u : ℤ)^4 + (s : ℤ)^2*d := by exact_mod_cast he
  have h : ((s : ℤ)*r)^2 + 5*((s : ℤ)*v)^2 + 5*(t : ℤ)^4 + (u : ℤ)^4 = 10*(n : ℤ) := by
    rw [hval,← hnorm]
    ring
  have hle : r^2 ≤ (d : ℤ) := by nlinarith [sq_nonneg v]
  have hb := hgap r hle (by omega)
  rw [← hnorm] at hb
  have hs : (t : ℤ)^4 ≤ ((s : ℤ)*v)^2 := by linarith
  have hp' : (n : ℤ)%2=0 ∨ ((s : ℤ)*v-(t : ℤ)^2)%2=0 := by omega
  obtain ⟨h1,h2⟩ := parities h hp'
  simpa using orient h hs (by exact_mod_cast hu) h1 h2

theorem fold_hit (L : List ℕ) (f : ℕ → ℕ) {i : ℕ}
    (h : (L.foldr (fun x acc => f x ||| acc) 0).testBit i = true) :
    ∃ x, (f x).testBit i = true := by
  induction L with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true] at h
    exact h.elim (fun h => ⟨x,h⟩) ih

theorem full_hit {x n b : ℕ} (hn : n < b) (h : x &&& (2^b-1) = 2^b-1) :
    x.testBit n = true := by
  have a := congrArg (fun k : ℕ => k.testBit n) h
  simpa only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hn, Bool.and_true] using a

-- B marks values z² + (u²-3z)². Shift by the values (y+t²)² + y²
-- and take the union. The coarser second grids cover sparse exceptions.
-- All bits below 2^19 are checked in the kernel.
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem small (n : ℕ) (hn : n < 524288) : ∃ (x y z : ℕ) (w : ℤ), P n x y z w := by
  let grid := fun (T Y : List ℕ) (F : ℕ → ℕ → ℕ) =>
    T.foldr (fun t M => (Y.foldr (fun y A => F t y ||| A) 0) ||| M) 0
  have readGrid (T Y : List ℕ) (F : ℕ → ℕ → ℕ) (i : ℕ)
      (hg : (grid T Y F).testBit i = true) : ∃ t y, (F t y).testBit i = true := by
    obtain ⟨t, ht⟩ := fold_hit T (fun t => Y.foldr (fun y A => F t y ||| A) 0) hg
    exact ⟨t,fold_hit Y (F t) ht⟩
  let R := fun u z : ℕ => z^2 + (u^2-3*z)^2 + (3*z-u^2)^2
  let B := fun u z : ℕ => if R u z < 524288 then 1 <<< R u z else 0
  let Z := grid (List.range 21) (List.range 256) B |||
    grid [22,24,26,28,30,32] ((List.range 128).map (4*·)) B
  let D := fun t y : ℕ => (y+t^2)^2+y^2
  let A := fun t y : ℕ => if D t y < 524288 then Z <<< D t y else 0
  let X := grid (List.range 7) (List.range 512) A |||
    grid [8,10,12,14,16] ((List.range 128).map (4*·)) A
  have full : X &&& (2^524288 - 1) = 2^524288 - 1 := by
    unfold X A D Z B R grid
    decide +kernel
  have get := full_hit hn full
  have left : ∃ t y, (A t y).testBit n = true := by
    unfold X at get
    rw [Nat.testBit_or, Bool.or_eq_true] at get
    exact get.elim (readGrid _ _ A n) (readGrid _ _ A n)
  obtain ⟨t,y,hh⟩ := left
  unfold A at hh
  split at hh
  case isFalse => simp at hh
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hh
  have right : ∃ u z, (B u z).testBit (n - D t y) = true := by
    have hh' := hh.2
    unfold Z at hh'
    rw [Nat.testBit_or, Bool.or_eq_true] at hh'
    exact hh'.elim (readGrid _ _ B _) (readGrid _ _ B _)
  obtain ⟨u,z,hb⟩ := right
  unfold B at hb
  split at hb
  case isFalse => simp at hb
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hb
  have h0 : n - D t y - R u z = 0 := by
    have h1 := hb.2
    rw [show (1 : ℕ) = 2^0 by rfl, Nat.testBit_two_pow, decide_eq_true_eq] at h1
    exact h1.symm
  have e : D t y + R u z = n := by omega
  unfold D R at e
  refine ⟨y+t^2, y, z, (u : ℤ)^2 - 3*z, ⟨(t : ℤ), ?_⟩, ⟨(u : ℤ), ?_⟩, ?_⟩
  · push_cast; ring
  · ring
  · have h := congrArg (Nat.cast : ℕ → ℤ) e
    rcases le_total (3*z) (u^2) with hu|hu
    · rw [Nat.sub_eq_zero_of_le hu] at h
      push_cast [Nat.cast_sub hu] at h ⊢
      linarith
    · rw [Nat.sub_eq_zero_of_le hu] at h
      push_cast [Nat.cast_sub hu] at h ⊢
      linarith

theorem build (h1 : H1) (h2 : H2) (n : ℕ) :
    ∃ (x y z : ℕ) (w : ℤ), P n x y z w := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n < 524288
    · exact small n hs
    by_cases hd : n%16 = 0
    · obtain ⟨x,y,z,w,hp⟩ := ih (n/16) (by omega)
      refine ⟨4*x,4*y,4*z,4*w,?_⟩
      convert lift16 hp using 1
      omega
    by_cases he : n%2=0
    · obtain ⟨t,u,s,d,k,eq,hu,hr,hk,hg⟩ := h1 n (by omega) he hd
      obtain ⟨r,v,hv⟩ := principal (by omega : 0 < d) hr k hk
      exact from_norm eq hu hg hv (.inl he)
    · obtain ⟨t,u,s,a,b,k,eq,hu,hs',ha,hb,hk,hg⟩ := h2 n (by omega) (by omega)
      obtain ⟨r,v,hv,hp⟩ := choose_pair ha hb hk t
      have hp' := odd_mul (x := s) (by omega) v
      exact from_norm eq hu hg (r := r) (v := v) (by push_cast; exact hv) (.inr (by omega))

theorem main : H1 → H2 → OMA.R_oeis_a281939_R1.H2 := by
  intro h1 h2 n _
  obtain ⟨x,y,z,w,h⟩ := build h1 h2 n
  exact count_pos h

end OMA.R_oeis_a281939_R1_H2_R1
