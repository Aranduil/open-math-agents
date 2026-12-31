import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1_H2_R1_H2_R1

/-!
# The two residue signs at 3 and 5

Use the common valuation of the interval lcms to choose two centers among
the seven roots. A form's digit records its valuation modulo two and the
square class of its leading unit. The digit 4 denotes missing information.
The bit-column calculation adapts the XOR fold in KoukiHama's dyadic
proof for the parent branch, with the extra sign for 3.

For valuation below four we lift pairs of residues one digit at a time.
The intermediate lists only guide the search. Lean checks every extension
of every pair, including the transition to the empty list. A Taylor
expansion supplies up to two additional digits of the curve equation.
Usually at most one digit is missing. Near the two intersections
±(-8/5,13/5), the divided differences link the missing digits on the
two lines, so four completions suffice there as well.

For larger valuations, write X = a + p^r U and Y = b + p^r V.
On a line through (a,b), eliminate Y using its divided difference and
read the first nonzero Taylor coefficient at a. This treats both the
quadratic tangencies at ±3 and the cubic tangency at zero.
-/


namespace OMA.Small
open Finset
def nonsq (p : ℕ) (z : ℤ) : Bool := z % p == 2 || (p == 5 && z % p == 3)

-- The XOR fold is adapted from @KoukiHama's dyadic proof, PR #420107.
-- Here a machine word packs the 48 columns of one profile.
def colRow (p t ev un i : ℕ) : ℕ :=
  ((t >>> (i*(i+1)/2)) % 2^(i+1)) &&&
    ((if ev.testBit i then (if p = 3 then ev ^^^ un else un) else 0) ^^^
      (if un.testBit i then ev else 0))

def colFold (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i r => r ^^^ f i) n

def colParity (n x : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) false (fun i r => r ^^ x.testBit i) n

def signBit (p t ev un : ℕ) : ℕ :=
  (colParity 48 (colFold 48 (colRow p t ev un))).toNat

def word (g : ℕ → Bool) : ℕ := colFold 48 (fun i => if g i then 2^i else 0)

lemma word_bit (g : ℕ → Bool) (i : ℕ) (hi : i < 48) : (word g).testBit i = g i := by
  let f := fun j : ℕ => if g j then 2^j else (0 : ℕ)
  have h (n : ℕ) : (colFold n f).testBit i = if i < n then g i else false := by
    induction n with
    | zero => simp [colFold]
    | succ n ih =>
      rw [show colFold (n+1) f = (colFold n f ^^^ f n) by rfl, Nat.testBit_xor, ih]
      by_cases e : n = i
      · subst n
        cases hb : g i <;> simp [f, hb]
      · have hz : (f n).testBit i = false := by
          cases hb : g n <;> simp [f, hb, e]
        rw [hz, Bool.xor_false]
        by_cases h' : i < n
        · rw [if_pos h', if_pos (show i < n+1 by omega)]
        · rw [if_neg h', if_neg (show ¬ i < n+1 by omega)]
  exact (h 48).trans (if_pos hi)

private lemma colParity_step (n x : ℕ) :
    colParity (n+1) x = (colParity n x ^^ x.testBit n) := rfl

private lemma colParity_zero (n : ℕ) : colParity n 0 = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [colParity_step, ih]

private lemma colParity_xor (n x y : ℕ) :
    colParity n (x ^^^ y) = (colParity n x ^^ colParity n y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [colParity_step, ih, Nat.testBit_xor, colParity_step, colParity_step]
    cases colParity n x <;> cases colParity n y <;>
      cases x.testBit n <;> cases y.testBit n <;> rfl

private lemma colParity_clip (p t ev un i m : ℕ) (h : i+1 ≤ m) :
    colParity m (colRow p t ev un i) = colParity (i+1) (colRow p t ev un i) := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    have e : (colRow p t ev un i).testBit m = false := by
      simp [colRow, Nat.not_lt_of_le h]
    rw [colParity_step, ih, e, Bool.xor_false]

private lemma colRow_bit (p t ev un i j : ℕ) (h : j < i+1) :
    (colRow p t ev un i).testBit j =
      (t.testBit (i*(i+1)/2+j) &&
        (((decide (p = 3) && (ev.testBit i && ev.testBit j)) ^^
          (un.testBit i && ev.testBit j)) ^^ (un.testBit j && ev.testBit i))) := by
  by_cases h3 : p = 3 <;> cases he : ev.testBit i <;> cases hu : un.testBit i <;>
    simp [colRow, h, he, hu, h3, Bool.xor_comm]

private def SQ (p : ℕ) (a : ℤ) (b : Bool) : Prop :=
  ∃ z : ZMod p, z ≠ 0 ∧ (a : ZMod p) = z^2 * 2^b.toNat

private lemma SQ.one {p : ℕ} [Fact p.Prime] : SQ p 1 false :=
  ⟨1, one_ne_zero, by simp⟩

private lemma SQ.neg {p : ℕ} (hp : p = 3 ∨ p = 5) :
    SQ p (-1) (decide (p = 3)) := by
  rcases hp with rfl | rfl
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩

private lemma SQ.unit {p : ℕ} (hp : p = 3 ∨ p = 5)
    (u : ℤ) (hu : ¬ (p : ℤ) ∣ u) : SQ p u (nonsq p u) := by
  let a := u % p
  have pa : 0 < (p : ℤ) := by omega
  have a0 : 0 ≤ a := Int.emod_nonneg _ pa.ne'
  have ap : a < (p : ℤ) := Int.emod_lt_of_pos _ pa
  have ha : a ≠ 0 := fun e => hu (Int.dvd_of_emod_eq_zero e)
  have he : (u : ZMod p) = (a : ZMod p) :=
    (ZMod.intCast_eq_intCast_iff' _ _ p).mpr (Int.emod_emod _ _).symm
  have hb : nonsq p u = nonsq p a := by simp [a, nonsq]
  unfold SQ
  rw [he, hb]
  rcases hp with rfl | rfl
  · have : a = 1 ∨ a = 2 := by omega
    rcases this with h | h <;> rw [h] <;> exact ⟨1, by decide, by decide⟩
  · have : (a = 1 ∨ a = 2) ∨ (a = 3 ∨ a = 4) := by omega
    rcases this with h | h
    · rcases h with h | h <;> rw [h] <;> exact ⟨1, by decide, by decide⟩
    · rcases h with h | h <;> rw [h] <;> exact ⟨2, by decide, by decide⟩

private lemma sqTwo {p : ℕ} (hp : p = 3 ∨ p = 5) : (2 : ZMod p) ≠ 0 := by
  rcases hp with rfl | rfl <;> decide

private lemma SQ.mul {p : ℕ} [Fact p.Prime] (hp : p = 3 ∨ p = 5)
    {x y : ℤ} {a b : Bool} (hx : SQ p x a) (hy : SQ p y b) :
    SQ p (x*y) (a ^^ b) := by
  obtain ⟨u, nu, eu⟩ := hx
  obtain ⟨v, nv, ev⟩ := hy
  have two : (2 : ZMod p) ≠ 0 := sqTwo hp
  have h2 : (2 : ZMod p)^a.toNat * 2^b.toNat =
      (2^(a && b).toNat)^2 * 2^(a ^^ b).toNat := by
    cases a <;> cases b <;> simp [sq]
  refine ⟨(u*v)*2^(a && b).toNat, mul_ne_zero (mul_ne_zero nu nv) (pow_ne_zero _ two), ?_⟩
  rw [Int.cast_mul, eu, ev, mul_mul_mul_comm, h2, mul_pow, mul_pow]
  exact (mul_assoc _ _ _).symm

private lemma SQ.pow {p : ℕ} [Fact p.Prime] (hp : p = 3 ∨ p = 5)
    {x : ℤ} {a : Bool} (h : SQ p x a) (n : ℕ) :
    SQ p (x^n) (a && (n%2 == 1)) := by
  induction n with
  | zero =>
    rw [pow_zero]
    simpa using (SQ.one (p:=p))
  | succ n ih =>
    have parity : (a && ((n+1)%2 == 1)) = ((a && (n%2 == 1)) ^^ a) := by
      rw [Nat.add_mod]
      have h : n%2 = 0 ∨ n%2 = 1 := by omega
      rcases h with h | h <;> rw [h] <;> cases a <;> rfl
    rw [pow_succ, parity]
    exact SQ.mul hp ih h

private lemma SQ.row {p : ℕ} [Fact p.Prime] (hp : p = 3 ∨ p = 5)
    (n x : ℕ) (f : ℕ → ℤ) (h : ∀ j < n, SQ p (f j) (x.testBit j)) :
    SQ p (∏ j ∈ range n, f j) (colParity n x) := by
  induction n with
  | zero =>
    rw [range_zero, prod_empty]
    exact SQ.one
  | succ n ih =>
    rw [prod_range_succ, colParity_step]
    exact SQ.mul hp (ih fun j hj => h j (Nat.lt_succ_of_lt hj)) (h n (Nat.lt_succ_self n))

private lemma SQ.rows {p : ℕ} [Fact p.Prime] (hp : p = 3 ∨ p = 5)
    (n : ℕ) (g : ℕ → ℕ) (f : ℕ → ℤ) (h : ∀ i < n, SQ p (f i) (colParity 48 (g i))) :
    SQ p (∏ i ∈ range n, f i) (colParity 48 (colFold n g)) := by
  induction n with
  | zero =>
    rw [range_zero, prod_empty, show colFold 0 g = 0 by rfl, colParity_zero]
    exact SQ.one
  | succ n ih =>
    rw [prod_range_succ, show colFold (n+1) g = (colFold n g ^^^ g n) by rfl, colParity_xor]
    exact SQ.mul hp (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h n (Nat.lt_succ_self n))

private lemma SQ.render {p : ℕ} [Fact p.Prime] {a : ℤ} {b : Bool}
    (h : SQ p a b) : ∃ z : ℤ, z.gcd p = 1 ∧ a % p = (z^2 * 2^b.toNat) % p := by
  obtain ⟨r, rn, hr⟩ := h
  have hn : ¬ p ∣ r.val := by
    intro h
    exact rn ((ZMod.natCast_zmod_val r).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr h))
  have cop : Nat.Coprime p r.val := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hn
  refine ⟨(r.val : ℤ), ?_, ?_⟩
  · rw [Int.gcd_natCast_natCast]
    exact cop.symm.gcd_eq_one
  · apply (ZMod.intCast_eq_intCast_iff' _ _ p).mp
    rw [Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_natCast, ZMod.natCast_zmod_val,
      Int.cast_ofNat, hr]

private lemma oddProd (i j : ℕ) :
    (i*j%2 == 1) = ((i%2 == 1) && (j%2 == 1)) := by
  rw [Nat.mul_mod]
  have hi : i%2 = 0 ∨ i%2 = 1 := by omega
  have hj : j%2 = 0 ∨ j%2 = 1 := by omega
  rcases hi with hi | hi <;> rcases hj with hj | hj <;> rw [hi, hj] <;> rfl

lemma signSound {p : ℕ} (hp : p=3 ∨ p=5) (I : ℕ → ℕ) (U : ℕ → ℤ) (t ev un e : ℕ)
    (hu : ∀ i < 48, ¬ (p:ℤ) ∣ U i) (hv : ∀ i < 48, ev.testBit i = (I i % 2 == 1))
    (hn : ∀ i < 48, un.testBit i = nonsq p (U i)) (hs : signBit p t ev un = e) :
    ∃ z : ℤ, z.gcd p = 1 ∧
      (∏ i ∈ range 48, ∏ j ∈ range (i+1), if t.testBit (i*(i+1)/2+j) then
        (-1)^(I i*I j)*U i^(I j)*U j^(I i) else (1:ℤ)) % p = (z^2 * 2^e) % p := by
  have : Fact p.Prime := ⟨by rcases hp with rfl | rfl <;> decide⟩
  rw [← hs, signBit]
  apply SQ.render
  refine SQ.rows hp 48 _ _ fun i hi => ?_
  rw [colParity_clip p t ev un i 48 hi]
  refine SQ.row hp (i+1) _ _ fun j hj => ?_
  have hj' : j < 48 := by omega
  rw [colRow_bit p t ev un i j hj, hv i hi, hv j hj', hn i hi, hn j hj', ← oddProd]
  split
  next h =>
    rw [h, Bool.true_and]
    exact SQ.mul hp (SQ.mul hp (SQ.pow hp (SQ.neg hp) _)
      (SQ.pow hp (SQ.unit hp _ (hu i hi)) _)) (SQ.pow hp (SQ.unit hp _ (hu j hj')) _)
  next h =>
    rw [Bool.eq_false_iff.mpr h, Bool.false_and]
    exact SQ.one

def tag (p r : ℕ) (a : ℤ) : ℕ := 2*(r%2)+(nonsq p a).toNat

def atom (p : ℕ) (x : ℤ) : ℕ :=
  tag p (x.natAbs.factorization p) (x / (p:ℤ)^(x.natAbs.factorization p))

private lemma tag_mul {p : ℕ} (hp : p=3 ∨ p=5) (r s : ℕ) {a b : ℤ}
    (ha : ¬ (p:ℤ) ∣ a) (hb : ¬ (p:ℤ) ∣ b) :
    tag p (r+s) (a*b) = (tag p r a ^^^ tag p s b) := by
  have hu : nonsq p (a*b) = (nonsq p a ^^ nonsq p b) := by
    have ha' : a % (p:ℤ) ≠ 0 := fun h => ha (Int.dvd_of_emod_eq_zero h)
    have hb' : b % (p:ℤ) ≠ 0 := fun h => hb (Int.dvd_of_emod_eq_zero h)
    unfold nonsq
    rw [Int.mul_emod]
    rcases hp with rfl|rfl
    · have ea : a%((3:ℕ):ℤ) = 1 ∨ a%((3:ℕ):ℤ) = 2 := by omega
      have eb : b%((3:ℕ):ℤ) = 1 ∨ b%((3:ℕ):ℤ) = 2 := by omega
      rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea, eb] <;> decide
    · have ea : a%((5:ℕ):ℤ) = 1 ∨ a%((5:ℕ):ℤ) = 2 ∨ a%((5:ℕ):ℤ) = 3 ∨ a%((5:ℕ):ℤ) = 4 := by omega
      have eb : b%((5:ℕ):ℤ) = 1 ∨ b%((5:ℕ):ℤ) = 2 ∨ b%((5:ℕ):ℤ) = 3 ∨ b%((5:ℕ):ℤ) = 4 := by omega
      rcases ea with ea|ea|ea|ea <;> rcases eb with eb|eb|eb|eb <;>
        rw [ea, eb] <;> decide
  unfold tag
  rw [hu, Nat.add_mod r s]
  have er : r%2 = 0 ∨ r%2 = 1 := by omega
  have es : s%2 = 0 ∨ s%2 = 1 := by omega
  rcases er with er|er <;> rcases es with es|es <;>
    rw [er, es] <;> cases nonsq p a <;> cases nonsq p b <;> rfl

private lemma atom_form {p : ℕ} (hp : p.Prime) (r : ℕ) {a : ℤ}
    (ha : ¬ (p:ℤ) ∣ a) : atom p ((p:ℤ)^r*a) = tag p r a := by
  have hpn : (p:ℤ) ≠ 0 := by have := hp.pos; omega
  have hna : a.natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (fun h => ha (h.symm ▸ dvd_zero _))
  have hfac : ((p:ℤ)^r*a).natAbs.factorization p = r := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
      Nat.factorization_mul ((Nat.pow_pos hp.pos).ne') hna,
      Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (fun h => ha (Int.natCast_dvd.mpr h)), add_zero]
  unfold atom
  rw [hfac, Int.mul_ediv_cancel_left _ (Int.pow_ne_zero hpn)]

lemma decomp {p : ℕ} (hp : p=3 ∨ p=5) {x : ℤ} (hx : x≠0) :
    ∃ (r : ℕ) (a : ℤ), x=(p:ℤ)^r*a ∧ ¬(p:ℤ)∣a ∧ atom p x=tag p r a := by
  have pp : p.Prime := by rcases hp with rfl|rfl <;> decide
  let r := x.natAbs.factorization p
  have hd : (p:ℤ)^r ∣ x := by
    rw [← Int.natCast_pow, Int.natCast_dvd]
    exact Nat.ordProj_dvd _ _
  let a := x / (p:ℤ)^r
  have he : (p:ℤ)^r*a = x := Int.mul_ediv_cancel' hd
  refine ⟨r,a,he.symm,?_,rfl⟩
  intro h
  have hd' : (p:ℤ)^(r+1) ∣ x := by
    rw [pow_succ, ← he]
    exact mul_dvd_mul_left _ h
  rw [← Int.natCast_pow, Int.natCast_dvd] at hd'
  exact Nat.not_succ_le_self _ ((pp.pow_dvd_iff_le_factorization
    (Int.natAbs_ne_zero.mpr hx)).mp hd')

lemma atom_mul {p : ℕ} (hp : p=3 ∨ p=5) {x y : ℤ} (hx : x≠0) (hy : y≠0) :
    atom p (x*y) = (atom p x ^^^ atom p y) := by
  have pp : p.Prime := by rcases hp with rfl|rfl <;> decide
  obtain ⟨r,a,ex,ha,tx⟩ := decomp hp hx
  obtain ⟨s,b,ey,hb,ty⟩ := decomp hp hy
  have hu : ¬ (p:ℤ) ∣ a*b := by
    rw [Int.natCast_dvd, Int.natAbs_mul, pp.dvd_mul]
    exact fun h => h.elim (fun h' => ha (Int.natCast_dvd.mpr h'))
      (fun h' => hb (Int.natCast_dvd.mpr h'))
  rw [tx, ty, ex, ey, mul_mul_mul_comm, ← pow_add, atom_form pp _ hu, tag_mul hp r s ha hb]

lemma atom_pow {p : ℕ} (hp : p=3 ∨ p=5) (r : ℕ) :
    atom p ((p:ℤ)^r) = 2*(r%2) := by
  have pp : p.Prime := by rcases hp with rfl|rfl <;> decide
  have hu : ¬ (p:ℤ) ∣ 1 := by rcases hp with rfl|rfl <;> decide
  have he := atom_form pp r hu
  rw [mul_one] at he
  rw [he]
  rcases hp with rfl|rfl <;> rfl

lemma atom_unit {p : ℕ} (hp : p=3 ∨ p=5) {x : ℤ} (hx : ¬ (p:ℤ)∣x) :
    atom p x = (nonsq p x).toNat := by
  have pp : p.Prime := by rcases hp with rfl|rfl <;> decide
  have he := atom_form pp 0 hx
  rw [pow_zero, one_mul] at he
  rw [he]
  exact zero_add _

def cap (p : ℕ) : ℕ → ℤ → ℕ
  | 0, _ => 4
  | k+1, z => if z % p = 0 then
      let t := cap p k (z / p)
      if t = 4 then 4 else t ^^^ 2
    else (nonsq p z).toNat

lemma atom_nsq_mod {p : ℕ} {x y : ℤ} (h : x ≡ y [ZMOD (p:ℤ)]) :
    nonsq p x = nonsq p y := by
  change x % (p:ℤ) = y % (p:ℤ) at h
  unfold nonsq
  rw [h]

lemma atom_bound (p : ℕ) (x : ℤ) : atom p x < 4 := by
  have aux (r : ℕ) (a : ℤ) : tag p r a < 4 := by
    unfold tag
    cases nonsq p a <;> simp <;> omega
  exact aux _ _

lemma cap_bound (p k : ℕ) (y : ℤ) : cap p k y ≤ 4 := by
  induction k generalizing y with
  | zero => exact le_rfl
  | succ k ih =>
    rw [cap]
    split
    · specialize ih (y/p)
      have ht : cap p k (y/p) = 0 ∨ cap p k (y/p) = 1 ∨ cap p k (y/p) = 2 ∨
          cap p k (y/p) = 3 ∨ cap p k (y/p) = 4 := by omega
      rcases ht with ht|ht|ht|ht|ht <;> rw [ht] <;> decide
    · cases nonsq p y <;> decide

lemma cap_sound {p : ℕ} (hp : p=3 ∨ p=5) {k : ℕ} {x y : ℤ}
    (h : x ≡ y [ZMOD (p:ℤ)^k]) (hu : cap p k y ≠ 4) :
    x≠0 ∧ atom p x=cap p k y := by
  induction k generalizing x y with
  | zero => exact False.elim (hu rfl)
  | succ k ih =>
    have pp : (p:ℤ) ≠ 0 := by omega
    rw [pow_succ'] at h
    have hm : x ≡ y [ZMOD (p:ℤ)] := h.of_dvd (Int.dvd_mul_right _ _)
    rw [cap] at hu ⊢
    by_cases hz : y % (p:ℤ) = 0
    · rw [if_pos hz] at hu ⊢
      have ht : cap p k (y/p) ≠ 4 := by
        intro ht
        exact hu (by simp only [ht, if_true])
      have ey := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hz)
      have ex := Int.mul_ediv_cancel' (hm.dvd_iff.mpr (Int.dvd_of_emod_eq_zero hz))
      have hq : x / p ≡ y / p [ZMOD (p:ℤ)^k] := by
        apply Int.ModEq.mul_left_cancel' pp
        rw [ex, ey]
        exact h
      obtain ⟨hx, ha⟩ := ih hq ht
      have he : atom p (p:ℤ) = 2 := by simpa using atom_pow hp 1
      refine ⟨by rw [← ex]; exact mul_ne_zero pp hx, ?_⟩
      calc
        atom p x = atom p ((p:ℤ)*(x/p)) := congrArg (atom p) ex.symm
        _ = _ := by rw [atom_mul hp pp hx, he, ha, Nat.xor_comm]; exact (if_neg ht).symm
    · rw [if_neg hz]
      have hx : ¬ (p:ℤ) ∣ x := fun hd => hz (Int.emod_eq_zero_of_dvd (hm.dvd_iff.mp hd))
      refine ⟨fun h0 => hx (h0.symm ▸ dvd_zero _), ?_⟩
      rw [atom_unit hp hx, atom_nsq_mod hm]

def F (x : ℤ) := x*(x^2-1)*(x^2-4)*(x^2-9)

def der (x : ℤ) := 7*x^6-70*x^4+147*x^2-36

/-- Divided difference of the homogeneous polynomial, including the diagonal. -/
def sec (j z t : ℤ) : ℤ :=
  (z^6+z^5*t+z^4*t^2+z^3*t^3+z^2*t^4+z*t^5+t^6) -
    14*j^2*(z^4+z^3*t+z^2*t^2+z*t^3+t^4) + 49*j^4*(z^2+z*t+t^2) - 36*j^6

def taylor (x : ℤ) : ℕ → ℤ
  | 0 => F x
  | 1 => der x
  | 2 => 21*x^5-140*x^3+147*x
  | 3 => 35*x^4-140*x^2+49
  | 4 => 35*x^3-70*x
  | 5 => 21*x^2-14
  | 6 => 7*x
  | 7 => 1
  | _ => 0

def coef (a b i j : ℤ) (k : ℕ) : ℤ :=
  4*j^7*taylor a k - (-i)^k*j^(7-k)*taylor b k

lemma sec_center (j b : ℤ) : sec j (j*b) (j*b) = j^6*der b := by
  unfold sec der
  ring

lemma sec_mod (j b z t N : ℤ) (hz : z ≡ j*b [ZMOD N]) (ht : t ≡ j*b [ZMOD N]) :
    sec j z t ≡ j^6*der b [ZMOD N] := by
  rw [← sec_center]
  unfold sec
  gcongr

private def homF (j z : ℤ) := z*(z^2-j^2)*(z^2-4*j^2)*(z^2-9*j^2)

private lemma homF_sec (j z t : ℤ) :
    (z-t)*sec j z t = homF j z - homF j t := by
  unfold sec homF
  ring

private lemma homF_scale (j y : ℤ) : homF j (j*y) = j^7*F y := by
  unfold homF F
  ring

set_option maxHeartbeats 900000 in
private lemma homF_expand (j x u : ℤ) :
    homF j (j*x+u) =
      j^7*taylor x 0 + j^6*taylor x 1*u + j^5*taylor x 2*u^2 +
      j^4*taylor x 3*u^3 + j^3*taylor x 4*u^4 + j^2*taylor x 5*u^5 +
      j*taylor x 6*u^6 + taylor x 7*u^7 := by
  simp only [homF, taylor, F, der]
  ring

set_option maxHeartbeats 900000 in
lemma residual (X Y a b i j w h : ℤ) (hx : X=a+h) (eq : F Y=4*F X)
    (hw : i*a+j*b+w=0) :
    (i*X+j*Y+w)*sec j (j*Y) (j*b-i*h) =
      coef a b i j 0 + coef a b i j 1*h + coef a b i j 2*h^2 +
      coef a b i j 3*h^3 + coef a b i j 4*h^4 + coef a b i j 5*h^5 +
      coef a b i j 6*h^6 + coef a b i j 7*h^7 := by
  have line : i*X+j*Y+w = j*Y-(j*b-i*h) := by
    rw [hx]
    linear_combination hw
  have left : F (a+h) = homF 1 (1*a+h) := by
    rw [one_mul, ← one_mul (a+h), homF_scale, one_pow, one_mul, one_mul]
  rw [line, homF_sec, homF_scale, eq, hx, left,
    show j*b-i*h = j*b+(-i)*h by ring, homF_expand, homF_expand]
  norm_num only [coef]
  ring

private lemma leadingTerm (A : ℕ → ℤ) (m : ℤ) (k : ℕ)
    (hk : k=1 ∨ k=2 ∨ k=3) (hc : ∀ n : ℕ, n<k → A n=0) :
    ∃ T : ℤ, A 0 + A 1*m + A 2*m^2 + A 3*m^3 + A 4*m^4 +
      A 5*m^5 + A 6*m^6 + A 7*m^7 = m^k * (A k + m*T) := by
  rcases hk with rfl | rfl | rfl
  · refine ⟨A 2 + m*(A 3 + m*(A 4 + m*(A 5 + m*(A 6 + m*A 7)))), ?_⟩
    rw [hc 0 (by decide)]
    ring
  · refine ⟨A 3 + m*(A 4 + m*(A 5 + m*(A 6 + m*A 7))), ?_⟩
    rw [hc 0 (by decide), hc 1 (by decide)]
    ring
  · refine ⟨A 4 + m*(A 5 + m*(A 6 + m*A 7)), ?_⟩
    rw [hc 0 (by decide), hc 1 (by decide), hc 2 (by decide)]
    ring

/- Simultaneous expansions along a line, with the two leading coefficients
specified modulo the fourth power of the base. -/
set_option maxHeartbeats 750000 in
lemma highResidual (X Y a b i j w u v : ℤ) (p r k : ℕ)
    (hr : 4 ≤ r) (hx : X = a+(p:ℤ)^r*u) (hy : Y = b+(p:ℤ)^r*v)
    (eq : F Y = 4*F X) (hw : i*a+j*b+w = 0)
    (hk : k=1 ∨ k=2 ∨ k=3) (hc : ∀ n : ℕ, n<k → coef a b i j n = 0) :
    ∃ C D : ℤ, C ≡ coef a b i j k*u^k [ZMOD (p:ℤ)^4] ∧
      D ≡ j^6*der b [ZMOD (p:ℤ)^4] ∧
      (i*X+j*Y+w)*D = (p:ℤ)^(r*k)*C := by
  have zero (z : ℤ) : (p:ℤ)^r*z ≡ 0 [ZMOD (p:ℤ)^4] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow _ hr) z)
  have zy : Y ≡ b [ZMOD (p:ℤ)^4] := by
    rw [hy]
    simpa only [add_zero] using (zero v).add_left b
  have zt : j*b-i*((p:ℤ)^r*u) ≡ j*b [ZMOD (p:ℤ)^4] := by
    simpa only [mul_zero, sub_zero] using ((zero u).mul_left i).sub_left (j*b)
  let A := fun n : ℕ => coef a b i j n * u^n
  have small (n : ℕ) (hn : n < k) : A n = 0 := by
    unfold A
    rw [hc n hn, zero_mul]
  obtain ⟨T, hT⟩ := leadingTerm A ((p:ℤ)^r) k hk small
  refine ⟨A k + (p:ℤ)^r*T, sec j (j*Y) (j*b-i*((p:ℤ)^r*u)), ?_,
    sec_mod _ _ _ _ _ (zy.mul_left j) zt, ?_⟩
  · simpa only [add_zero] using (zero T).add_left (A k)
  · rw [residual X Y a b i j w _ hx eq hw, pow_mul, ← hT]
    unfold A
    ring

private lemma secFive (x t : ℤ) :
    (5*x-t)*sec 5 (5*x) t = 5^7*F x - t*(t^2-25)*(t^2-100)*(t^2-225) := by
  unfold sec F
  ring

lemma special (X Y s : ℤ) (hs : s=1 ∨ s= -1) (eq : F Y=4*F X)
    (hx : 5*X ≡ -8*s [ZMOD (3:ℤ)^4]) (hy : 5*Y ≡ 13*s [ZMOD (3:ℤ)^4]) :
    ∃ C D : ℤ, C ≡ -1291680 [ZMOD (3:ℤ)^4] ∧ D ≡ -4856880 [ZMOD (3:ℤ)^4] ∧
      (X+Y-s)*D = (4*X-Y+9*s)*C := by
  have ax : sec 5 (5*X) (-8*s) ≡ -15492 [ZMOD (3:ℤ)^4] := by
    rw [← show sec 5 (-8*s) (-8*s) = -15492 by
      rcases hs with rfl | rfl <;> norm_num [sec]]
    unfold sec
    gcongr
  have ay : sec 5 (5*Y) (13*s) ≡ -1229712 [ZMOD (3:ℤ)^4] := by
    rw [← show sec 5 (13*s) (13*s) = -1229712 by
      rcases hs with rfl | rfl <;> norm_num [sec]]
    unfold sec
    gcongr
  refine ⟨4*sec 5 (5*X) (-8*s)+sec 5 (5*Y) (13*s),
    4*(sec 5 (5*Y) (13*s)-sec 5 (5*X) (-8*s)), ?_, ?_, ?_⟩
  · exact (ax.mul_left 4).add ay
  · exact (ay.sub ax).mul_left 4
  · have center : (13*s)*((13*s)^2-25)*((13*s)^2-100)*((13*s)^2-225) =
        4*((-8*s)*((-8*s)^2-25)*((-8*s)^2-100)*((-8*s)^2-225)) := by
      rcases hs with rfl | rfl <;> norm_num
    linear_combination secFive Y (13*s) - 4 * secFive X (-8*s) + 5^7 * eq - center

lemma small_link (X Y s : ℤ) (hs : s=1 ∨ s= -1) (eq : F Y=4*F X)
    (hx : 5*X ≡ -8*s [ZMOD (3:ℤ)^4]) (hy : 5*Y ≡ 13*s [ZMOD (3:ℤ)^4])
    (na : X+Y-s≠0) (nb : 4*X-Y+9*s≠0) :
    atom 3 (X+Y-s) = (atom 3 (4*X-Y+9*s) ^^^ 1) := by
  obtain ⟨C,D,hc,hd,he⟩ := special X Y s hs eq hx hy
  have hp : (3:ℕ)=3 ∨ (3:ℕ)=5 := Or.inl rfl
  obtain ⟨nc,ac⟩ := cap_sound hp (k:=4) (x:=C) (y:= -1291680) hc (by decide)
  obtain ⟨nd,ad⟩ := cap_sound hp (k:=4) (x:=D) (y:= -4856880) hd (by decide)
  change atom 3 C = 2 at ac
  change atom 3 D = 3 at ad
  have e := congrArg (atom 3) he
  rw [atom_mul hp na nd, atom_mul hp nb nc, ad, ac] at e
  calc
    _ = (atom 3 (X+Y-s) ^^^ 3) ^^^ 3 := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    _ = _ := by rw [e, Nat.xor_assoc]; rfl

abbrev Form := ℤ × ℤ × ℤ

def expr (X Y : ℤ) (w : Form) := w.1*X + w.2.1*Y + w.2.2

def forms : List Form :=
  [(0,0,2), (0,0,3), (0,0,5), (0,0,7), (1,0,0), (0,1,0),
   (1,0,-1), (1,0,1), (0,1,-1), (0,1,1), (-1,1,0), (1,1,0),
   (1,0,-2), (1,0,2), (0,1,-2), (0,1,2), (-1,1,-1), (-1,1,1),
   (1,1,-1), (1,1,1), (1,0,-3), (1,0,3), (0,1,-3), (-1,1,-2),
   (-1,1,2), (1,1,-2), (1,1,2), (2,1,0), (4,-1,0), (2,1,-1),
   (2,1,1), (-1,2,-1), (-1,2,1), (2,-1,1), (2,-1,-1), (1,1,-3),
   (1,1,3), (-1,1,-3), (2,1,-3), (2,1,3), (-1,2,-3), (-1,2,3),
   (2,-1,3), (4,-1,9), (4,-1,-9), (-1,2,0), (2,-1,2), (2,-1,-2)]
def axis (i : ℕ) := forms.getD i (0,0,1)
def maskA : ℕ := 0x968401540010e48025400000000000048008a108042008a04400010099ed000100d5da0000000001000414e1480082c9140008342d0002091744000c4372000c43700216a2c0084ab300c30f00000000008214184100062c20131c10130009a00008f4314b41532c52658d834981a0036080e595f42437c048779b28d6b9800
def a3 : ℕ := 0x37fda79
def a5 : ℕ := 0x20404048180810090081018120202041249
def maskB : ℕ := 0x800188d9050400184e505000000000000008010e822002004b4110000011a600000045340000000000000040745c0008098540000000000000000000000000000000000203e106041782180f0cc00000000000090a80040aa2060501090900001801260b4630140149803230902288110ce3180430b541400e028e71324cfbc400
def b3 : ℕ := 0x13f9279
def b5 : ℕ := 0x40000000000020000000002004

def highDigit (p : ℕ) (a b : ℤ) (s u : ℕ) (w : Form) : ℕ :=
  let i := w.1
  let j := w.2.1
  if expr a b w ≠ 0 then cap p 4 (expr a b w)
  else if j = 0 then
    let c := cap p 4 i
    if c = 4 then 4 else 2*s ^^^ c ^^^ (nonsq p u).toNat
  else
    let k := if coef a b i j 1 ≠ 0 then 1 else if coef a b i j 2 ≠ 0 then 2 else 3
    let c := cap p 4 (coef a b i j k)
    let d := cap p 4 (j^6*der b)
    if c = 4 ∨ d = 4 then 4
    else 2*((s*k)%2) ^^^ c ^^^ (if k%2 = 1 then (nonsq p u).toNat else 0) ^^^ d

private lemma highCoprime {p : ℕ} (hp : p=3 ∨ p=5) {U : ℤ}
    (hu : ¬ (p:ℤ) ∣ U) (n k : ℕ) : Int.gcd ((p:ℤ)^n) (U^k) = 1 := by
  have hp' : Nat.Prime p := by rcases hp with rfl | rfl <;> decide
  have h : Nat.Coprime p U.natAbs := hp'.coprime_iff_not_dvd.mpr (by
    intro d
    exact hu (Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using d)))
  simpa only [Int.gcd_def, Int.natAbs_pow, Int.natAbs_natCast] using
    ((h.pow_left n).pow_right k).gcd_eq_one

private lemma highCapMul {p : ℕ} (hp : p=3 ∨ p=5) {C T z : ℤ}
    (h : C ≡ T*z [ZMOD (p:ℤ)^4]) (hz : Int.gcd ((p:ℤ)^4) z = 1)
    (hc : cap p 4 T ≠ 4) : C ≠ 0 ∧ atom p C = cap p 4 T ^^^ atom p z := by
  let v := Int.gcdB ((p:ℤ)^4) z
  have hv : z*v ≡ 1 [ZMOD (p:ℤ)^4] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨Int.gcdA ((p:ℤ)^4) z, ?_⟩
    have g := Int.gcd_eq_gcd_ab ((p:ℤ)^4) z
    rw [hz, Int.natCast_one] at g
    exact sub_eq_of_eq_add g
  have he : C*v ≡ T [ZMOD (p:ℤ)^4] := by
    have e := h.mul_right v
    rw [mul_assoc] at e
    exact e.trans (by simpa only [mul_one] using hv.mul_left T)
  have h1 : cap p 4 1 = 0 := by rcases hp with rfl | rfl <;> decide
  obtain ⟨zv, azv⟩ := cap_sound hp hv (by omega)
  obtain ⟨cv, acv⟩ := cap_sound hp he hc
  have nC := left_ne_zero_of_mul cv
  have nv := right_ne_zero_of_mul zv
  rw [atom_mul hp (left_ne_zero_of_mul zv) nv, h1] at azv
  rw [atom_mul hp nC nv] at acv
  refine ⟨nC, ?_⟩
  rw [← acv, Nat.xor_assoc, Nat.xor_comm (atom p v), azv, Nat.xor_zero]

private lemma highUnit {p : ℕ} (hp : p=3 ∨ p=5) {U : ℤ} (hu : ¬ (p:ℤ) ∣ U)
    {k : ℕ} (hk : k=1 ∨ k=2 ∨ k=3) :
    atom p (U^k) = if k%2 = 1 then (nonsq p (U%p).toNat).toNat else 0 := by
  have n : U ≠ 0 := fun h => hu (h.symm ▸ dvd_zero _)
  have e : nonsq p (U%p).toNat = nonsq p U := by
    unfold nonsq
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_emod]
  rw [e, ← atom_unit hp hu]
  rcases hk with rfl | rfl | rfl
  · rw [pow_one]; rfl
  · rw [pow_two, atom_mul hp n n, Nat.xor_self]; rfl
  · rw [pow_succ, atom_mul hp (pow_ne_zero _ n) n, pow_two, atom_mul hp n n,
      Nat.xor_self, Nat.zero_xor]
    rfl

private lemma secOne (x a : ℤ) : (x-a) * sec 1 x a = F x - F a := by
  unfold sec F
  ring

private lemma highCenter {p r : ℕ} (hr : 4 ≤ r) {X a U : ℤ}
    (hx : X = a+(p:ℤ)^r*U) : X ≡ a [ZMOD (p:ℤ)^4] := by
  have zero : (p:ℤ)^r*U ≡ 0 [ZMOD (p:ℤ)^4] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow _ hr) U)
  rw [hx]
  simpa only [add_zero] using zero.add_left a

lemma der_match {p r : ℕ} (hp : p=3 ∨ p=5) (hr : 4 ≤ r) {X Y a b U V : ℤ}
    (hx : X = a+(p:ℤ)^r*U) (hy : Y = b+(p:ℤ)^r*V)
    (hu : ¬ (p:ℤ) ∣ U) (hv : ¬ (p:ℤ) ∣ V)
    (eq : F Y = 4*F X) (ha : F a=0) (hb : F b=0) :
    (if p=3 then ((9:ℤ) ∣ der a ↔ (9:ℤ) ∣ der b)
     else ((5:ℤ) ∣ der a ↔ (5:ℤ) ∣ der b)) := by
  have scale {x c u : ℤ} (h : x = c+(p:ℤ)^r*u) (hc : F c=0) :
      F x = (p:ℤ)^r*u*sec 1 x c := by
    rw [← show x-c = (p:ℤ)^r*u by rw [h]; ring, secOne, hc, sub_zero]
  have e : V * sec 1 Y b = 4 * (U * sec 1 X a) := by
    apply mul_left_cancel₀ (pow_ne_zero r (show (p:ℤ) ≠ 0 by omega))
    rw [scale hx ha, scale hy hb] at eq
    linear_combination eq
  have lin {x c u : ℤ} (h : x = c+(p:ℤ)^r*u) :
      sec 1 x c ≡ der c [ZMOD (p:ℤ)^4] := by
    simpa only [one_pow, one_mul] using
      sec_mod 1 c x c ((p:ℤ)^4) (by rw [one_mul]; exact highCenter hr h) (by rw [one_mul])
  have balance : 4 * (U*der a) ≡ V*der b [ZMOD (p:ℤ)^4] := by
    have left := ((lin hx).mul_left U).mul_left 4
    rw [← e] at left
    exact left.symm.trans ((lin hy).mul_left V)
  have test (n : ℕ) (hn : n ≤ 4) :
      (p:ℤ)^n ∣ der a ↔ (p:ℤ)^n ∣ der b := by
    have cancel (u z : ℤ) (h : ¬ (p:ℤ) ∣ u) :
        (p:ℤ)^n ∣ u*z ↔ (p:ℤ)^n ∣ z := by
      have cop : Int.gcd ((p:ℤ)^n) u = 1 := by simpa using highCoprime hp h n 1
      exact ⟨fun d => Int.dvd_of_dvd_mul_right_of_gcd_one d cop,
        fun d => dvd_mul_of_dvd_right d u⟩
    have h := balance.of_dvd (pow_dvd_pow _ hn)
    rw [← cancel U _ hu, ← cancel 4 _ (by rcases hp with rfl | rfl <;> decide),
      ← cancel V (der b) hv, ← Int.modEq_zero_iff_dvd, ← Int.modEq_zero_iff_dvd]
    exact ⟨h.symm.trans, h.trans⟩
  rcases hp with rfl | rfl
  · exact test 2 (by decide)
  · exact test 1 (by decide)

private lemma pickHigh {a b i j : ℤ} (ha : F a=0) (hb : F b=0) :
    let k := if coef a b i j 1 ≠ 0 then 1 else if coef a b i j 2 ≠ 0 then 2 else 3
    (k=1 ∨ k=2 ∨ k=3) ∧ ∀ n : ℕ, n<k → coef a b i j n = 0 := by
  have z : coef a b i j 0 = 0 := by simp [coef, taylor, ha, hb]
  dsimp only
  split
  · refine ⟨Or.inl rfl, fun n h => ?_⟩
    rwa [show n=0 by omega]
  · rename_i h1
    split
    · refine ⟨Or.inr (.inl rfl), fun n h => ?_⟩
      rcases show n=0 ∨ n=1 by omega with rfl | rfl
      · exact z
      · exact not_not.mp h1
    · rename_i h2
      refine ⟨Or.inr (.inr rfl), fun n h => ?_⟩
      rcases show n=0 ∨ n=1 ∨ n=2 by omega with rfl | rfl | rfl
      · exact z
      · exact not_not.mp h1
      · exact not_not.mp h2

set_option maxHeartbeats 800000 in
lemma high_sound {p r : ℕ} (hp : p=3 ∨ p=5) (hr : 4 ≤ r) {X Y a b U V : ℤ}
    (hx : X = a+(p:ℤ)^r*U) (hy : Y = b+(p:ℤ)^r*V)
    (hu : ¬ (p:ℤ) ∣ U) (hv : ¬ (p:ℤ) ∣ V)
    (eq : F Y = 4*F X) (ha : F a=0) (hb : F b=0) (w : Form)
    (npos : expr X Y w ≠ 0) (hk : highDigit p a b (r%2) (U%p).toNat w ≠ 4) :
    atom p (expr X Y w) = highDigit p a b (r%2) (U%p).toNat w := by
  have np : (p:ℤ) ≠ 0 := by omega
  by_cases hw : expr a b w ≠ 0
  · simp only [highDigit, if_pos hw] at hk ⊢
    have hm : expr X Y w ≡ expr a b w [ZMOD (p:ℤ)^4] :=
      (((highCenter hr hx).mul_left w.1).add
        ((highCenter hr hy).mul_left w.2.1)).add_right w.2.2
    exact (cap_sound hp hm hk).2
  simp only [highDigit, if_neg hw] at hk ⊢
  have ez := not_not.mp hw
  by_cases hj : w.2.1 = 0
  · rw [if_pos hj] at hk ⊢
    have hn : cap p 4 w.1 ≠ 4 := fun h => hk (if_pos h)
    rw [if_neg hn]
    obtain ⟨ni, ai⟩ := cap_sound hp (Int.ModEq.refl w.1) hn
    have line : expr X Y w = (p:ℤ)^r * w.1 * U := by
      unfold expr at ez ⊢
      rw [hj] at ez ⊢
      rw [hx]
      linear_combination ez
    have un : U ≠ 0 := fun h => hu (h.symm ▸ dvd_zero _)
    have au : atom p U = (nonsq p (U%p).toNat).toNat := by
      simpa using
        highUnit hp hu (k := 1) (.inl rfl)
    rw [line, atom_mul hp (mul_ne_zero (pow_ne_zero r np) ni) un,
      atom_mul hp (pow_ne_zero r np) ni, atom_pow hp, ai, au]
  rw [if_neg hj] at hk ⊢
  let i := w.1
  let j := w.2.1
  let k := if coef a b i j 1 ≠ 0 then 1 else if coef a b i j 2 ≠ 0 then 2 else 3
  obtain ⟨small, lower⟩ := pickHigh (i := i) (j := j) ha hb
  have hn : ¬ (cap p 4 (coef a b i j k) = 4 ∨ cap p 4 (j^6*der b) = 4) :=
    fun h => hk (if_pos h)
  rw [if_neg hn]
  obtain ⟨C, D, hC, hD, e⟩ :=
    highResidual X Y a b i j w.2.2 U V p r k hr hx hy eq ez small lower
  obtain ⟨nc, ac⟩ := highCapMul hp hC (highCoprime hp hu 4 k) (fun h => hn (.inl h))
  obtain ⟨nd, ad⟩ := cap_sound hp hD (fun h => hn (.inr h))
  change expr X Y w * D = (p:ℤ)^(r*k) * C at e
  have ed := congrArg (atom p) e
  rw [atom_mul hp npos nd, ad, atom_mul hp (pow_ne_zero _ np) nc,
    atom_pow hp, ac, highUnit hp hu small] at ed
  have rev := congrArg (fun z => z ^^^ cap p 4 (j^6*der b)) ed
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, ← Nat.xor_assoc,
    ← Nat.mod_mul_mod] at rev
  exact rev

def bits (p x y t f : ℕ) : ℕ :=
  if p=3 then t/2^((x%9*12+y%9)%27)%2 else f/2^((x%25*50+y%25)%140)%2

def holes (d : ℕ → ℕ) : List ℕ := (List.range 48).filter (fun i => d i == 4)

def fill (d : ℕ → ℕ) (z i : ℕ) : ℕ :=
  if d i = 4 then if i = 18 ∨ i = 19 then z ^^^ 1 else z else d i

def checkBits (p x y : ℕ) (d : ℕ → ℕ) (z : ℕ) : Bool :=
  let ev := word fun i => fill d z i / 2 == 1
  let un := word fun i => fill d z i % 2 == 1
  signBit p maskA ev un == bits p x y a3 a5 &&
  signBit p maskB ev un == bits p x y b3 b5

def checks (p x y : ℕ) (d : ℕ → ℕ) : Bool :=
  (if (holes d).isEmpty then [0] else [0,1,2,3]).all (checkBits p x y d)

def allowed (p k x y : ℕ) (d : ℕ → ℕ) : Bool :=
  decide ((holes d).length ≤ 1) ||
  (p == 3 && decide (4 ≤ k) &&
   ((holes d == [18,43] && (5*x)%81 == 73 && (5*y)%81 == 13) ||
    (holes d == [19,44] && (5*x)%81 == 8 && (5*y)%81 == 68)))

def covering (p k x : ℕ) : Bool :=
  (List.range 7).any fun a => (x+3)%p^k == a%p^k

def off (p k x y : ℕ) : ℕ :=
  if 2 ≤ k ∧ der x % (p:ℤ)^2 = 0 ∧ der y % (p:ℤ)^2 = 0 then 2
  else if der x % p = 0 ∧ der y % p = 0 then 1 else 0

def feasible (p k x y : ℕ) : Bool :=
  (F y - 4*F x)%((p:ℤ)^k * (p:ℤ)^(off p k x y)) == 0 &&
  (covering p k x == covering p k y) && !(k == 4 && covering p k x)

def lowDigit (p k x y i : ℕ) := cap p k (expr x y (axis i))

def solved (p k x y : ℕ) : Bool :=
  let d := lowDigit p k x y
  decide (2 ≤ k) && allowed p k x y d && checks p x y d

abbrev Pair := ℕ × ℕ
def nextOK (p k : ℕ) (t : List Pair) (x y : ℕ) : Bool :=
  !feasible p k x y || t.contains (x,y) || solved p k x y

def pass (p k : ℕ) (l t : List Pair) : Bool :=
  l.all fun b => (List.range p).all fun i => (List.range p).all fun j =>
    nextOK p (k+1) t (b.1+p^k*i) (b.2+p^k*j)


private lemma hole_iff (d : ℕ → ℕ) (i : ℕ) : i ∈ holes d ↔ i < 48 ∧ d i = 4 := by
  simp [holes]

private lemma four_choices (u : ℕ) (h : u < 4) :
    u ∈ [0,1,2,3] ∧ (u ^^^ 1) ∈ [0,1,2,3] ∧ (u ^^^ 1 ^^^ 1) = u := by
  have hc : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;> decide

lemma fill_one (d a : ℕ → ℕ) (he : ∀ i < 48, d i ≠ 4 → a i = d i)
    (ha : ∀ i < 48, a i < 4) (h : (holes d).length ≤ 1) :
    ∃ z ∈ (if (holes d).isEmpty then [0] else [0,1,2,3]), ∀ i < 48, a i = fill d z i := by
  cases hd : holes d with
  | nil =>
    refine ⟨0, by decide, fun i hi => ?_⟩
    have hn : d i ≠ 4 := by
      intro e
      have ht := (hole_iff d i).mpr ⟨hi, e⟩
      rw [hd] at ht
      exact List.not_mem_nil ht
    rw [fill, if_neg hn, he i hi hn]
  | cons j l =>
    have hl : l = [] := by simpa [hd] using h
    subst l
    have hj := ((hole_iff d j).mp (by rw [hd]; simp)).1
    obtain ⟨hh, hu, hx⟩ := four_choices _ (ha j hj)
    let z := if j = 18 ∨ j = 19 then a j ^^^ 1 else a j
    have hz : z ∈ [0,1,2,3] := by unfold z; split <;> assumption
    refine ⟨z, hz, fun i hi => ?_⟩
    rw [fill]
    split
    next e =>
      have eq : i = j := by simpa [hd] using (hole_iff d i).mpr ⟨hi, e⟩
      subst i
      by_cases hh' : j = 18 ∨ j = 19
      · rw [if_pos hh']
        unfold z
        rw [if_pos hh', hx]
      · rw [if_neg hh']
        unfold z
        rw [if_neg hh']
    next e => exact he i hi e

lemma fill_two (d a : ℕ → ℕ) (he : ∀ i < 48, d i ≠ 4 → a i = d i)
    (ha : ∀ i < 48, a i < 4) (j k : ℕ) (hj : j = 18 ∨ j = 19)
    (hk : k = 43 ∨ k = 44) (h : holes d = [j,k]) (link : a j = a k ^^^ 1) :
    ∃ z ∈ (if (holes d).isEmpty then [0] else [0,1,2,3]), ∀ i < 48, a i = fill d z i := by
  rw [h]
  refine ⟨a k, (four_choices _ (ha k (by omega))).1, fun i hi => ?_⟩
  rw [fill]
  split
  next e =>
    have eq : i = j ∨ i = k := by simpa [h] using (hole_iff d i).mpr ⟨hi, e⟩
    rcases eq with rfl | rfl
    · rw [if_pos hj, link]
    · rw [if_neg (by omega)]
  next e => exact he i hi e

private lemma first_order (x h : ℤ) :
    ∃ w : ℤ, F (x+h) = F x+der x*h+h^2*w := by
  refine ⟨21*x^5-140*x^3+147*x + h*(35*x^4-140*x^2+49) +
    h^2*(35*x^3-70*x)+h^3*(21*x^2-14)+7*x*h^4+h^5, ?_⟩
  unfold F der
  ring

private lemma centerMod (X p k : ℕ) : (X:ℤ) ≡ ((X%p^k:ℕ):ℤ) [ZMOD (p:ℤ)^k] := by
  unfold Int.ModEq
  rw [Int.natCast_emod, Nat.cast_pow, Int.emod_emod]

private lemma liftMod {X x p k c : ℕ} (hc : c ≤ k) (he : (p:ℤ)^c ∣ der x)
    (hx : (X:ℤ) ≡ (x:ℤ) [ZMOD (p:ℤ)^k]) :
    F X ≡ F x [ZMOD ((p:ℤ)^k*(p:ℤ)^c)] := by
  obtain ⟨r,hr⟩ := Int.modEq_iff_dvd.mp hx.symm
  obtain ⟨z,hz⟩ := he
  obtain ⟨u,hu⟩ := pow_dvd_pow (p:ℤ) hc
  obtain ⟨w,hw⟩ := first_order x ((p:ℤ)^k*r)
  rw [← hr, add_sub_cancel] at hw
  apply Int.ModEq.symm
  apply Int.modEq_iff_dvd.mpr
  refine ⟨z*r + u*r^2*w, ?_⟩
  rw [hw, hr, hz, hu]
  ring

private lemma off_spec (p k x y : ℕ) (hk : 0<k) :
    let c := off p k x y
    c ≤ k ∧ (p:ℤ)^c ∣ der x ∧ (p:ℤ)^c ∣ der y := by
  unfold off
  split
  · rename_i h
    exact ⟨h.1,Int.dvd_of_emod_eq_zero h.2.1,Int.dvd_of_emod_eq_zero h.2.2⟩
  · split
    · rename_i h
      simp only [pow_one]
      exact ⟨hk,Int.dvd_of_emod_eq_zero h.1,Int.dvd_of_emod_eq_zero h.2⟩
    · simp

private def Near (p X r : ℕ) : Prop :=
  (∃ a : ℕ, a≤6 ∧ (p:ℤ)^r ∣ (X:ℤ)-((a:ℤ)-3)) ∧
  ∀ c : ℕ, c≤6 → ¬(p:ℤ)^(r+1) ∣ (X:ℤ)-((c:ℤ)-3)

private lemma cover_iff (X p k r : ℕ) (h : Near p X r) :
    covering p k (X%p^k) = true ↔ k ≤ r := by
  have ee (a : ℕ) : (X%p^k+3)%p^k = a%p^k ↔ (p:ℤ)^k ∣ (X:ℤ)-((a:ℤ)-3) := by
    rw [Nat.mod_add_mod, ← Int.modEq_iff_dvd]
    have hq : ((a:ℤ)-3) ≡ (X:ℤ) [ZMOD (p:ℤ)^k] ↔
        (a:ℤ) ≡ (X:ℤ)+3 [ZMOD (p:ℤ)^k] := by
      rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, show (X:ℤ)-(a-3) = X+3-a by ring]
    rw [hq]
    simp only [Int.ModEq, ← Nat.cast_pow, ← Nat.cast_ofNat (R:=ℤ) (n:=3),
      ← Nat.cast_add, ← Int.natCast_emod, Nat.cast_inj]
    exact eq_comm
  simp only [covering, List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨a,ha,ea⟩
    by_contra! bad
    exact h.2 a (by omega) (dvd_trans (pow_dvd_pow _ bad) ((ee a).mp ea))
  · intro le
    obtain ⟨a,ha,ea⟩ := h.1
    exact ⟨a,by omega,(ee a).mpr (dvd_trans (pow_dvd_pow _ le) ea)⟩

private lemma low_feasible {p k r X Y : ℕ} (hk : 0<k) (hr : r<4)
    (eq : F Y = 4*F X) (nx : Near p X r) (ny : Near p Y r) :
    feasible p k (X%p^k) (Y%p^k) = true := by
  let x := X%p^k
  let y := Y%p^k
  obtain ⟨le,hd,he⟩ := off_spec p k x y hk
  have hy := liftMod le he (centerMod Y p k)
  have hx := liftMod le hd (centerMod X p k)
  have h : F y - 4*F x ≡ 0 [ZMOD (p:ℤ)^k * (p:ℤ)^off p k x y] := by
    rw [eq] at hy
    simpa only [sub_self] using hy.symm.sub ((Int.ModEq.refl (4:ℤ)).mul hx.symm)
  have cc : covering p k x = covering p k y := by
    rw [Bool.eq_iff_iff, cover_iff X p k r nx, cover_iff Y p k r ny]
  have neg : ¬ (k=4 ∧ covering p k x=true) := by
    rw [cover_iff X p k r nx]
    omega
  change feasible p k x y = true
  unfold Int.ModEq at h
  rw [Int.zero_emod] at h
  simp only [feasible, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.and_eq_false_iff]
  exact ⟨⟨h,cc⟩,by by_cases he : k=4 <;> simp_all⟩


private def row3_0 : List Pair :=
  [(0,0)]
private def row3_1 : List Pair :=
  [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),
   (2,2)]
private def row3_2 : List Pair :=
  [(0,0),(0,3),(0,6),(3,0),(3,3),(3,6),(6,0),(6,3),
   (6,6),(0,1),(0,7),(3,1),(3,7),(6,1),(6,7),(0,2),
   (0,8),(3,2),(3,8),(6,2),(6,8),(1,0),(1,3),(1,6),
   (7,0),(7,3),(7,6),(1,1),(1,7),(7,1),(7,7),(1,2),
   (1,8),(7,2),(7,8),(2,0),(2,3),(2,6),(8,0),(8,3),
   (8,6),(2,1),(2,7),(8,1),(8,7),(2,2),(2,8),(8,2),
   (8,8)]
private def row3_3 : List Pair :=
  [(0,0),(9,9),(18,18),(0,3),(9,12),(18,21),(0,24),(9,6),
   (3,0),(3,3),(12,12),(21,21),(3,24),(12,6),(21,15),(24,0),
   (6,12),(15,21),(24,3),(6,6),(15,15),(24,24),(0,1),(0,25),
   (3,1),(3,25),(24,1),(24,25),(0,2),(0,26),(3,2),(3,26),
   (24,2),(24,26),(1,0),(1,3),(1,24),(25,0),(25,3),(25,24),
   (1,1),(10,10),(19,19),(1,25),(19,7),(7,19),(16,10),(25,1),
   (7,7),(16,16),(25,25),(1,2),(10,20),(19,11),(1,26),(10,8),
   (19,17),(25,2),(7,17),(16,8),(25,26),(2,0),(2,3),(2,24),
   (26,0),(26,3),(26,24),(2,1),(11,19),(20,10),(2,25),(8,10),
   (17,19),(26,1),(8,16),(17,7),(26,25),(2,2),(11,11),(20,20),
   (2,26),(11,17),(20,8),(8,20),(26,2),(8,8),(17,17),(26,26)]
private def row3_4 : List Pair :=
  [(27,27),(54,54),(27,30),(54,57),(18,48),(63,33),(30,30),(57,57),
   (66,12),(21,75),(48,21),(75,48),(57,51),(24,30),(6,33),(33,60),
   (60,6),(15,69),(24,24),(51,51),(28,28),(55,55),(28,52),(55,25),
   (7,73),(61,19),(16,64),(43,37),(70,10),(25,55),(52,28),(25,25),
   (52,52),(28,56),(55,29),(28,26),(55,53),(25,53),(52,26),(29,55),
   (56,28),(26,28),(53,55),(26,52),(53,25),(29,29),(56,56),(29,53),
   (56,26),(11,71),(38,44),(65,17),(20,62),(74,8),(26,56),(53,29),
   (26,26),(53,53)]
private def row3_5 : List Pair :=
  [(30,111),(111,192),(192,30),(57,219),(138,57),(219,138),(147,93),(21,75),
   (102,156),(183,237),(48,183),(129,21),(210,102),(75,48),(156,129),(237,210),
   (6,33),(87,114),(168,195),(33,141),(114,222),(195,60),(60,6),(141,87),
   (222,168),(96,150),(24,105),(105,186),(186,24),(51,213),(132,51),(213,132),
   (7,235),(88,154),(169,73),(61,181),(142,100),(223,19),(25,217),(106,136),
   (187,55),(52,190),(133,109),(214,28),(25,215),(106,134),(187,53),(56,190),
   (137,109),(218,28),(29,215),(110,134),(191,53),(56,188),(137,107),(218,26),
   (20,224),(101,143),(182,62),(74,170),(155,89),(236,8)]
private def row3_6 : List Pair :=
  [(30,111),(273,354),(516,597),(111,435),(354,678),(597,192),(192,30),(435,273),
   (678,516),(57,219),(300,462),(543,705),(138,543),(381,57),(624,300),(219,138),
   (462,381),(705,624),(147,579),(582,150),(24,105),(267,348),(510,591),(105,429),
   (348,672),(591,186),(186,24),(429,267),(672,510),(51,213),(294,456),(537,699),
   (132,537),(375,51),(618,294),(213,132),(456,375),(699,618)]
private def row3_7 : List Pair :=
  [(30,111),(759,840),(1488,1569),(273,1083),(1002,1812),(1731,354),(516,2055),(1245,597),
   (1974,1326),(111,435),(840,1164),(1569,1893),(354,1407),(1083,2136),(1812,678),(597,192),
   (1326,921),(2055,1650),(192,759),(921,1488),(1650,30),(435,1731),(1164,273),(1893,1002),
   (678,516),(1407,1245),(2136,1974),(57,219),(786,948),(1515,1677),(300,1191),(1029,1920),
   (1758,462),(543,2163),(1272,705),(2001,1434),(138,543),(867,1272),(1596,2001),(381,1515),
   (1110,57),(1839,786),(624,300),(1353,1029),(2082,1758),(219,867),(948,1596),(1677,138),
   (462,1839),(1191,381),(1920,1110),(705,624),(1434,1353),(2163,2082),(24,105),(753,834),
   (1482,1563),(267,1077),(996,1806),(1725,348),(510,2049),(1239,591),(1968,1320),(105,429),
   (834,1158),(1563,1887),(348,1401),(1077,2130),(1806,672),(591,186),(1320,915),(2049,1644),
   (186,753),(915,1482),(1644,24),(429,1725),(1158,267),(1887,996),(672,510),(1401,1239),
   (2130,1968),(51,213),(780,942),(1509,1671),(294,1185),(1023,1914),(1752,456),(537,2157),
   (1266,699),(1995,1428),(132,537),(861,1266),(1590,1995),(375,1509),(1104,51),(1833,780),
   (618,294),(1347,1023),(2076,1752),(213,861),(942,1590),(1671,132),(456,1833),(1185,375),
   (1914,1104),(699,618),(1428,1347),(2157,2076)]
private def row3_8 : List Pair :=
  []
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
private lemma step3_0 : pass 3 0 row3_0 row3_1 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
private lemma step3_1 : pass 3 1 row3_1 row3_2 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
private lemma step3_2 : pass 3 2 row3_2 row3_3 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
private lemma step3_3 : pass 3 3 row3_3 row3_4 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
private lemma step3_4 : pass 3 4 row3_4 row3_5 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
private lemma step3_5 : pass 3 5 row3_5 row3_6 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
private lemma step3_6 : pass 3 6 row3_6 row3_7 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
private lemma step3_7 : pass 3 7 row3_7 row3_8 = true := by decide +kernel
private def row5_0 : List Pair :=
  [(0,0)]
private def row5_1 : List Pair :=
  [(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,2),
   (1,3),(1,4),(2,0),(2,1),(2,2),(2,3),(2,4),(3,0),
   (3,1),(3,2),(3,3),(3,4),(4,0),(4,1),(4,2),(4,3),
   (4,4)]
private def row5_2 : List Pair :=
  [(0,0),(5,20),(10,15),(15,10),(20,5),(0,1),(5,11),(15,6),
   (20,16),(0,2),(0,22),(0,3),(0,23),(0,24),(5,9),(10,19),
   (20,14),(1,0),(6,15),(11,5),(16,20),(1,1),(6,21),(21,6),
   (1,2),(1,22),(1,3),(1,23),(1,24),(6,19),(11,14),(16,9),
   (21,4),(2,0),(22,0),(2,1),(22,1),(2,2),(2,22),(22,2),
   (22,22),(2,3),(2,23),(7,8),(7,18),(17,8),(17,18),(22,3),
   (22,23),(2,24),(22,24),(3,0),(23,0),(3,1),(23,1),(3,2),
   (3,22),(8,7),(8,17),(18,7),(18,17),(23,2),(23,22),(3,3),
   (3,23),(23,3),(23,23),(3,24),(23,24),(9,5),(14,20),(19,10),
   (24,0),(4,21),(9,16),(14,11),(19,6),(24,1),(24,2),(24,22),
   (24,3),(24,23),(4,19),(19,4),(24,24)]
private def row5_3 : List Pair :=
  [(0,0),(25,100),(50,75),(75,50),(100,25),(0,1),(25,51),(50,101),
   (75,26),(100,76),(5,11),(0,2),(0,122),(0,3),(0,123),(0,124),
   (25,49),(50,99),(75,24),(100,74),(120,114),(1,0),(26,75),(51,25),
   (76,100),(101,50),(1,1),(26,101),(51,76),(76,51),(101,26),(1,2),
   (1,122),(1,3),(1,123),(1,124),(26,99),(51,74),(76,49),(101,24),
   (2,0),(122,0),(2,1),(122,1),(2,2),(2,122),(122,2),(22,97),
   (47,72),(72,47),(97,22),(122,122),(2,3),(27,28),(52,53),(77,78),
   (102,103),(2,123),(27,98),(52,73),(77,48),(102,23),(47,78),(72,53),
   (122,3),(22,23),(97,98),(122,123),(2,124),(122,124),(3,0),(123,0),
   (3,1),(123,1),(3,2),(28,27),(103,102),(3,122),(53,72),(78,47),
   (23,102),(48,77),(73,52),(98,27),(123,2),(23,22),(48,47),(73,72),
   (98,97),(123,122),(3,3),(28,103),(53,78),(78,53),(103,28),(3,123),
   (123,3),(123,123),(3,124),(123,124),(24,75),(49,25),(74,100),(99,50),
   (124,0),(24,101),(49,76),(74,51),(99,26),(124,1),(124,2),(124,122),
   (124,3),(124,123),(24,99),(49,74),(74,49),(99,24),(124,124)]
private def row5_4 : List Pair :=
  [(125,500),(250,375),(375,250),(500,125),(250,501),(375,126),(250,499),(375,124),
   (251,125),(376,500),(126,501),(501,126),(126,499),(251,374),(376,249),(501,124),
   (122,497),(247,372),(372,247),(497,122),(127,128),(252,253),(377,378),(502,503),
   (127,498),(252,373),(377,248),(502,123),(122,503),(247,378),(372,253),(497,128),
   (22,23),(147,148),(272,273),(397,398),(522,523),(97,98),(222,223),(347,348),
   (472,473),(597,598),(122,123),(247,248),(372,373),(497,498),(128,127),(253,252),
   (378,377),(503,502),(28,27),(153,152),(278,277),(403,402),(528,527),(103,102),
   (228,227),(353,352),(478,477),(603,602),(128,497),(253,372),(378,247),(503,122),
   (123,502),(248,377),(373,252),(498,127),(123,122),(248,247),(373,372),(498,497),
   (128,503),(253,378),(378,253),(503,128),(249,125),(374,500),(124,501),(249,376),
   (374,251),(499,126),(124,499),(499,124)]
private def row5_5 : List Pair :=
  [(122,497),(747,2997),(1372,2372),(1997,1747),(2622,1122),(247,997),(872,372),(1497,2872),
   (2122,2247),(2747,1622),(372,1497),(997,872),(1622,247),(2247,2747),(2872,2122),(497,1997),
   (1122,1372),(1747,747),(2372,122),(2997,2622),(122,123),(747,748),(1372,1373),(1997,1998),
   (2622,2623),(247,248),(872,873),(1497,1498),(2122,2123),(2747,2748),(372,373),(997,998),
   (1622,1623),(2247,2248),(2872,2873),(497,498),(1122,1123),(1747,1748),(2372,2373),(2997,2998),
   (128,127),(753,752),(1378,1377),(2003,2002),(2628,2627),(253,252),(878,877),(1503,1502),
   (2128,2127),(2753,2752),(378,377),(1003,1002),(1628,1627),(2253,2252),(2878,2877),(503,502),
   (1128,1127),(1753,1752),(2378,2377),(3003,3002),(128,503),(753,3003),(1378,2378),(2003,1753),
   (2628,1128),(253,1003),(878,378),(1503,2878),(2128,2253),(2753,1628),(378,1503),(1003,878),
   (1628,253),(2253,2753),(2878,2128),(503,2003),(1128,1378),(1753,753),(2378,128),(3003,2628)]
private def row5_6 : List Pair :=
  []
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
private lemma step5_0 : pass 5 0 row5_0 row5_1 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
private lemma step5_1 : pass 5 1 row5_1 row5_2 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
private lemma step5_2 : pass 5 2 row5_2 row5_3 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
private lemma step5_3 : pass 5 3 row5_3 row5_4 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
private lemma step5_4 : pass 5 4 row5_4 row5_5 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
private lemma step5_5 : pass 5 5 row5_5 row5_6 = true := by decide +kernel


private lemma digit_step (p k X : ℕ) (hp : 0 < p) :
    ∃ i ∈ List.range p, X % p^(k+1) = X % p^k + p^k*i := by
  refine ⟨(X / p^k) % p, List.mem_range.mpr (Nat.mod_lt _ hp), ?_⟩
  rw [pow_succ, ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_mod X (p^k) p]
  exact (Nat.mod_add_div _ _).symm

private def Found (p X Y : ℕ) : Prop :=
  ∃ k : ℕ, solved p k (X%p^k) (Y%p^k) = true

private lemma advance {p r X Y : ℕ} (hp : 0<p) (hr : r<4)
    (eq : F Y = 4*F X) (nx : Near p X r) (ny : Near p Y r)
    {k : ℕ} {l t : List Pair} (step : pass p k l t = true)
    (hin : Found p X Y ∨ (X%p^k,Y%p^k) ∈ l) :
    Found p X Y ∨ (X%p^(k+1),Y%p^(k+1)) ∈ t := by
  rcases hin with h|h
  · exact Or.inl h
  obtain ⟨i,hi,xi⟩ := digit_step p k X hp
  obtain ⟨j,hj,yj⟩ := digit_step p k Y hp
  simp only [pass, List.all_eq_true] at step
  have a := step _ h i hi j hj
  simp only [nextOK, ← xi, ← yj, low_feasible (Nat.succ_pos k) hr eq nx ny,
    Bool.not_true, Bool.false_or, Bool.or_eq_true, List.contains_iff_mem] at a
  exact a.elim Or.inr (fun z => Or.inl ⟨k+1,z⟩)


private lemma find3 {r X Y : ℕ} (hr : r<4)
    (eq : F Y = 4*F X) (nx : Near 3 X r) (ny : Near 3 Y r) :
    Found 3 X Y := by
  have go := @advance 3 r X Y (by decide) hr eq nx ny
  have h0 : Found 3 X Y ∨ (X%3^0,Y%3^0) ∈ row3_0 := by
    right
    simp [row3_0, Nat.mod_one]
  have h1 := go step3_0 h0
  have h2 := go step3_1 h1
  have h3 := go step3_2 h2
  have h4 := go step3_3 h3
  have h5 := go step3_4 h4
  have h6 := go step3_5 h5
  have h7 := go step3_6 h6
  have h8 := go step3_7 h7
  simpa only [row3_8, List.not_mem_nil, or_false] using h8

private lemma find5 {r X Y : ℕ} (hr : r<4)
    (eq : F Y = 4*F X) (nx : Near 5 X r) (ny : Near 5 Y r) :
    Found 5 X Y := by
  have go := @advance 5 r X Y (by decide) hr eq nx ny
  have h0 : Found 5 X Y ∨ (X%5^0,Y%5^0) ∈ row5_0 := by
    right
    simp [row5_0, Nat.mod_one]
  have h1 := go step5_0 h0
  have h2 := go step5_1 h1
  have h3 := go step5_2 h2
  have h4 := go step5_3 h3
  have h5 := go step5_4 h4
  have h6 := go step5_5 h5
  simpa only [row5_6, List.not_mem_nil, or_false] using h6


def matchDer (p : ℕ) (a b : ℤ) : Prop :=
  if p=3 then ((9:ℤ)∣der a ↔ (9:ℤ)∣der b) else ((5:ℤ)∣der a ↔ (5:ℤ)∣der b)

def highOK (p : ℕ) : Prop :=
  ∀ i ∈ List.range 7, ∀ j ∈ List.range 7,
    let a := (i:ℤ)-3
    let b := (j:ℤ)-3
    matchDer p a b →
    ∀ s ∈ List.range 2, ∀ u ∈ List.range p, u ≠ 0 →
      let d := fun n => highDigit p a b s u (axis n)
      (holes d).length ≤ 1 ∧ checks p ((a%(p:ℤ)^2).toNat) ((b%(p:ℤ)^2).toNat) d = true

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8000 in
lemma all_high_three : highOK 3 := by
  unfold highOK matchDer
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8000 in
lemma all_high_five : highOK 5 := by
  unfold highOK matchDer
  decide +kernel


def actual (p X Y i : ℕ) := atom p (expr X Y (axis i))

private def Good (p X Y : ℕ) : Prop :=
  ∃ (d : ℕ → ℕ) (z : ℕ), (∀ i<48, actual p X Y i = fill d z i) ∧ checkBits p X Y d z = true

private lemma finish {p X Y x y : ℕ} (hp : p=3 ∨ p=5)
    (hx : X%p^2 = x%p^2) (hy : Y%p^2 = y%p^2)
    (d : ℕ → ℕ) (hc : checks p x y d = true)
    (hz : ∃ z ∈ (if (holes d).isEmpty then [0] else [0,1,2,3]),
      ∀ i<48, actual p X Y i = fill d z i) : Good p X Y := by
  obtain ⟨z,hz,he⟩ := hz
  have ch := List.all_eq_true.mp hc z hz
  refine ⟨d,z,he,?_⟩
  rcases hp with rfl|rfl
  · change X%9=x%9 at hx
    change Y%9=y%9 at hy
    simpa only [checkBits, bits, if_true, hx, hy] using ch
  · change X%25=x%25 at hx
    change Y%25=y%25 at hy
    simpa only [checkBits, bits, if_neg (by decide : (5:ℕ)≠3), hx, hy] using ch

private lemma low_result {p X Y : ℕ} (hp : p=3 ∨ p=5) (found : Found p X Y)
    (eq : F Y=4*F X) (gap : X+7≤Y) (le : Y+4≤2*X) : Good p X Y := by
  obtain ⟨k,hk⟩ := found
  simp only [solved, Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨k2,ha⟩,ch⟩ := hk
  let d := lowDigit p k (X%p^k) (Y%p^k)
  have same (i : ℕ) (_ : i<48) (h : d i≠4) : actual p X Y i = d i := by
    have e : expr X Y (axis i) ≡ expr (X%p^k:ℕ) (Y%p^k:ℕ) (axis i) [ZMOD (p:ℤ)^k] := by
      unfold expr
      exact (((centerMod X p k).mul_left _).add ((centerMod Y p k).mul_left _)).add_right _
    exact (cap_sound hp e h).2
  have ab (i : ℕ) (_ : i<48) : actual p X Y i < 4 := atom_bound _ _
  have md (Z : ℕ) : Z%p^2=(Z%p^k)%p^2 :=
    (Nat.mod_mod_of_dvd Z (pow_dvd_pow _ k2)).symm
  apply finish hp (md X) (md Y) d ch
  change allowed p k (X%p^k) (Y%p^k) d = true at ha
  simp only [allowed, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ha
  rcases ha with h|⟨⟨rfl,k4⟩,h⟩
  · exact fill_one d _ same ab h
  have sm (Z : ℕ) : (5*(Z%3^k))%81=(5*Z)%81 := by
    have hh : Z%3^k ≡ Z [MOD 81] :=
      Nat.mod_mod_of_dvd Z (show 81 ∣ 3^k from pow_dvd_pow 3 k4)
    exact hh.mul_left 5
  rw [sm X,sm Y] at h
  rcases h with ⟨⟨hh,hx⟩,hy⟩|⟨⟨hh,hx⟩,hy⟩
  · apply fill_two d _ same ab 18 43 (by decide) (by decide) hh
    have ex : 5*(X:ℤ) ≡ -8*(1:ℤ) [ZMOD (3:ℤ)^4] := by unfold Int.ModEq; norm_num; omega
    have ey : 5*(Y:ℤ) ≡ 13*(1:ℤ) [ZMOD (3:ℤ)^4] := by unfold Int.ModEq; norm_num; omega
    have em := small_link X Y 1 (Or.inl rfl) eq ex ey (by omega) (by omega)
    unfold actual
    rw [show axis 18=(1,1,-1) by decide +kernel, show axis 43=(4,-1,9) by decide +kernel]
    simpa [expr, sub_eq_add_neg] using em
  · apply fill_two d _ same ab 19 44 (by decide) (by decide) hh
    have ex : 5*(X:ℤ) ≡ -8*(-1:ℤ) [ZMOD (3:ℤ)^4] := by unfold Int.ModEq; norm_num; omega
    have ey : 5*(Y:ℤ) ≡ 13*(-1:ℤ) [ZMOD (3:ℤ)^4] := by unfold Int.ModEq; norm_num; omega
    have em := small_link X Y (-1) (Or.inr rfl) eq ex ey (by omega) (by omega)
    unfold actual
    rw [show axis 19=(1,1,1) by decide +kernel, show axis 44=(4,-1,-9) by decide +kernel]
    simpa [expr, sub_eq_add_neg] using em

private lemma roots (i : ℕ) (hi : i≤6) : F ((i:ℤ)-3) = 0 := by
  interval_cases i <;> decide

private lemma high_mod {p r X : ℕ} {a U : ℤ} (hr : 4≤r) (hx : (X:ℤ)=a+(p:ℤ)^r*U) :
    X%p^2 = (a%(p:ℤ)^2).toNat % p^2 := by
  have e : (X:ℤ) ≡ a [ZMOD (p:ℤ)^2] := by
    apply Int.ModEq.symm
    apply Int.modEq_iff_dvd.mpr
    rw [hx, add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : 2≤r)) _
  unfold Int.ModEq at e
  rw [← e, ← Nat.cast_pow, ← Int.natCast_emod, Int.toNat_natCast, Nat.mod_mod]

private lemma high_result {p r X Y i j : ℕ} {U V : ℤ} (hp : p=3 ∨ p=5)
    (hr : 4≤r) (hi : i≤6) (hj : j≤6)
    (hu : ¬(p:ℤ)∣U) (hv : ¬(p:ℤ)∣V)
    (hx : (X:ℤ)=((i:ℤ)-3)+(p:ℤ)^r*U) (hy : (Y:ℤ)=((j:ℤ)-3)+(p:ℤ)^r*V)
    (eq : F Y=4*F X) (pos : ∀ n<48, expr X Y (axis n)≠0) : Good p X Y := by
  have test : highOK p := by rcases hp with rfl | rfl; exact all_high_three; exact all_high_five
  have pp : 0 < (p:ℤ) := by omega
  have e0 := Int.emod_nonneg U pp.ne'
  have e1 := Int.emod_lt_of_pos U pp
  have e2 : U%(p:ℤ) ≠ 0 := fun h => hu (Int.dvd_of_emod_eq_zero h)
  have ma := roots i hi
  have mb := roots j hj
  have hm := der_match hp hr hx hy hu hv eq ma mb
  have ht := test i (List.mem_range.mpr (by omega)) j (List.mem_range.mpr (by omega)) hm
    (r%2) (List.mem_range.mpr (by omega)) (U%p).toNat (List.mem_range.mpr (by omega)) (by omega)
  let d := fun n => highDigit p ((i:ℤ)-3) ((j:ℤ)-3) (r%2) (U%p).toNat (axis n)
  apply finish hp (high_mod hr hx) (high_mod hr hy) d ht.2
  apply fill_one d _ _ (fun n _ => atom_bound _ _) ht.1
  intro n hn h
  exact high_sound hp hr hx hy hu hv eq ma mb _ (pos n hn) h


def data : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(maskA,0,a3,a5,0), (maskB,1,b3,b5,0)]

lemma extract {p X Y : ℕ} (hp : p = 3 ∨ p = 5) (I : ℕ → ℕ) (U : ℕ → ℤ)
    (hu : ∀ i < 48, ¬ (p:ℤ) ∣ U i) (d : ℕ → ℕ) (z : ℕ)
    (h : ∀ i < 48, tag p (I i) (U i) = fill d z i) (hc : checkBits p X Y d z = true) :
    ∀ t ∈ data, ∃ z : ℤ, z.gcd p=1 ∧
    (∏ i ∈ range 48, ∏ j ∈ range (i+1), if t.1.testBit (i*(i+1)/2+j) then
      (-1)^(I i*I j)*U i^(I j)*U j^(I i) else (1:ℤ))%p=
      (z^2 * 2^(if p=3 then t.2.2.1/2^((X%9*12+Y%9)%27)%2 else if p=5 then
        t.2.2.2.1/2^((X%25*50+Y%25)%140)%2 else 0))%p := by
  let ev := word fun i => fill d z i / 2 == 1
  let un := word fun i => fill d z i % 2 == 1
  have hv (i : ℕ) (hi : i < 48) : ev.testBit i = (I i % 2 == 1) := by
    unfold ev
    rw [word_bit _ i hi]
    rw [← h i hi, tag]
    rcases Nat.mod_two_eq_zero_or_one (I i) with q | q <;>
      rw [q] <;> cases nonsq p (U i) <;> rfl
  have hn (i : ℕ) (hi : i < 48) : un.testBit i = nonsq p (U i) := by
    unfold un
    rw [word_bit _ i hi]
    rw [← h i hi, tag]
    rcases Nat.mod_two_eq_zero_or_one (I i) with q | q <;>
      rw [q] <;> cases nonsq p (U i) <;> rfl
  have hm : signBit p maskA ev un = bits p X Y a3 a5 ∧
      signBit p maskB ev un = bits p X Y b3 b5 := by
    simpa only [checkBits, Bool.and_eq_true, beq_iff_eq, ev, un] using hc
  intro t ht
  refine signSound hp I U t.1 ev un _ hu hv hn ?_
  have eq : signBit p t.1 ev un = bits p X Y t.2.2.1 t.2.2.2.1 := by
    simp only [data, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact hm.1
    · exact hm.2
  rw [eq, bits]
  rcases hp with rfl | rfl <;> rfl

open Finset

-- A positive prime exponent of the lcm is attained by a member.
private lemma attained {p : ℕ} (s : Finset ℕ) (hn : ∀ i ∈ s, i ≠ 0)
    (hp : 0 < (s.lcm id).factorization p) :
    ∃ i ∈ s, i.factorization p = (s.lcm id).factorization p := by
  induction s using Finset.induction_on with
  | empty => simp at hp
  | @insert x s _ ih =>
    have hx : x ≠ 0 := hn x (Finset.mem_insert_self _ _)
    have hs : ∀ j ∈ s, j ≠ 0 := fun j hj => hn j (Finset.mem_insert_of_mem hj)
    have ht : s.lcm id ≠ 0 := Finset.lcm_ne_zero_iff.mpr hs
    have he : ((insert x s).lcm id).factorization p =
        max (x.factorization p) ((s.lcm id).factorization p) := by
      rw [Finset.lcm_insert]
      change (Nat.lcm x (s.lcm id)).factorization p = _
      rw [Nat.factorization_lcm hx ht]
      rfl
    rw [he] at hp ⊢
    rcases le_total ((s.lcm id).factorization p) (x.factorization p) with h|h
    · exact ⟨x, Finset.mem_insert_self _ _, (max_eq_left h).symm⟩
    · rw [max_eq_right h] at hp ⊢
      obtain ⟨i, hi, hv⟩ := ih hs hp
      exact ⟨i, Finset.mem_insert_of_mem hi, hv⟩

private lemma nearOne (n p : ℕ) (hp : p.Prime) (hb : p ≤ 7) :
    0 < (lcmInterval n 7).factorization p ∧
    ∃ (a : ℕ) (u : ℤ), a ≤ 6 ∧ ¬ (p:ℤ) ∣ u ∧
      ((n+4:ℕ):ℤ) = ((a:ℤ)-3)+(p:ℤ)^((lcmInterval n 7).factorization p)*u := by
  let s := Finset.Ioc n (n+7)
  have hn : ∀ i ∈ s, i ≠ 0 := fun i hi =>
    (Nat.zero_le n |>.trans_lt (Finset.mem_Ioc.mp hi).1).ne'
  have hpos : 0 < (s.lcm id).factorization p := by
    apply hp.factorization_pos_of_dvd (Finset.lcm_ne_zero_iff.mpr hn)
    have hm : p*(n/p)+p ∈ s := by
      have := Nat.mod_add_div n p
      have := Nat.mod_lt n hp.pos
      apply Finset.mem_Ioc.mpr
      omega
    have hd : p ∣ p*(n/p)+p := Nat.dvd_add (Nat.dvd_mul_right _ _) (dvd_refl p)
    exact hd.trans (Finset.dvd_lcm hm)
  obtain ⟨i, hi, hv⟩ := attained s hn hpos
  have hpci := Nat.not_dvd_ordCompl hp (hn i hi)
  have he : p^((s.lcm id).factorization p)*(ordCompl[p] i) = i := by
    rw [← hv]
    exact Nat.ordProj_mul_ordCompl_eq_self i p
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hi
  refine ⟨hpos, n+7-i, ((ordCompl[p] i):ℤ), by omega, ?_, ?_⟩
  · exact fun h => hpci (Int.natCast_dvd_natCast.mp h)
  · have hc : (p:ℤ)^((s.lcm id).factorization p)*((ordCompl[p] i):ℤ) = i := by
      exact_mod_cast he
    change ((n+4:ℕ):ℤ) = _ + (p:ℤ)^((s.lcm id).factorization p)*((ordCompl[p] i):ℤ)
    rw [hc]
    omega

private lemma nearMax (n p : ℕ) (hp : p.Prime) (c : ℕ) (hc : c ≤ 6) :
    ¬ (p:ℤ)^((lcmInterval n 7).factorization p+1) ∣ ((n+4:ℕ):ℤ)-((c:ℤ)-3) := by
  have ht : n+7-c ∈ Finset.Ioc n (n+7) := Finset.mem_Ioc.mpr (by omega)
  have hn : lcmInterval n 7 ≠ 0 := by
    unfold lcmInterval
    apply Finset.lcm_ne_zero_iff.mpr
    intro i hi
    exact (Nat.zero_le n |>.trans_lt (Finset.mem_Ioc.mp hi).1).ne'
  have hd : n+7-c ∣ lcmInterval n 7 := Finset.dvd_lcm ht
  rw [show ((n+4:ℕ):ℤ)-((c:ℤ)-3) = ((n+7-c:ℕ):ℤ) by omega,
    ← Int.natCast_pow, Int.natCast_dvd_natCast]
  intro h
  exact Nat.not_succ_le_self _ ((hp.pow_dvd_iff_le_factorization hn).mp (h.trans hd))

lemma nearest {n m p : ℕ} (hp : p=3 ∨ p=5)
    (eq : (lcmInterval n 7).factorization p = (lcmInterval m 7).factorization p) :
    ∃ (r a b : ℕ) (u v : ℤ), 0<r ∧ a≤6 ∧ b≤6 ∧ ¬(p:ℤ)∣u ∧ ¬(p:ℤ)∣v ∧
      ((n+4:ℕ):ℤ)=((a:ℤ)-3)+(p:ℤ)^r*u ∧
      ((m+4:ℕ):ℤ)=((b:ℤ)-3)+(p:ℤ)^r*v ∧
      (∀ c : ℕ, c ≤ 6 → ¬ (p:ℤ)^(r+1) ∣ ((n+4:ℕ):ℤ)-((c:ℤ)-3)) ∧
      (∀ c : ℕ, c ≤ 6 → ¬ (p:ℤ)^(r+1) ∣ ((m+4:ℕ):ℤ)-((c:ℤ)-3)) := by
  have pp : p.Prime := by rcases hp with rfl|rfl <;> decide
  have hb : p ≤ 7 := by omega
  obtain ⟨hr,a,u,ha,hu,hx⟩ := nearOne n p pp hb
  obtain ⟨_,b,v,hb,hv,hy⟩ := nearOne m p pp hb
  rw [← eq] at hy
  refine ⟨_,a,b,u,v,hr,ha,hb,hu,hv,hx,hy,nearMax n p pp,?_⟩
  rw [eq]
  exact nearMax m p pp

private def vals (X Y : ℕ) : List ℕ := [2,3,5,7,X,Y,X-1,X+1,Y-1,Y+1,Y-X,X+Y,
    X-2,X+2,Y-2,Y+2,Y-X-1,Y-X+1,X+Y-1,X+Y+1,X-3,X+3,Y-3,Y-X-2,
    Y-X+2,X+Y-2,X+Y+2,2*X+Y,4*X-Y,2*X+Y-1,2*X+Y+1,2*Y-X-1,2*Y-X+1,2*X-Y+1,2*X-Y-1,X+Y-3,
    X+Y+3,Y-X-3,2*X+Y-3,2*X+Y+3,2*Y-X-3,2*Y-X+3,2*X-Y+3,4*X-Y+9,4*X-Y-9,2*Y-X,2*X-Y+2,2*X-Y-2]

private lemma getMapped {K : Type} (g : ℕ → K) (l : List ℕ) (i : ℕ) :
    (l.map g).getD i (g 1) = g (l.getD i 1) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
private lemma line_value {X Y : ℕ} (gap : X + 7 ≤ Y) (le : Y + 4 ≤ 2*X) (i : ℕ) :
    ((vals X Y).getD i 1 : ℤ) = expr X Y (axis i) := by
  let g := fun l : ℤ × ℤ × ℤ => l.1*X + l.2.1*Y + l.2.2
  have ht : (vals X Y).map (fun a : ℕ => (a : ℤ)) = forms.map g := by
    simp (disch := omega) only [vals, forms, g, List.map_cons, List.map_nil,
      Nat.cast_add, Nat.cast_sub, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    simp only [List.cons.injEq]
    repeat' first | constructor | ring
  change ((vals X Y).getD i 1 : ℤ) = g (forms.getD i (0,0,1))
  rw [← getMapped (fun a : ℕ => (a : ℤ)) (vals X Y) i, ht]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases forms[i]? <;> simp [g]

private lemma positive_vals {X Y : ℕ} (gap : X + 7 ≤ Y) (le : Y + 4 ≤ 2*X) (i : ℕ) :
    0 < (vals X Y).getD i 1 := by
  have h : ∀ x ∈ vals X Y, 0 < x := by
    simp only [vals, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    repeat' first | apply And.intro | omega
  rw [List.getD_eq_getElem?_getD]
  by_cases b : i < (vals X Y).length
  · rw [List.getElem?_eq_getElem b]
    exact h _ (List.getElem_mem _)
  · rw [List.getElem?_eq_none (by omega)]
    exact Nat.one_pos

private lemma convert_form {X Y p : ℕ} (hp : p=3 ∨ p=5)
    (gap : X+7 ≤ Y) (le : Y+4 ≤ 2*X) (i : ℕ) :
    ∃ k a : ℕ, (vals X Y).getD i 1 = p^k*a ∧ ¬p∣a ∧
      actual p X Y i = tag p k a := by
  let l := (vals X Y).getD i 1
  have pos : 0 < (l:ℤ) := by exact_mod_cast positive_vals gap le i
  obtain ⟨k,a,e,u,h⟩ := decomp hp pos.ne'
  have na : 0 ≤ a := by
    by_contra! ha
    have neg := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (Int.natCast_nonneg p) k) ha.le
    exact pos.not_ge (e.trans_le neg)
  have he := Int.toNat_of_nonneg na
  refine ⟨k,a.toNat,?_,?_,?_⟩
  · have aux : (l:ℤ)=(p:ℤ)^k*(a.toNat:ℤ) := by rw [he];exact e
    exact_mod_cast aux
  · intro dv
    apply u
    rw [← he]
    exact_mod_cast dv
  · unfold actual
    rw [← line_value gap le,he]
    exact h

private lemma intCurve {X Y : ℕ} (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9))) :
    F Y = 4*F X := by
  have u : 9 ≤ X^2 := by nlinarith [show 11≤X by omega]
  have v : 9 ≤ Y^2 := by nlinarith [show 11≤Y by omega]
  have hh := congrArg (fun t : ℕ => (t:ℤ)) eq
  simp (disch := omega) only [Nat.cast_mul, Nat.cast_sub, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at hh
  exact hh

end OMA.Small

open OMA.Small

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1_H2_R1_H2_R1.H4 := by
  intro n m gap eq p prime ne two hval X Y L _hit
  have hp : p=3 ∨ p=5 := by
    have h2 := prime.two_le
    have h4 : p≠4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ prime)
    omega
  have gg : X+7≤Y := by unfold X Y; omega
  have lim := OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1_H2_R1_H2_R1.limit (n:=n) (m:=m) eq
  have le : Y+4≤2*X := by unfold X Y; omega
  have curve := intCurve gg le eq
  have pos (i : ℕ) (_ : i<48) : expr X Y (axis i) ≠ 0 := by
    rw [← line_value gg le]
    exact_mod_cast (positive_vals gg le i).ne'
  obtain ⟨r,a,b,U,V,hr,ha,hb,hu,hv,hx,hy,up,vp⟩ := nearest hp hval
  have g : Good p X Y := by
    by_cases big : 4≤r
    · exact high_result hp big ha hb hu hv hx hy curve pos
    · have nx : Near p X r :=
        ⟨⟨a,ha,U,by change ((n+4:ℕ):ℤ)-_ = _; rw [hx,add_sub_cancel_left]⟩,up⟩
      have ny : Near p Y r :=
        ⟨⟨b,hb,V,by change ((m+4:ℕ):ℤ)-_ = _; rw [hy,add_sub_cancel_left]⟩,vp⟩
      apply low_result hp _ curve gg le
      rcases hp with rfl|rfl
      · exact find3 (by omega) curve nx ny
      · exact find5 (by omega) curve nx ny
  obtain ⟨d,z,he,hc⟩ := g
  choose I A h using convert_form hp gg le
  let B := fun i => (A i : ℤ)
  have unit (i : ℕ) (_ : i<48) : ¬ (p:ℤ) ∣ B i := by
    unfold B
    exact_mod_cast (h i).2.1
  have fillEq (i : ℕ) (hi : i<48) : tag p (I i) (B i) = fill d z i :=
    (h i).2.2.symm.trans (he i hi)
  refine ⟨1,I,B,1,by decide,fun _ => rfl, by simp,?_,?_⟩
  · intro i _
    refine ⟨A i,?_,(h i).2.1,?_⟩
    · rw [one_mul]
      exact (h i).1
    · simp [B]
  · exact extract hp I B unit d z fillEq hc

