import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1_H2_R1_H2_R1

/-!
# Local signs for the seven-term curve at the exceptional odd primes

We prove the assertion for every prime above five. The key distinction
is whether the point reduces to a rational center. Away from the centers,
active forms may meet, but we only have to separate neighbors in the
two prescribed masks. Their products are certified as squares modulo
the residual factors of the line sections. Seven small characteristics
are checked separately.

At a rational center we first use integral Taylor jets of degree three.
We test exceptional factors of the actual leading coefficients for that
center. The fallback is a finite tree of compatible residue lifts, stopped
by an exact local calculation whenever the point is sufficiently close to
a rational center. In particular no global bound on the valuations is used.

For the packing of the columns we adapt the XOR fold of @KoukiHama in
PR #420107. The section, jet and mask identities reuse our local proofs
for the other branches of reductions #420205 and #420313.
-/

namespace OMA.Exc

open Finset

def sqPower (p a : ℕ) (i : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % p)
    (fun _ f n => let r := f (n / 2)
                  (r^2 * (if n % 2 = 1 then a else 1)) % p) i

def nonsq (p : ℕ) (z : ℤ) : Bool :=
  let a := (z % p).toNat
  a != 0 && sqPower p a ((p / 2).log2 + 1) (p / 2) != 1

-- The XOR fold is adapted from @KoukiHama's dyadic proof, PR #420107.
-- Here a machine word packs the 48 columns of one profile.
def colRow (p t ev un i : ℕ) : ℕ :=
  ((t >>> (i*(i+1)/2)) % 2^(i+1)) &&&
    ((if ev.testBit i then (if p % 4 = 3 then ev ^^^ un else un) else 0) ^^^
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

lemma colParity_step (n x : ℕ) :
    colParity (n+1) x = (colParity n x ^^ x.testBit n) := rfl

lemma colParity_zero (n : ℕ) : colParity n 0 = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [colParity_step, ih]

lemma colParity_xor (n x y : ℕ) :
    colParity n (x ^^^ y) = (colParity n x ^^ colParity n y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [colParity_step, ih, Nat.testBit_xor, colParity_step, colParity_step]
    cases colParity n x <;> cases colParity n y <;>
      cases x.testBit n <;> cases y.testBit n <;> rfl

lemma colParity_clip (p t ev un i m : ℕ) (h : i+1 ≤ m) :
    colParity m (colRow p t ev un i) = colParity (i+1) (colRow p t ev un i) := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    have e : (colRow p t ev un i).testBit m = false := by
      simp [colRow, Nat.not_lt_of_le h]
    rw [colParity_step, ih, e, Bool.xor_false]

lemma colRow_bit (p t ev un i j : ℕ) (h : j < i+1) :
    (colRow p t ev un i).testBit j =
      (t.testBit (i*(i+1)/2+j) &&
        (((decide (p % 4 = 3) && (ev.testBit i && ev.testBit j)) ^^
          (un.testBit i && ev.testBit j)) ^^ (un.testBit j && ev.testBit i))) := by
  by_cases h3 : p % 4 = 3 <;> cases he : ev.testBit i <;> cases hu : un.testBit i <;>
    simp [colRow, h, he, hu, h3, Bool.xor_comm]

lemma sqPower_val (p a i n : ℕ) [NeZero p] (hn : n < 2 ^ i) :
    sqPower p a i n = ((a : ZMod p)^n).val := by
  induction i generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    rw [this, pow_zero, ZMod.val_one_eq_one_mod]
    rfl
  | succ i ih =>
    have h : n / 2 < 2^i := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
      simpa only [pow_succ] using hn
    change (sqPower p a i (n / 2) ^ 2 *
      (if n % 2 = 1 then a else 1)) % p = _
    rw [ih _ h, ← ZMod.val_natCast]
    congr 1
    rw [pow_two, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_zmod_val, ← pow_add]
    rcases Nat.mod_two_eq_zero_or_one n with k | k
    · rw [k, if_neg (by decide : ¬ (0:ℕ)=1), Nat.cast_one, mul_one,
        show n / 2 + n / 2 = n by omega]
    · rw [k, if_pos rfl, ← pow_succ, show n / 2 + n / 2 + 1 = n by omega]

lemma nonsq_eq {p : ℕ} [Fact p.Prime] (hp : 5 < p) (z : ℤ) :
    nonsq p z = decide (legendreSym p z = -1) := by
  have hv : (z % p).toNat = (z : ZMod p).val := by
    rw [← ZMod.val_intCast, Int.toNat_natCast]
  simp only [nonsq, hv, sqPower_val p _ _ _ Nat.lt_log2_self, ZMod.natCast_zmod_val]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, ne_eq,
    ZMod.val_eq_zero, ZMod.val_eq_one (by omega : 1 < p), legendreSym.eq_neg_one_iff]
  by_cases h : (z : ZMod p) = 0
  · simp [h]
  · simp [h, ZMod.euler_criterion p h]

def SQ (p : ℕ) [Fact p.Prime] (a : ℤ) (b : Bool) : Prop :=
  legendreSym p a = if b then -1 else 1

lemma SQ.one {p : ℕ} [Fact p.Prime] : SQ p 1 false :=
  legendreSym.at_one p

lemma SQ.neg {p : ℕ} [Fact p.Prime] :
    SQ p (-1) (decide (p % 4 = 3)) := by
  unfold SQ
  have h : ((-1 : ℤ) : ZMod p) ≠ 0 := by simp
  by_cases e : p % 4 = 3
  · rw [if_pos (by simp [e]), legendreSym.eq_neg_one_iff]
    simpa only [Int.cast_neg, Int.cast_one, ZMod.exists_sq_eq_neg_one_iff, not_not] using e
  · rw [if_neg (by simp [e]), legendreSym.eq_one_iff p h]
    simpa only [Int.cast_neg, Int.cast_one, ZMod.exists_sq_eq_neg_one_iff] using e

lemma SQ.unit {p : ℕ} [Fact p.Prime] (hp : 5 < p)
    (u : ℤ) (hu : ¬ (p : ℤ) ∣ u) : SQ p u (nonsq p u) := by
  have h : (u : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp hu
  unfold SQ
  rw [nonsq_eq hp]
  rcases legendreSym.eq_one_or_neg_one p h with e | e <;> rw [e] <;> decide

lemma SQ.mul {p : ℕ} [Fact p.Prime]
    {x y : ℤ} {a b : Bool} (hx : SQ p x a) (hy : SQ p y b) :
    SQ p (x*y) (a ^^ b) := by
  unfold SQ at *
  rw [legendreSym.mul, hx, hy]
  cases a <;> cases b <;> decide

lemma SQ.pow {p : ℕ} [Fact p.Prime]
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
    exact SQ.mul ih h

lemma SQ.row {p : ℕ} [Fact p.Prime]
    (n x : ℕ) (f : ℕ → ℤ) (h : ∀ j < n, SQ p (f j) (x.testBit j)) :
    SQ p (∏ j ∈ range n, f j) (colParity n x) := by
  induction n with
  | zero =>
    rw [range_zero, prod_empty]
    exact SQ.one
  | succ n ih =>
    rw [prod_range_succ, colParity_step]
    exact SQ.mul (ih fun j hj => h j (Nat.lt_succ_of_lt hj)) (h n (Nat.lt_succ_self n))

lemma SQ.rows {p : ℕ} [Fact p.Prime]
    (n : ℕ) (g : ℕ → ℕ) (f : ℕ → ℤ) (h : ∀ i < n, SQ p (f i) (colParity 48 (g i))) :
    SQ p (∏ i ∈ range n, f i) (colParity 48 (colFold n g)) := by
  induction n with
  | zero =>
    rw [range_zero, prod_empty, show colFold 0 g = 0 by rfl, colParity_zero]
    exact SQ.one
  | succ n ih =>
    rw [prod_range_succ, show colFold (n+1) g = (colFold n g ^^^ g n) by rfl, colParity_xor]
    exact SQ.mul (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h n (Nat.lt_succ_self n))

lemma SQ.render {p : ℕ} [Fact p.Prime] {a : ℤ} {b : Bool} (hb : b.toNat = 0)
    (h : SQ p a b) : ∃ z : ℤ, z.gcd p = 1 ∧ a % p = z^2 % p := by
  have h1 : legendreSym p a = 1 := by
    rw [Bool.toNat_eq_zero] at hb
    rw [hb] at h
    exact h
  have nz : (a : ZMod p) ≠ 0 := fun e =>
    one_ne_zero (h1.symm.trans ((legendreSym.eq_zero_iff p a).mpr e))
  obtain ⟨r, hr⟩ := (isSquare_iff_exists_sq _).mp ((legendreSym.eq_one_iff p nz).mp h1)
  have rn : r ≠ 0 := by
    intro e
    apply nz
    rw [hr, e, sq, zero_mul]
  have hn : ¬ p ∣ r.val := by
    intro h
    exact rn ((ZMod.natCast_zmod_val r).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr h))
  have cop : Nat.Coprime p r.val := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hn
  refine ⟨(r.val : ℤ), ?_, ?_⟩
  · rw [Int.gcd_natCast_natCast]
    exact cop.symm.gcd_eq_one
  · apply (ZMod.intCast_eq_intCast_iff' _ _ p).mp
    rw [Int.cast_pow, Int.cast_natCast, ZMod.natCast_zmod_val, hr]

lemma oddProd (i j : ℕ) :
    (i*j%2 == 1) = ((i%2 == 1) && (j%2 == 1)) := by
  rw [Nat.mul_mod]
  have hi : i%2 = 0 ∨ i%2 = 1 := by omega
  have hj : j%2 = 0 ∨ j%2 = 1 := by omega
  rcases hi with hi | hi <;> rcases hj with hj | hj <;> rw [hi, hj] <;> rfl

lemma signSound {p : ℕ} [Fact p.Prime] (hp : 5 < p) (I : ℕ → ℕ) (U : ℕ → ℤ) (t ev un : ℕ)
    (hu : ∀ i < 48, ¬ (p:ℤ) ∣ U i) (hv : ∀ i < 48, ev.testBit i = (I i % 2 == 1))
    (hn : ∀ i < 48, un.testBit i = nonsq p (U i)) (hs : signBit p t ev un = 0) :
    ∃ z : ℤ, z.gcd p = 1 ∧
      (∏ i ∈ range 48, ∏ j ∈ range (i+1), if t.testBit (i*(i+1)/2+j) then
        (-1)^(I i*I j)*U i^(I j)*U j^(I i) else (1:ℤ)) % p = z^2 % p := by
  unfold signBit at hs
  apply SQ.render hs
  refine SQ.rows 48 _ _ fun i hi => ?_
  rw [colParity_clip p t ev un i 48 hi]
  refine SQ.row (i+1) _ _ fun j hj => ?_
  have hj' : j < 48 := by omega
  rw [colRow_bit p t ev un i j hj, hv i hi, hv j hj', hn i hi, hn j hj', ← oddProd]
  split
  next h =>
    rw [h, Bool.true_and]
    exact SQ.mul (SQ.mul (SQ.pow SQ.neg _)
      (SQ.pow (SQ.unit hp _ (hu i hi)) _)) (SQ.pow (SQ.unit hp _ (hu j hj')) _)
  next h =>
    rw [Bool.eq_false_iff.mpr h, Bool.false_and]
    exact SQ.one

end OMA.Exc

namespace OMA.Exc

def maskA : ℕ := 0x968401540010e48025400000000000048008a108042008a04400010099ed000100d5da0000000001000414e1480082c9140008342d0002091744000c4372000c43700216a2c0084ab300c30f00000000008214184100062c20131c10130009a00008f4314b41532c52658d834981a0036080e595f42437c048779b28d6b9800
def maskB : ℕ := 0x800188d9050400184e505000000000000008010e822002004b4110000011a600000045340000000000000040745c0008098540000000000000000000000000000000000203e106041782180f0cc00000000000090a80040aa2060501090900001801260b4630140149803230902288110ce3180430b541400e028e71324cfbc400

def Good (p : ℕ) (z : ℕ → ℕ) : Prop :=
  signBit p maskA (word fun i => z i / 2 == 1) (word fun i => z i % 2 == 1) = 0 ∧
  signBit p maskB (word fun i => z i / 2 == 1) (word fun i => z i % 2 == 1) = 0

def chooseCheck (d : ℕ) (k : ℕ → Bool) : Bool :=
  if d = 4 then k 0 && k 1 && k 2 && k 3 else k d

def walkCheck (p : ℕ) (ds : List ℕ) (n : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun ev un => signBit p maskA ev un == 0 && signBit p maskB ev un == 0)
    (fun i rest ev un =>
      let j := 48 - (i+1)
      chooseCheck (ds.getD j 4) fun d =>
        rest (ev ^^^ (if d / 2 == 1 then 2^j else 0))
          (un ^^^ (if d % 2 == 1 then 2^j else 0))) n

def passes (p : ℕ) (ds : List ℕ) : Bool := walkCheck p ds 48 0 0

lemma chooseCheck_sound {d a : ℕ} (ha : a < 4) (hd : d ≠ 4 → a = d)
    (k : ℕ → Bool) (h : chooseCheck d k) : k a := by
  by_cases e : d = 4
  · simp only [chooseCheck, if_pos e, Bool.and_eq_true] at h
    have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact h.1.1.1
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  · rw [hd e]
    simpa only [chooseCheck, if_neg e] using h

lemma passes_sound {p : ℕ} {ds : List ℕ} {z : ℕ → ℕ}
    (hz : ∀ i < 48, z i < 4) (he : ∀ i < 48, ds.getD i 4 ≠ 4 → z i = ds.getD i 4)
    (h : passes p ds) : Good p z := by
  let v := fun i : ℕ => if z i / 2 == 1 then 2^i else (0 : ℕ)
  let u := fun i : ℕ => if z i % 2 == 1 then 2^i else (0 : ℕ)
  have aux (n : ℕ) (hn : n ≤ 48)
      (hc : walkCheck p ds n (colFold (48-n) v) (colFold (48-n) u)) : Good p z := by
    induction n with
    | zero =>
      change (signBit p maskA (colFold 48 v) (colFold 48 u) == 0 &&
        signBit p maskB (colFold 48 v) (colFold 48 u) == 0) = true at hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact hc
    | succ n ih =>
      let j := 48 - (n+1)
      have hj : j < 48 := by unfold j; omega
      apply ih (by omega)
      rw [show 48-n = j + 1 by unfold j; omega]
      exact chooseCheck_sound (hz j hj) (he j hj)
        (fun d => walkCheck p ds n
          (colFold j v ^^^ (if d / 2 == 1 then 2^j else 0))
          (colFold j u ^^^ (if d % 2 == 1 then 2^j else 0))) hc
  exact aux 48 (by decide) h

end OMA.Exc

namespace OMA.Exc

def tag (p r : ℕ) (a : ℤ) : ℕ := 2*(r%2)+(nonsq p a).toNat

def atom (p : ℕ) (x : ℤ) : ℕ :=
  tag p (x.natAbs.factorization p) (x / (p:ℤ)^(x.natAbs.factorization p))

lemma nonsq_mul {p : ℕ} [Fact p.Prime] (hp : 5 < p) {a b : ℤ}
    (ha : ¬ (p:ℤ) ∣ a) (hb : ¬ (p:ℤ) ∣ b) :
    nonsq p (a*b) = (nonsq p a ^^ nonsq p b) := by
  rw [nonsq_eq hp, nonsq_eq hp, nonsq_eq hp, legendreSym.mul]
  have ua : (a : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha
  have ub : (b : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb
  rcases legendreSym.eq_one_or_neg_one p ua with ea|ea <;>
    rcases legendreSym.eq_one_or_neg_one p ub with eb|eb <;>
    rw [ea, eb] <;> decide

lemma tag_mul {p : ℕ} [Fact p.Prime] (hp : 5 < p) (r s : ℕ) {a b : ℤ}
    (ha : ¬ (p:ℤ) ∣ a) (hb : ¬ (p:ℤ) ∣ b) :
    tag p (r+s) (a*b) = (tag p r a ^^^ tag p s b) := by
  have hu := nonsq_mul hp ha hb
  unfold tag
  rw [hu, Nat.add_mod r s]
  have er : r%2 = 0 ∨ r%2 = 1 := by omega
  have es : s%2 = 0 ∨ s%2 = 1 := by omega
  rcases er with er|er <;> rcases es with es|es <;>
    rw [er, es] <;> cases nonsq p a <;> cases nonsq p b <;> rfl

lemma atom_form {p : ℕ} (hp : p.Prime) (r : ℕ) {a : ℤ}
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

lemma decomp {p : ℕ} [Fact p.Prime] (_hp : 5 < p) {x : ℤ} (hx : x≠0) :
    ∃ (r : ℕ) (a : ℤ), x=(p:ℤ)^r*a ∧ ¬(p:ℤ)∣a ∧ atom p x=tag p r a := by
  have pp : p.Prime := Fact.out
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

lemma atom_mul {p : ℕ} [Fact p.Prime] (hp : 5 < p) {x y : ℤ} (hx : x≠0) (hy : y≠0) :
    atom p (x*y) = (atom p x ^^^ atom p y) := by
  have pp : p.Prime := Fact.out
  obtain ⟨r,a,ex,ha,tx⟩ := decomp hp hx
  obtain ⟨s,b,ey,hb,ty⟩ := decomp hp hy
  have hu : ¬ (p:ℤ) ∣ a*b := by
    rw [Int.natCast_dvd, Int.natAbs_mul, pp.dvd_mul]
    exact fun h => h.elim (fun h' => ha (Int.natCast_dvd.mpr h'))
      (fun h' => hb (Int.natCast_dvd.mpr h'))
  rw [tx, ty, ex, ey, mul_mul_mul_comm, ← pow_add, atom_form pp _ hu, tag_mul hp r s ha hb]

lemma atom_pow {p : ℕ} [Fact p.Prime] (hp : 5 < p) (r : ℕ) :
    atom p ((p:ℤ)^r) = 2*(r%2) := by
  have pp : p.Prime := Fact.out
  have hu : ¬ (p:ℤ) ∣ 1 := by
    rw [Int.natCast_dvd, Int.natAbs_one]
    exact pp.not_dvd_one
  have he := atom_form pp r hu
  rw [mul_one] at he
  simp [he, tag, nonsq_eq hp, legendreSym.at_one]

lemma atom_unit {p : ℕ} [Fact p.Prime] (_hp : 5 < p) {x : ℤ} (hx : ¬ (p:ℤ)∣x) :
    atom p x = (nonsq p x).toNat := by
  have pp : p.Prime := Fact.out
  have he := atom_form pp 0 hx
  rw [pow_zero, one_mul] at he
  rw [he]
  exact zero_add _

end OMA.Exc

namespace OMA.Exc

def cap (p : ℕ) : ℕ → ℤ → ℕ :=
  Nat.rec (motive := fun _ => ℤ → ℕ) (fun _ => 4)
    (fun _ f z => if z % p = 0 then
      let t := f (z / p)
      if t = 4 then 4 else t ^^^ 2
    else (nonsq p z).toNat)

lemma cap_succ (p k : ℕ) (z : ℤ) :
    cap p (k+1) z = if z % p = 0 then
      let t := cap p k (z / p)
      if t = 4 then 4 else t ^^^ 2
    else (nonsq p z).toNat := rfl

lemma cap_one {p m : ℕ} [Fact p.Prime] (hp : 5 < p) (hm : 1 ≤ m) :
    cap p m 1 = 0 := by
  obtain _|k := m
  · omega
  have h1 : (1:ℤ) % (p:ℤ) = 1 := Int.emod_eq_of_lt (by decide) (by omega)
  simp [cap_succ, h1, nonsq_eq hp, legendreSym.at_one]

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
    rw [cap_succ]
    split
    · specialize ih (y/p)
      have ht : cap p k (y/p) = 0 ∨ cap p k (y/p) = 1 ∨ cap p k (y/p) = 2 ∨
          cap p k (y/p) = 3 ∨ cap p k (y/p) = 4 := by omega
      rcases ht with ht|ht|ht|ht|ht <;> rw [ht] <;> decide
    · cases nonsq p y <;> decide

lemma cap_sound {p : ℕ} [Fact p.Prime] (hp : 5 < p) {k : ℕ} {x y : ℤ}
    (h : x ≡ y [ZMOD (p:ℤ)^k]) (hu : cap p k y ≠ 4) :
    x≠0 ∧ atom p x=cap p k y := by
  induction k generalizing x y with
  | zero => exact False.elim (hu rfl)
  | succ k ih =>
    have pp : (p:ℤ) ≠ 0 := by omega
    rw [pow_succ'] at h
    have hm : x ≡ y [ZMOD (p:ℤ)] := h.of_dvd (Int.dvd_mul_right _ _)
    rw [cap_succ] at hu ⊢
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

end OMA.Exc

namespace OMA.Exc

def F (x : ℤ) := x*(x^2-1)*(x^2-4)*(x^2-9)

def HF (d x : ℤ) := x*(x^2-d^2)*(x^2-4*d^2)*(x^2-9*d^2)

def HD (d x : ℤ) := 7*x^6-70*d^2*x^4+147*d^4*x^2-36*d^6

def taylor (d x : ℤ) : ℕ → ℤ
  | 0 => HF d x
  | 1 => HD d x
  | 2 => 21*x^5-140*d^2*x^3+147*d^4*x
  | 3 => 35*x^4-140*d^2*x^2+49*d^4
  | 4 => 35*x^3-70*d^2*x
  | 5 => 21*x^2-14*d^2
  | 6 => 7*x
  | 7 => 1
  | _ => 0

def coef (d A B a b i j : ℤ) (k : ℕ) : ℤ :=
  A*j^7*taylor d a k - B*(-i)^k*j^(7-k)*taylor d b k

/-- Divided difference, including the diagonal. -/
def sec (j z t : ℤ) : ℤ :=
  (z^6+z^5*t+z^4*t^2+z^3*t^3+z^2*t^4+z*t^5+t^6) -
    14*j^2*(z^4+z^3*t+z^2*t^2+z*t^3+t^4) + 49*j^4*(z^2+z*t+t^2) - 36*j^6

lemma sec_center (d j b : ℤ) : sec (j*d) (j*b) (j*b) = j^6*HD d b := by
  unfold sec HD
  ring

lemma sec_mod (d j b z t N : ℤ) (hz : z ≡ j*b [ZMOD N]) (ht : t ≡ j*b [ZMOD N]) :
    sec (j*d) z t ≡ j^6*HD d b [ZMOD N] := by
  rw [← sec_center]
  unfold sec
  gcongr

lemma HF_sec (d z t : ℤ) : (z-t)*sec d z t = HF d z - HF d t := by
  unfold sec HF
  ring

lemma HF_scale (j d y : ℤ) : HF (j*d) (j*y) = j^7*HF d y := by
  unfold HF
  ring

lemma curve_scale {A B X Y : ℤ} (eq : B*F Y = A*F X) (d : ℤ) :
    B*HF d (d*Y) = A*HF d (d*X) := by
  have scale (x : ℤ) : HF d (d*x) = d^7*F x := by
    unfold HF F
    ring
  rw [scale, scale]
  linear_combination d^7*eq

set_option maxHeartbeats 900000 in
lemma HF_expand (d j x u : ℤ) :
    HF (j*d) (j*x+u) =
      j^7*taylor d x 0 + j^6*taylor d x 1*u + j^5*taylor d x 2*u^2 +
      j^4*taylor d x 3*u^3 + j^3*taylor d x 4*u^4 + j^2*taylor d x 5*u^5 +
      j*taylor d x 6*u^6 + taylor d x 7*u^7 := by
  simp only [HF, taylor, HD]
  ring

set_option maxHeartbeats 1100000 in
lemma residual (X Y d A B a b i j w h : ℤ) (hx : X=a+h)
    (eq : B*HF d Y = A*HF d X) (hw : i*a+j*b+w=0) :
    (i*X+j*Y+w)*(B*sec (j*d) (j*Y) (j*b-i*h)) =
      coef d A B a b i j 0 + coef d A B a b i j 1*h + coef d A B a b i j 2*h^2 +
      coef d A B a b i j 3*h^3 + coef d A B a b i j 4*h^4 +
      coef d A B a b i j 5*h^5 + coef d A B a b i j 6*h^6 +
      coef d A B a b i j 7*h^7 := by
  have line : i*X+j*Y+w = j*Y-(j*b-i*h) := by
    rw [hx]
    linear_combination hw
  have left : HF d (a+h) = HF (1*d) (1*a+h) := by rw [one_mul, one_mul]
  rw [line, mul_left_comm, HF_sec, HF_scale, mul_sub, mul_left_comm B (j^7),
    eq, hx, left, show j*b-i*h = j*b+(-i)*h by ring, HF_expand, HF_expand]
  norm_num only [coef]
  ring

end OMA.Exc

namespace OMA.Exc

lemma leadingTerm (A : ℕ → ℤ) (m : ℤ) (k : ℕ)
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

/- Evaluate a leading term modulo the chosen power of the base. -/
set_option maxHeartbeats 750000 in
lemma highResidual (X Y d A B a b i j w u v : ℤ) (p m r k : ℕ)
    (hr : m ≤ r) (hx : X = a+(p:ℤ)^r*u) (hy : Y = b+(p:ℤ)^r*v)
    (eq : B*HF d Y = A*HF d X) (hw : i*a+j*b+w = 0)
    (hk : k=1 ∨ k=2 ∨ k=3) (hc : ∀ n : ℕ, n<k → coef d A B a b i j n = 0) :
    ∃ C D : ℤ, C ≡ coef d A B a b i j k*u^k [ZMOD (p:ℤ)^m] ∧
      D ≡ B*j^6*HD d b [ZMOD (p:ℤ)^m] ∧
      (i*X+j*Y+w)*D = (p:ℤ)^(r*k)*C := by
  have zero (z : ℤ) : (p:ℤ)^r*z ≡ 0 [ZMOD (p:ℤ)^m] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow _ hr) z)
  have zy : Y ≡ b [ZMOD (p:ℤ)^m] := by
    rw [hy]
    simpa only [add_zero] using (zero v).add_left b
  have zt : j*b-i*((p:ℤ)^r*u) ≡ j*b [ZMOD (p:ℤ)^m] := by
    simpa only [mul_zero, sub_zero] using ((zero u).mul_left i).sub_left (j*b)
  let L := fun n : ℕ => coef d A B a b i j n * u^n
  have small (n : ℕ) (hn : n < k) : L n = 0 := by
    unfold L
    rw [hc n hn, zero_mul]
  obtain ⟨T, hT⟩ := leadingTerm L ((p:ℤ)^r) k hk small
  refine ⟨L k + (p:ℤ)^r*T, B*sec (j*d) (j*Y) (j*b-i*((p:ℤ)^r*u)), ?_, ?_, ?_⟩
  · simpa only [add_zero] using (zero T).add_left (L k)
  · rw [mul_assoc B (j^6)]
    exact (sec_mod _ _ _ _ _ _ (zy.mul_left j) zt).mul_left B
  · rw [residual X Y d A B a b i j w _ hx eq hw, pow_mul, ← hT]
    unfold L
    ring

lemma highCoprime {p : ℕ} [Fact p.Prime] (_hp : 5 < p) {U : ℤ}
    (hu : ¬ (p:ℤ) ∣ U) (n k : ℕ) : Int.gcd ((p:ℤ)^n) (U^k) = 1 := by
  have hp' : Nat.Prime p := Fact.out
  have h : Nat.Coprime p U.natAbs := hp'.coprime_iff_not_dvd.mpr (by
    intro q
    exact hu (Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using q)))
  simpa only [Int.gcd_def, Int.natAbs_pow, Int.natAbs_natCast] using
    ((h.pow_left n).pow_right k).gcd_eq_one

lemma high_extract {p m : ℕ} [Fact p.Prime] (hp : 5 < p) (hm : 1 ≤ m)
    {d A B X Y a b : ℤ} (hx : d*X ≡ a [ZMOD (p:ℤ)^m]) (hy : d*Y ≡ b [ZMOD (p:ℤ)^m])
    (hne : d*X ≠ a) (eq : B*F Y = A*F X) (hc : B*HF d b = A*HF d a)
    (hder : ¬ (p:ℤ) ∣ B*HD d b) :
    ∃ (r : ℕ) (U V : ℤ), m ≤ r ∧ d*X=a+(p:ℤ)^r*U ∧ d*Y=b+(p:ℤ)^r*V ∧ ¬ (p:ℤ) ∣ U := by
  let r := (d*X-a).natAbs.factorization p
  have pp : Nat.Prime p := Fact.out
  have div_iff (k : ℕ) : (p:ℤ)^k ∣ d*X-a ↔ k ≤ r := by
    rw [← Int.natCast_pow, Int.natCast_dvd]
    exact pp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hne))
  have hr := (div_iff m).mp (Int.modEq_iff_dvd.mp hx.symm)
  have dx := (div_iff r).mpr (le_refl _)
  obtain ⟨U, ex⟩ := dx
  have hu : ¬ (p:ℤ) ∣ U := by
    intro h
    have hh : (p:ℤ)^(r+1) ∣ d*X-a := by
      rw [pow_succ, ex]
      exact mul_dvd_mul_left _ h
    exact Nat.not_succ_le_self _ ((div_iff _).mp hh)
  have sy : sec d (d*Y) b ≡ HD d b [ZMOD (p:ℤ)] := by
    have hy' : d*Y ≡ b [ZMOD (p:ℤ)] :=
      hy.of_dvd (by simpa only [pow_one] using pow_dvd_pow (p:ℤ) hm)
    simpa only [one_pow, one_mul] using
      sec_mod d 1 b (d*Y) b p (by rw [one_mul]; exact hy') (by rw [one_mul])
  have nd : ¬ (p:ℤ) ∣ B*sec d (d*Y) b := by
    intro q
    exact hder (Int.modEq_zero_iff_dvd.mp ((sy.mul_left B).symm.trans (Int.modEq_zero_iff_dvd.mpr q)))
  have cop : Int.gcd ((p:ℤ)^r) (B*sec d (d*Y) b) = 1 := by
    simpa using highCoprime hp nd r 1
  have line : (d*Y-b)*(B*sec d (d*Y) b) = (d*X-a)*(A*sec d (d*X) a) := by
    rw [mul_left_comm, mul_left_comm (d*X-a), HF_sec, HF_sec,
      mul_sub, mul_sub, curve_scale eq d, hc]
  have dy : (p:ℤ)^r ∣ d*Y-b := by
    apply Int.dvd_of_dvd_mul_left_of_gcd_one _ cop
    rw [line]
    exact dvd_mul_of_dvd_left ((div_iff r).mpr (le_refl _)) _
  obtain ⟨V, ey⟩ := dy
  exact ⟨r,U,V,hr,by linear_combination ex,by linear_combination ey,hu⟩

end OMA.Exc

namespace OMA.Exc

abbrev Form := ℤ × ℤ × ℤ

def expr (X Y : ℤ) (w : Form) := w.1*X + w.2.1*Y + w.2.2

def homDigit (p m : ℕ) (d A B a b : ℤ) (s u : ℕ) (w : Form) : ℕ :=
  let i := w.1
  let j := w.2.1
  let g := i*a+j*b+d*w.2.2
  if g ≠ 0 then cap p m g
  else if j = 0 then
    let c := cap p m i
    if c = 4 then 4 else 2*s ^^^ c ^^^ u
  else
    let k := if coef d A B a b i j 1 ≠ 0 then 1 else if coef d A B a b i j 2 ≠ 0 then 2 else 3
    let c := cap p m (coef d A B a b i j k)
    let e := cap p m (B*j^6*HD d b)
    if c = 4 ∨ e = 4 then 4
    else 2*((s*k)%2) ^^^ c ^^^ (if k%2 = 1 then u else 0) ^^^ e

def highDigit (p m : ℕ) (d A B a b : ℤ) (s u : ℕ) (w : Form) : ℕ :=
  let c := homDigit p m d A B a b s u w
  if c = 4 then 4 else c ^^^ (nonsq p d).toNat

lemma highCapMul {p m : ℕ} [Fact p.Prime] (hp : 5 < p) (hm : 1 ≤ m)
    {C T z : ℤ}
    (h : C ≡ T*z [ZMOD (p:ℤ)^m]) (hz : Int.gcd ((p:ℤ)^m) z = 1)
    (hc : cap p m T ≠ 4) : C ≠ 0 ∧ atom p C = cap p m T ^^^ atom p z := by
  let v := Int.gcdB ((p:ℤ)^m) z
  have hv : z*v ≡ 1 [ZMOD (p:ℤ)^m] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨Int.gcdA ((p:ℤ)^m) z, ?_⟩
    have g := Int.gcd_eq_gcd_ab ((p:ℤ)^m) z
    rw [hz, Int.natCast_one] at g
    exact sub_eq_of_eq_add g
  have he : C*v ≡ T [ZMOD (p:ℤ)^m] := by
    have e := h.mul_right v
    rw [mul_assoc] at e
    exact e.trans (by simpa only [mul_one] using hv.mul_left T)
  have h1 : cap p m 1 = 0 := cap_one hp hm
  obtain ⟨zv, azv⟩ := cap_sound hp hv (by omega)
  obtain ⟨cv, acv⟩ := cap_sound hp he hc
  have nC := left_ne_zero_of_mul cv
  have nv := right_ne_zero_of_mul zv
  rw [atom_mul hp (left_ne_zero_of_mul zv) nv, h1] at azv
  rw [atom_mul hp nC nv] at acv
  refine ⟨nC, ?_⟩
  rw [← acv, Nat.xor_assoc, Nat.xor_comm (atom p v), azv, Nat.xor_zero]

lemma highUnit {p : ℕ} [Fact p.Prime] (hp : 5 < p) {U : ℤ} (hu : ¬ (p:ℤ) ∣ U)
    {k : ℕ} (hk : k=1 ∨ k=2 ∨ k=3) :
    atom p (U^k) = if k%2 = 1 then (nonsq p U).toNat else 0 := by
  have n : U ≠ 0 := fun h => hu (h.symm ▸ dvd_zero _)
  rw [← atom_unit hp hu]
  rcases hk with rfl | rfl | rfl
  · rw [pow_one]; rfl
  · rw [pow_two, atom_mul hp n n, Nat.xor_self]; rfl
  · rw [pow_succ, atom_mul hp (pow_ne_zero _ n) n, pow_two, atom_mul hp n n,
      Nat.xor_self, Nat.zero_xor]
    rfl

lemma highCenter {p m r : ℕ} (hr : m ≤ r) {X a U : ℤ}
    (hx : X = a+(p:ℤ)^r*U) : X ≡ a [ZMOD (p:ℤ)^m] := by
  have zero : (p:ℤ)^r*U ≡ 0 [ZMOD (p:ℤ)^m] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow _ hr) U)
  rw [hx]
  simpa only [add_zero] using zero.add_left a

lemma pickHigh {d A B a b i j : ℤ}
    (hc : B*HF d b = A*HF d a) :
    let k := if coef d A B a b i j 1 ≠ 0 then 1 else if coef d A B a b i j 2 ≠ 0 then 2 else 3
    (k=1 ∨ k=2 ∨ k=3) ∧ ∀ n : ℕ, n<k → coef d A B a b i j n = 0 := by
  have z : coef d A B a b i j 0 = 0 := by
    simp only [coef, taylor, pow_zero, mul_one, Nat.sub_zero]
    linear_combination -(j^7) * hc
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



set_option maxHeartbeats 900000 in
lemma hom_sound {p m r : ℕ} [Fact p.Prime] (hp : 5 < p) (hm : 1 ≤ m) (hr : m ≤ r)
    {d A B X Y a b U V : ℤ} (hx : X = a+(p:ℤ)^r*U) (hy : Y = b+(p:ℤ)^r*V)
    (hu : ¬ (p:ℤ) ∣ U) (eq : B*HF d Y = A*HF d X) (hc : B*HF d b = A*HF d a)
    (w : Form) (npos : w.1*X+w.2.1*Y+d*w.2.2 ≠ 0)
    (hk : homDigit p m d A B a b (r%2) (nonsq p U).toNat w ≠ 4) :
    atom p (w.1*X+w.2.1*Y+d*w.2.2) = homDigit p m d A B a b (r%2) (nonsq p U).toNat w := by
  have np : (p:ℤ) ≠ 0 := by omega
  by_cases hw : w.1*a+w.2.1*b+d*w.2.2 ≠ 0
  · simp only [homDigit, if_pos hw] at hk ⊢
    have hg : w.1*X+w.2.1*Y+d*w.2.2 ≡ w.1*a+w.2.1*b+d*w.2.2 [ZMOD (p:ℤ)^m] :=
      (((highCenter hr hx).mul_left w.1).add
        ((highCenter hr hy).mul_left w.2.1)).add_right (d*w.2.2)
    exact (cap_sound hp hg hk).2
  simp only [homDigit, if_neg hw] at hk ⊢
  have ez := not_not.mp hw
  by_cases hj : w.2.1 = 0
  · rw [if_pos hj] at hk ⊢
    have hn : cap p m w.1 ≠ 4 := fun h => hk (if_pos h)
    rw [if_neg hn]
    obtain ⟨ni, ai⟩ := cap_sound hp (Int.ModEq.refl w.1) hn
    have line : w.1*X+w.2.1*Y+d*w.2.2 = (p:ℤ)^r*w.1*U := by
      rw [hj] at ez ⊢
      rw [hx]
      linear_combination ez
    have un : U ≠ 0 := fun h => hu (h.symm ▸ dvd_zero _)
    rw [line, atom_mul hp (mul_ne_zero (pow_ne_zero r np) ni) un,
      atom_mul hp (pow_ne_zero r np) ni, atom_pow hp, ai, atom_unit hp hu]
  rw [if_neg hj] at hk ⊢
  let i := w.1
  let j := w.2.1
  let k := if coef d A B a b i j 1 ≠ 0 then 1 else if coef d A B a b i j 2 ≠ 0 then 2 else 3
  obtain ⟨small, lower⟩ := pickHigh (i := i) (j := j) hc
  have hn : ¬ (cap p m (coef d A B a b i j k) = 4 ∨ cap p m (B*j^6*HD d b) = 4) :=
    fun h => hk (if_pos h)
  rw [if_neg hn]
  obtain ⟨C, D, hC, hD, e⟩ :=
    highResidual X Y d A B a b i j (d*w.2.2) U V p m r k hr hx hy eq ez small lower
  obtain ⟨nc, ac⟩ := highCapMul hp hm hC (highCoprime hp hu m k) (fun h => hn (.inl h))
  obtain ⟨nd, ad⟩ := cap_sound hp hD (fun h => hn (.inr h))
  have ed := congrArg (atom p) e
  rw [atom_mul hp npos nd, ad, atom_mul hp (pow_ne_zero _ np) nc,
    atom_pow hp, ac, highUnit hp hu small] at ed
  have rev := congrArg (fun z => z ^^^ cap p m (B*j^6*HD d b)) ed
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, ← Nat.xor_assoc,
    ← Nat.mod_mul_mod] at rev
  exact rev

lemma high_sound {p m r : ℕ} [Fact p.Prime] (hp : 5 < p) (hm : 1 ≤ m) (hr : m ≤ r)
    {d A B X Y a b U V : ℤ} (hd : ¬ (p:ℤ) ∣ d) (hx : d*X = a+(p:ℤ)^r*U)
    (hy : d*Y = b+(p:ℤ)^r*V) (hu : ¬ (p:ℤ) ∣ U)
    (eq : B*F Y = A*F X) (hc : B*HF d b = A*HF d a) (w : Form)
    (npos : expr X Y w ≠ 0) (hk : highDigit p m d A B a b (r%2) (nonsq p U).toNat w ≠ 4) :
    atom p (expr X Y w) = highDigit p m d A B a b (r%2) (nonsq p U).toNat w := by
  have h : homDigit p m d A B a b (r%2) (nonsq p U).toNat w ≠ 4 :=
    fun e => hk (if_pos e)
  have nd : d ≠ 0 := fun e => hd (e.symm ▸ dvd_zero _)
  have line : w.1*(d*X)+w.2.1*(d*Y)+d*w.2.2 = expr X Y w * d := by
    unfold expr
    ring
  have nz : w.1*(d*X)+w.2.1*(d*Y)+d*w.2.2 ≠ 0 := by
    rw [line]
    exact mul_ne_zero npos nd
  have e := hom_sound hp hm hr hx hy hu (curve_scale eq d) hc w nz h
  rw [line, atom_mul hp npos nd, atom_unit hp hd] at e
  simp only [highDigit, if_neg h]
  rw [← e, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

end OMA.Exc

namespace OMA.Exc



def allDigits (n : ℕ) (g : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i r => r && g i) n

lemma allDigits_spec {n : ℕ} {g : ℕ → Bool} (h : allDigits n g = true)
    {i : ℕ} (hi : i < n) : g i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (allDigits n g && g n) = true at h
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    by_cases e : i = n
    · exact e.symm ▸ h₂
    · exact ih h₁ (by omega)

def treeStep (p : ℕ) (P next : ℕ → ℤ → ℤ → Bool) (m : ℕ) (x y : ℤ) : Bool :=
  P m x y ||
    let q := (p:ℤ)^m
    let M := q * p
    allDigits p fun i =>
      let a := x + q*i
      let r := (4*F a) % M
      allDigits p fun j =>
        let b := y + q*j
        if F b % M = r then next (m+1) a b else true

/-- Refine a residue pair only when the local check has not already succeeded.
Discard precisely the next digits incompatible with the curve. -/
def Tree (p : ℕ) (P : ℕ → ℤ → ℤ → Bool) (fuel : ℕ) : ℕ → ℤ → ℤ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℤ → ℤ → Bool) P (fun _ next => treeStep p P next) fuel

lemma refine_digit {p : ℕ} [Fact p.Prime] {m : ℕ} {X x : ℤ}
    (h : X ≡ x [ZMOD (p:ℤ)^m]) :
    ∃ i : ℕ, i < p ∧ X ≡ x + (p:ℤ)^m * i [ZMOD (p:ℤ)^(m+1)] := by
  have hp : 0 < (p:ℤ) := by have := (Fact.out : p.Prime).pos; omega
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp h.symm
  let i := (t % p).toNat
  have hi : (i:ℤ) = t % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')
  refine ⟨i, by have := Int.emod_lt_of_pos t hp; omega, ?_⟩
  have he : X = x + (p:ℤ)^m * t := by omega
  rw [he, hi, pow_succ]
  exact ((Int.mod_modEq t (p:ℤ)).symm.mul_left').add_left x

lemma tree_sound {p : ℕ} [Fact p.Prime] {P : ℕ → ℤ → ℤ → Bool} {fuel m : ℕ}
    {x y X Y : ℤ} (eq : F Y = 4*F X) (hx : X ≡ x [ZMOD (p:ℤ)^m])
    (hy : Y ≡ y [ZMOD (p:ℤ)^m]) (h : Tree p P fuel m x y = true) :
    ∃ k a b, m ≤ k ∧ X ≡ a [ZMOD (p:ℤ)^k] ∧ Y ≡ b [ZMOD (p:ℤ)^k] ∧ P k a b = true := by
  induction fuel generalizing m x y with
  | zero => exact ⟨m, x, y, le_rfl, hx, hy, h⟩
  | succ fuel ih =>
    change treeStep p P (Tree p P fuel) m x y = true at h
    unfold treeStep at h
    obtain h|h := Bool.or_eq_true_iff.mp h
    · exact ⟨m, x, y, le_rfl, hx, hy, h⟩
    obtain ⟨i, hi, hx'⟩ := refine_digit hx
    obtain ⟨j, hj, hy'⟩ := refine_digit hy
    let a := x + (p:ℤ)^m*i
    let b := y + (p:ℤ)^m*j
    have ha : F X ≡ F a [ZMOD (p:ℤ)^(m+1)] := by
      unfold F a
      gcongr
    have hb : F Y ≡ F b [ZMOD (p:ℤ)^(m+1)] := by
      unfold F b
      gcongr
    have hc : F b ≡ 4*F a [ZMOD (p:ℤ)^(m+1)] := by
      rw [eq] at hb
      exact hb.symm.trans (ha.mul_left 4)
    have hh := allDigits_spec (allDigits_spec h hi) hj
    change (if F b % ((p:ℤ)^m*p) = (4*F a) % ((p:ℤ)^m*p) then
      Tree p P fuel (m+1) a b else true) = true at hh
    rw [pow_succ] at hc
    rw [if_pos (show F b % ((p:ℤ)^m*p) = (4*F a) % ((p:ℤ)^m*p) from hc)] at hh
    obtain ⟨k,u,v,hk,hu,hv,hs⟩ := ih hx' hy' hh
    exact ⟨k,u,v,by omega,hu,hv,hs⟩

end OMA.Exc

namespace OMA.Exc

def resDepth (p m : ℕ) (z : ℤ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun n r => if z % (p:ℤ)^(n+1) = 0 then n+1 else r) m

def resDigit (p m : ℕ) (x y : ℤ) (w : Form) : ℕ :=
  let z := cap p m (expr x y w)
  if z ≠ 4 then z else
  let i := w.1
  let j := w.2.1
  let a := -i*x-w.2.2
  let D := j^6*HD 1 y
  if D % p = 0 then 4 else
  let q := 4*j^7*F x-HF j a
  let der := 4*j^7*HD 1 x+i*HD j a
  let k := m+resDepth p m der
  let c := cap p k q
  if c = 4 then 4 else c ^^^ (nonsq p D).toNat

lemma resDepth_spec (p m : ℕ) (z : ℤ) :
    resDepth p m z ≤ m ∧ (p:ℤ)^(resDepth p m z) ∣ z := by
  induction m with
  | zero => exact ⟨le_refl _, by change (p:ℤ)^0 ∣ z; rw [pow_zero]; exact one_dvd _⟩
  | succ m ih =>
    change (if z % (p:ℤ)^(m+1) = 0 then m+1 else resDepth p m z) ≤ m+1 ∧
      (p:ℤ)^(if z % (p:ℤ)^(m+1) = 0 then m+1 else resDepth p m z) ∣ z
    split
    · rename_i h
      exact ⟨le_refl _, Int.dvd_of_emod_eq_zero h⟩
    · exact ⟨Nat.le_succ_of_le ih.1, ih.2⟩

lemma resCapZero {p m : ℕ} (hm : 1 ≤ m) {x : ℤ} (h : cap p m x = 4) :
    (p:ℤ) ∣ x := by
  obtain _|m := m
  · omega
  rw [cap_succ] at h
  by_cases hz : x % p = 0
  · exact Int.dvd_of_emod_eq_zero hz
  rw [if_neg hz] at h
  cases hn : nonsq p x <;> simp [hn] at h

lemma resSec {N d x X : ℤ} (hx : X ≡ x [ZMOD N]) :
    sec d X x ≡ HD d x [ZMOD N] := by
  simpa only [one_pow, one_mul] using
    sec_mod d 1 x X x N (by rw [one_mul]; exact hx) (by rw [one_mul])

lemma resQ {p m : ℕ} {X x : ℤ} (hx : X ≡ x [ZMOD (p:ℤ)^m])
    (i j t : ℤ) :
    4*j^7*F X-HF j (-i*X-t) ≡ 4*j^7*F x-HF j (-i*x-t)
      [ZMOD (p:ℤ)^(m+resDepth p m (4*j^7*HD 1 x+i*HD j (-i*x-t)))] := by
  let L := 4*j^7*sec 1 X x+i*sec j (-i*X-t) (-i*x-t)
  let d := 4*j^7*HD 1 x+i*HD j (-i*x-t)
  have hd : L ≡ d [ZMOD (p:ℤ)^m] :=
    ((resSec (d:=1) hx).mul_left (4*j^7)).add
      ((resSec (d:=j) ((hx.mul_left (-i)).sub_right t)).mul_left i)
  obtain ⟨hl, hz⟩ := resDepth_spec p m d
  have dv : (p:ℤ)^(resDepth p m d) ∣ L :=
    Int.modEq_zero_iff_dvd.mp ((hd.of_dvd (pow_dvd_pow _ hl)).trans
      (Int.modEq_zero_iff_dvd.mpr hz))
  have one : (X-x)*sec 1 X x = F X - F x := by
    unfold sec F
    ring
  have e : (4*j^7*F X-HF j (-i*X-t))-(4*j^7*F x-HF j (-i*x-t)) = (X-x)*L := by
    unfold L
    linear_combination -(4*j^7)*one + HF_sec j (-i*X-t) (-i*x-t)
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd, e, pow_add]
  exact mul_dvd_mul (Int.modEq_iff_dvd.mp hx.symm) dv

lemma resEq (X Y i j t : ℤ) (eq : F Y = 4*F X) :
    (i*X+j*Y+t)*sec j (j*Y) (-i*X-t) = 4*j^7*F X-HF j (-i*X-t) := by
  have scale : HF j (j*Y) = j^7*F Y := by
    unfold F HF
    ring
  rw [show i*X+j*Y+t = j*Y-(-i*X-t) by ring, HF_sec, scale, eq]
  ring

set_option maxHeartbeats 600000 in
lemma res_sound {p m : ℕ} [Fact p.Prime] (hp : 5 < p) (hm : 1 ≤ m)
    {X Y x y : ℤ} (hx : X ≡ x [ZMOD (p:ℤ)^m]) (hy : Y ≡ y [ZMOD (p:ℤ)^m])
    (eq : F Y = 4*F X) (w : Form) (npos : expr X Y w ≠ 0)
    (hk : resDigit p m x y w ≠ 4) :
    atom p (expr X Y w) = resDigit p m x y w := by
  by_cases hz : cap p m (expr x y w) ≠ 4
  · simp only [resDigit, if_pos hz]
    exact (cap_sound hp (((hx.mul_left w.1).add (hy.mul_left w.2.1)).add_right w.2.2) hz).2
  simp only [resDigit, if_neg hz] at hk ⊢
  let i := w.1
  let j := w.2.1
  let t := w.2.2
  let D := j^6*HD 1 y
  let q := 4*j^7*F x-HF j (-i*x-t)
  let k := m+resDepth p m (4*j^7*HD 1 x+i*HD j (-i*x-t))
  have hD : D % p ≠ 0 := fun h => hk (if_pos h)
  rw [if_neg hD] at hk ⊢
  have hq : cap p k q ≠ 4 := fun h => hk (if_pos h)
  rw [if_neg hq]
  have ha : -i*x-t ≡ j*y [ZMOD (p:ℤ)] := by
    rw [Int.modEq_iff_dvd, show j*y-(-i*x-t) = expr x y w by
      unfold i j t expr
      ring]
    exact resCapZero hm (not_not.mp hz)
  have hpm : (p:ℤ) ∣ (p:ℤ)^m := by simpa only [pow_one] using pow_dvd_pow (p:ℤ) hm
  let S := sec j (j*Y) (-i*X-t)
  have hs : S ≡ D [ZMOD (p:ℤ)] := by
    have h := sec_mod 1 j y (j*Y) (-i*X-t) p ((hy.of_dvd hpm).mul_left j)
      ((((hx.of_dvd hpm).mul_left (-i)).sub_right t).trans ha)
    rw [mul_one] at h
    exact h
  have hu : ¬ (p:ℤ) ∣ S := by
    intro h
    exact hD (Int.emod_eq_zero_of_dvd
      (Int.modEq_zero_iff_dvd.mp (hs.symm.trans (Int.modEq_zero_iff_dvd.mpr h))))
  have sn : S ≠ 0 := fun e => hu (e.symm ▸ dvd_zero _)
  have e : expr X Y w*S = 4*j^7*F X-HF j (-i*X-t) := resEq X Y i j t eq
  have hg : expr X Y w*S ≡ q [ZMOD (p:ℤ)^k] := by
    rw [e]
    exact resQ hx i j t
  have ev := (cap_sound hp hg hq).2
  rw [atom_mul hp npos sn, atom_unit hp hu, atom_nsq_mod hs] at ev
  rw [← ev, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

end OMA.Exc

namespace OMA.Exc
open Finset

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
def actual (p X Y i : ℕ) := atom p (expr X Y (axis i))

def vals (X Y : ℕ) : List ℕ := [2,3,5,7,X,Y,X-1,X+1,Y-1,Y+1,Y-X,X+Y,
    X-2,X+2,Y-2,Y+2,Y-X-1,Y-X+1,X+Y-1,X+Y+1,X-3,X+3,Y-3,Y-X-2,
    Y-X+2,X+Y-2,X+Y+2,2*X+Y,4*X-Y,2*X+Y-1,2*X+Y+1,2*Y-X-1,2*Y-X+1,2*X-Y+1,2*X-Y-1,X+Y-3,
    X+Y+3,Y-X-3,2*X+Y-3,2*X+Y+3,2*Y-X-3,2*Y-X+3,2*X-Y+3,4*X-Y+9,4*X-Y-9,2*Y-X,2*X-Y+2,2*X-Y-2]

lemma getMapped {K : Type} (g : ℕ → K) (l : List ℕ) (i : ℕ) :
    (l.map g).getD i (g 1) = g (l.getD i 1) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
lemma line_value {X Y : ℕ} (gap : X + 7 ≤ Y) (le : Y + 4 ≤ 2*X) (i : ℕ) :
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

lemma positive_vals {X Y : ℕ} (gap : X + 7 ≤ Y) (le : Y + 4 ≤ 2*X) (i : ℕ) :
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

lemma convert_form {X Y p : ℕ} [Fact p.Prime] (hp : 5 < p)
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

lemma intCurve {X Y : ℕ} (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9))) :
    F Y = 4*F X := by
  have u : 9 ≤ X^2 := by nlinarith [show 11≤X by omega]
  have v : 9 ≤ Y^2 := by nlinarith [show 11≤Y by omega]
  have hh := congrArg (fun t : ℕ => (t:ℤ)) eq
  simp (disch := omega) only [Nat.cast_mul, Nat.cast_sub, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at hh
  exact hh


def Out (X Y p : ℕ) : Prop :=
  ∃ (r : ℕ) (I : ℕ → ℕ) (U : ℕ → ℤ) (w : ℤ), 0 < r ∧ w.gcd p=1 ∧
    (∀ i<48, ∃ a : ℕ, (vals X Y).getD i 1=p^(r*I i)*a ∧ ¬p∣a ∧
      (a:ℤ)%p=(w^(I i)*U i)%p) ∧
    ∀ t ∈ ([maskA, maskB] : List ℕ), ∃ z : ℤ, z.gcd p=1 ∧
    (∏ i ∈ range 48, ∏ j ∈ range (i+1), if t.testBit (i*(i+1)/2+j) then
      (-1)^(I i*I j)*U i^(I j)*U j^(I i) else (1:ℤ))%p = z^2%p


lemma actual_lt (p X Y i : ℕ) : actual p X Y i < 4 := by
  unfold actual atom tag
  cases nonsq p _ <;> simp <;> omega

lemma outputGood {X Y p : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7 ≤ Y) (le : Y+4 ≤ 2*X) (g : Good p (actual p X Y)) : Out X Y p := by
  choose I A h using convert_form hp gap le
  let B := fun i => (A i : ℤ)
  have hu (i : ℕ) (_ : i < 48) : ¬(p:ℤ)∣B i := by unfold B; exact_mod_cast (h i).2.1
  let v := word (fun i => actual p X Y i / 2 == 1)
  let u := word (fun i => actual p X Y i % 2 == 1)
  have hv (i : ℕ) (hi : i<48) : v.testBit i = (I i % 2 == 1) := by
    unfold v
    rw [word_bit _ _ hi, (h i).2.2]
    unfold tag
    cases nonsq p _ <;> simp
    omega
  have hn (i : ℕ) (hi : i<48) : u.testBit i = nonsq p (B i) := by
    unfold u B
    rw [word_bit _ _ hi, (h i).2.2]
    unfold tag
    cases nonsq p _ <;> simp
  refine ⟨1,I,B,1,by decide,by simp,?_,?_⟩
  · intro i _
    refine ⟨A i,?_,(h i).2.1,?_⟩
    · rw [one_mul]
      exact (h i).1
    · simp [B]
  · intro t ht
    apply signSound hp I B t v u hu hv hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl|rfl
    · exact g.1
    · exact g.2

end OMA.Exc

namespace OMA.Exc

def prof (p : ℕ) (f : Form → ℕ) := passes p (forms.map f)

lemma prof_sound {p X Y : ℕ} {f : Form → ℕ}
    (h : ∀ i < 48, f (axis i) ≠ 4 → actual p X Y i = f (axis i))
    (v : prof p f = true) : Good p (actual p X Y) := by
  refine passes_sound (fun i _ => actual_lt p X Y i) ?_ v
  intro i hi
  have hl : i < forms.length := hi
  have el : i < (forms.map f).length := by rwa [List.length_map]
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem el,List.getElem_map]
  simpa only [axis,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl,Option.getD_some]
    using h i hi

structure Aim where
  a : ℤ
  b : ℤ
  d : ℤ
  rev : Bool
  depth : ℕ

def flipF (r : Bool) (w : Form) : Form := if r then (w.2.1,w.1,w.2.2) else w

def testHigh (p m : ℕ) (x y d A B a b : ℤ) (r : Bool) : Bool :=
  decide (0<d ∧ a<d*11 ∧ ¬(p:ℤ) ∣ d ∧ B*HF d b = A*HF d a ∧ ¬ (p:ℤ) ∣ B*HD d b ∧
    (d*x) % (p:ℤ)^m = a % (p:ℤ)^m ∧ (d*y) % (p:ℤ)^m = b % (p:ℤ)^m) &&
    allDigits 2 (fun s => allDigits 2 fun u =>
      prof p (fun w => highDigit p m d A B a b s u (flipF r w)))

def tryAim (p m : ℕ) (x y : ℤ) (t : Aim) : Bool :=
  decide (t.depth ≤ m) &&
    if t.rev then testHigh p m y x t.d 1 4 t.b t.a true
    else testHigh p m x y t.d 4 1 t.a t.b false

lemma testHigh_sound {p m X Y : ℕ} [Fact p.Prime] (hp : 5 < p) (hm : 1 ≤ m)
    {x y d A B a b V W : ℤ} {r : Bool}
    (lo : 11 ≤ V) (eq : B*F W = A*F V)
    (hx : V ≡ x [ZMOD (p:ℤ)^m]) (hy : W ≡ y [ZMOD (p:ℤ)^m])
    (el : ∀ w, expr V W (flipF r w) = expr X Y w)
    (pos : ∀ i < 48, expr X Y (axis i) ≠ 0)
    (h : testHigh p m x y d A B a b r = true) : Good p (actual p X Y) := by
  obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hd,ha,nd,ce,der,h1,h2⟩ := of_decide_eq_true hc
  have hv : d*V ≠ a := (ha.trans_le (mul_le_mul_of_nonneg_left lo hd.le)).ne'
  have hx' : d*V ≡ a [ZMOD (p:ℤ)^m] := (hx.mul_left d).trans h1
  have hy' : d*W ≡ b [ZMOD (p:ℤ)^m] := (hy.mul_left d).trans h2
  obtain ⟨k,U,T,hr,hu,ht,nu⟩ := high_extract hp hm hx' hy' hv eq ce der
  have hc := allDigits_spec (allDigits_spec hh (Nat.mod_lt k (by decide : 0<2)))
    (show (nonsq p U).toNat < 2 by cases nonsq p U <;> decide)
  refine prof_sound ?_ hc
  intro i hi hne
  unfold actual
  rw [← el]
  exact high_sound hp hm hr nd hu ht nu eq ce _ (by rw [el]; exact pos i hi) hne

def localTest (p : ℕ) (ts : List Aim) (m : ℕ) (x y : ℤ) : Bool :=
  ts.any (tryAim p m x y) ||
    ((m > 1 || ts.isEmpty) && prof p (resDigit p m x y))

lemma test_sound {p X Y m : ℕ} [Fact p.Prime] (hp : 5 < p) (hm : 1 ≤ m)
    (gap : X+7 ≤ Y) (le : Y+4 ≤ 2*X) (eq : F Y = 4*F X)
    {x y : ℤ} {ts : List Aim}
    (hx : (X:ℤ) ≡ x [ZMOD (p:ℤ)^m]) (hy : (Y:ℤ) ≡ y [ZMOD (p:ℤ)^m])
    (h : localTest p ts m x y = true) : Out X Y p := by
  have pos (i : ℕ) (_ : i < 48) : expr X Y (axis i) ≠ 0 := by
    rw [← line_value gap le]
    exact_mod_cast (positive_vals gap le i).ne'
  apply outputGood hp gap le
  rcases Bool.or_eq_true_iff.mp h with ha | hb
  · obtain ⟨t,_,ht⟩ := List.any_eq_true.mp ha
    have h1 := (Bool.and_eq_true_iff.mp ht).2
    split at h1
    · exact testHigh_sound hp hm (by omega) (by rw [one_mul,eq]) hy hx
        (fun w => by simp only [flipF,if_true,expr];ring) pos h1
    · exact testHigh_sound hp hm (by omega) (by rw [one_mul,eq]) hx hy
        (fun _ => rfl) pos h1
  · refine prof_sound ?_ (Bool.and_eq_true_iff.mp hb).2
    intro i hi hk
    exact res_sound hp hm hx hy eq _ (pos i hi) hk

def job (p : ℕ) (x y : ℤ) (ts : List Aim) (fuel : ℕ) :=
  Tree p (localTest p ts) fuel 1 x y

lemma job_sound {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7 ≤ Y) (le : Y+4 ≤ 2*X) (eq : F Y = 4*F X)
    {x y : ℤ} {ts : List Aim} {fuel : ℕ}
    (hx : (X:ℤ) ≡ x [ZMOD (p:ℤ)]) (hy : (Y:ℤ) ≡ y [ZMOD (p:ℤ)])
    (h : job p x y ts fuel = true) : Out X Y p := by
  rw [← pow_one (p:ℤ)] at hx hy
  obtain ⟨m,a,b,hm,h1,h2,h3⟩ := tree_sound eq hx hy h
  exact test_sound hp hm gap le eq h1 h2 h3

end OMA.Exc

namespace OMA.Exc

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_0_0 : job 7 0 0 [⟨0,0,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_0_1 : job 7 0 1 [⟨0,1,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_0_2 : job 7 0 2 [⟨0,2,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_0_3 : job 7 0 3 [⟨0,3,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_0_4 : job 7 0 4 [⟨0,-3,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_0_5 : job 7 0 5 [⟨0,-2,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_0_6 : job 7 0 6 [⟨0,-1,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_1_0 : job 7 1 0 [⟨1,0,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_1_1 : job 7 1 1 [⟨1,1,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_1_2 : job 7 1 2 [⟨1,2,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_1_3 : job 7 1 3 [⟨1,3,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_1_4 : job 7 1 4 [⟨1,-3,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_1_5 : job 7 1 5 [⟨1,-2,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_1_6 : job 7 1 6 [⟨1,-1,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_2_0 : job 7 2 0 [⟨2,0,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_2_1 : job 7 2 1 [⟨2,1,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_2_2 : job 7 2 2 [⟨2,2,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_2_3 : job 7 2 3 [⟨2,3,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_2_4 : job 7 2 4 [⟨2,-3,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_2_5 : job 7 2 5 [⟨2,-2,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_2_6 : job 7 2 6 [⟨2,-1,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_3_0 : job 7 3 0 [⟨3,0,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_3_1 : job 7 3 1 [⟨3,1,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_3_2 : job 7 3 2 [⟨3,2,1,false,3⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_3_3 : job 7 3 3 [⟨3,3,1,false,3⟩,⟨8,-13,5,false,4⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_3_4 : job 7 3 4 [⟨3,-3,1,false,2⟩,⟨16,19,3,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_3_5 : job 7 3 5 [⟨3,-2,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_3_6 : job 7 3 6 [⟨3,-1,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_4_0 : job 7 4 0 [⟨-3,0,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_4_1 : job 7 4 1 [⟨-3,1,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_4_2 : job 7 4 2 [⟨-3,2,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_4_3 : job 7 4 3 [⟨-3,3,1,false,2⟩,⟨-16,-19,3,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_4_4 : job 7 4 4 [⟨-3,-3,1,false,3⟩,⟨-8,13,5,false,4⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_4_5 : job 7 4 5 [⟨-3,-2,1,false,3⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_4_6 : job 7 4 6 [⟨-3,-1,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_5_0 : job 7 5 0 [⟨-2,0,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_5_1 : job 7 5 1 [⟨-2,1,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_5_2 : job 7 5 2 [⟨-2,2,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_5_3 : job 7 5 3 [⟨-2,3,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_5_4 : job 7 5 4 [⟨-2,-3,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_5_5 : job 7 5 5 [⟨-2,-2,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_5_6 : job 7 5 6 [⟨-2,-1,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_6_0 : job 7 6 0 [⟨-1,0,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_6_1 : job 7 6 1 [⟨-1,1,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_6_2 : job 7 6 2 [⟨-1,2,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_6_3 : job 7 6 3 [⟨-1,3,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_6_4 : job 7 6 4 [⟨-1,-3,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_6_5 : job 7 6 5 [⟨-1,-2,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_6_6 : job 7 6 6 [⟨-1,-1,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_0_2 : job 11 0 2 [⟨0,2,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_0_3 : job 11 0 3 [⟨0,3,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_0_9 : job 11 0 9 [⟨0,-2,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_1_0 : job 11 1 0 [⟨1,0,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_1_2 : job 11 1 2 [⟨1,2,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_1_3 : job 11 1 3 [⟨1,3,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_2_1 : job 11 2 1 [⟨2,1,1,false,1⟩,⟨-16,-19,3,false,2⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_2_8 : job 11 2 8 [⟨2,-3,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_3_1 : job 11 3 1 [⟨3,1,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_3_2 : job 11 3 2 [⟨3,2,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_3_8 : job 11 3 8 [⟨3,-3,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_3_9 : job 11 3 9 [⟨3,-2,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_3_10 : job 11 3 10 [⟨3,-1,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_5_7 : job 11 5 7 [⟨-8,13,5,true,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_6_4 : job 11 6 4 [⟨8,-13,5,true,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_8_1 : job 11 8 1 [⟨-3,1,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_8_3 : job 11 8 3 [⟨-3,3,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_8_9 : job 11 8 9 [⟨-3,-2,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_8_10 : job 11 8 10 [⟨-3,-1,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_9_1 : job 11 9 1 [⟨-2,1,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_9_3 : job 11 9 3 [⟨-2,3,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_9_10 : job 11 9 10 [⟨-2,-1,1,false,1⟩,⟨16,19,3,false,2⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_10_0 : job 11 10 0 [⟨-1,0,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_10_8 : job 11 10 8 [⟨-1,-3,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_10_9 : job 11 10 9 [⟨-1,-2,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_13_1_0 : job 13 1 0 [⟨1,0,1,false,2⟩,⟨-8,13,5,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_13_1_2 : job 13 1 2 [⟨1,2,1,false,1⟩,⟨16,19,3,false,2⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_13_1_3 : job 13 1 3 [⟨1,3,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_13_3_12 : job 13 3 12 [⟨3,-1,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_13_10_1 : job 13 10 1 [⟨-3,1,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_13_12_0 : job 13 12 0 [⟨-1,0,1,false,2⟩,⟨8,-13,5,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_13_12_2 : job 13 12 2 [⟨-1,2,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_13_12_10 : job 13 12 10 [⟨-1,-3,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_13_12_11 : job 13 12 11 [⟨-1,-2,1,false,1⟩,⟨-16,-19,3,false,2⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_17_1_14 : job 17 1 14 [⟨1,-3,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_17_2_0 : job 17 2 0 [⟨2,0,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_17_3_1 : job 17 3 1 [⟨3,1,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_17_5_11 : job 17 5 11 [⟨8,-13,5,true,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_17_6_5 : job 17 6 5 [⟨-16,-19,3,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_17_11_12 : job 17 11 12 [⟨16,19,3,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_17_12_6 : job 17 12 6 [⟨-8,13,5,true,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_17_14_16 : job 17 14 16 [⟨-3,-1,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_17_15_0 : job 17 15 0 [⟨-2,0,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_17_16_3 : job 17 16 3 [⟨-1,3,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_19_1_0 : job 19 1 0 [⟨1,0,1,false,1⟩,⟨-16,-19,3,false,2⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_19_1_16 : job 19 1 16 [⟨1,-3,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_19_2_17 : job 19 2 17 [⟨2,-2,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_19_3_2 : job 19 3 2 [⟨3,2,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_19_6_14 : job 19 6 14 [⟨-8,13,5,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_19_13_5 : job 19 13 5 [⟨8,-13,5,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_19_16_17 : job 19 16 17 [⟨-3,-2,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_19_17_2 : job 19 17 2 [⟨-2,2,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_19_18_0 : job 19 18 0 [⟨-1,0,1,false,1⟩,⟨16,19,3,false,2⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_19_18_3 : job 19 18 3 [⟨-1,3,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_23_3_0 : job 23 3 0 [⟨3,0,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_23_3_21 : job 23 3 21 [⟨3,-2,1,false,2⟩,⟨-8,13,5,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_23_20_0 : job 23 20 0 [⟨-3,0,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_23_20_2 : job 23 20 2 [⟨-3,2,1,false,2⟩,⟨8,-13,5,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_29_10_20 : job 29 10 20 [⟨-8,13,5,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_29_14_13 : job 29 14 13 [⟨-16,-19,3,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_29_15_16 : job 29 15 16 [⟨16,19,3,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_29_19_9 : job 29 19 9 [⟨8,-13,5,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_31_5_4 : job 31 5 4 [⟨-16,-19,3,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_31_14_16 : job 31 14 16 [⟨8,-13,5,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_31_17_15 : job 31 17 15 [⟨-8,13,5,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_31_26_27 : job 31 26 27 [⟨16,19,3,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_37_2_0 : job 37 2 0 [⟨2,0,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_37_35_0 : job 37 35 0 [⟨-2,0,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_41_19_20 : job 41 19 20 [⟨16,19,3,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_41_22_21 : job 41 22 21 [⟨-16,-19,3,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_43_2_0 : job 43 2 0 [⟨2,0,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_43_41_0 : job 43 41 0 [⟨-2,0,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_59_3_1 : job 59 3 1 [⟨3,1,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_59_22_38 : job 59 22 38 [⟨-8,13,5,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_59_37_21 : job 59 37 21 [⟨8,-13,5,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_59_56_58 : job 59 56 58 [⟨-3,-1,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_61_3_60 : job 61 3 60 [⟨3,-1,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_61_58_1 : job 61 58 1 [⟨-3,1,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_79_3_0 : job 79 3 0 [⟨3,0,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_79_76_0 : job 79 76 0 [⟨-3,0,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_137_29_107 : job 137 29 107 [⟨8,-13,5,true,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_137_108_30 : job 137 108 30 [⟨-8,13,5,true,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_263_93_94 : job 263 93 94 [⟨16,19,3,true,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_263_170_169 : job 263 170 169 [⟨-16,-19,3,true,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11953_3979_3978 : job 11953 3979 3978 [⟨-16,-19,3,true,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11953_7974_7975 : job 11953 7974 7975 [⟨16,19,3,true,1⟩] 0 = true := by decide +kernel

end OMA.Exc

namespace OMA.Exc
open Finset

def Witness (X Y p : ℕ) : Prop :=
  ∃ (R:ℕ) (s C:ℤ) (I:ℕ→ℕ) (U:ℕ→ℤ),
    let Z:=s*(Y:ℤ)
    let T:=s^7*(4*((X*(X^2-1)*(X^2-4)*(X^2-9):ℕ):ℤ))
    0<R∧p∣R∧¬ (p:ℤ)∣s∧(p:ℤ)∣Z-C∧¬ (p:ℤ)∣(7*C^6-70*s^2*C^4+147*s^4*C^2-36*s^6)∧
    (R:ℤ)^4∣C*(C^2-s^2)*(C^2-4*s^2)*(C^2-9*s^2)-T∧
    (∀ i<48, I i<4∧¬ (p:ℤ)∣U i∧
      ∃ A b:ℤ, s*((vals X Y).getD i 1:ℤ)=(R:ℤ)^(I i)*A+(Z-C)*b∧A≡s*U i [ZMOD (p:ℤ)])∧
    ∀ t∈([maskA,maskB]:List ℕ), ∃ z:ℤ, z.gcd p=1∧
    (∏ i∈range 48, ∏ j∈range (i+1), if t.testBit (i*(i+1)/2+j) then
      (-1)^(I i*I j)*U i^(I j)*U j^(I i) else (1:ℤ))%p=
      z^2%p

private def input (X : ℕ) : ℤ := 4 * ((X*(X^2-1)*(X^2-4)*(X^2-9) : ℕ) : ℤ)

private lemma input_eq {X : ℕ} (lo : 11 ≤ X) :
    input X = 4 * ((X:ℤ)*((X:ℤ)^2-1)*((X:ℤ)^2-4)*((X:ℤ)^2-9)) := by
  have h : 9 ≤ X^2 := by nlinarith
  simp (disch := omega) only [input, Nat.cast_mul, Nat.cast_sub, Nat.cast_pow,
    Nat.cast_one, Nat.cast_ofNat]

private lemma notDvd {p : ℕ} {v : ℤ} (h : (v : ZMod p) ≠ 0) : ¬ (p:ℤ) ∣ v :=
  fun e => h ((ZMod.intCast_zmod_eq_zero_iff_dvd v p).mpr e)

def jet (c0 c1 c2 c3 r : ℤ) := c0+c1*r+c2*r^2+c3*r^3

private def jetD1 (s t : ℤ) := 7*t^6-70*s^2*t^4+147*s^4*t^2-36*s^6
private def jetD2 (s t : ℤ) := 21*t^5-140*s^2*t^3+147*s^4*t
private def jetD3 (s t : ℤ) := 35*t^4-140*s^2*t^2+49*s^4

def jetsOK (a d h c0 c1 c2 c3 : ℤ) : Bool :=
  decide (HF (d*h) c0 = 4*h^7*HF d a ∧
    c1*jetD1 (d*h) c0 = 4*h^7*jetD1 d a ∧
    c2*jetD1 (d*h) c0+c1^2*jetD2 (d*h) c0 = 4*h^7*jetD2 d a ∧
    c3*jetD1 (d*h) c0+2*c1*c2*jetD2 (d*h) c0+c1^3*jetD3 (d*h) c0 =
      4*h^7*jetD3 d a)

-- Keep the increment v independent until the fourth-order remainder is removed.
private lemma jetTaylor (s t v r : ℤ) :
    ∃ q : ℤ, HF s (t+r*v) = HF s t + v*jetD1 s t*r + v^2*jetD2 s t*r^2 +
      v^3*jetD3 s t*r^3 + r^4*q := by
  refine ⟨v^4*(35*t^3-70*s^2*t+(21*t^2-14*s^2)*(r*v)+7*t*(r*v)^2+(r*v)^3), ?_⟩
  unfold HF jetD1 jetD2 jetD3
  ring

private lemma jetCompose (s c0 c1 c2 c3 r : ℤ) :
    ∃ q : ℤ, HF s (jet c0 c1 c2 c3 r) =
      jet (HF s c0) (c1*jetD1 s c0)
        (c2*jetD1 s c0+c1^2*jetD2 s c0)
        (c3*jetD1 s c0+2*c1*c2*jetD2 s c0+c1^3*jetD3 s c0) r + r^4*q := by
  let v := c1+c2*r+c3*r^2
  obtain ⟨q,hq⟩ := jetTaylor s c0 v r
  refine ⟨q + jetD2 s c0*(2*c1*c3+c2^2+2*c2*c3*r+c3^2*r^2) +
    jetD3 s c0*(c2+c3*r)*(v^2+v*c1+c1^2), ?_⟩
  rw [show jet c0 c1 c2 c3 r = c0+r*v by unfold jet v; ring, hq]
  unfold jet v
  ring

lemma jetsLift (a d h c0 c1 c2 c3 X r : ℤ) (hr : d*X=a+r)
    (ok : jetsOK a d h c0 c1 c2 c3 = true) :
    r^4 ∣ HF (d*h) (jet c0 c1 c2 c3 r) -
      (d*h)^7 * (4*(X*(X^2-1)*(X^2-4)*(X^2-9))) := by
  unfold jetsOK at ok
  obtain ⟨h0,h1,h2,h3⟩ := of_decide_eq_true ok
  obtain ⟨u,hu⟩ := jetCompose (d*h) c0 c1 c2 c3 r
  obtain ⟨v,hv⟩ := jetTaylor d a 1 r
  simp only [mul_one, one_pow, one_mul] at hv
  have hs : (d*h)^7 * (4*(X*(X^2-1)*(X^2-4)*(X^2-9))) = 4*h^7*HF d (a+r) := by
    rw [← hr]
    unfold HF
    ring
  rw [hu, h0, h1, h2, h3, hs, hv]
  refine ⟨u-4*h^7*v, ?_⟩
  unfold jet
  ring

def maskZ (t : ℕ) (I : ℕ → ℕ) (A : ℕ → ℤ) : ℤ :=
  Nat.rec (motive := fun _ => ℤ) 1 (fun i r =>
    r * Nat.rec (motive := fun _ => ℤ) 1 (fun j q =>
      if t.testBit (i*(i+1)/2+j) then
        q * ((-1)^(I i*I j)*A i^(I j)*A j^(I i))
      else q) (i+1)) 48

private lemma maskFold (n : ℕ) (f : ℕ → ℤ) :
    Nat.rec (motive := fun _ => ℤ) 1 (fun i r => r * f i) n =
      ∏ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ, ← ih]

private lemma maskFoldIf (n : ℕ) (b : ℕ → Bool) (f : ℕ → ℤ) :
    Nat.rec (motive := fun _ => ℤ) 1 (fun j q => if b j then q * f j else q) n =
      ∏ j ∈ range n, if b j then f j else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ← ih]
    cases h : b n <;> simp [h]

private lemma maskZ_eq (t : ℕ) (I : ℕ → ℕ) (A : ℕ → ℤ) :
    maskZ t I A =
      (∏ i ∈ range 48, ∏ j ∈ range (i+1), if t.testBit (i*(i+1)/2+j) then
        (-1)^(I i*I j)*A i^(I j)*A j^(I i) else (1:ℤ)) := by
  unfold maskZ
  rw [maskFold]
  refine prod_congr rfl fun i _ => ?_
  exact maskFoldIf (i+1) (fun j => t.testBit (i*(i+1)/2+j))
    (fun j => (-1)^(I i*I j)*A i^(I j)*A j^(I i))

private def SqScale (p : ℕ) (a b : ℤ) : Prop :=
  (b : ZMod p) ≠ 0 ∧ ∃ q : ZMod p, q ≠ 0 ∧ (a : ZMod p) = q^2 * (b : ZMod p)

private lemma SqScale.self {p : ℕ} [Fact p.Prime] {a : ℤ}
    (h : (a : ZMod p) ≠ 0) : SqScale p a a :=
  ⟨h, 1, one_ne_zero, by simp⟩

private lemma SqScale.mul {p : ℕ} [Fact p.Prime] {a b c d : ℤ}
    (h : SqScale p a b) (k : SqScale p c d) : SqScale p (a*c) (b*d) := by
  obtain ⟨hb, q, hq, eq⟩ := h
  obtain ⟨hd, r, hr, er⟩ := k
  refine ⟨?_, q*r, mul_ne_zero hq hr, ?_⟩
  · rw [Int.cast_mul]
    exact mul_ne_zero hb hd
  · rw [Int.cast_mul, Int.cast_mul, eq, er, mul_pow]
    ac_rfl

private lemma SqScale.pow {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (h : SqScale p a b) (n : ℕ) : SqScale p (a^n) (b^n) := by
  obtain ⟨hb, q, hq, eq⟩ := h
  refine ⟨?_, q^n, pow_ne_zero _ hq, ?_⟩
  · rw [Int.cast_pow]
    exact pow_ne_zero _ hb
  · rw [Int.cast_pow, Int.cast_pow, eq, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 2 n]

private lemma SqScale.prod {p : ℕ} [Fact p.Prime] (n : ℕ) (f g : ℕ → ℤ)
    (h : ∀ i < n, SqScale p (f i) (g i)) :
    SqScale p (∏ i ∈ range n, f i) (∏ i ∈ range n, g i) := by
  induction n with
  | zero =>
    rw [range_zero, prod_empty, prod_empty]
    exact SqScale.self (by simp)
  | succ n ih =>
    rw [prod_range_succ, prod_range_succ]
    exact (ih fun i hi => h i (Nat.lt_succ_of_lt hi)).mul (h n (Nat.lt_succ_self n))

lemma maskMany {p : ℕ} [Fact p.Prime] (t : ℕ) (I : ℕ → ℕ) (A U : ℕ → ℤ)
    (v w : ℤ) (hv : ¬ (p:ℤ) ∣ v) (hu : ∀ i < 48, ¬ (p:ℤ) ∣ U i)
    (ha : ∀ i < 48, A i ≡ v^2 * U i [ZMOD (p:ℤ)]) (hw : maskZ t I A = w^2) :
    ∃ z : ℤ, z.gcd p = 1 ∧
      (∏ i ∈ range 48, ∏ j ∈ range (i+1), if t.testBit (i*(i+1)/2+j) then
        (-1)^(I i*I j)*U i^(I j)*U j^(I i) else (1:ℤ)) % p = z^2 % p := by
  have hscale (i : ℕ) (hi : i < 48) : SqScale p (A i) (U i) := by
    refine ⟨fun h => hu i hi ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h),
      (v : ZMod p), fun h => hv ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h), ?_⟩
    have e := (ZMod.intCast_eq_intCast_iff _ _ p).mpr (ha i hi)
    rw [Int.cast_mul, Int.cast_pow] at e
    exact e
  have hs : SqScale p (maskZ t I A) (maskZ t I U) := by
    rw [maskZ_eq, maskZ_eq]
    refine SqScale.prod _ _ _ fun i hi => SqScale.prod _ _ _ fun j hj => ?_
    split
    · have hn : SqScale p (-1) (-1) := SqScale.self (by simp)
      exact ((hn.pow _).mul ((hscale i hi).pow _)).mul
        ((hscale j (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hj) hi)).pow _)
    · exact SqScale.self (by simp)
  obtain ⟨hne, q, hq, e⟩ := hs
  rw [hw, Int.cast_pow] at e
  let r := (w : ZMod p) / q
  have hr : r^2 = (maskZ t I U : ZMod p) := by
    unfold r
    rw [div_pow, div_eq_iff (pow_ne_zero _ hq), e, mul_comm]
  have rn : r ≠ 0 := by
    intro h
    exact hne (by rw [← hr, h, sq, zero_mul])
  have hn : ¬ p ∣ r.val := by
    intro h
    exact rn ((ZMod.natCast_zmod_val r).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr h))
  have cop : Nat.Coprime p r.val := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hn
  refine ⟨(r.val : ℤ), ?_, ?_⟩
  · rw [Int.gcd_natCast_natCast]
    exact cop.symm.gcd_eq_one
  · rw [← maskZ_eq]
    apply (ZMod.intCast_eq_intCast_iff' _ _ p).mp
    rw [Int.cast_pow, Int.cast_natCast, ZMod.natCast_zmod_val, hr]

structure Pt where
  a : ℤ
  b : ℤ
  d : ℤ
  h : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  v : ℤ
  w : ℤ
  z : ℤ
  sc : ℕ

private def coeff (g : Pt) (i : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  let l := forms.getD i (0,0,1)
  (g.h*(l.1*g.a + l.2.2*g.d) + l.2.1*(g.h*g.b), g.h*l.1+l.2.1*g.c1, l.2.1*g.c2, l.2.1*g.c3)

private def ord4 (q : ℤ × ℤ × ℤ × ℤ) : ℕ :=
  if q.1 = 0 then if q.2.1 = 0 then if q.2.2.1 = 0 then 3 else 2 else 1 else 0

private def top4 (q : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  if q.1 = 0 then if q.2.1 = 0 then if q.2.2.1 = 0 then q.2.2.2 else q.2.2.1 else q.2.1 else q.1

private def ind (g : Pt) (i : ℕ) := ord4 (coeff g i)
private def lead (g : Pt) (i : ℕ) := top4 (coeff g i)

private def good (g : Pt) (z : ℤ) := g.sc^61 % z.natAbs = 0

def valid (g : Pt) : Prop :=
  0 < g.d ∧ g.a < g.d*11 ∧ g.d*g.h = g.v^2 ∧
  jetsOK g.a g.d g.h (g.h*g.b) g.c1 g.c2 g.c3 = true ∧
  good g g.v ∧ good g (HD (g.d*g.h) (g.h*g.b)) ∧
  (List.range 48).all (fun i => g.sc^61 % (lead g i).natAbs == 0) = true ∧
  maskZ maskA (ind g) (lead g) = g.w^2 ∧ maskZ maskB (ind g) (lead g) = g.z^2

private lemma good_ne {p : ℕ} [Fact p.Prime] {g : Pt}
    (ok : (g.sc : ZMod p) ≠ 0) {z : ℤ} (hz : good g z) : (z : ZMod p) ≠ 0 := by
  intro e
  have h : (p:ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e
  have h' : p ∣ z.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr h
  have hv := (ZMod.natCast_eq_zero_iff _ p).mpr
    (dvd_trans h' (Nat.dvd_of_mod_eq_zero (show g.sc^61 % z.natAbs = 0 from hz)))
  rw [Nat.cast_pow] at hv
  exact pow_ne_zero 61 ok hv

private lemma split_four {p : ℕ} (a b c d r : ℤ) (hr : (r : ZMod p) = 0) :
    let q := (a,b,c,d)
    ord4 q < 4 ∧ ∃ A : ℤ, jet a b c d r = r^(ord4 q)*A ∧
      A ≡ top4 q [ZMOD (p:ℤ)] := by
  dsimp only [ord4, top4]
  by_cases ha : a = 0
  · subst a
    simp only [if_true]
    by_cases hb : b = 0
    · subst b
      simp only [if_true]
      by_cases hc : c = 0
      · subst c
        simp only [if_true]
        exact ⟨by decide, d, by unfold jet; ring, Int.ModEq.refl _⟩
      · simp only [if_neg hc]
        refine ⟨by decide, c+d*r, by unfold jet; ring, ?_⟩
        apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
        simp [hr]
    · simp only [if_neg hb]
      refine ⟨by decide, b+c*r+d*r^2, by unfold jet; ring, ?_⟩
      apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
      simp [hr]
  · simp only [if_neg ha]
    refine ⟨by decide, jet a b c d r, by ring, ?_⟩
    apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
    simp [jet, hr]

private lemma expand_form {X Y p : ℕ} (gap : X+7 ≤ Y) (le : Y+4 ≤ 2*X)
    (g : Pt) (r : ℤ) (hx : g.d*X = g.a+r) (hr : (r : ZMod p) = 0) (i : ℕ) :
    let C := jet (g.h*g.b) g.c1 g.c2 g.c3 r
    ind g i < 4 ∧ ∃ A b : ℤ, g.d*g.h*((vals X Y).getD i 1:ℤ) =
      r^(ind g i)*A + (g.d*g.h*Y-C)*b ∧ A ≡ lead g i [ZMOD (p:ℤ)] := by
  let q := coeff g i
  let l := forms.getD i (0,0,1)
  obtain ⟨hi, A, hA, ha⟩ := split_four q.1 q.2.1 q.2.2.1 q.2.2.2 r hr
  refine ⟨hi, A, l.2.1, ?_, ha⟩
  change jet q.1 q.2.1 q.2.2.1 q.2.2.2 r = r^(ind g i)*A at hA
  rw [← hA, line_value gap le]
  have eq : g.a = g.d*X-r := by omega
  dsimp only [q, coeff, l, jet, expr, axis]
  rw [eq]
  ring


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma rational {X Y p : ℕ} [Fact p.Prime] (gap : X+7 ≤ Y)
    (le : Y+4 ≤ 2*X) (g : Pt) (ok : (g.sc : ZMod p) ≠ 0) (hc : valid g)
    (hx : (g.d : ZMod p)*X = (g.a : ZMod p))
    (hy : (g.d : ZMod p)*Y = (g.b : ZMod p)) : Witness X Y p := by
  obtain ⟨hd, hb, hs, hj, hv, hf, hU, hw, hz⟩ := hc
  have lo : 11 ≤ X := by omega
  let r := g.d*X - g.a
  have rp : 0 < r := by
    have hl : (11 : ℤ) ≤ X := by exact_mod_cast lo
    exact sub_pos.mpr (hb.trans_le (mul_le_mul_of_nonneg_left hl hd.le))
  have rx : g.d*X = g.a + r := by unfold r; ring
  have hr : (r : ZMod p) = 0 := by simp only [r, Int.cast_sub, Int.cast_mul,
    Int.cast_natCast, hx, sub_self]
  have nr : (r.toNat : ℤ) = r := Int.toNat_of_nonneg rp.le
  have pr : p ∣ r.toNat := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Int.cast_natCast] using (show ((r.toNat : ℤ) : ZMod p) = 0 by rw [nr, hr])
  let s := g.d * g.h
  let C := jet (g.h*g.b) g.c1 g.c2 g.c3 r
  have nv := good_ne ok hv
  have ns : (s : ZMod p) ≠ 0 := by rw [show s = g.v^2 from hs, Int.cast_pow]; exact pow_ne_zero _ nv
  have c : (C : ZMod p) = ((g.h*g.b : ℤ) : ZMod p) := by simp [C, jet, hr]
  have zc : (p:ℤ) ∣ s*Y-C := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub, c, Int.cast_mul, Int.cast_natCast, Int.cast_mul, Int.cast_mul, ← hy]
    ring
  have dd : ¬ (p:ℤ) ∣ HD s C := by
    apply notDvd
    have eq : ((HD s C : ℤ) : ZMod p) = ((HD s (g.h*g.b) : ℤ) : ZMod p) := by
      simp only [HD, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, c, Int.cast_ofNat]
    rw [eq]
    exact good_ne ok hf
  have du : r^4 ∣ HF s C - s^7 * input X := by
    rw [input_eq lo]
    exact jetsLift g.a g.d g.h (g.h*g.b) g.c1 g.c2 g.c3 X r rx hj
  let U := fun i : ℕ => (((lead g i : ZMod p) / (s : ZMod p)).val : ℤ)
  have castU (i : ℕ) : (U i : ZMod p) = (lead g i : ZMod p) / (s : ZMod p) := by
    simp only [U, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hu (i : ℕ) (hi : i < 48) : ¬ (p:ℤ) ∣ U i := by
    apply notDvd
    rw [castU]
    apply div_ne_zero _ ns
    exact good_ne ok (show good g (lead g i) from
      eq_of_beq (List.all_eq_true.mp hU i (List.mem_range.mpr hi)))
  have ha (i : ℕ) : lead g i ≡ s*U i [ZMOD (p:ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
    rw [Int.cast_mul, castU, mul_div_cancel₀ _ ns]
  refine ⟨r.toNat, s, C, ind g, U, by omega, pr, notDvd ns, zc, dd, ?_, ?_, ?_⟩
  · rw [nr]
    exact du
  · intro i hi
    obtain ⟨lt, A, b, eq, mod⟩ := expand_form gap le g r rx hr i
    refine ⟨lt, hu i hi, A, b, ?_, mod.trans (ha i)⟩
    rw [nr]
    exact eq
  · intro t ht
    have hh (i : ℕ) (_ : i < 48) : lead g i ≡ g.v^2*U i [ZMOD (p:ℤ)] := by
      rw [← hs]
      exact ha i
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact maskMany maskA (ind g) (lead g) U g.v g.w (notDvd nv) hu hh hw
    · exact maskMany maskB (ind g) (lead g) U g.v g.z (notDvd nv) hu hh hz

private lemma pt_clear {p : ℕ} [Fact p.Prime] (hp : 5 < p) {g : Pt}
    (h : (g.sc : ZMod p) = 0) (t : ℕ) (e : g.sc = 2*3*5*t) : p ∣ t := by
  have pp : Nat.Prime p := Fact.out
  have q := (ZMod.natCast_eq_zero_iff _ _).mp h
  rw [e, pp.dvd_mul, pp.dvd_mul, pp.dvd_mul] at q
  rcases q with ((h2 | h3) | h5) | ht
  · have := Nat.le_of_dvd (by decide : 0 < 2) h2
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 3) h3
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 5) h5
    omega
  · exact ht

private lemma pt_prime7 : Nat.Prime 7 := by decide +kernel
private lemma pt_prime11 : Nat.Prime 11 := by decide +kernel
private lemma pt_prime13 : Nat.Prime 13 := by decide +kernel
private lemma pt_prime17 : Nat.Prime 17 := by decide +kernel
private lemma pt_prime19 : Nat.Prime 19 := by decide +kernel
private lemma pt_prime23 : Nat.Prime 23 := by decide +kernel
private lemma pt_prime29 : Nat.Prime 29 := by decide +kernel
private lemma pt_prime31 : Nat.Prime 31 := by decide +kernel
private lemma pt_prime37 : Nat.Prime 37 := by decide +kernel
private lemma pt_prime41 : Nat.Prime 41 := by decide +kernel
private lemma pt_prime43 : Nat.Prime 43 := by decide +kernel
private lemma pt_prime59 : Nat.Prime 59 := by decide +kernel
private lemma pt_prime61 : Nat.Prime 61 := by decide +kernel
private lemma pt_prime79 : Nat.Prime 79 := by decide +kernel
private lemma pt_prime137 : Nat.Prime 137 := by decide +kernel
private lemma pt_prime263 : Nat.Prime 263 := by decide +kernel
private lemma pt_prime11953 : Nat.Prime 11953 := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨by decide, fun m lo hi => ?_⟩
  have chk : ∀ i ≤ Nat.sqrt 11953, 2 ≤ i → ¬ i ∣ 11953 := by decide +kernel
  exact chk m hi lo

def pt0 : Pt :=
  ⟨(-3), (-3), 1, 225, 900, 6615, 99204, 15, 0x32b08900d351f0755a414727421646fd3bc955e225340945744bbd4dc00000, 0x13f605f8b7556f97b80e99563ed56b75ec5f040ad9b87b02b04230e659f160ba3c36072000, 210⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt0_valid : valid pt0 := by
  unfold valid good
  decide +kernel

lemma pt0_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt0.sc : ZMod p) = 0) :
    p = 7 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7) (by decide +kernel)
  simp only [Nat.prime_dvd_prime_iff_eq pp pt_prime7] at d
  exact d

def pt1 : Pt :=
  ⟨(-3), (-2), 1, 225, (-5400), 179550, (-12342540), 15, 0xe7b2508655d9b854bc7372961dcbdfe6dcc0035e5a667b8788f000, 0x8962ba51a43b45b6149864221e8224d489e0fbbc00, 43890⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt1_valid : valid pt1 := by
  unfold valid good
  decide +kernel

lemma pt1_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt1.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 ∨ p = 19 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11*(19))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11,
      Nat.prime_dvd_prime_iff_eq pp pt_prime19] at d
  exact d

def pt2 : Pt :=
  ⟨(-3), (-1), 1, 9, 540, 17577, 3499608, 3, 0x2696dc33784bd7c7169e1a4c00, 0x6301835e9ad8000a00, 2316930⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt2_valid : valid pt2 := by
  unfold valid good
  decide +kernel

lemma pt2_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt2.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 ∨ p = 17 ∨ p = 59 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11*(17*(59)))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11,
      Nat.prime_dvd_prime_iff_eq pp pt_prime17,
      Nat.prime_dvd_prime_iff_eq pp pt_prime59] at d
  exact d

def pt3 : Pt :=
  ⟨(-3), 0, 1, 9, (-720), 1764, (-6273624), 3, 0xdd02ed26c83e025cf5e6969c00, 0xb6ac36f3a5819eb0199ca10e000, 381570⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt3_valid : valid pt3 := by
  unfold valid good
  decide +kernel

lemma pt3_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt3.sc : ZMod p) = 0) :
    p = 7 ∨ p = 23 ∨ p = 79 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(23*(79))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime23,
      Nat.prime_dvd_prime_iff_eq pp pt_prime79] at d
  exact d

def pt4 : Pt :=
  ⟨(-3), 1, 1, 9, 540, (-20223), 3684828, 3, 0x35b0524fe59a69576c3b800, 0x11f4b3f7df39bedd3e00, 1831830⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt4_valid : valid pt4 := by
  unfold valid good
  decide +kernel

lemma pt4_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt4.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 61 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11*(13*(61)))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11,
      Nat.prime_dvd_prime_iff_eq pp pt_prime13,
      Nat.prime_dvd_prime_iff_eq pp pt_prime61] at d
  exact d

def pt5 : Pt :=
  ⟨(-3), 2, 1, 225, (-5400), (-153090), (-10712604), 15, 0xdc5356fd4e6cb2561deb971892efc83a927aca258de6800, 0x23b905868414555c9a0c2df80ff8833199c0, 4830⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt5_valid : valid pt5 := by
  unfold valid good
  decide +kernel

lemma pt5_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt5.sc : ZMod p) = 0) :
    p = 7 ∨ p = 23 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(23)) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime23] at d
  exact d

def pt6 : Pt :=
  ⟨(-3), 3, 1, 225, 900, (-11025), 185640, 15, 0x406f1762c6cd8fa1050db9636ce185bcd956975511616e8000, 0xe0a764bc74af9342616c6576a0dc0af12be00, 2310⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt6_valid : valid pt6 := by
  unfold valid good
  decide +kernel

lemma pt6_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt6.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11)) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11] at d
  exact d

def pt7 : Pt :=
  ⟨(-2), (-3), 1, 72900, (-48600), 141750, (-394485), 270, 0x923e39af1ff0c7171a2d5ac7d4ddfe83dde264146b126ce43c927e9ff509b9740000000000, 0x4066e1c89feee9e5f0bc1987e3bba6c525f033d1e79461c00000000, 210⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt7_valid : valid pt7 := by
  unfold valid good
  decide +kernel

lemma pt7_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt7.sc : ZMod p) = 0) :
    p = 7 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7) (by decide +kernel)
  simp only [Nat.prime_dvd_prime_iff_eq pp pt_prime7] at d
  exact d

def pt8 : Pt :=
  ⟨(-2), (-2), 1, 900, 3600, 13860, 164346, 30, 0x6ce144a337bde4186bce4fd4fac1023d547ce0dc758c8cd103b8000000000000, 0x7358d3a24e18e49943b58a0523781901ab518bae69235a8077008b80000000000000, 210⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt8_valid : valid pt8 := by
  unfold valid good
  decide +kernel

lemma pt8_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt8.sc : ZMod p) = 0) :
    p = 7 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7) (by decide +kernel)
  simp only [Nat.prime_dvd_prime_iff_eq pp pt_prime7] at d
  exact d

def pt9 : Pt :=
  ⟨(-2), (-1), 1, 36, (-360), 2562, (-71743), 6, 0x2869dc5edcef8b674e9c44800000000000000, 0x40f346bd07a58dc17532006000000000000000, 2310⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt9_valid : valid pt9 := by
  unfold valid good
  decide +kernel

lemma pt9_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt9.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11)) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11] at d
  exact d

def pt10 : Pt :=
  ⟨(-2), 0, 1, 729, 9720, (-12474), 2348031, 27, 0x8df4ad4a58073ca51ecb30da3687f35fdb247164b4078fa84e38abba22039ec300, 0x107298440350de80808a154a8bf1dffc5de0525a41bb2de5e690566000, 5679870⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt10_valid : valid pt10 := by
  unfold valid good
  decide +kernel

lemma pt10_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt10.sc : ZMod p) = 0) :
    p = 7 ∨ p = 17 ∨ p = 37 ∨ p = 43 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(17*(37*(43)))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime17,
      Nat.prime_dvd_prime_iff_eq pp pt_prime37,
      Nat.prime_dvd_prime_iff_eq pp pt_prime43] at d
  exact d

def pt11 : Pt :=
  ⟨(-2), 1, 1, 36, (-360), (-1638), (-60963), 6, 0x3c132e1543840f738a85dd01a8e10913600000000000000000000, 0x4926ceb16992fc0ffd019cee9f38000000000000000, 2310⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt11_valid : valid pt11 := by
  unfold valid good
  decide +kernel

lemma pt11_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt11.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11)) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11] at d
  exact d

def pt12 : Pt :=
  ⟨(-2), 2, 1, 900, 3600, (-23100), 259210, 30, 0x3bcf3e54287eaf6bea38349a5e3e45daf08919051a1254da50aaf30000000000000, 0x3a37e3eb21ca796a6d0c816eac2d9d2490a43fd14180000000000, 3990⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt12_valid : valid pt12 := by
  unfold valid good
  decide +kernel

lemma pt12_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt12.sc : ZMod p) = 0) :
    p = 7 ∨ p = 19 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(19)) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime19] at d
  exact d

def pt13 : Pt :=
  ⟨(-2), 3, 1, 72900, (-48600), (-17010), 12999, 270, 0x3ce1f470be395ed67ba51c4ef75c02193b10be6d0ea5d470da38fdcbe8ba59c4628b3b88970c3aaab0000000000000, 0x378b86df9a9d1354d3fef9ed13c2ac667a41b7e78a73faf72fef488edc686cf49380000000000, 2310⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt13_valid : valid pt13 := by
  unfold valid good
  decide +kernel

lemma pt13_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt13.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11)) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11] at d
  exact d

def pt14 : Pt :=
  ⟨(-1), (-3), 1, 11390625, 3037500, 212625, (-3753120), 3375, 0x2b19902e1c48d16c93e9c5e2e6b60b354517ea38846bc8add2676410f4505dc6eb12240dd6dbbfcb402363ac26c904548ac7b274ad8000, 0x4d791dffd7ccbb8579540292471944e3a45e26040, 30030⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt14_valid : valid pt14 := by
  unfold valid good
  decide +kernel

lemma pt14_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt14.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 ∨ p = 13 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11*(13))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11,
      Nat.prime_dvd_prime_iff_eq pp pt_prime13] at d
  exact d

def pt15 : Pt :=
  ⟨(-1), (-2), 1, 140625, (-225000), 593250, (-2408980), 375, 0x15e2055b60fd03a2c00788b9a7b66ec23a0550ec7e91cd85e9b1ba501e1a165bf428f4a48ff090b48b7a4bfa5547914d10fd9518bce8d643ce50e4cc4b4cc000, 0x4c08d0197a5a34c711274f574bfccfd7b7725b01814ccfcb3b17e2e6df09051045c8363414f40ed2379951c729cd4cfdf644bcea27000800, 30030⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt15_valid : valid pt15 := by
  unfold valid good
  decide +kernel

lemma pt15_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt15.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 ∨ p = 13 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11*(13))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11,
      Nat.prime_dvd_prime_iff_eq pp pt_prime13] at d
  exact d

def pt16 : Pt :=
  ⟨(-1), (-1), 1, 9, 36, 63, 924, 3, 0x6794e48edb5ba2e60e0fb3a13682fa331f5d0180000, 0x9e88a8604017ce4a337c0bc5c000, 210⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt16_valid : valid pt16 := by
  unfold valid good
  decide +kernel

lemma pt16_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt16.sc : ZMod p) = 0) :
    p = 7 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7) (by decide +kernel)
  simp only [Nat.prime_dvd_prime_iff_eq pp pt_prime7] at d
  exact d

def pt17 : Pt :=
  ⟨(-1), 0, 1, 729, (-3888), 2268, (-145992), 27, 0x70ee4f71a4d8109f30dcbaccbdbe5cadc02fec7a0cc3dde24bd7c131743495614d9ecbdb96c000, 0x4c7d9b81eb2ec81b46925aed3cc4929a8f266447071b0c000, 570570⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt17_valid : valid pt17 := by
  unfold valid good
  decide +kernel

lemma pt17_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt17.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 19 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11*(13*(19)))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11,
      Nat.prime_dvd_prime_iff_eq pp pt_prime13,
      Nat.prime_dvd_prime_iff_eq pp pt_prime19] at d
  exact d

def pt18 : Pt :=
  ⟨(-1), 1, 1, 9, 36, (-105), 1120, 3, 0x462687d3e1c427e397bec8370058b4488c6fc000000, 0xc09e5befd2fe343dfe8dc180e8000, 210⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt18_valid : valid pt18 := by
  unfold valid good
  decide +kernel

lemma pt18_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt18.sc : ZMod p) = 0) :
    p = 7 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7) (by decide +kernel)
  simp only [Nat.prime_dvd_prime_iff_eq pp pt_prime7] at d
  exact d

def pt19 : Pt :=
  ⟨(-1), 2, 1, 140625, (-225000), (-330750), (-1330980), 375, 0xf5a17ff666d8f423d04e1edfcb91ea426f9e9a6b54dfc3080bcea894a0cb9004ff000a1a8b92b19c620e52b970b2d98000, 0x4999897cc1879739ca2f7fc2b74e5028352bd4a5248d527a16e3ea40, 2730⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt19_valid : valid pt19 := by
  unfold valid good
  decide +kernel

lemma pt19_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt19.sc : ZMod p) = 0) :
    p = 7 ∨ p = 13 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(13)) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime13] at d
  exact d

def pt20 : Pt :=
  ⟨(-1), 3, 1, 11390625, 3037500, (-3756375), 877380, 3375, 0x4706c079fcdc801ece40defb4bf33fb8693cc91be3391f55731c2207709df08a2ea2852a4e7362b1125251e1526a8402d233d736076b50000, 0xfa16390da1f69f260f30cb5d73f9d44d614fda407515df512c4e9defc84fbdb0ba6def3606375600, 67830⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt20_valid : valid pt20 := by
  unfold valid good
  decide +kernel

lemma pt20_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt20.sc : ZMod p) = 0) :
    p = 7 ∨ p = 17 ∨ p = 19 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(17*(19))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime17,
      Nat.prime_dvd_prime_iff_eq pp pt_prime19] at d
  exact d

def pt21 : Pt :=
  ⟨0, (-3), 1, 2250000, (-450000), 220500, 437010, 1500, 0xd3fc56b8d0a732bbf112a089f615c4c79b6990b6167d09a4b96af8bb6d73e743fa7a65f4f37f34a32def6edad100000000000000000000000, 0x33b9b8bdbaebd55c121497231b956506c7ed5e14feea64c83f6bea1c149872df19426ffe89732c200000000000000000000, 210⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt21_valid : valid pt21 := by
  unfold valid good
  decide +kernel

lemma pt21_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt21.sc : ZMod p) = 0) :
    p = 7 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7) (by decide +kernel)
  simp only [Nat.prime_dvd_prime_iff_eq pp pt_prime7] at d
  exact d

def pt22 : Pt :=
  ⟨0, (-2), 1, 562500, 675000, 1039500, 2679810, 750, 0x240ecc7e7b4238c6cc88ec64f26e54cb6505d9b0bbff3762b37b40c44707f320ff9784c8c3b4185a3b917afc7e216fb8eb2575fc66271127b736c778f000000000000000, 0x1b116f5830080d0d63923f9fe39ce170bed40d761430bba69e10e54f0671164477847cc7ed13360c8e321bf42b29bc4e95cd88f68f00000000000000, 2310⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt22_valid : valid pt22 := by
  unfold valid good
  decide +kernel

lemma pt22_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt22.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11)) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11] at d
  exact d

def pt23 : Pt :=
  ⟨0, (-1), 1, 144, (-432), 756, (-6594), 12, 0xcfda7602053bb88f62ccfbe5565c2922cf84000000000000000000000000000000000000000, 0x1e18be5d78f7b829afc6263c24400000000000000000000000000000000, 210⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt23_valid : valid pt23 := by
  unfold valid good
  decide +kernel

lemma pt23_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt23.sc : ZMod p) = 0) :
    p = 7 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7) (by decide +kernel)
  simp only [Nat.prime_dvd_prime_iff_eq pp pt_prime7] at d
  exact d

def pt24 : Pt :=
  ⟨0, 0, 1, 9, 36, 0, 735, 3, 0x524819b47b692b196082cae2123f57923634720fd400, 0x23b450a3cd52aa042797d71f5b1e3a923034edd6694000, 210⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt24_valid : valid pt24 := by
  unfold valid good
  decide +kernel

lemma pt24_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt24.sc : ZMod p) = 0) :
    p = 7 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7) (by decide +kernel)
  simp only [Nat.prime_dvd_prime_iff_eq pp pt_prime7] at d
  exact d

def pt25 : Pt :=
  ⟨0, 1, 1, 144, (-432), (-756), (-6594), 12, 0x377d7a711a15a98d8788695f81c62a9b631665600000000000000000000000000000000000000000, 0x7862f975e3dee0a6bf1898f09100000000000000000000000000000000, 210⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt25_valid : valid pt25 := by
  unfold valid good
  decide +kernel

lemma pt25_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt25.sc : ZMod p) = 0) :
    p = 7 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7) (by decide +kernel)
  simp only [Nat.prime_dvd_prime_iff_eq pp pt_prime7] at d
  exact d

def pt26 : Pt :=
  ⟨0, 2, 1, 562500, 675000, (-1039500), 2679810, 750, 0x866ee98d44b834315ef74c6e3b051e2fd8628c0cda2fe30ed00c3726213178f2cfed84054a1eeb7fedd8a35dd80fe9f6d2cda230e72b15448b6f800000000000000, 0x2f07e467f0a427dfff01bc4956090adea908a5d49a0589bbd934865b5400164f244c074493f5c8be414d71076d6d8a6178000000000000, 2310⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt26_valid : valid pt26 := by
  unfold valid good
  decide +kernel

lemma pt26_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt26.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11)) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11] at d
  exact d

def pt27 : Pt :=
  ⟨0, 3, 1, 2250000, (-450000), (-220500), 437010, 1500, 0x3d00ca17adc27320547924c62dc3ec27dc4dff02f65f45e50e59af73fb2fea28f8f9f922601d9054f1f0bab9640e3a490710000000000000000000000000, 0x113de83f3e4e9c740606dd0bb3dc770242a474b1aa4e21981523f8b406dd7b9fb3162554d87bb9600000000000000000000, 2310⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt27_valid : valid pt27 := by
  unfold valid good
  decide +kernel

lemma pt27_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt27.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11)) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11] at d
  exact d

def pt28 : Pt :=
  ⟨1, (-3), 1, 11390625, 3037500, 3756375, 877380, 3375, 0x2be4982a62d773dd098deecc63eb8ebcc268e4780fe768f11a66beb781045a8a24d9c7332903265955468741b2a27b1c8e4eb15b0f8dbd2c4000, 0x6adbfd22349183e3fbfa3f6171690683cbe7fbe230b36756d3e7ef142115bfc76193009078cd8f4ad7ced019463b3400, 67830⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt28_valid : valid pt28 := by
  unfold valid good
  decide +kernel

lemma pt28_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt28.sc : ZMod p) = 0) :
    p = 7 ∨ p = 17 ∨ p = 19 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(17*(19))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime17,
      Nat.prime_dvd_prime_iff_eq pp pt_prime19] at d
  exact d

def pt29 : Pt :=
  ⟨1, (-2), 1, 140625, (-225000), 330750, (-1330980), 375, 0x1015b5493e50c55b0645f132411128c4829690bd47f61eede548a5c314bb223dcda5e9309057cb8e65caf93be1e1c05e415cb8000, 0x1cbc8314128304c15f60c5be2bc4c65919bcc27d712ce2a8233bf3d6b61bce0a2a7a3e381378dfa00, 210⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt29_valid : valid pt29 := by
  unfold valid good
  decide +kernel

lemma pt29_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt29.sc : ZMod p) = 0) :
    p = 7 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7) (by decide +kernel)
  simp only [Nat.prime_dvd_prime_iff_eq pp pt_prime7] at d
  exact d

def pt30 : Pt :=
  ⟨1, (-1), 1, 9, 36, 105, 1120, 3, 0x3e5b23670191ea916a70b1f8004ed9240b0e00000, 0x269135247add09f1d1b1de189173d0000, 210⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt30_valid : valid pt30 := by
  unfold valid good
  decide +kernel

lemma pt30_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt30.sc : ZMod p) = 0) :
    p = 7 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7) (by decide +kernel)
  simp only [Nat.prime_dvd_prime_iff_eq pp pt_prime7] at d
  exact d

def pt31 : Pt :=
  ⟨1, 0, 1, 729, (-3888), (-2268), (-145992), 27, 0xabb51cad4c75e7a65e4be59b0221dcc3cbd031c9cad18d3975c55931a295dd4e4f240929059dd804000, 0x117703c7d50dc2b3799a482c4e8e212006675acd4b8fdb1ddaaa216000, 570570⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt31_valid : valid pt31 := by
  unfold valid good
  decide +kernel

lemma pt31_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt31.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 19 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11*(13*(19)))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11,
      Nat.prime_dvd_prime_iff_eq pp pt_prime13,
      Nat.prime_dvd_prime_iff_eq pp pt_prime19] at d
  exact d

def pt32 : Pt :=
  ⟨1, 1, 1, 9, 36, (-63), 924, 3, 0x1d7f197c47dd9849b6344573ced2b2a5f53b2f53c00000, 0xa94b2ecdc8716bea7cba97124be8000, 210⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt32_valid : valid pt32 := by
  unfold valid good
  decide +kernel

lemma pt32_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt32.sc : ZMod p) = 0) :
    p = 7 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7) (by decide +kernel)
  simp only [Nat.prime_dvd_prime_iff_eq pp pt_prime7] at d
  exact d

def pt33 : Pt :=
  ⟨1, 2, 1, 140625, (-225000), (-593250), (-2408980), 375, 0x9642066882e74f86f42fbb814ae75a650605a0b8e0d5860711b6ac1f3fb180a745737854359b049cb3f7aed2d6b17a63fc3a3653eca383bd7618d40806caf01c000, 0x37b0746aa91d11a7cd104a9c7027aa3a7edc41a79a33c23159c7feb0185b1b356b1c23b32558c0daf7b8cb655f1ddde401df585d7f9085dc00, 30030⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt33_valid : valid pt33 := by
  unfold valid good
  decide +kernel

lemma pt33_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt33.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 ∨ p = 13 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11*(13))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11,
      Nat.prime_dvd_prime_iff_eq pp pt_prime13] at d
  exact d

def pt34 : Pt :=
  ⟨1, 3, 1, 11390625, 3037500, (-212625), (-3753120), 3375, 0x47214571239d46920bc6d50c8c9c29bd268797525ecbd088a454807c03dc280934d84c7ca2197aa898b26ad6006145f0d30e911602e9b86f1df22fa85a04d10000, 0x6c8248eed7a9033a2d5b82557f711b0ce489b98ffb834251b4b35999087932e25e00, 30030⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt34_valid : valid pt34 := by
  unfold valid good
  decide +kernel

lemma pt34_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt34.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 ∨ p = 13 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11*(13))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11,
      Nat.prime_dvd_prime_iff_eq pp pt_prime13] at d
  exact d

def pt35 : Pt :=
  ⟨2, (-3), 1, 72900, (-48600), 17010, 12999, 270, 0xdd6ab9fba93fb1d4e2439214e42b529b0c13dcc8a552a64e5cc03d920d78d3e923590b82f1800000000000, 0x118e129b5f023c785c48fffa04fb27f2e079e7f33680f122823113c57ca70232c0000000000, 2310⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt35_valid : valid pt35 := by
  unfold valid good
  decide +kernel

lemma pt35_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt35.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11)) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11] at d
  exact d

def pt36 : Pt :=
  ⟨2, (-2), 1, 900, 3600, 23100, 259210, 30, 0x99cbc4d8682130cc5a4762b184a021578f1764e88c2f2355f400ba0000000000000, 0xa8a5607963c3d20ca0d1a29d0bffe72e4885e784879d0da000000000000, 3990⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt36_valid : valid pt36 := by
  unfold valid good
  decide +kernel

lemma pt36_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt36.sc : ZMod p) = 0) :
    p = 7 ∨ p = 19 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(19)) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime19] at d
  exact d

def pt37 : Pt :=
  ⟨2, (-1), 1, 36, (-360), 1638, (-60963), 6, 0x3cc1db6c1a4fb49ac78376f7b0fde30000000000000000000, 0x1075881b1e2778b6cc205ce8e3d30000000000000000, 210⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt37_valid : valid pt37 := by
  unfold valid good
  decide +kernel

lemma pt37_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt37.sc : ZMod p) = 0) :
    p = 7 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7) (by decide +kernel)
  simp only [Nat.prime_dvd_prime_iff_eq pp pt_prime7] at d
  exact d

def pt38 : Pt :=
  ⟨2, 0, 1, 729, 9720, 12474, 2348031, 27, 0x10d30b0e8000db929f255b1f8d19981a87f52617501f3ca410db1a0aaeb2ae500, 0x1bc160f2c5987778d8e903edcc2829f9de6a8af84eebdd73f51391c2000, 5679870⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt38_valid : valid pt38 := by
  unfold valid good
  decide +kernel

lemma pt38_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt38.sc : ZMod p) = 0) :
    p = 7 ∨ p = 17 ∨ p = 37 ∨ p = 43 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(17*(37*(43)))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime17,
      Nat.prime_dvd_prime_iff_eq pp pt_prime37,
      Nat.prime_dvd_prime_iff_eq pp pt_prime43] at d
  exact d

def pt39 : Pt :=
  ⟨2, 1, 1, 36, (-360), (-2562), (-71743), 6, 0x28758af8905b68a59a78fdabcd00000000000000000, 0x2013002ac7ba0d1d2a125f000000000000000, 2310⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt39_valid : valid pt39 := by
  unfold valid good
  decide +kernel

lemma pt39_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt39.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11)) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11] at d
  exact d

def pt40 : Pt :=
  ⟨2, 2, 1, 900, 3600, (-13860), 164346, 30, 0x20a9fafdc3ec2ad420577e597e6d1a459958a9dbbcdd5d71e784000000000000, 0x2ea9afb3aa2ccf782e33d9122252b7d1243584f0c4a9f3350198000000000000, 210⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt40_valid : valid pt40 := by
  unfold valid good
  decide +kernel

lemma pt40_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt40.sc : ZMod p) = 0) :
    p = 7 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7) (by decide +kernel)
  simp only [Nat.prime_dvd_prime_iff_eq pp pt_prime7] at d
  exact d

def pt41 : Pt :=
  ⟨2, 3, 1, 72900, (-48600), (-141750), (-394485), 270, 0x304131143f8bf6e2f8fe677f4ba3fcc4128a2caa933331165cca64d1ec38e1238862f3000000000000, 0x4b8e6170e719e74fc178922304e01427ee8deeb009248cd87cc2000000000, 210⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt41_valid : valid pt41 := by
  unfold valid good
  decide +kernel

lemma pt41_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt41.sc : ZMod p) = 0) :
    p = 7 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7) (by decide +kernel)
  simp only [Nat.prime_dvd_prime_iff_eq pp pt_prime7] at d
  exact d

def pt42 : Pt :=
  ⟨3, (-3), 1, 225, 900, 11025, 185640, 15, 0x26e2bd15b87aace426808a39c744ee839e2c99734e8da00181540000, 0x27f03f6b75748bf50ba17e20779e95db3b00, 2310⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt42_valid : valid pt42 := by
  unfold valid good
  decide +kernel

lemma pt42_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt42.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11)) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11] at d
  exact d

def pt43 : Pt :=
  ⟨3, (-2), 1, 225, (-5400), 153090, (-10712604), 15, 0x39c6a943fc1c2b815574c22cabef5b083b4d23f1fc004cd909512b4000, 0x44fcc75a33210e8b8964c6645ec3b248314628600, 53130⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt43_valid : valid pt43 := by
  unfold valid good
  decide +kernel

lemma pt43_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt43.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 ∨ p = 23 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11*(23))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11,
      Nat.prime_dvd_prime_iff_eq pp pt_prime23] at d
  exact d

def pt44 : Pt :=
  ⟨3, (-1), 1, 9, 540, 20223, 3684828, 3, 0xabcdd432debaeab15a5800, 0x3975731930b8c92a600, 1831830⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt44_valid : valid pt44 := by
  unfold valid good
  decide +kernel

lemma pt44_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt44.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 61 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11*(13*(61)))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11,
      Nat.prime_dvd_prime_iff_eq pp pt_prime13,
      Nat.prime_dvd_prime_iff_eq pp pt_prime61] at d
  exact d

def pt45 : Pt :=
  ⟨3, 0, 1, 9, (-720), (-1764), (-6273624), 3, 0x790089bfa2bb60d8461c19a8eef92000, 0xd8804120c427d884dbfc014000, 381570⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt45_valid : valid pt45 := by
  unfold valid good
  decide +kernel

lemma pt45_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt45.sc : ZMod p) = 0) :
    p = 7 ∨ p = 23 ∨ p = 79 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(23*(79))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime23,
      Nat.prime_dvd_prime_iff_eq pp pt_prime79] at d
  exact d

def pt46 : Pt :=
  ⟨3, 1, 1, 9, 540, (-17577), 3499608, 3, 0x74078becab22e1cb242064f9058f85100000, 0x3de0f21b20c70006400, 2316930⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt46_valid : valid pt46 := by
  unfold valid good
  decide +kernel

lemma pt46_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt46.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 ∨ p = 17 ∨ p = 59 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11*(17*(59)))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11,
      Nat.prime_dvd_prime_iff_eq pp pt_prime17,
      Nat.prime_dvd_prime_iff_eq pp pt_prime59] at d
  exact d

def pt47 : Pt :=
  ⟨3, 2, 1, 225, (-5400), (-179550), (-12342540), 15, 0x6543583b4f07f47d91b100c6aa46ecaa1651fc52cd2a0166f8bca7b11cc7c8000, 0xde50510528cdbf0f05bdef12b9d9c029536b00, 43890⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt47_valid : valid pt47 := by
  unfold valid good
  decide +kernel

lemma pt47_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt47.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 ∨ p = 19 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11*(19))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11,
      Nat.prime_dvd_prime_iff_eq pp pt_prime19] at d
  exact d

def pt48 : Pt :=
  ⟨3, 3, 1, 225, 900, (-6615), 99204, 15, 0x2bcf6a2a4e9a810991281e533d004e87e8958b279df032dab5111980c567cf075d2bc8000000, 0x15ee0a0f7f6a9cd96ef609f60087f84f4def6330ebb1ed24b424b83912506f849aa65b53e8000, 210⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt48_valid : valid pt48 := by
  unfold valid good
  decide +kernel

lemma pt48_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt48.sc : ZMod p) = 0) :
    p = 7 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7) (by decide +kernel)
  simp only [Nat.prime_dvd_prime_iff_eq pp pt_prime7] at d
  exact d

def pt49 : Pt :=
  ⟨16, 19, 3, 0x3c43267e50ed195f8db972016d46f993261c74f22f1fca1b0, 0x4be32fcc5da4cbaed8dac9220246e91038ee34704ed7dca70, (-85894379125740399357601140328908724437490758488859249300), 0x598530136d30066a6ce0d1629ab3f81d8cf612f428825a, 0x35c86642ff22a879fa2addc24, 0x22879330ac1965467cca1a5e7ea65175220ac48503d0a5b5dc1bfef93d143e4efb3f74c714bb887f05c7398b149ae99f96ce8d1f80b060f82cb5e5b777fa5b503092d17a642bca7f03e889261244657b3dfc80447a0000, 0x2493bf466a0c8cacf8e9f754082757eb923a8ec28ededff4684a61f4279dd41ca54b9550e45f64887f6adf6a6e0b0b2a4ed184f834c2e3b3b0c13354240f0ec49dc8df24173bb989dec180a2cb4d4d52b5f2dbd81a21ae40da992915c063833cb3852d15d1067836f0e580b1e7000000, 0xf98f42885c111e2⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt49_valid : valid pt49 := by
  unfold valid good
  decide +kernel

lemma pt49_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt49.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 29 ∨ p = 31 ∨ p = 41 ∨ p = 263 ∨ p = 11953 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11*(13*(17*(19*(29*(31*(41*(263*(11953)))))))))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11,
      Nat.prime_dvd_prime_iff_eq pp pt_prime13,
      Nat.prime_dvd_prime_iff_eq pp pt_prime17,
      Nat.prime_dvd_prime_iff_eq pp pt_prime19,
      Nat.prime_dvd_prime_iff_eq pp pt_prime29,
      Nat.prime_dvd_prime_iff_eq pp pt_prime31,
      Nat.prime_dvd_prime_iff_eq pp pt_prime41,
      Nat.prime_dvd_prime_iff_eq pp pt_prime263,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11953] at d
  exact d

def pt50 : Pt :=
  ⟨(-16), (-19), 3, 0x3c43267e50ed195f8db972016d46f993261c74f22f1fca1b0, 0x4be32fcc5da4cbaed8dac9220246e91038ee34704ed7dca70, 0x380c7771f61139eedb734f4baecd04a3e1bacca7d2a8a94, 0x598530136d30066a6ce0d1629ab3f81d8cf612f428825a, 0x35c86642ff22a879fa2addc24, 0x741192f1faac545a81c5f5674465443028e3f3ce79ebd61e977fb9719cf91b06e2d7fb645d27bd5a29a9bf5a3ac45170f76649cbab80ecdd68b9f0e84fed91a5128ebd7d58fb0d3050c9fa8ad9d7a29eb0b1cc7deacfaba1be5ea6457f375479280000, 0x2493bf466a0c8cacf8e9f754082757eb923a8ec28ededff4684a61f4279dd41ca54b9550e45f64887f6adf6a6e0b0b2a4ed184f834c2e3b3b0c13354240f0ec49dc8df24173bb989dec180a2cb4d4d52b5f2dbd81a21ae40da992915c063833cb3852d15d1067836f0e580b1e7000000, 0xf98f42885c111e2⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt50_valid : valid pt50 := by
  unfold valid good
  decide +kernel

lemma pt50_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt50.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 29 ∨ p = 31 ∨ p = 41 ∨ p = 263 ∨ p = 11953 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11*(13*(17*(19*(29*(31*(41*(263*(11953)))))))))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11,
      Nat.prime_dvd_prime_iff_eq pp pt_prime13,
      Nat.prime_dvd_prime_iff_eq pp pt_prime17,
      Nat.prime_dvd_prime_iff_eq pp pt_prime19,
      Nat.prime_dvd_prime_iff_eq pp pt_prime29,
      Nat.prime_dvd_prime_iff_eq pp pt_prime31,
      Nat.prime_dvd_prime_iff_eq pp pt_prime41,
      Nat.prime_dvd_prime_iff_eq pp pt_prime263,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11953] at d
  exact d

def pt51 : Pt :=
  ⟨(-8), 13, 5, 0x291c1f69352cc98db9ba3fc50, 0x21255a91481a1e4e5b4a88d0, (-243704488780071040209248722500), 0x1702711fcd5e2772ddb3b04e, 0x395913ced1794, 0xe5bccc1fe7bc301cdd5198dcfb163ca2665c31eb18057e864681c664b70bff5d3603bd1434a49b57f6e003868ff3e1900a09474a89eb514d6144fa36a47d366667e8348ef32b0acb69aa239e165655448a9cca9805e92e8ba763c1bbcef0ad060ff087d55e5e2f31c2b258cf52f62aa5fdc3d6fb719ab36d1d3725c77d781c00000000000, 0x359d040184046c8bab3ba51480c715213bfdcd97ce162c0e75f9013dfc5f93b00ee5746d32b9cfb921550b2e81bc7e82acbdee800c45859918be51c3180014ba3fcfc2f8b61f01d8e7c75fcf82f61af0bd52ee79778db0373e06624a9ede8eba4dae4f6671d65ee39fc76acc2f20000000000, 0x5c268d81d03d6⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt51_valid : valid pt51 := by
  unfold valid good
  decide +kernel

lemma pt51_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt51.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 59 ∨ p = 137 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11*(13*(17*(19*(23*(29*(31*(59*(137)))))))))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11,
      Nat.prime_dvd_prime_iff_eq pp pt_prime13,
      Nat.prime_dvd_prime_iff_eq pp pt_prime17,
      Nat.prime_dvd_prime_iff_eq pp pt_prime19,
      Nat.prime_dvd_prime_iff_eq pp pt_prime23,
      Nat.prime_dvd_prime_iff_eq pp pt_prime29,
      Nat.prime_dvd_prime_iff_eq pp pt_prime31,
      Nat.prime_dvd_prime_iff_eq pp pt_prime59,
      Nat.prime_dvd_prime_iff_eq pp pt_prime137] at d
  exact d

def pt52 : Pt :=
  ⟨8, (-13), 5, 0x291c1f69352cc98db9ba3fc50, 0x21255a91481a1e4e5b4a88d0, 0x31373a0d8fdb9968f02ba1e44, 0x1702711fcd5e2772ddb3b04e, 0x395913ced1794, 0xe5bccc1fe7bc301cdd5198dcfb163ca2665c31eb18057e864681c664b70bff5d3603bd1434a49b57f6e003868ff3e1900a09474a89eb514d6144fa36a47d366667e8348ef32b0acb69aa239e165655448a9cca9805e92e8ba763c1bbcef0ad060ff087d55e5e2f31c2b258cf52f62aa5fdc3d6fb719ab36d1d3725c77d781c00000000000, 0x359d040184046c8bab3ba51480c715213bfdcd97ce162c0e75f9013dfc5f93b00ee5746d32b9cfb921550b2e81bc7e82acbdee800c45859918be51c3180014ba3fcfc2f8b61f01d8e7c75fcf82f61af0bd52ee79778db0373e06624a9ede8eba4dae4f6671d65ee39fc76acc2f20000000000, 0x5c268d81d03d6⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt52_valid : valid pt52 := by
  unfold valid good
  decide +kernel

lemma pt52_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt52.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 59 ∨ p = 137 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11*(13*(17*(19*(23*(29*(31*(59*(137)))))))))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11,
      Nat.prime_dvd_prime_iff_eq pp pt_prime13,
      Nat.prime_dvd_prime_iff_eq pp pt_prime17,
      Nat.prime_dvd_prime_iff_eq pp pt_prime19,
      Nat.prime_dvd_prime_iff_eq pp pt_prime23,
      Nat.prime_dvd_prime_iff_eq pp pt_prime29,
      Nat.prime_dvd_prime_iff_eq pp pt_prime31,
      Nat.prime_dvd_prime_iff_eq pp pt_prime59,
      Nat.prime_dvd_prime_iff_eq pp pt_prime137] at d
  exact d

end OMA.Exc

namespace OMA.Exc
open Finset
private lemma factor_cancel {p k : ℕ} (pp : p.Prime) {u v : ℤ}
    (hu : ¬ (p:ℤ) ∣ u) (h : (p:ℤ)^k ∣ u*v) : (p:ℤ)^k ∣ v := by
  rw [← Int.natCast_pow, Int.natCast_dvd, Int.natAbs_mul] at h
  rw [← Int.natCast_pow, Int.natCast_dvd]
  rw [Int.natCast_dvd] at hu
  exact ((pp.coprime_iff_not_dvd.mpr hu).pow_left k).dvd_of_dvd_mul_left h

private lemma transfer_item {p r u n w : ℕ} (pp : p.Prime) (hw : ¬ p ∣ w)
    {s U A D b : ℤ} (hs : ¬ (p:ℤ) ∣ s) (hU : ¬ (p:ℤ) ∣ U)
    (hA : A ≡ s*U [ZMOD (p:ℤ)])
    (hD : (p:ℤ)^(r*u+1) ∣ D)
    (h : s * n = ((p:ℤ)^r * w)^u * A + D * b) :
    ∃ a : ℕ, n = p^(r*u)*a ∧ ¬p∣a ∧ (a:ℤ)%p = ((w:ℤ)^u*U)%p := by
  rw [mul_pow, ← pow_mul, mul_assoc] at h
  obtain ⟨t, ht⟩ := hD
  rw [ht, pow_succ, mul_assoc ((p:ℤ)^(r*u)) (p:ℤ) t, mul_assoc ((p:ℤ)^(r*u)),
    ← mul_add] at h
  have hn : (p:ℤ)^(r*u) ∣ n := factor_cancel pp hs ⟨_, h⟩
  rw [← Int.natCast_pow, Int.natCast_dvd, Int.natAbs_natCast] at hn
  obtain ⟨a,ha⟩ := hn
  have ht' : s * a = (w:ℤ)^u*A + p*t*b := by
    apply mul_left_cancel₀ (pow_ne_zero (r*u) (Int.natCast_ne_zero.mpr pp.ne_zero))
    rw [mul_left_comm, ← Int.natCast_pow, ← Int.natCast_mul, ← ha]
    exact h
  have hh : s*a ≡ (w:ℤ)^u*A [ZMOD (p:ℤ)] := by
    rw [ht', add_comm]
    simpa only [zero_add] using (show (p:ℤ) ∣ (p:ℤ)*t*b from ⟨t*b, mul_assoc _ _ _⟩).zero_modEq_int.symm.add_right ((w:ℤ)^u*A)
  have hmod : (a:ℤ) ≡ (w:ℤ)^u*U [ZMOD (p:ℤ)] := by
    have hc := hh.trans (hA.mul_left ((w:ℤ)^u))
    rw [mul_left_comm ((w:ℤ)^u), Int.modEq_iff_dvd, ← mul_sub] at hc
    rw [Int.modEq_iff_dvd]
    simpa only [pow_one] using factor_cancel (k:=1) pp hs (by simpa only [pow_one] using hc)
  refine ⟨a, ha, ?_, hmod⟩
  intro hd
  have hc := hmod.dvd_iff.mp (Int.natCast_dvd_natCast.mpr hd)
  rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hc
  rw [Int.natCast_dvd] at hU
  exact pp.not_dvd_mul (fun h' => hw (pp.dvd_of_dvd_pow h')) hU hc

lemma transfer {X Y p : ℕ} [Fact p.Prime] (_hp : 5 < p)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (lo : 11 ≤ Y) (hw : Witness X Y p) : Out X Y p := by
  have pp : p.Prime := Fact.out
  obtain ⟨R,s,C,I,U,hR,hpR,hs,hZ,hD,hC,hvals,hm⟩ := hw
  let r := R.factorization p
  let w := R / p^r
  let Z := s*(Y:ℤ)
  have hr : 0 < r := (pp.dvd_iff_one_le_factorization hR.ne').mp hpR
  have hw' : ¬ p ∣ w := Nat.not_dvd_ordCompl pp hR.ne'
  have hR' : (R:ℤ) = (p:ℤ)^r*w := by
    rw [← Int.natCast_pow, ← Int.natCast_mul]
    exact congrArg Nat.cast (Nat.ordProj_mul_ordCompl_eq_self R p).symm
  have hSec : ¬ (p:ℤ) ∣ sec s C Z := by
    have hz : Z ≡ C [ZMOD (p:ℤ)] := (Int.modEq_iff_dvd.mpr hZ).symm
    have hsec : sec s C Z ≡ HD s C [ZMOD (p:ℤ)] := by
      simpa only [one_mul, one_pow] using
        sec_mod s 1 C C Z p (by rw [one_mul]) (by simpa only [one_mul] using hz)
    exact fun hd => hD (hsec.dvd_iff.mp hd)
  have hF : HF s Z = s^7*(4*((X*(X^2-1)*(X^2-4)*(X^2-9):ℕ):ℤ)) := by
    have h : 9 ≤ Y^2 := by have : 11^2 ≤ Y^2 := Nat.pow_le_pow_left lo 2; omega
    have he : (4:ℤ)*((X*(X^2-1)*(X^2-4)*(X^2-9):ℕ):ℤ) = ((Y*(Y^2-1)*(Y^2-4)*(Y^2-9):ℕ):ℤ) := by
      simp only [eq, Nat.cast_mul, Nat.cast_ofNat]
    rw [he]
    simp (disch := omega) only [Nat.cast_mul, Nat.cast_sub, Nat.cast_pow, Nat.cast_ofNat]
    unfold Z HF
    ring
  have hDiv : (p:ℤ)^(r*4) ∣ Z-C := by
    have hd : (p:ℤ)^(r*4) ∣ (R:ℤ)^4 := by
      rw [hR', pow_mul, mul_pow]
      exact dvd_mul_right _ _
    have he : (R:ℤ)^4 ∣ HF s C - HF s Z := by rw [hF]; exact hC
    have hc : (p:ℤ)^(r*4) ∣ C-Z := by
      apply factor_cancel pp hSec
      rw [mul_comm (sec s C Z), HF_sec]
      exact hd.trans he
    simpa only [neg_sub] using (dvd_neg.mpr hc)
  refine ⟨r, I, U, w, hr, ?_, ?_, hm⟩
  · change Nat.gcd (w:ℤ).natAbs (p:ℤ).natAbs = 1
    rw [Int.natAbs_natCast, Int.natAbs_natCast]
    exact (pp.coprime_iff_not_dvd.mpr hw').symm
  intro i hi
  obtain ⟨hu,hU,A,b,h,hA⟩ := hvals i hi
  have he : r*I i + 1 ≤ r*4 := Nat.mul_lt_mul_of_pos_left hu hr
  rw [hR'] at h
  exact transfer_item pp hw' hs hU hA ((pow_dvd_pow _ he).trans hDiv) h

end OMA.Exc

namespace OMA.Exc

def Covered (g : Pt) (p : ℕ) : Prop :=
  ∃ (x y : ℤ) (ts : List Aim) (fuel : ℕ),
    ¬(p:ℤ) ∣ g.d ∧ g.d*x ≡ g.a [ZMOD (p:ℤ)] ∧ g.d*y ≡ g.b [ZMOD (p:ℤ)] ∧
    job p x y ts fuel = true

lemma cancelCenter {p : ℕ} [Fact p.Prime] {d x a : ℤ} {X : ℕ}
    (hd : ¬(p:ℤ) ∣ d) (h : (d : ZMod p)*X = (a : ZMod p))
    (e : d*x ≡ a [ZMOD (p:ℤ)]) : (X:ℤ) ≡ x [ZMOD (p:ℤ)] := by
  have he := (ZMod.intCast_eq_intCast_iff _ _ p).mpr e
  rw [Int.cast_mul] at he
  apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
  rw [Int.cast_natCast]
  exact mul_left_cancel₀ (mt (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hd) (h.trans he.symm)

lemma dispatch {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (g : Pt) (validity : valid g)
    (exc : (g.sc : ZMod p) = 0 → Covered g p)
    (hx : (g.d : ZMod p)*X = (g.a : ZMod p))
    (hy : (g.d : ZMod p)*Y = (g.b : ZMod p)) : Out X Y p := by
  by_cases h : (g.sc : ZMod p) = 0
  · obtain ⟨x,y,ts,k,hd,h1,h2,h3⟩ := exc h
    exact job_sound hp gap le (intCurve gap le eq) (cancelCenter hd hx h1) (cancelCenter hd hy h2) h3
  · exact transfer hp eq (by omega) (rational gap le g h validity hx hy)

lemma atPt0 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = -3) (y : (Y : ZMod p) = -3) : Out X Y p := by
  refine dispatch hp gap le eq pt0 pt0_valid ?_ ?_ ?_
  · intro h
    rcases pt0_ex hp h with rfl
    · exact ⟨4,4,[⟨-3,-3,1,false,3⟩,⟨-8,13,5,false,4⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_4_4⟩
  · norm_num [pt0]
    exact x
  · norm_num [pt0]
    exact y

lemma atPt1 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = -3) (y : (Y : ZMod p) = -2) : Out X Y p := by
  refine dispatch hp gap le eq pt1 pt1_valid ?_ ?_ ?_
  · intro h
    rcases pt1_ex hp h with rfl | rfl | rfl
    · exact ⟨4,5,[⟨-3,-2,1,false,3⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_4_5⟩
    · exact ⟨8,9,[⟨-3,-2,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_8_9⟩
    · exact ⟨16,17,[⟨-3,-2,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_19_16_17⟩
  · norm_num [pt1]
    exact x
  · norm_num [pt1]
    exact y

lemma atPt2 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = -3) (y : (Y : ZMod p) = -1) : Out X Y p := by
  refine dispatch hp gap le eq pt2 pt2_valid ?_ ?_ ?_
  · intro h
    rcases pt2_ex hp h with rfl | rfl | rfl | rfl
    · exact ⟨4,6,[⟨-3,-1,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_4_6⟩
    · exact ⟨8,10,[⟨-3,-1,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_8_10⟩
    · exact ⟨14,16,[⟨-3,-1,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_17_14_16⟩
    · exact ⟨56,58,[⟨-3,-1,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_59_56_58⟩
  · norm_num [pt2]
    exact x
  · norm_num [pt2]
    exact y

lemma atPt3 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = -3) (y : (Y : ZMod p) = 0) : Out X Y p := by
  refine dispatch hp gap le eq pt3 pt3_valid ?_ ?_ ?_
  · intro h
    rcases pt3_ex hp h with rfl | rfl | rfl
    · exact ⟨4,0,[⟨-3,0,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_4_0⟩
    · exact ⟨20,0,[⟨-3,0,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_23_20_0⟩
    · exact ⟨76,0,[⟨-3,0,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_79_76_0⟩
  · norm_num [pt3]
    exact x
  · norm_num [pt3]
    exact y

lemma atPt4 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = -3) (y : (Y : ZMod p) = 1) : Out X Y p := by
  refine dispatch hp gap le eq pt4 pt4_valid ?_ ?_ ?_
  · intro h
    rcases pt4_ex hp h with rfl | rfl | rfl | rfl
    · exact ⟨4,1,[⟨-3,1,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_7_4_1⟩
    · exact ⟨8,1,[⟨-3,1,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_8_1⟩
    · exact ⟨10,1,[⟨-3,1,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_13_10_1⟩
    · exact ⟨58,1,[⟨-3,1,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_61_58_1⟩
  · norm_num [pt4]
    exact x
  · norm_num [pt4]
    exact y

lemma atPt5 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = -3) (y : (Y : ZMod p) = 2) : Out X Y p := by
  refine dispatch hp gap le eq pt5 pt5_valid ?_ ?_ ?_
  · intro h
    rcases pt5_ex hp h with rfl | rfl
    · exact ⟨4,2,[⟨-3,2,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_4_2⟩
    · exact ⟨20,2,[⟨-3,2,1,false,2⟩,⟨8,-13,5,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_23_20_2⟩
  · norm_num [pt5]
    exact x
  · norm_num [pt5]
    exact y

lemma atPt6 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = -3) (y : (Y : ZMod p) = 3) : Out X Y p := by
  refine dispatch hp gap le eq pt6 pt6_valid ?_ ?_ ?_
  · intro h
    rcases pt6_ex hp h with rfl | rfl
    · exact ⟨4,3,[⟨-3,3,1,false,2⟩,⟨-16,-19,3,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_4_3⟩
    · exact ⟨8,3,[⟨-3,3,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_8_3⟩
  · norm_num [pt6]
    exact x
  · norm_num [pt6]
    exact y

lemma atPt7 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = -2) (y : (Y : ZMod p) = -3) : Out X Y p := by
  refine dispatch hp gap le eq pt7 pt7_valid ?_ ?_ ?_
  · intro h
    rcases pt7_ex hp h with rfl
    · exact ⟨5,4,[⟨-2,-3,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_5_4⟩
  · norm_num [pt7]
    exact x
  · norm_num [pt7]
    exact y

lemma atPt8 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = -2) (y : (Y : ZMod p) = -2) : Out X Y p := by
  refine dispatch hp gap le eq pt8 pt8_valid ?_ ?_ ?_
  · intro h
    rcases pt8_ex hp h with rfl
    · exact ⟨5,5,[⟨-2,-2,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_5_5⟩
  · norm_num [pt8]
    exact x
  · norm_num [pt8]
    exact y

lemma atPt9 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = -2) (y : (Y : ZMod p) = -1) : Out X Y p := by
  refine dispatch hp gap le eq pt9 pt9_valid ?_ ?_ ?_
  · intro h
    rcases pt9_ex hp h with rfl | rfl
    · exact ⟨5,6,[⟨-2,-1,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_5_6⟩
    · exact ⟨9,10,[⟨-2,-1,1,false,1⟩,⟨16,19,3,false,2⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_9_10⟩
  · norm_num [pt9]
    exact x
  · norm_num [pt9]
    exact y

lemma atPt10 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = -2) (y : (Y : ZMod p) = 0) : Out X Y p := by
  refine dispatch hp gap le eq pt10 pt10_valid ?_ ?_ ?_
  · intro h
    rcases pt10_ex hp h with rfl | rfl | rfl | rfl
    · exact ⟨5,0,[⟨-2,0,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_5_0⟩
    · exact ⟨15,0,[⟨-2,0,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_17_15_0⟩
    · exact ⟨35,0,[⟨-2,0,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_37_35_0⟩
    · exact ⟨41,0,[⟨-2,0,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_43_41_0⟩
  · norm_num [pt10]
    exact x
  · norm_num [pt10]
    exact y

lemma atPt11 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = -2) (y : (Y : ZMod p) = 1) : Out X Y p := by
  refine dispatch hp gap le eq pt11 pt11_valid ?_ ?_ ?_
  · intro h
    rcases pt11_ex hp h with rfl | rfl
    · exact ⟨5,1,[⟨-2,1,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_5_1⟩
    · exact ⟨9,1,[⟨-2,1,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_9_1⟩
  · norm_num [pt11]
    exact x
  · norm_num [pt11]
    exact y

lemma atPt12 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = -2) (y : (Y : ZMod p) = 2) : Out X Y p := by
  refine dispatch hp gap le eq pt12 pt12_valid ?_ ?_ ?_
  · intro h
    rcases pt12_ex hp h with rfl | rfl
    · exact ⟨5,2,[⟨-2,2,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_5_2⟩
    · exact ⟨17,2,[⟨-2,2,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_19_17_2⟩
  · norm_num [pt12]
    exact x
  · norm_num [pt12]
    exact y

lemma atPt13 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = -2) (y : (Y : ZMod p) = 3) : Out X Y p := by
  refine dispatch hp gap le eq pt13 pt13_valid ?_ ?_ ?_
  · intro h
    rcases pt13_ex hp h with rfl | rfl
    · exact ⟨5,3,[⟨-2,3,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_5_3⟩
    · exact ⟨9,3,[⟨-2,3,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_11_9_3⟩
  · norm_num [pt13]
    exact x
  · norm_num [pt13]
    exact y

lemma atPt14 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = -1) (y : (Y : ZMod p) = -3) : Out X Y p := by
  refine dispatch hp gap le eq pt14 pt14_valid ?_ ?_ ?_
  · intro h
    rcases pt14_ex hp h with rfl | rfl | rfl
    · exact ⟨6,4,[⟨-1,-3,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_6_4⟩
    · exact ⟨10,8,[⟨-1,-3,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_10_8⟩
    · exact ⟨12,10,[⟨-1,-3,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_13_12_10⟩
  · norm_num [pt14]
    exact x
  · norm_num [pt14]
    exact y

lemma atPt15 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = -1) (y : (Y : ZMod p) = -2) : Out X Y p := by
  refine dispatch hp gap le eq pt15 pt15_valid ?_ ?_ ?_
  · intro h
    rcases pt15_ex hp h with rfl | rfl | rfl
    · exact ⟨6,5,[⟨-1,-2,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_6_5⟩
    · exact ⟨10,9,[⟨-1,-2,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_10_9⟩
    · exact ⟨12,11,[⟨-1,-2,1,false,1⟩,⟨-16,-19,3,false,2⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_13_12_11⟩
  · norm_num [pt15]
    exact x
  · norm_num [pt15]
    exact y

lemma atPt16 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = -1) (y : (Y : ZMod p) = -1) : Out X Y p := by
  refine dispatch hp gap le eq pt16 pt16_valid ?_ ?_ ?_
  · intro h
    rcases pt16_ex hp h with rfl
    · exact ⟨6,6,[⟨-1,-1,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_6_6⟩
  · norm_num [pt16]
    exact x
  · norm_num [pt16]
    exact y

lemma atPt17 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = -1) (y : (Y : ZMod p) = 0) : Out X Y p := by
  refine dispatch hp gap le eq pt17 pt17_valid ?_ ?_ ?_
  · intro h
    rcases pt17_ex hp h with rfl | rfl | rfl | rfl
    · exact ⟨6,0,[⟨-1,0,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_6_0⟩
    · exact ⟨10,0,[⟨-1,0,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_10_0⟩
    · exact ⟨12,0,[⟨-1,0,1,false,2⟩,⟨8,-13,5,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_13_12_0⟩
    · exact ⟨18,0,[⟨-1,0,1,false,1⟩,⟨16,19,3,false,2⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_19_18_0⟩
  · norm_num [pt17]
    exact x
  · norm_num [pt17]
    exact y

lemma atPt18 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = -1) (y : (Y : ZMod p) = 1) : Out X Y p := by
  refine dispatch hp gap le eq pt18 pt18_valid ?_ ?_ ?_
  · intro h
    rcases pt18_ex hp h with rfl
    · exact ⟨6,1,[⟨-1,1,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_6_1⟩
  · norm_num [pt18]
    exact x
  · norm_num [pt18]
    exact y

lemma atPt19 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = -1) (y : (Y : ZMod p) = 2) : Out X Y p := by
  refine dispatch hp gap le eq pt19 pt19_valid ?_ ?_ ?_
  · intro h
    rcases pt19_ex hp h with rfl | rfl
    · exact ⟨6,2,[⟨-1,2,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_7_6_2⟩
    · exact ⟨12,2,[⟨-1,2,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_13_12_2⟩
  · norm_num [pt19]
    exact x
  · norm_num [pt19]
    exact y

lemma atPt20 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = -1) (y : (Y : ZMod p) = 3) : Out X Y p := by
  refine dispatch hp gap le eq pt20 pt20_valid ?_ ?_ ?_
  · intro h
    rcases pt20_ex hp h with rfl | rfl | rfl
    · exact ⟨6,3,[⟨-1,3,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_6_3⟩
    · exact ⟨16,3,[⟨-1,3,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_17_16_3⟩
    · exact ⟨18,3,[⟨-1,3,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_19_18_3⟩
  · norm_num [pt20]
    exact x
  · norm_num [pt20]
    exact y

lemma atPt21 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 0) (y : (Y : ZMod p) = -3) : Out X Y p := by
  refine dispatch hp gap le eq pt21 pt21_valid ?_ ?_ ?_
  · intro h
    rcases pt21_ex hp h with rfl
    · exact ⟨0,4,[⟨0,-3,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_0_4⟩
  · norm_num [pt21]
    exact x
  · norm_num [pt21]
    exact y

lemma atPt22 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 0) (y : (Y : ZMod p) = -2) : Out X Y p := by
  refine dispatch hp gap le eq pt22 pt22_valid ?_ ?_ ?_
  · intro h
    rcases pt22_ex hp h with rfl | rfl
    · exact ⟨0,5,[⟨0,-2,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_0_5⟩
    · exact ⟨0,9,[⟨0,-2,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_11_0_9⟩
  · norm_num [pt22]
    exact x
  · norm_num [pt22]
    exact y

lemma atPt23 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 0) (y : (Y : ZMod p) = -1) : Out X Y p := by
  refine dispatch hp gap le eq pt23 pt23_valid ?_ ?_ ?_
  · intro h
    rcases pt23_ex hp h with rfl
    · exact ⟨0,6,[⟨0,-1,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_7_0_6⟩
  · norm_num [pt23]
    exact x
  · norm_num [pt23]
    exact y

lemma atPt24 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 0) (y : (Y : ZMod p) = 0) : Out X Y p := by
  refine dispatch hp gap le eq pt24 pt24_valid ?_ ?_ ?_
  · intro h
    rcases pt24_ex hp h with rfl
    · exact ⟨0,0,[⟨0,0,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_0_0⟩
  · norm_num [pt24]
    exact x
  · norm_num [pt24]
    exact y

lemma atPt25 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 0) (y : (Y : ZMod p) = 1) : Out X Y p := by
  refine dispatch hp gap le eq pt25 pt25_valid ?_ ?_ ?_
  · intro h
    rcases pt25_ex hp h with rfl
    · exact ⟨0,1,[⟨0,1,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_7_0_1⟩
  · norm_num [pt25]
    exact x
  · norm_num [pt25]
    exact y

lemma atPt26 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 0) (y : (Y : ZMod p) = 2) : Out X Y p := by
  refine dispatch hp gap le eq pt26 pt26_valid ?_ ?_ ?_
  · intro h
    rcases pt26_ex hp h with rfl | rfl
    · exact ⟨0,2,[⟨0,2,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_0_2⟩
    · exact ⟨0,2,[⟨0,2,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_11_0_2⟩
  · norm_num [pt26]
    exact x
  · norm_num [pt26]
    exact y

lemma atPt27 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 0) (y : (Y : ZMod p) = 3) : Out X Y p := by
  refine dispatch hp gap le eq pt27 pt27_valid ?_ ?_ ?_
  · intro h
    rcases pt27_ex hp h with rfl | rfl
    · exact ⟨0,3,[⟨0,3,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_0_3⟩
    · exact ⟨0,3,[⟨0,3,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_0_3⟩
  · norm_num [pt27]
    exact x
  · norm_num [pt27]
    exact y

lemma atPt28 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 1) (y : (Y : ZMod p) = -3) : Out X Y p := by
  refine dispatch hp gap le eq pt28 pt28_valid ?_ ?_ ?_
  · intro h
    rcases pt28_ex hp h with rfl | rfl | rfl
    · exact ⟨1,4,[⟨1,-3,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_1_4⟩
    · exact ⟨1,14,[⟨1,-3,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_17_1_14⟩
    · exact ⟨1,16,[⟨1,-3,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_19_1_16⟩
  · norm_num [pt28]
    exact x
  · norm_num [pt28]
    exact y

lemma atPt29 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 1) (y : (Y : ZMod p) = -2) : Out X Y p := by
  refine dispatch hp gap le eq pt29 pt29_valid ?_ ?_ ?_
  · intro h
    rcases pt29_ex hp h with rfl
    · exact ⟨1,5,[⟨1,-2,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_1_5⟩
  · norm_num [pt29]
    exact x
  · norm_num [pt29]
    exact y

lemma atPt30 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 1) (y : (Y : ZMod p) = -1) : Out X Y p := by
  refine dispatch hp gap le eq pt30 pt30_valid ?_ ?_ ?_
  · intro h
    rcases pt30_ex hp h with rfl
    · exact ⟨1,6,[⟨1,-1,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_1_6⟩
  · norm_num [pt30]
    exact x
  · norm_num [pt30]
    exact y

lemma atPt31 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 1) (y : (Y : ZMod p) = 0) : Out X Y p := by
  refine dispatch hp gap le eq pt31 pt31_valid ?_ ?_ ?_
  · intro h
    rcases pt31_ex hp h with rfl | rfl | rfl | rfl
    · exact ⟨1,0,[⟨1,0,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_1_0⟩
    · exact ⟨1,0,[⟨1,0,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_1_0⟩
    · exact ⟨1,0,[⟨1,0,1,false,2⟩,⟨-8,13,5,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_13_1_0⟩
    · exact ⟨1,0,[⟨1,0,1,false,1⟩,⟨-16,-19,3,false,2⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_19_1_0⟩
  · norm_num [pt31]
    exact x
  · norm_num [pt31]
    exact y

lemma atPt32 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 1) (y : (Y : ZMod p) = 1) : Out X Y p := by
  refine dispatch hp gap le eq pt32 pt32_valid ?_ ?_ ?_
  · intro h
    rcases pt32_ex hp h with rfl
    · exact ⟨1,1,[⟨1,1,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_1_1⟩
  · norm_num [pt32]
    exact x
  · norm_num [pt32]
    exact y

lemma atPt33 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 1) (y : (Y : ZMod p) = 2) : Out X Y p := by
  refine dispatch hp gap le eq pt33 pt33_valid ?_ ?_ ?_
  · intro h
    rcases pt33_ex hp h with rfl | rfl | rfl
    · exact ⟨1,2,[⟨1,2,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_1_2⟩
    · exact ⟨1,2,[⟨1,2,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_1_2⟩
    · exact ⟨1,2,[⟨1,2,1,false,1⟩,⟨16,19,3,false,2⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_13_1_2⟩
  · norm_num [pt33]
    exact x
  · norm_num [pt33]
    exact y

lemma atPt34 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 1) (y : (Y : ZMod p) = 3) : Out X Y p := by
  refine dispatch hp gap le eq pt34 pt34_valid ?_ ?_ ?_
  · intro h
    rcases pt34_ex hp h with rfl | rfl | rfl
    · exact ⟨1,3,[⟨1,3,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_1_3⟩
    · exact ⟨1,3,[⟨1,3,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_1_3⟩
    · exact ⟨1,3,[⟨1,3,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_13_1_3⟩
  · norm_num [pt34]
    exact x
  · norm_num [pt34]
    exact y

lemma atPt35 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 2) (y : (Y : ZMod p) = -3) : Out X Y p := by
  refine dispatch hp gap le eq pt35 pt35_valid ?_ ?_ ?_
  · intro h
    rcases pt35_ex hp h with rfl | rfl
    · exact ⟨2,4,[⟨2,-3,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_2_4⟩
    · exact ⟨2,8,[⟨2,-3,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_11_2_8⟩
  · norm_num [pt35]
    exact x
  · norm_num [pt35]
    exact y

lemma atPt36 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 2) (y : (Y : ZMod p) = -2) : Out X Y p := by
  refine dispatch hp gap le eq pt36 pt36_valid ?_ ?_ ?_
  · intro h
    rcases pt36_ex hp h with rfl | rfl
    · exact ⟨2,5,[⟨2,-2,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_2_5⟩
    · exact ⟨2,17,[⟨2,-2,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_19_2_17⟩
  · norm_num [pt36]
    exact x
  · norm_num [pt36]
    exact y

lemma atPt37 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 2) (y : (Y : ZMod p) = -1) : Out X Y p := by
  refine dispatch hp gap le eq pt37 pt37_valid ?_ ?_ ?_
  · intro h
    rcases pt37_ex hp h with rfl
    · exact ⟨2,6,[⟨2,-1,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_2_6⟩
  · norm_num [pt37]
    exact x
  · norm_num [pt37]
    exact y

lemma atPt38 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 2) (y : (Y : ZMod p) = 0) : Out X Y p := by
  refine dispatch hp gap le eq pt38 pt38_valid ?_ ?_ ?_
  · intro h
    rcases pt38_ex hp h with rfl | rfl | rfl | rfl
    · exact ⟨2,0,[⟨2,0,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_2_0⟩
    · exact ⟨2,0,[⟨2,0,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_17_2_0⟩
    · exact ⟨2,0,[⟨2,0,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_37_2_0⟩
    · exact ⟨2,0,[⟨2,0,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_43_2_0⟩
  · norm_num [pt38]
    exact x
  · norm_num [pt38]
    exact y

lemma atPt39 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 2) (y : (Y : ZMod p) = 1) : Out X Y p := by
  refine dispatch hp gap le eq pt39 pt39_valid ?_ ?_ ?_
  · intro h
    rcases pt39_ex hp h with rfl | rfl
    · exact ⟨2,1,[⟨2,1,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_2_1⟩
    · exact ⟨2,1,[⟨2,1,1,false,1⟩,⟨-16,-19,3,false,2⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_2_1⟩
  · norm_num [pt39]
    exact x
  · norm_num [pt39]
    exact y

lemma atPt40 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 2) (y : (Y : ZMod p) = 2) : Out X Y p := by
  refine dispatch hp gap le eq pt40 pt40_valid ?_ ?_ ?_
  · intro h
    rcases pt40_ex hp h with rfl
    · exact ⟨2,2,[⟨2,2,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_2_2⟩
  · norm_num [pt40]
    exact x
  · norm_num [pt40]
    exact y

lemma atPt41 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 2) (y : (Y : ZMod p) = 3) : Out X Y p := by
  refine dispatch hp gap le eq pt41 pt41_valid ?_ ?_ ?_
  · intro h
    rcases pt41_ex hp h with rfl
    · exact ⟨2,3,[⟨2,3,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_2_3⟩
  · norm_num [pt41]
    exact x
  · norm_num [pt41]
    exact y

lemma atPt42 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 3) (y : (Y : ZMod p) = -3) : Out X Y p := by
  refine dispatch hp gap le eq pt42 pt42_valid ?_ ?_ ?_
  · intro h
    rcases pt42_ex hp h with rfl | rfl
    · exact ⟨3,4,[⟨3,-3,1,false,2⟩,⟨16,19,3,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_3_4⟩
    · exact ⟨3,8,[⟨3,-3,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_3_8⟩
  · norm_num [pt42]
    exact x
  · norm_num [pt42]
    exact y

lemma atPt43 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 3) (y : (Y : ZMod p) = -2) : Out X Y p := by
  refine dispatch hp gap le eq pt43 pt43_valid ?_ ?_ ?_
  · intro h
    rcases pt43_ex hp h with rfl | rfl | rfl
    · exact ⟨3,5,[⟨3,-2,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_3_5⟩
    · exact ⟨3,9,[⟨3,-2,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_3_9⟩
    · exact ⟨3,21,[⟨3,-2,1,false,2⟩,⟨-8,13,5,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_23_3_21⟩
  · norm_num [pt43]
    exact x
  · norm_num [pt43]
    exact y

lemma atPt44 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 3) (y : (Y : ZMod p) = -1) : Out X Y p := by
  refine dispatch hp gap le eq pt44 pt44_valid ?_ ?_ ?_
  · intro h
    rcases pt44_ex hp h with rfl | rfl | rfl | rfl
    · exact ⟨3,6,[⟨3,-1,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_3_6⟩
    · exact ⟨3,10,[⟨3,-1,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_3_10⟩
    · exact ⟨3,12,[⟨3,-1,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_13_3_12⟩
    · exact ⟨3,60,[⟨3,-1,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_61_3_60⟩
  · norm_num [pt44]
    exact x
  · norm_num [pt44]
    exact y

lemma atPt45 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 3) (y : (Y : ZMod p) = 0) : Out X Y p := by
  refine dispatch hp gap le eq pt45 pt45_valid ?_ ?_ ?_
  · intro h
    rcases pt45_ex hp h with rfl | rfl | rfl
    · exact ⟨3,0,[⟨3,0,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_3_0⟩
    · exact ⟨3,0,[⟨3,0,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_23_3_0⟩
    · exact ⟨3,0,[⟨3,0,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_79_3_0⟩
  · norm_num [pt45]
    exact x
  · norm_num [pt45]
    exact y

lemma atPt46 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 3) (y : (Y : ZMod p) = 1) : Out X Y p := by
  refine dispatch hp gap le eq pt46 pt46_valid ?_ ?_ ?_
  · intro h
    rcases pt46_ex hp h with rfl | rfl | rfl | rfl
    · exact ⟨3,1,[⟨3,1,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_3_1⟩
    · exact ⟨3,1,[⟨3,1,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_3_1⟩
    · exact ⟨3,1,[⟨3,1,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_17_3_1⟩
    · exact ⟨3,1,[⟨3,1,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_59_3_1⟩
  · norm_num [pt46]
    exact x
  · norm_num [pt46]
    exact y

lemma atPt47 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 3) (y : (Y : ZMod p) = 2) : Out X Y p := by
  refine dispatch hp gap le eq pt47 pt47_valid ?_ ?_ ?_
  · intro h
    rcases pt47_ex hp h with rfl | rfl | rfl
    · exact ⟨3,2,[⟨3,2,1,false,3⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_3_2⟩
    · exact ⟨3,2,[⟨3,2,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_3_2⟩
    · exact ⟨3,2,[⟨3,2,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_19_3_2⟩
  · norm_num [pt47]
    exact x
  · norm_num [pt47]
    exact y

lemma atPt48 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 3) (y : (Y : ZMod p) = 3) : Out X Y p := by
  refine dispatch hp gap le eq pt48 pt48_valid ?_ ?_ ?_
  · intro h
    rcases pt48_ex hp h with rfl
    · exact ⟨3,3,[⟨3,3,1,false,3⟩,⟨8,-13,5,false,4⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_3_3⟩
  · norm_num [pt48]
    exact x
  · norm_num [pt48]
    exact y

lemma atPt49 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : 3*(X : ZMod p) = 16) (y : 3*(Y : ZMod p) = 19) : Out X Y p := by
  refine dispatch hp gap le eq pt49 pt49_valid ?_ ?_ ?_
  · intro h
    rcases pt49_ex hp h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨3,4,[⟨3,-3,1,false,2⟩,⟨16,19,3,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_3_4⟩
    · exact ⟨9,10,[⟨-2,-1,1,false,1⟩,⟨16,19,3,false,2⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_9_10⟩
    · exact ⟨1,2,[⟨1,2,1,false,1⟩,⟨16,19,3,false,2⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_13_1_2⟩
    · exact ⟨11,12,[⟨16,19,3,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_17_11_12⟩
    · exact ⟨18,0,[⟨-1,0,1,false,1⟩,⟨16,19,3,false,2⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_19_18_0⟩
    · exact ⟨15,16,[⟨16,19,3,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_29_15_16⟩
    · exact ⟨26,27,[⟨16,19,3,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_31_26_27⟩
    · exact ⟨19,20,[⟨16,19,3,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_41_19_20⟩
    · exact ⟨93,94,[⟨16,19,3,true,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_263_93_94⟩
    · exact ⟨7974,7975,[⟨16,19,3,true,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11953_7974_7975⟩
  · norm_num [pt49]
    exact x
  · norm_num [pt49]
    exact y

lemma atPt50 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : 3*(X : ZMod p) = -16) (y : 3*(Y : ZMod p) = -19) : Out X Y p := by
  refine dispatch hp gap le eq pt50 pt50_valid ?_ ?_ ?_
  · intro h
    rcases pt50_ex hp h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨4,3,[⟨-3,3,1,false,2⟩,⟨-16,-19,3,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_4_3⟩
    · exact ⟨2,1,[⟨2,1,1,false,1⟩,⟨-16,-19,3,false,2⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_2_1⟩
    · exact ⟨12,11,[⟨-1,-2,1,false,1⟩,⟨-16,-19,3,false,2⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_13_12_11⟩
    · exact ⟨6,5,[⟨-16,-19,3,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_17_6_5⟩
    · exact ⟨1,0,[⟨1,0,1,false,1⟩,⟨-16,-19,3,false,2⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_19_1_0⟩
    · exact ⟨14,13,[⟨-16,-19,3,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_29_14_13⟩
    · exact ⟨5,4,[⟨-16,-19,3,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_31_5_4⟩
    · exact ⟨22,21,[⟨-16,-19,3,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_41_22_21⟩
    · exact ⟨170,169,[⟨-16,-19,3,true,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_263_170_169⟩
    · exact ⟨3979,3978,[⟨-16,-19,3,true,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11953_3979_3978⟩
  · norm_num [pt50]
    exact x
  · norm_num [pt50]
    exact y

lemma atPt51 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : 5*(X : ZMod p) = -8) (y : 5*(Y : ZMod p) = 13) : Out X Y p := by
  refine dispatch hp gap le eq pt51 pt51_valid ?_ ?_ ?_
  · intro h
    rcases pt51_ex hp h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨4,4,[⟨-3,-3,1,false,3⟩,⟨-8,13,5,false,4⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_4_4⟩
    · exact ⟨5,7,[⟨-8,13,5,true,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_5_7⟩
    · exact ⟨1,0,[⟨1,0,1,false,2⟩,⟨-8,13,5,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_13_1_0⟩
    · exact ⟨12,6,[⟨-8,13,5,true,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_17_12_6⟩
    · exact ⟨6,14,[⟨-8,13,5,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_19_6_14⟩
    · exact ⟨3,21,[⟨3,-2,1,false,2⟩,⟨-8,13,5,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_23_3_21⟩
    · exact ⟨10,20,[⟨-8,13,5,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_29_10_20⟩
    · exact ⟨17,15,[⟨-8,13,5,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_31_17_15⟩
    · exact ⟨22,38,[⟨-8,13,5,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_59_22_38⟩
    · exact ⟨108,30,[⟨-8,13,5,true,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_137_108_30⟩
  · norm_num [pt51]
    exact x
  · norm_num [pt51]
    exact y

lemma atPt52 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : 5*(X : ZMod p) = 8) (y : 5*(Y : ZMod p) = -13) : Out X Y p := by
  refine dispatch hp gap le eq pt52 pt52_valid ?_ ?_ ?_
  · intro h
    rcases pt52_ex hp h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨3,3,[⟨3,3,1,false,3⟩,⟨8,-13,5,false,4⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_3_3⟩
    · exact ⟨6,4,[⟨8,-13,5,true,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_11_6_4⟩
    · exact ⟨12,0,[⟨-1,0,1,false,2⟩,⟨8,-13,5,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_13_12_0⟩
    · exact ⟨5,11,[⟨8,-13,5,true,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_17_5_11⟩
    · exact ⟨13,5,[⟨8,-13,5,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_19_13_5⟩
    · exact ⟨20,2,[⟨-3,2,1,false,2⟩,⟨8,-13,5,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_23_20_2⟩
    · exact ⟨19,9,[⟨8,-13,5,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_29_19_9⟩
    · exact ⟨14,16,[⟨8,-13,5,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_31_14_16⟩
    · exact ⟨37,21,[⟨8,-13,5,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_59_37_21⟩
    · exact ⟨29,107,[⟨8,-13,5,true,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_137_29_107⟩
  · norm_num [pt52]
    exact x
  · norm_num [pt52]
    exact y

end OMA.Exc

namespace OMA.Exc
open Finset

def adj (k t : ℕ) : List ℕ :=
  (List.range 48).filter (fun j => t.testBit (max k j * (max k j + 1) / 2 + min k j))

private lemma maskFiltered (n : ℕ) (b : ℕ → Bool) (U : ℕ → ℤ) :
    (∏ j ∈ range n, if b j then U j else (1 : ℤ)) =
      (((List.range n).filter b).map U).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih, List.range_succ, List.filter_append, List.map_append,
      List.prod_append]
    cases h : b n <;> simp [h]

private lemma twoTriangles (f : ℕ → ℕ → ℤ) (n : ℕ) (hd : ∀ i < n, f i i = 1) :
    (∏ i ∈ range n, ∏ j ∈ range (i+1), f j i * f i j) =
      ∏ i ∈ range n, ∏ j ∈ range n, f i j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hg : (∏ i ∈ range n, ∏ j ∈ range (n+1), f i j) =
        (∏ i ∈ range n, ∏ j ∈ range n, f i j) * ∏ i ∈ range n, f i n := by
      simp only [prod_range_succ, prod_mul_distrib]
    rw [prod_range_succ, ih (fun i hi => hd i (Nat.lt_succ_of_lt hi)),
      prod_range_succ (fun i => ∏ j ∈ range (n+1), f i j) n, hg]
    rw [prod_range_succ, prod_range_succ, hd n (Nat.lt_succ_self n), mul_one,
      mul_one, mul_one, prod_mul_distrib, mul_assoc]

private def NeighborSquare (p : ℕ) (x : ℤ) : Prop :=
  ∃ z : ℤ, z.gcd p = 1 ∧ x ≡ z^2 [ZMOD (p : ℤ)]

private lemma NeighborSquare.one (p : ℕ) : NeighborSquare p 1 :=
  ⟨1, by simp, by rw [one_pow]⟩

private lemma NeighborSquare.pow {p : ℕ} {x : ℤ} (hx : NeighborSquare p x) (n : ℕ) :
    NeighborSquare p (x^n) := by
  obtain ⟨z, hz, he⟩ := hx
  refine ⟨z^n, ?_, ?_⟩
  · change Nat.Coprime (z^n).natAbs (p:ℤ).natAbs
    rw [Int.natAbs_pow]
    exact Nat.Coprime.pow_left n hz
  · rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact he.pow n

private lemma NeighborSquare.prod (p n : ℕ) (f : ℕ → ℤ)
    (h : ∀ i < n, NeighborSquare p (f i)) : NeighborSquare p (∏ i ∈ range n, f i) := by
  induction n with
  | zero =>
    rw [range_zero, prod_empty]
    exact NeighborSquare.one p
  | succ n ih =>
    rw [prod_range_succ]
    obtain ⟨r, hr, er⟩ := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    obtain ⟨s, hs, es⟩ := h n (Nat.lt_succ_self n)
    refine ⟨r*s, ?_, ?_⟩
    · change Nat.Coprime (r*s).natAbs (p:ℤ).natAbs
      rw [Int.natAbs_mul]
      exact Nat.Coprime.mul_left hr hs
    · rw [mul_pow]
      exact er.mul es

lemma manyMask {p : ℕ} [Fact p.Prime] (t : ℕ) (I : ℕ → ℕ) (U : ℕ → ℤ)
    (kn : ∀ i < 48, I i ≠ 0 → (∀ j ∈ adj i t, I j = 0) ∧
      ∃ v : ℤ, v.gcd p = 1 ∧ ((adj i t).map U).prod % p = v^2 % p) :
    ∃ z : ℤ, z.gcd p = 1 ∧
      (∏ i ∈ range 48, ∏ j ∈ range (i+1), if t.testBit (i*(i+1)/2+j) then
        (-1)^(I i*I j)*U i^(I j)*U j^(I i) else (1:ℤ)) % p = z^2 % p := by
  let hit := fun i j : ℕ => t.testBit (max i j * (max i j + 1) / 2 + min i j)
  let f := fun i j : ℕ => (if hit i j then U j else (1:ℤ)) ^ I i
  have hd (i : ℕ) (hi : i < 48) : f i i = 1 := by
    by_cases h : I i = 0
    · simp [f, h]
    have hx : ¬ hit i i := fun e => h ((kn i hi h).1 i
      (List.mem_filter.mpr ⟨List.mem_range.mpr hi, e⟩))
    simp [f, hx]
  have he : (∏ i ∈ range 48, ∏ j ∈ range (i+1), if t.testBit (i*(i+1)/2+j) then
        (-1)^(I i*I j)*U i^(I j)*U j^(I i) else (1:ℤ)) =
        ∏ i ∈ range 48, ∏ j ∈ range 48, f i j := by
    rw [← twoTriangles f 48 hd]
    refine prod_congr rfl fun i hi => prod_congr rfl fun j hj => ?_
    have h' : i < 48 := mem_range.mp hi
    have hji := Nat.le_of_lt_succ (mem_range.mp hj)
    have e : hit i j = t.testBit (i*(i+1)/2+j) := by
      simp [hit, max_eq_left hji, min_eq_right hji]
    have e' : hit j i = hit i j := by simp [hit, max_comm, min_comm]
    rw [← e]
    by_cases hh : hit i j
    · have h0 : I i * I j = 0 := by
        by_cases h : I i = 0
        · rw [h, zero_mul]
        have hj' : j ∈ adj i t :=
          List.mem_filter.mpr ⟨List.mem_range.mpr (lt_of_le_of_lt hji h'), hh⟩
        rw [(kn i h' h).1 j hj', mul_zero]
      simp [f, e', hh, h0]
    · simp [f, e', hh]
  rw [he]
  apply NeighborSquare.prod
  intro i hi
  unfold f
  rw [prod_pow, maskFiltered]
  by_cases h : I i = 0
  · rw [h, pow_zero]
    exact NeighborSquare.one p
  · apply NeighborSquare.pow
    exact (kn i hi h).2

lemma scaleNeighbors {p : ℕ} [Fact p.Prime]
    (U : ℕ → ℤ) (g : ℕ → ZMod p) (s : ZMod p) (l : List ℕ)
    (hv : ∀ j ∈ l, g j = s * (U j : ZMod p) ∧ (U j : ZMod p) ≠ 0) :
    (l.map g).prod = s^l.length * ((l.map U).prod : ZMod p) ∧
      ((l.map U).prod : ZMod p) ≠ 0 := by
  induction l with
  | nil => simp
  | cons j l ih =>
    obtain ⟨a, b⟩ := hv j List.mem_cons_self
    obtain ⟨c, d⟩ := ih (fun i h => hv i (List.mem_cons_of_mem _ h))
    simp only [List.map_cons, List.prod_cons, Int.cast_mul, List.length_cons]
    refine ⟨?_, mul_ne_zero b d⟩
    rw [a, c, pow_succ]
    ac_rfl

lemma liftMaskSquare {p : ℕ} [Fact p.Prime] (A : ℤ) (ha : (A : ZMod p) ≠ 0)
    (s : ZMod p) (hs : s ≠ 0) (n : ℕ)
    (hsq : ∃ w : ZMod p, s^(n%2) * (s^n * (A : ZMod p)) = w^2) :
    ∃ z : ℤ, z.gcd p = 1 ∧ A % p = z^2 % p := by
  obtain ⟨w, hw⟩ := hsq
  let r := w / s^((n+1)/2)
  have hr : r^2 = (A : ZMod p) := by
    unfold r
    rw [div_pow, div_eq_iff (pow_ne_zero _ (pow_ne_zero _ hs)), ← hw, ← pow_mul,
      show (n+1)/2*2 = n%2 + n by omega, pow_add]
    ac_rfl
  have rn : r ≠ 0 := by
    intro h
    exact ha (by rw [← hr, h, sq, zero_mul])
  have hn : ¬ p ∣ r.val := by
    intro h
    exact rn ((ZMod.natCast_zmod_val r).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr h))
  have cop : Nat.Coprime p r.val := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hn
  refine ⟨(r.val : ℤ), ?_, ?_⟩
  · rw [Int.gcd_natCast_natCast]
    exact cop.symm.gcd_eq_one
  · apply (ZMod.intCast_eq_intCast_iff' _ _ p).mp
    rw [Int.cast_pow, Int.cast_natCast, ZMod.natCast_zmod_val, hr]

def grid {K : Type} [Field K] (s x y : K) : List K :=
  [2*s, 3*s, 5*s, 7*s, x,
    y, x - s, x + s, y - s, y + s,
    y - x, x + y, x - 2*s, x + 2*s, y - 2*s,
    y + 2*s, y - x - s, y + s - x, x + y - s, x + y + s,
    x - 3*s, x + 3*s, y - 3*s, y - x - 2*s, y + 2*s - x,
    x + y - 2*s, x + y + 2*s, 2*x + y, 4*x - y, 2*x + y - s,
    2*x + y + s, 2*y - x - s, 2*y + s - x, 2*x + s - y, 2*x - y - s,
    x + y - 3*s, x + y + 3*s, y - x - 3*s, 2*x + y - 3*s, 2*x + y + 3*s,
    2*y - x - 3*s, 2*y + 3*s - x, 2*x + 3*s - y, 4*x + 9*s - y, 4*x - y - 9*s,
    2*y - x, 2*x + 2*s - y, 2*x - y - 2*s]

def testAt {K : Type} [Field K] (s x t : K) (j : ℕ) : K :=
  (grid s (s*x) t).getD j s

def sqTest {K : Type} [Field K] (s : K) (g : ℕ → K) (l : List ℕ) : Prop :=
  ∃ w : K, s^(l.length % 2) * (l.map g).prod = w^2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
lemma scaled {K : Type} [Field K] {X Y : ℕ} (gap : X+7 ≤ Y)
    (le : Y+4 ≤ 2*X) (s : K) (i : ℕ) :
    testAt s (X:K) (s*(Y:K)) i = s*(((vals X Y).getD i 1 : ℕ) : K) := by
  have ht : (vals X Y).map (fun a : ℕ => s * (a : K)) = grid s (s*(X:K)) (s*(Y:K)) := by
    simp (disch := omega) only [vals, grid, List.map_cons, List.map_nil, Nat.cast_add,
      Nat.cast_sub, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, mul_add, mul_sub, mul_one]
    simp only [List.cons.injEq]
    repeat' first | constructor | ring
  have q := getMapped (fun a : ℕ => s * (a : K)) (vals X Y) i
  rw [ht, Nat.cast_one, mul_one] at q
  exact q


def Isolated {K : Type} [Field K] (x y : K) (i : ℕ) : Prop :=
  ∃ s : K, s ≠ 0 ∧ ∀ t ∈ ([maskA, maskB] : List ℕ),
    (∀ j ∈ adj i t, testAt s x (s*y) j ≠ 0) ∧ sqTest s (testAt s x (s*y)) (adj i t)

lemma connect {X Y p : ℕ} [Fact p.Prime] (gap : X+7 ≤ Y) (le : Y+4 ≤ 2*X)
    (h : ∀ i < 48, testAt (1 : ZMod p) X Y i = 0 → Isolated (X : ZMod p) Y i) :
    Out X Y p := by
  let L := fun i => (vals X Y).getD i 1
  let I := fun i => (L i).factorization p
  let A := fun i => ordCompl[p] (L i)
  let U := fun i => (A i : ℤ)
  have fac (i : ℕ) : L i = p^(I i) * A i := (Nat.ordProj_mul_ordCompl_eq_self (L i) p).symm
  have hz (i : ℕ) (hi : I i ≠ 0) : (L i : ZMod p) = 0 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    exact Classical.byContradiction fun nd => hi (Nat.factorization_eq_zero_of_not_dvd nd)
  refine ⟨1, I, U, 1, by decide, by simp, ?_, ?_⟩
  · intro i _
    refine ⟨A i, ?_, Nat.not_dvd_ordCompl (Fact.out : p.Prime) (positive_vals gap le i).ne', ?_⟩
    · rw [one_mul]
      exact fac i
    · simp [U]
  intro t ht
  apply manyMask
  intro i hi hn
  have hi0 : testAt (1 : ZMod p) X Y i = 0 := by
    have e := scaled gap le (1 : ZMod p) i
    simp only [one_mul] at e
    exact e.trans (hz i hn)
  obtain ⟨s, hs, hm⟩ := h i hi hi0
  obtain ⟨hnz, hsquare⟩ := hm t ht
  have hL (j : ℕ) (hj : j ∈ adj i t) : (L j : ZMod p) ≠ 0 := by
    intro h0
    apply hnz j hj
    rw [scaled gap le]
    exact mul_eq_zero.mpr (Or.inr h0)
  have hI (j : ℕ) (hj : j ∈ adj i t) : I j = 0 :=
    Classical.byContradiction fun e => hL j hj (hz j e)
  refine ⟨hI, ?_⟩
  have hv (j : ℕ) (hj : j ∈ adj i t) :
      testAt s X (s*Y) j = s * (U j : ZMod p) ∧ (U j : ZMod p) ≠ 0 := by
    have ea : A j = L j := by
      simpa only [hI j hj, pow_zero, one_mul] using (fac j).symm
    unfold U
    rw [Int.cast_natCast, ea]
    exact ⟨scaled gap le s j, hL j hj⟩
  obtain ⟨e, ne⟩ := scaleNeighbors U (testAt s X (s*Y)) s (adj i t) hv
  unfold sqTest at hsquare
  rw [e] at hsquare
  exact liftMaskSquare _ ne s hs _ hsquare

end OMA.Exc



namespace OMA.Exc

def Rat {p : ℕ} (x y : ZMod p) : Prop :=
  (3*x=16 ∧ 3*y=19) ∨ (3*x= -16 ∧ 3*y= -19) ∨
  (5*x= -8 ∧ 5*y=13) ∨ (5*x=8 ∧ 5*y= -13)

private def ratCheck (p : ℕ) (x y : ℤ) : Bool :=
  let q := (p:ℤ)
  decide (((3*x)%q = 16%q ∧ (3*y)%q = 19%q) ∨
    ((3*x)%q = (-16)%q ∧ (3*y)%q = (-19)%q) ∨
    ((5*x)%q = (-8)%q ∧ (5*y)%q = 13%q) ∨
    ((5*x)%q = 8%q ∧ (5*y)%q = (-13)%q))

private lemma ratCheck_iff (p : ℕ) (x y : ℤ) :
    ratCheck p x y = true ↔ Rat (x : ZMod p) y := by
  simp only [ratCheck, decide_eq_true_eq, ← ZMod.intCast_eq_intCast_iff', Int.cast_ofNat,
    Int.cast_mul, Int.cast_neg, Rat]

private def awayCheck (p : ℕ) : Bool :=
  allDigits p fun x =>
    if F x % (p:ℤ) = 0 then true else
    let t := (4 * F x) % (p:ℤ)
    allDigits p fun y =>
      if F y % (p:ℤ) = t then
        ratCheck p x y || passes p (forms.map (resDigit p 1 x y))
      else true

set_option maxHeartbeats 3000000 in
private lemma away_small {p : ℕ} (sm : p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=31 ∨ p=73) :
    awayCheck p = true := by
  rcases sm with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

lemma smallAway {X Y p : ℕ} [Fact p.Prime] (hp : 5 < p) (gap : X+7 ≤ Y)
    (le : Y+4 ≤ 2*X) (eq : F Y = 4*F X) (nx : ¬ (p:ℤ) ∣ F X)
    (nr : ¬ Rat (X : ZMod p) Y) (sm : p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=31 ∨ p=73) :
    Out X Y p := by
  let x := X%p
  let y := Y%p
  have pp : 0 < p := by omega
  have hx : (X:ℤ) ≡ x [ZMOD (p:ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, Int.cast_natCast]
    exact (ZMod.natCast_mod X p).symm
  have hy : (Y:ℤ) ≡ y [ZMOD (p:ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, Int.cast_natCast]
    exact (ZMod.natCast_mod Y p).symm
  have hfx : F X ≡ F x [ZMOD (p:ℤ)] := by unfold F; gcongr
  have hfy : F Y ≡ F y [ZMOD (p:ℤ)] := by unfold F; gcongr
  have he : F y % (p:ℤ) = (4 * F x) % (p:ℤ) := by
    rw [eq] at hfy
    exact hfy.symm.trans (hfx.mul_left 4)
  have hn : F x % (p:ℤ) ≠ 0 :=
    fun hz => nx (hfx.dvd_iff.mpr (Int.dvd_of_emod_eq_zero hz))
  have h := allDigits_spec (away_small sm) (Nat.mod_lt X pp)
  change (if F x % (p:ℤ) = 0 then true else
    allDigits p fun z => if F z % (p:ℤ) = (4*F x) % (p:ℤ) then
      ratCheck p x z || passes p (forms.map (resDigit p 1 x z)) else true) = true at h
  rw [if_neg hn] at h
  have h' := allDigits_spec h (Nat.mod_lt Y pp)
  change (if F y % (p:ℤ) = (4*F x) % (p:ℤ) then
    ratCheck p x y || passes p (forms.map (resDigit p 1 x y)) else true) = true at h'
  rw [if_pos he] at h'
  rcases Bool.or_eq_true_iff.mp h' with hr | hg
  · apply False.elim
    apply nr
    simpa only [Int.cast_natCast, x, y, ZMod.natCast_mod] using (ratCheck_iff p x y).mp hr
  rw [← pow_one (p:ℤ)] at hx hy
  apply outputGood hp gap le
  refine passes_sound (fun i _ => actual_lt p X Y i) ?_ hg
  intro i hi
  have hl : i < forms.length := hi
  have el : i < (forms.map (resDigit p 1 x y)).length := by rwa [List.length_map]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem el, List.getElem_map]
  have pos : expr X Y (axis i) ≠ 0 := by
    rw [← line_value gap le]
    exact_mod_cast (positive_vals gap le i).ne'
  simpa only [actual, axis, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
    using res_sound hp (le_refl 1) hx hy eq (axis i) pos

end OMA.Exc

namespace OMA.Exc.Sections

variable {K : Type} [Field K]

def F (x : K) := x*(x^2-1)*(x^2-4)*(x^2-9)
def G (x : K) := x*(x^2-4)*(x^2-16)*(x^2-36)

lemma double {x y : K} (h : F y = 4 * F x) : G (2*y) = 512 * F x := by
  calc
    _ = 128 * F y := by unfold F G; ring
    _ = _ := by rw [h]; ring

structure UnitsOK (K : Type) [Field K] : Prop where
  n2 : (2 : K) ≠ 0
  n3 : (3 : K) ≠ 0
  n5 : (5 : K) ≠ 0
  n7 : (7 : K) ≠ 0

structure Away (x : K) : Prop where
  plus3 : x+3 ≠ 0
  plus2 : x+2 ≠ 0
  plus1 : x+1 ≠ 0
  center : x ≠ 0
  minus1 : x-1 ≠ 0
  minus2 : x-2 ≠ 0
  minus3 : x-3 ≠ 0

lemma away {x : K} (hx : F x ≠ 0) : Away x := by
  rw [show F x = (x+3)*(x+2)*(x+1)*x*(x-1)*(x-2)*(x-3) by unfold F; ring] at hx
  simp only [mul_ne_zero_iff] at hx
  obtain ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩ := hx
  exact ⟨a,b,c,d,e,f,g⟩

structure Outside (x y : K) : Prop where
  unit : UnitsOK K
  curve : F y = 4 * F x
  X : Away x
  Y : Away y

  nonrat : ¬ ((3*x=16 ∧ 3*y=19) ∨ (3*x= -16 ∧ 3*y= -19) ∨
    (5*x= -8 ∧ 5*y=13) ∨ (5*x=8 ∧ 5*y= -13))
  ok : (21950398470 : K) ≠ 0

variable {x y : K}

lemma scalar (h : (21950398470 : K) ≠ 0) (a : ℕ)
    (hd : 21950398470^64 % a = 0) : (a : K) ≠ 0 := by
  obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero hd
  have q := congrArg (fun z : ℕ => (z : K)) hu
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at q
  intro hz
  rw [hz, zero_mul] at q
  exact pow_ne_zero 64 h q

lemma divideSquare {K : Type} [Field K] (a b c : K) (ha : a ≠ 0)
    (h : c^2 = a^2*b) : ∃ w : K, b = w^2 := by
  refine ⟨c/a, ?_⟩
  rw [div_pow, h, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ ha)]

lemma row01 (h : Outside x y) {P : Prop} (hu : 3*x-16 = 0) (hv : 3*y-19 = 0) : P := by
  exfalso
  apply h.nonrat
  left; constructor
  · linear_combination hu
  · linear_combination hv

lemma row02 (h : Outside x y) {P : Prop} (hu : 3*x+16 = 0) (hv : 3*y+19 = 0) : P := by
  exfalso
  apply h.nonrat
  right; left; constructor
  · linear_combination hu
  · linear_combination hv

lemma row03 (h : Outside x y) {P : Prop} (hu : 5*x+8 = 0) (hv : 5*y-13 = 0) : P := by
  exfalso
  apply h.nonrat
  right; right; left; constructor
  · linear_combination hu
  · linear_combination hv

lemma row04 (h : Outside x y) {P : Prop} (hu : 5*x-8 = 0) (hv : 5*y+13 = 0) : P := by
  exfalso
  apply h.nonrat
  right; right; right; constructor
  · linear_combination hu
  · linear_combination hv

set_option maxHeartbeats 1100000 in
lemma line10 (h : Outside x y) (hl : y-x = 0) : False := by
  have e : y = x := by linear_combination hl
  have r := h.curve
  rw [e] at r
  have nz : 3*(x+3)*(x+2)*(x+1)*x*(x-1)*(x-2)*(x-3) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.unit.n3 h.X.plus3) h.X.plus2) h.X.plus1) h.X.center) h.X.minus1) h.X.minus2) h.X.minus3)
  have fac : 3*(x+3)*(x+2)*(x+1)*x*(x-1)*(x-2)*(x-3) = 0 := by
    calc
      _ = 4 * F x - F (x) := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  exact (nz fac).elim

set_option maxHeartbeats 1100000 in
lemma line11 (h : Outside x y) (hl : x+y = 0) : False := by
  have e : y = -x := by linear_combination hl
  have r := h.curve
  rw [e] at r
  have nz : 5*(x+3)*(x+2)*(x+1)*x*(x-1)*(x-2)*(x-3) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.unit.n5 h.X.plus3) h.X.plus2) h.X.plus1) h.X.center) h.X.minus1) h.X.minus2) h.X.minus3)
  have fac : 5*(x+3)*(x+2)*(x+1)*x*(x-1)*(x-2)*(x-3) = 0 := by
    calc
      _ = 4 * F x - F (-x) := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  exact (nz fac).elim

set_option maxHeartbeats 1100000 in
lemma line16 (h : Outside x y) (hl : y-x-1 = 0) : False := by
  have e : y = x+1 := by linear_combination hl
  have r := h.curve
  rw [e] at r
  have nz : (x+3)*(x+2)*(x+1)*x*(x-1)*(x-2) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.X.plus3 h.X.plus2) h.X.plus1) h.X.center) h.X.minus1) h.X.minus2)
  have fac : (x+3)*(x+2)*(x+1)*x*(x-1)*(x-2) * ((3*x-16)) = 0 := by
    calc
      _ = 4 * F x - F (x+1) := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row01 h remn (by linear_combination remn + 3 * hl)

set_option maxHeartbeats 1100000 in
lemma line17 (h : Outside x y) (hl : y-x+1 = 0) : False := by
  have e : y = x-1 := by linear_combination hl
  have r := h.curve
  rw [e] at r
  have nz : (x+2)*(x+1)*x*(x-1)*(x-2)*(x-3) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.X.plus2 h.X.plus1) h.X.center) h.X.minus1) h.X.minus2) h.X.minus3)
  have fac : (x+2)*(x+1)*x*(x-1)*(x-2)*(x-3) * ((3*x+16)) = 0 := by
    calc
      _ = 4 * F x - F (x-1) := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row02 h remn (by linear_combination remn + 3 * hl)

set_option maxHeartbeats 1100000 in
lemma line18 (h : Outside x y) (hl : x+y-1 = 0) : False := by
  have e : y = -x+1 := by linear_combination hl
  have r := h.curve
  rw [e] at r
  have nz : (x+2)*(x+1)*x*(x-1)*(x-2)*(x-3) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.X.plus2 h.X.plus1) h.X.center) h.X.minus1) h.X.minus2) h.X.minus3)
  have fac : (x+2)*(x+1)*x*(x-1)*(x-2)*(x-3) * ((5*x+8)) = 0 := by
    calc
      _ = 4 * F x - F (-x+1) := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row03 h remn (by linear_combination -remn + 5 * hl)

set_option maxHeartbeats 1100000 in
lemma line19 (h : Outside x y) (hl : x+y+1 = 0) : False := by
  have e : y = -x-1 := by linear_combination hl
  have r := h.curve
  rw [e] at r
  have nz : (x+3)*(x+2)*(x+1)*x*(x-1)*(x-2) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.X.plus3 h.X.plus2) h.X.plus1) h.X.center) h.X.minus1) h.X.minus2)
  have fac : (x+3)*(x+2)*(x+1)*x*(x-1)*(x-2) * ((5*x-8)) = 0 := by
    calc
      _ = 4 * F x - F (-x-1) := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row04 h remn (by linear_combination -remn + 5 * hl)

set_option maxHeartbeats 2500000 in
lemma early (h : Outside x y) (d : K) (hd : d ≠ 0) (j : ℕ) (hj : j < 23) :
    testAt d x (d*y) j ≠ 0 := by
  intro he
  interval_cases j
  · change 2*d = 0 at he
    apply h.unit.n2
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change 3*d = 0 at he
    apply h.unit.n3
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change 5*d = 0 at he
    apply h.unit.n5
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change 7*d = 0 at he
    apply h.unit.n7
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change (d*x) = 0 at he
    apply h.X.center
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change (d*y) = 0 at he
    apply h.Y.center
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change (d*x) - d = 0 at he
    apply h.X.minus1
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change (d*x) + d = 0 at he
    apply h.X.plus1
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change (d*y) - d = 0 at he
    apply h.Y.minus1
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change (d*y) + d = 0 at he
    apply h.Y.plus1
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change (d*y) - (d*x) = 0 at he
    apply line10 h
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change (d*x) + (d*y) = 0 at he
    apply line11 h
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change (d*x) - 2*d = 0 at he
    apply h.X.minus2
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change (d*x) + 2*d = 0 at he
    apply h.X.plus2
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change (d*y) - 2*d = 0 at he
    apply h.Y.minus2
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change (d*y) + 2*d = 0 at he
    apply h.Y.plus2
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change (d*y) - (d*x) - d = 0 at he
    apply line16 h
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change (d*y) + d - (d*x) = 0 at he
    apply line17 h
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change (d*x) + (d*y) - d = 0 at he
    apply line18 h
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change (d*x) + (d*y) + d = 0 at he
    apply line19 h
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change (d*x) - 3*d = 0 at he
    apply h.X.minus3
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change (d*x) + 3*d = 0 at he
    apply h.X.plus3
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change (d*y) - 3*d = 0 at he
    apply h.Y.minus3
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
lemma row05 (h : Outside x y) (q : 3*x^2-29*x+4 = 0) (hv : y-x-2 = 0) : Isolated x y 23 := by
  have he : 1*y = (x + 2) := by linear_combination hv
  have hd : (1 : K) ≠ 0 := one_ne_zero
  refine ⟨1,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 1 x (x + 2) j ≠ 0 := by
    rw [← he]
    exact early h 1 hd j hj
  have cross : (2*(1*x) + (x + 2) - 1)*(2*(1*x) + (x + 2) - 3*1)*(4*(1*x) + 9*1 - (x + 2))*(4*(1*x) - (x + 2) - 9*1) ≠ 0 := by
    have nc : (10999296 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar h.ok 10999296 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-18119*x + 172636) * hz + (489213*x^3 - 584397*x^2 - 4326405*x - 573419) * q
  obtain ⟨cross,n44⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n43⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n38⟩ := mul_ne_zero_iff.mp cross
  have n29 := cross
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 23 maskA = [0,1,4,12,18,19,20,38,43,44] by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 1 (by decide),small 4 (by decide),small 12 (by decide),small 18 (by decide),small 19 (by decide),small 20 (by decide),n38,n43,n44, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * ((2*1) * ((3*1) * (((1*x)) * (((1*x) - 2*1) * (((1*x) + (x + 2) - 1) * (((1*x) + (x + 2) + 1) * (((1*x) - 3*1) * ((2*(1*x) + (x + 2) - 3*1) * ((4*(1*x) + 9*1 - (x + 2)) * ((4*(1*x) - (x + 2) - 9*1) * (1))))))))))) = w^2
      have nc : (1 : K) ≠ 0 := one_ne_zero
      refine divideSquare 1 _ (15596*x - 2212) nc ?_
      linear_combination (-216*x^6 - 1080*x^5 - 8778*x^4 - 92238*x^3 - 881778*x^2 - 8382794*x + 1223236) * q
  · rw [show adj 23 maskB = [4,7,12,15,20,29] by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 4 (by decide),small 7 (by decide),small 12 (by decide),small 15 (by decide),small 20 (by decide),n29, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * (((1*x)) * (((1*x) + 1) * (((1*x) - 2*1) * (((x + 2) + 2*1) * (((1*x) - 3*1) * ((2*(1*x) + (x + 2) - 1) * (1))))))) = w^2
      have nc : (3 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 3 (by decide +kernel)
      refine divideSquare 3 _ (448*x - 56) nc ?_
      linear_combination (-9*x^4 - 90*x^3 - 723*x^2 - 6914*x + 784) * q

set_option maxHeartbeats 1100000 in
lemma line23 (h : Outside x y) (hl : y-x-2 = 0) : Isolated x y 23 := by
  have e : y = x+2 := by linear_combination hl
  have r := h.curve
  rw [e] at r
  have nz : (x+3)*(x+2)*(x+1)*x*(x-1) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.X.plus3 h.X.plus2) h.X.plus1) h.X.center) h.X.minus1)
  have fac : (x+3)*(x+2)*(x+1)*x*(x-1) * ((3*x^2-29*x+4)) = 0 := by
    calc
      _ = 4 * F x - F (x+2) := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row05 h remn hl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
lemma row06 (h : Outside x y) (q : 3*x^2+29*x+4 = 0) (hv : y-x+2 = 0) : Isolated x y 24 := by
  have he : 1*y = (x - 2) := by linear_combination hv
  have hd : (1 : K) ≠ 0 := one_ne_zero
  refine ⟨1,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 1 x (x - 2) j ≠ 0 := by
    rw [← he]
    exact early h 1 hd j hj
  have cross : (2*(1*x) + (x - 2) + 1)*(2*(1*x) + (x - 2) + 3*1)*(4*(1*x) + 9*1 - (x - 2))*(4*(1*x) - (x - 2) - 9*1) ≠ 0 := by
    have nc : (10999296 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar h.ok 10999296 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (18119*x + 172636) * hz + (-489213*x^3 - 584397*x^2 + 4326405*x - 573419) * q
  obtain ⟨cross,n44⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n43⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n39⟩ := mul_ne_zero_iff.mp cross
  have n30 := cross
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 24 maskA = [0,1,4,13,18,19,21,39,43,44] by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 1 (by decide),small 4 (by decide),small 13 (by decide),small 18 (by decide),small 19 (by decide),small 21 (by decide),n39,n43,n44, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * ((2*1) * ((3*1) * (((1*x)) * (((1*x) + 2*1) * (((1*x) + (x - 2) - 1) * (((1*x) + (x - 2) + 1) * (((1*x) + 3*1) * ((2*(1*x) + (x - 2) + 3*1) * ((4*(1*x) + 9*1 - (x - 2)) * ((4*(1*x) - (x - 2) - 9*1) * (1))))))))))) = w^2
      have nc : (1 : K) ≠ 0 := one_ne_zero
      refine divideSquare 1 _ (-15596*x - 2212) nc ?_
      linear_combination (-216*x^6 + 1080*x^5 - 8778*x^4 + 92238*x^3 - 881778*x^2 + 8382794*x + 1223236) * q
  · rw [show adj 24 maskB = [4,6,13,14,21,30] by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 4 (by decide),small 6 (by decide),small 13 (by decide),small 14 (by decide),small 21 (by decide),n30, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * (((1*x)) * (((1*x) - 1) * (((1*x) + 2*1) * (((x - 2) - 2*1) * (((1*x) + 3*1) * ((2*(1*x) + (x - 2) + 1) * (1))))))) = w^2
      have nc : (3 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 3 (by decide +kernel)
      refine divideSquare 3 _ (-448*x - 56) nc ?_
      linear_combination (-9*x^4 + 90*x^3 - 723*x^2 + 6914*x + 784) * q

set_option maxHeartbeats 1100000 in
lemma line24 (h : Outside x y) (hl : y-x+2 = 0) : Isolated x y 24 := by
  have e : y = x-2 := by linear_combination hl
  have r := h.curve
  rw [e] at r
  have nz : (x+1)*x*(x-1)*(x-2)*(x-3) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.X.plus1 h.X.center) h.X.minus1) h.X.minus2) h.X.minus3)
  have fac : (x+1)*x*(x-1)*(x-2)*(x-3) * ((3*x^2+29*x+4)) = 0 := by
    calc
      _ = 4 * F x - F (x-2) := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row06 h remn hl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
lemma row07 (h : Outside x y) (q : 5*x^2+11*x+44 = 0) (hv : y+x-2 = 0) : Isolated x y 25 := by
  have he : 1*y = (-x + 2) := by linear_combination hv
  have hd : (1 : K) ≠ 0 := one_ne_zero
  refine ⟨1,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 1 x (-x + 2) j ≠ 0 := by
    rw [← he]
    exact early h 1 hd j hj
  have cross : (4*(1*x) + 9*1 - (-x + 2))*(4*(1*x) - (-x + 2) - 9*1) ≠ 0 := by
    have nc : (29568 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar h.ok 29568 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (25*x - 44) * hz + (-125*x + 595) * q
  obtain ⟨cross,n44⟩ := mul_ne_zero_iff.mp cross
  have n43 := cross
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 25 maskA = [0,1,15,21,43] by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 1 (by decide),small 15 (by decide),small 21 (by decide),n43, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^1 * ((2*1) * ((3*1) * (((-x + 2) + 2*1) * (((1*x) + 3*1) * ((4*(1*x) + 9*1 - (-x + 2)) * (1)))))) = w^2
      have nc : (1 : K) ≠ 0 := one_ne_zero
      refine divideSquare 1 _ (12*x + 36) nc ?_
      linear_combination (6*x + 18) * q
  · rw [show adj 25 maskB = [0,2,4,6,13,43,44] by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 2 (by decide),small 4 (by decide),small 6 (by decide),small 13 (by decide),n43,n44, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^1 * ((2*1) * ((5*1) * (((1*x)) * (((1*x) - 1) * (((1*x) + 2*1) * ((4*(1*x) + 9*1 - (-x + 2)) * ((4*(1*x) - (-x + 2) - 9*1) * (1)))))))) = w^2
      have nc : (1 : K) ≠ 0 := one_ne_zero
      refine divideSquare 1 _ (108*x + 132) nc ?_
      linear_combination (-50*x^3 + 100*x^2 + 514*x + 396) * q

set_option maxHeartbeats 1100000 in
lemma line25 (h : Outside x y) (hl : x+y-2 = 0) : Isolated x y 25 := by
  have e : y = -x+2 := by linear_combination hl
  have r := h.curve
  rw [e] at r
  have nz : (x+1)*x*(x-1)*(x-2)*(x-3) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.X.plus1 h.X.center) h.X.minus1) h.X.minus2) h.X.minus3)
  have fac : (x+1)*x*(x-1)*(x-2)*(x-3) * ((5*x^2+11*x+44)) = 0 := by
    calc
      _ = 4 * F x - F (-x+2) := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row07 h remn (by linear_combination hl)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
lemma row08 (h : Outside x y) (q : 5*x^2-11*x+44 = 0) (hv : y+x+2 = 0) : Isolated x y 26 := by
  have he : 1*y = (-x - 2) := by linear_combination hv
  have hd : (1 : K) ≠ 0 := one_ne_zero
  refine ⟨1,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 1 x (-x - 2) j ≠ 0 := by
    rw [← he]
    exact early h 1 hd j hj
  have cross : (4*(1*x) + 9*1 - (-x - 2))*(4*(1*x) - (-x - 2) - 9*1) ≠ 0 := by
    have nc : (29568 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar h.ok 29568 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-25*x - 44) * hz + (125*x + 595) * q
  obtain ⟨cross,n44⟩ := mul_ne_zero_iff.mp cross
  have n43 := cross
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 26 maskA = [0,1,7,9,14,20,44] by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 1 (by decide),small 7 (by decide),small 9 (by decide),small 14 (by decide),small 20 (by decide),n44, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^1 * ((2*1) * ((3*1) * (((1*x) + 1) * (((-x - 2) + 1) * (((-x - 2) - 2*1) * (((1*x) - 3*1) * ((4*(1*x) - (-x - 2) - 9*1) * (1)))))))) = w^2
      have nc : (5 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 5 (by decide +kernel)
      refine divideSquare 5 _ (-12*x + 708) nc ?_
      linear_combination (-150*x^3 - 570*x^2 + 2046*x + 11106) * q
  · rw [show adj 26 maskB = [0,2,4,9,12,43,44] by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 2 (by decide),small 4 (by decide),small 9 (by decide),small 12 (by decide),n43,n44, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^1 * ((2*1) * ((5*1) * (((1*x)) * (((-x - 2) + 1) * (((1*x) - 2*1) * ((4*(1*x) + 9*1 - (-x - 2)) * ((4*(1*x) - (-x - 2) - 9*1) * (1)))))))) = w^2
      have nc : (1 : K) ≠ 0 := one_ne_zero
      refine divideSquare 1 _ (-108*x + 132) nc ?_
      linear_combination (50*x^3 + 100*x^2 - 514*x + 396) * q

set_option maxHeartbeats 1100000 in
lemma line26 (h : Outside x y) (hl : x+y+2 = 0) : Isolated x y 26 := by
  have e : y = -x-2 := by linear_combination hl
  have r := h.curve
  rw [e] at r
  have nz : (x+3)*(x+2)*(x+1)*x*(x-1) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.X.plus3 h.X.plus2) h.X.plus1) h.X.center) h.X.minus1)
  have fac : (x+3)*(x+2)*(x+1)*x*(x-1) * ((5*x^2-11*x+44)) = 0 := by
    calc
      _ = 4 * F x - F (-x-2) := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row08 h remn (by linear_combination hl)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
lemma row11 (h : Outside x y) (q : 13*x^2-7 = 0) (hv : y-4*x = 0) : Isolated x y 28 := by
  have he : 1*y = (4*x) := by linear_combination hv
  have hd : (1 : K) ≠ 0 := one_ne_zero
  refine ⟨1,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 1 x (4*x) j ≠ 0 := by
    rw [← he]
    exact early h 1 hd j hj
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 28 maskA = [6,7,8,9,14,15,20,21] by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 6 (by decide),small 7 (by decide),small 8 (by decide),small 9 (by decide),small 14 (by decide),small 15 (by decide),small 20 (by decide),small 21 (by decide), fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * (((1*x) - 1) * (((1*x) + 1) * (((4*x) - 1) * (((4*x) + 1) * (((4*x) - 2*1) * (((4*x) + 2*1) * (((1*x) - 3*1) * (((1*x) + 3*1) * (1))))))))) = w^2
      have nc : (169 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 169 (by decide +kernel)
      refine divideSquare 169 _ (1980) nc ?_
      linear_combination (-562432*x^6 + 5497232*x^4 - 3868228*x^2 - 413172) * q
  · rw [show adj 28 maskB = [8,9,12,13,18,19,20,21] by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 8 (by decide),small 9 (by decide),small 12 (by decide),small 13 (by decide),small 18 (by decide),small 19 (by decide),small 20 (by decide),small 21 (by decide), fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * (((4*x) - 1) * (((4*x) + 1) * (((1*x) - 2*1) * (((1*x) + 2*1) * (((1*x) + (4*x) - 1) * (((1*x) + (4*x) + 1) * (((1*x) - 3*1) * (((1*x) + 3*1) * (1))))))))) = w^2
      have nc : (169 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 169 (by decide +kernel)
      refine divideSquare 169 _ (8910) nc ?_
      linear_combination (-878800*x^6 + 11041277*x^4 - 26864695*x^2 - 11194272) * q

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
lemma row12 (h : Outside x y) (q : 3*x^2-1 = 0) (hv : y-4*x = 0) : Isolated x y 28 := by
  have he : 1*y = (4*x) := by linear_combination hv
  have hd : (1 : K) ≠ 0 := one_ne_zero
  refine ⟨1,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 1 x (4*x) j ≠ 0 := by
    rw [← he]
    exact early h 1 hd j hj
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 28 maskA = [6,7,8,9,14,15,20,21] by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 6 (by decide),small 7 (by decide),small 8 (by decide),small 9 (by decide),small 14 (by decide),small 15 (by decide),small 20 (by decide),small 21 (by decide), fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * (((1*x) - 1) * (((1*x) + 1) * (((4*x) - 1) * (((4*x) + 1) * (((4*x) - 2*1) * (((4*x) + 2*1) * (((1*x) - 3*1) * (((1*x) + 3*1) * (1))))))))) = w^2
      have nc : (9 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 9 (by decide +kernel)
      refine divideSquare 9 _ (52) nc ?_
      linear_combination (-6912*x^6 + 68976*x^4 - 60924*x^2 + 212) * q
  · rw [show adj 28 maskB = [8,9,12,13,18,19,20,21] by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 8 (by decide),small 9 (by decide),small 12 (by decide),small 13 (by decide),small 18 (by decide),small 19 (by decide),small 20 (by decide),small 21 (by decide), fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * (((4*x) - 1) * (((4*x) + 1) * (((1*x) - 2*1) * (((1*x) + 2*1) * (((1*x) + (4*x) - 1) * (((1*x) + (4*x) + 1) * (((1*x) - 3*1) * (((1*x) + 3*1) * (1))))))))) = w^2
      have nc : (9 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 9 (by decide +kernel)
      refine divideSquare 9 _ (286) nc ?_
      linear_combination (-10800*x^6 + 137907*x^4 - 357249*x^2 - 78880) * q

set_option maxHeartbeats 1100000 in
lemma line28 (h : Outside x y) (hl : 4*x-y = 0) : Isolated x y 28 := by
  have e : y = 4*x := by linear_combination -hl
  have r := h.curve
  rw [e] at r
  have nz : 2*2*3*5*7*x*x*x ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.unit.n2 h.unit.n2) h.unit.n3) h.unit.n5) h.unit.n7) h.X.center) h.X.center) h.X.center)
  have fac : 2*2*3*5*7*x*x*x * ((13*x^2-7)*(3*x^2-1)) = 0 := by
    calc
      _ = F (4*x) - 4 * F x := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  rcases mul_eq_zero.mp remn with z | z
  · exact row11 h z (by linear_combination -hl)
  · exact row12 h z (by linear_combination -hl)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
lemma row13 (h : Outside x y) (q : 33*x^3-46*x^2-17*x-6 = 0) (hv : y+2*x-1 = 0) : Isolated x y 29 := by
  have he : 1*y = (-2*x + 1) := by linear_combination hv
  have hd : (1 : K) ≠ 0 := one_ne_zero
  refine ⟨1,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 1 x (-2*x + 1) j ≠ 0 := by
    rw [← he]
    exact early h 1 hd j hj
  have cross : ((-2*x + 1) - (1*x) - 2*1)*(2*(-2*x + 1) - (1*x) - 1)*(2*(-2*x + 1) - (1*x) - 3*1)*(4*(1*x) - (-2*x + 1) - 9*1) ≠ 0 := by
    have nc : (164640 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar h.ok 164640 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-9768*x^2 + 14837*x + 3198) * hz + (-133200*x^3 + 194250*x^2 + 55328*x - 32770) * q
  obtain ⟨cross,n44⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n40⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n31⟩ := mul_ne_zero_iff.mp cross
  have n23 := cross
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 29 maskA = [1,2,5,6,8,10,12,15,20,31,40,44] by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 1 (by decide),small 2 (by decide),small 5 (by decide),small 6 (by decide),small 8 (by decide),small 10 (by decide),small 12 (by decide),small 15 (by decide),small 20 (by decide),n31,n40,n44, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * ((3*1) * ((5*1) * (((-2*x + 1)) * (((1*x) - 1) * (((-2*x + 1) - 1) * (((-2*x + 1) - (1*x)) * (((1*x) - 2*1) * (((-2*x + 1) + 2*1) * (((1*x) - 3*1) * ((2*(-2*x + 1) - (1*x) - 1) * ((2*(-2*x + 1) - (1*x) - 3*1) * ((4*(1*x) - (-2*x + 1) - 9*1) * (1))))))))))))) = w^2
      have nc : (3993 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 3993 (by decide +kernel)
      refine divideSquare 3993 _ (946400*x^2 - 1174040*x - 644280) nc ?_
      linear_combination (-26090262000*x^7 + 224534376000*x^6 - 750992020020*x^5 + 1256829753960*x^4 - 1120483787280*x^3 + 506036114840*x^2 - 41769291500*x - 69182786400) * q
  · rw [show adj 29 maskB = [0,1,6,12,13,14,15,17,23,40] by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 1 (by decide),small 6 (by decide),small 12 (by decide),small 13 (by decide),small 14 (by decide),small 15 (by decide),small 17 (by decide),n23,n40, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * ((2*1) * ((3*1) * (((1*x) - 1) * (((1*x) - 2*1) * (((1*x) + 2*1) * (((-2*x + 1) - 2*1) * (((-2*x + 1) + 2*1) * (((-2*x + 1) + 1 - (1*x)) * (((-2*x + 1) - (1*x) - 2*1) * ((2*(-2*x + 1) - (1*x) - 3*1) * (1))))))))))) = w^2
      have nc : (121 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 121 (by decide +kernel)
      refine divideSquare 121 _ (1974*x^2 - 1470*x + 1764) nc ?_
      linear_combination (479160*x^5 - 354288*x^4 - 2054514*x^3 + 1728522*x^2 + 928236*x - 870000) * q

set_option maxHeartbeats 1100000 in
lemma line29 (h : Outside x y) (hl : 2*x+y-1 = 0) : Isolated x y 29 := by
  have e : y = -2*x+1 := by linear_combination hl
  have r := h.curve
  rw [e] at r
  have nz : 2*2*(x+1)*x*(x-1)*(x-2) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.unit.n2 h.unit.n2) h.X.plus1) h.X.center) h.X.minus1) h.X.minus2)
  have fac : 2*2*(x+1)*x*(x-1)*(x-2) * ((33*x^3-46*x^2-17*x-6)) = 0 := by
    calc
      _ = 4 * F x - F (-2*x+1) := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row13 h remn (by linear_combination hl)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
lemma row14 (h : Outside x y) (q : 33*x^3+46*x^2-17*x+6 = 0) (hv : y+2*x+1 = 0) : Isolated x y 30 := by
  have he : 1*y = (-2*x - 1) := by linear_combination hv
  have hd : (1 : K) ≠ 0 := one_ne_zero
  refine ⟨1,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 1 x (-2*x - 1) j ≠ 0 := by
    rw [← he]
    exact early h 1 hd j hj
  have cross : ((-2*x - 1) + 2*1 - (1*x))*(2*(-2*x - 1) + 1 - (1*x))*(2*(-2*x - 1) + 3*1 - (1*x))*(4*(1*x) + 9*1 - (-2*x - 1)) ≠ 0 := by
    have nc : (164640 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar h.ok 164640 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-9768*x^2 - 14837*x + 3198) * hz + (-133200*x^3 - 194250*x^2 + 55328*x + 32770) * q
  obtain ⟨cross,n43⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n41⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n32⟩ := mul_ne_zero_iff.mp cross
  have n24 := cross
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 30 maskA = [1,2,4,8,10,12,13,15,20,32,41,43] by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 1 (by decide),small 2 (by decide),small 4 (by decide),small 8 (by decide),small 10 (by decide),small 12 (by decide),small 13 (by decide),small 15 (by decide),small 20 (by decide),n32,n41,n43, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * ((3*1) * ((5*1) * (((1*x)) * (((-2*x - 1) - 1) * (((-2*x - 1) - (1*x)) * (((1*x) - 2*1) * (((1*x) + 2*1) * (((-2*x - 1) + 2*1) * (((1*x) - 3*1) * ((2*(-2*x - 1) + 1 - (1*x)) * ((2*(-2*x - 1) + 3*1 - (1*x)) * ((4*(1*x) + 9*1 - (-2*x - 1)) * (1))))))))))))) = w^2
      have nc : (3993 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 3993 (by decide +kernel)
      refine divideSquare 3993 _ (1000720*x^2 + 866320*x - 139440) nc ?_
      linear_combination (13045131000*x^7 - 24706687500*x^6 - 95611107240*x^5 + 93796659000*x^4 + 190856317080*x^3 + 14442024340*x^2 - 21518465000*x + 3240585600) * q
  · rw [show adj 30 maskB = [0,1,7,12,13,14,15,16,24,41] by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 1 (by decide),small 7 (by decide),small 12 (by decide),small 13 (by decide),small 14 (by decide),small 15 (by decide),small 16 (by decide),n24,n41, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * ((2*1) * ((3*1) * (((1*x) + 1) * (((1*x) - 2*1) * (((1*x) + 2*1) * (((-2*x - 1) - 2*1) * (((-2*x - 1) + 2*1) * (((-2*x - 1) - (1*x) - 1) * (((-2*x - 1) + 2*1 - (1*x)) * ((2*(-2*x - 1) + 3*1 - (1*x)) * (1))))))))))) = w^2
      have nc : (121 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 121 (by decide +kernel)
      refine divideSquare 121 _ (1974*x^2 + 1470*x + 1764) nc ?_
      linear_combination (479160*x^5 + 354288*x^4 - 2054514*x^3 - 1728522*x^2 + 928236*x + 870000) * q

set_option maxHeartbeats 1100000 in
lemma line30 (h : Outside x y) (hl : 2*x+y+1 = 0) : Isolated x y 30 := by
  have e : y = -2*x-1 := by linear_combination hl
  have r := h.curve
  rw [e] at r
  have nz : 2*2*(x+2)*(x+1)*x*(x-1) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.unit.n2 h.unit.n2) h.X.plus2) h.X.plus1) h.X.center) h.X.minus1)
  have fac : 2*2*(x+2)*(x+1)*x*(x-1) * ((33*x^3+46*x^2-17*x+6)) = 0 := by
    calc
      _ = 4 * F x - F (-2*x-1) := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row14 h remn (by linear_combination hl)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
lemma row15 (h : Outside x y) (q : 73*x^3-x^2-289*x+25 = 0) (hv : 2*y-x-1 = 0) : Isolated x y 31 := by
  have he : 2*y = (x + 1) := by linear_combination hv
  have hd : (2 : K) ≠ 0 := h.unit.n2
  refine ⟨2,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 2 x (x + 1) j ≠ 0 := by
    rw [← he]
    exact early h 2 hd j hj
  have cross : (2*(2*x) + (x + 1) - 2) ≠ 0 := by
    have nc : (4032 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar h.ok 4032 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (1825*x^2 + 340*x - 7157) * hz + (-125) * q
  have n29 := cross
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 31 maskA = [0,1,2,4,5,10,14,15,29] by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 1 (by decide),small 2 (by decide),small 4 (by decide),small 5 (by decide),small 10 (by decide),small 14 (by decide),small 15 (by decide),n29, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (2 : K)^1 * ((2*2) * ((3*2) * ((5*2) * (((2*x)) * (((x + 1)) * (((x + 1) - (2*x)) * (((x + 1) - 2*2) * (((x + 1) + 2*2) * ((2*(2*x) + (x + 1) - 2) * (1)))))))))) = w^2
      have nc : (73 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 73 (by decide +kernel)
      refine divideSquare 73 _ (13920*x^2 - 6720*x + 2400) nc ?_
      linear_combination (350400*x^3 + 635520*x^2 - 1696320*x + 230400) * q
  · rw [show adj 31 maskB = [] by decide +kernel]
    exact ⟨by simp, 1, by simp⟩

set_option maxHeartbeats 1100000 in
lemma line31 (h : Outside x y) (hl : 2*y-x-1 = 0) : Isolated x y 31 := by
  have e : 2*y = x+1 := by linear_combination hl
  have r := double h.curve
  rw [e] at r
  have nz : 7*(x+3)*(x+1)*(x-1)*(x-3) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.unit.n7 h.X.plus3) h.X.plus1) h.X.minus1) h.X.minus3)
  have fac : 7*(x+3)*(x+1)*(x-1)*(x-3) * ((73*x^3-x^2-289*x+25)) = 0 := by
    calc
      _ = 512 * F x - G (x+1) := by unfold G F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row15 h remn hl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
lemma row16 (h : Outside x y) (q : 73*x^3+x^2-289*x-25 = 0) (hv : 2*y-x+1 = 0) : Isolated x y 32 := by
  have he : 2*y = (x - 1) := by linear_combination hv
  have hd : (2 : K) ≠ 0 := h.unit.n2
  refine ⟨2,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 2 x (x - 1) j ≠ 0 := by
    rw [← he]
    exact early h 2 hd j hj
  have cross : (2*(2*x) + (x - 1) + 2) ≠ 0 := by
    have nc : (4032 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar h.ok 4032 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-1825*x^2 + 340*x + 7157) * hz + (125) * q
  have n30 := cross
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 32 maskA = [0,1,2,4,5,10,14,15,30] by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 1 (by decide),small 2 (by decide),small 4 (by decide),small 5 (by decide),small 10 (by decide),small 14 (by decide),small 15 (by decide),n30, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (2 : K)^1 * ((2*2) * ((3*2) * ((5*2) * (((2*x)) * (((x - 1)) * (((x - 1) - (2*x)) * (((x - 1) - 2*2) * (((x - 1) + 2*2) * ((2*(2*x) + (x - 1) + 2) * (1)))))))))) = w^2
      have nc : (73 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 73 (by decide +kernel)
      refine divideSquare 73 _ (13920*x^2 + 6720*x + 2400) nc ?_
      linear_combination (350400*x^3 - 635520*x^2 - 1696320*x - 230400) * q
  · rw [show adj 32 maskB = [] by decide +kernel]
    exact ⟨by simp, 1, by simp⟩

set_option maxHeartbeats 1100000 in
lemma line32 (h : Outside x y) (hl : 2*y-x+1 = 0) : Isolated x y 32 := by
  have e : 2*y = x-1 := by linear_combination hl
  have r := double h.curve
  rw [e] at r
  have nz : 7*(x+3)*(x+1)*(x-1)*(x-3) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.unit.n7 h.X.plus3) h.X.plus1) h.X.minus1) h.X.minus3)
  have fac : 7*(x+3)*(x+1)*(x-1)*(x-3) * ((73*x^3+x^2-289*x-25)) = 0 := by
    calc
      _ = 512 * F x - G (x-1) := by unfold G F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row16 h remn hl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
lemma row17 (h : Outside x y) (q : 31*x^3+50*x^2+x-30 = 0) (hv : y-2*x-1 = 0) : Isolated x y 33 := by
  have he : 1*y = (2*x + 1) := by linear_combination hv
  have hd : (1 : K) ≠ 0 := one_ne_zero
  refine ⟨1,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 1 x (2*x + 1) j ≠ 0 := by
    rw [← he]
    exact early h 1 hd j hj
  have cross : ((1*x) + (2*x + 1) - 3*1)*(2*(2*x + 1) + 3*1 - (1*x)) ≠ 0 := by
    have nc : (13720 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar h.ok 13720 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-10323*x^2 - 22230*x - 15223) * hz + (2997*x + 4617) * q
  obtain ⟨cross,n41⟩ := mul_ne_zero_iff.mp cross
  have n35 := cross
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 33 maskA = [1,3,4,5,7,11,14,20,35,41] by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 1 (by decide),small 3 (by decide),small 4 (by decide),small 5 (by decide),small 7 (by decide),small 11 (by decide),small 14 (by decide),small 20 (by decide),n35,n41, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * ((3*1) * ((7*1) * (((1*x)) * (((2*x + 1)) * (((1*x) + 1) * (((1*x) + (2*x + 1)) * (((2*x + 1) - 2*1) * (((1*x) - 3*1) * (((1*x) + (2*x + 1) - 3*1) * ((2*(2*x + 1) + 3*1 - (1*x)) * (1))))))))))) = w^2
      have nc : (961 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 961 (by decide +kernel)
      refine divideSquare 961 _ (46620*x^2 + 70980*x - 59220) nc ?_
      linear_combination (-67565988*x^5 + 154021392*x^4 + 206074701*x^3 - 223808676*x^2 + 256938423*x - 116900280) * q
  · rw [show adj 33 maskB = [] by decide +kernel]
    exact ⟨by simp, 1, by simp⟩

set_option maxHeartbeats 1100000 in
lemma line33 (h : Outside x y) (hl : 2*x-y+1 = 0) : Isolated x y 33 := by
  have e : y = 2*x+1 := by linear_combination -hl
  have r := h.curve
  rw [e] at r
  have nz : 2*2*(x+2)*(x+1)*x*(x-1) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.unit.n2 h.unit.n2) h.X.plus2) h.X.plus1) h.X.center) h.X.minus1)
  have fac : 2*2*(x+2)*(x+1)*x*(x-1) * ((31*x^3+50*x^2+x-30)) = 0 := by
    calc
      _ = F (2*x+1) - 4 * F x := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row17 h remn (by linear_combination -hl)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
lemma row18 (h : Outside x y) (q : 31*x^3-50*x^2+x+30 = 0) (hv : y-2*x+1 = 0) : Isolated x y 34 := by
  have he : 1*y = (2*x - 1) := by linear_combination hv
  have hd : (1 : K) ≠ 0 := one_ne_zero
  refine ⟨1,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 1 x (2*x - 1) j ≠ 0 := by
    rw [← he]
    exact early h 1 hd j hj
  have cross : ((1*x) + (2*x - 1) + 3*1)*(2*(2*x - 1) - (1*x) - 3*1) ≠ 0 := by
    have nc : (13720 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar h.ok 13720 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-10323*x^2 + 22230*x - 15223) * hz + (2997*x - 4617) * q
  obtain ⟨cross,n40⟩ := mul_ne_zero_iff.mp cross
  have n36 := cross
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 34 maskA = [1,3,4,6,11,13,14,20,36,40] by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 1 (by decide),small 3 (by decide),small 4 (by decide),small 6 (by decide),small 11 (by decide),small 13 (by decide),small 14 (by decide),small 20 (by decide),n36,n40, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * ((3*1) * ((7*1) * (((1*x)) * (((1*x) - 1) * (((1*x) + (2*x - 1)) * (((1*x) + 2*1) * (((2*x - 1) - 2*1) * (((1*x) - 3*1) * (((1*x) + (2*x - 1) + 3*1) * ((2*(2*x - 1) - (1*x) - 3*1) * (1))))))))))) = w^2
      have nc : (961 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 961 (by decide +kernel)
      refine divideSquare 961 _ (67410*x^2 - 48090*x - 36540) nc ?_
      linear_combination (-33782994*x^5 + 108795771*x^4 + 112754502*x^3 - 439589661*x^2 + 232027362*x + 44505720) * q
  · rw [show adj 34 maskB = [] by decide +kernel]
    exact ⟨by simp, 1, by simp⟩

set_option maxHeartbeats 1100000 in
lemma line34 (h : Outside x y) (hl : 2*x-y-1 = 0) : Isolated x y 34 := by
  have e : y = 2*x-1 := by linear_combination -hl
  have r := h.curve
  rw [e] at r
  have nz : 2*2*(x+1)*x*(x-1)*(x-2) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.unit.n2 h.unit.n2) h.X.plus1) h.X.center) h.X.minus1) h.X.minus2)
  have fac : 2*2*(x+1)*x*(x-1)*(x-2) * ((31*x^3-50*x^2+x+30)) = 0 := by
    calc
      _ = F (2*x-1) - 4 * F x := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row18 h remn (by linear_combination -hl)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
lemma row19 (h : Outside x y) (q : 5*x^3+9*x^2+118*x-96 = 0) (hv : y+x-3 = 0) : Isolated x y 35 := by
  have he : 1*y = (-x + 3) := by linear_combination hv
  have hd : (1 : K) ≠ 0 := one_ne_zero
  refine ⟨1,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 1 x (-x + 3) j ≠ 0 := by
    rw [← he]
    exact early h 1 hd j hj
  have cross : (2*(1*x) + 1 - (-x + 3)) ≠ 0 := by
    have nc : (320 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar h.ok 320 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (45*x^2 + 111*x + 1136) * hz + (-27) * q
  have n33 := cross
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 35 maskA = [0,2,6,9,12,13,15,21,33] by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 2 (by decide),small 6 (by decide),small 9 (by decide),small 12 (by decide),small 13 (by decide),small 15 (by decide),small 21 (by decide),n33, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^1 * ((2*1) * ((5*1) * (((1*x) - 1) * (((-x + 3) + 1) * (((1*x) - 2*1) * (((1*x) + 2*1) * (((-x + 3) + 2*1) * (((1*x) + 3*1) * ((2*(1*x) + 1 - (-x + 3)) * (1)))))))))) = w^2
      have nc : (5 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 5 (by decide +kernel)
      refine divideSquare 5 _ (-516*x^2 + 108*x + 264) nc ?_
      linear_combination (-150*x^4 + 1420*x^3 + 1034*x^2 + 248*x - 1976) * q
  · rw [show adj 35 maskB = [0,2,4,9,10,13,21] by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 2 (by decide),small 4 (by decide),small 9 (by decide),small 10 (by decide),small 13 (by decide),small 21 (by decide), fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^1 * ((2*1) * ((5*1) * (((1*x)) * (((-x + 3) + 1) * (((-x + 3) - (1*x)) * (((1*x) + 2*1) * (((1*x) + 3*1) * (1)))))))) = w^2
      have nc : (1 : K) ≠ 0 := one_ne_zero
      refine divideSquare 1 _ (8*x^2 - 44*x + 48) nc ?_
      linear_combination (-4*x^2 + 22*x - 24) * q

set_option maxHeartbeats 1100000 in
lemma line35 (h : Outside x y) (hl : x+y-3 = 0) : Isolated x y 35 := by
  have e : y = -x+3 := by linear_combination hl
  have r := h.curve
  rw [e] at r
  have nz : x*(x-1)*(x-2)*(x-3) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero h.X.center h.X.minus1) h.X.minus2) h.X.minus3)
  have fac : x*(x-1)*(x-2)*(x-3) * ((5*x^3+9*x^2+118*x-96)) = 0 := by
    calc
      _ = 4 * F x - F (-x+3) := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row19 h remn (by linear_combination hl)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
lemma row20 (h : Outside x y) (q : 5*x^3-9*x^2+118*x+96 = 0) (hv : y+x+3 = 0) : Isolated x y 36 := by
  have he : 1*y = (-x - 3) := by linear_combination hv
  have hd : (1 : K) ≠ 0 := one_ne_zero
  refine ⟨1,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 1 x (-x - 3) j ≠ 0 := by
    rw [← he]
    exact early h 1 hd j hj
  have cross : (2*(1*x) - (-x - 3) - 1) ≠ 0 := by
    have nc : (320 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar h.ok 320 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-45*x^2 + 111*x - 1136) * hz + (27) * q
  have n34 := cross
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 36 maskA = [0,2,7,8,9,12,14,20,34] by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 2 (by decide),small 7 (by decide),small 8 (by decide),small 9 (by decide),small 12 (by decide),small 14 (by decide),small 20 (by decide),n34, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^1 * ((2*1) * ((5*1) * (((1*x) + 1) * (((-x - 3) - 1) * (((-x - 3) + 1) * (((1*x) - 2*1) * (((-x - 3) - 2*1) * (((1*x) - 3*1) * ((2*(1*x) - (-x - 3) - 1) * (1)))))))))) = w^2
      have nc : (5 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 5 (by decide +kernel)
      refine divideSquare 5 _ (-516*x^2 - 108*x + 264) nc ?_
      linear_combination (150*x^4 + 1420*x^3 - 1034*x^2 + 248*x + 1976) * q
  · rw [show adj 36 maskB = [0,1,2,4,8,10,11,12,20] by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 1 (by decide),small 2 (by decide),small 4 (by decide),small 8 (by decide),small 10 (by decide),small 11 (by decide),small 12 (by decide),small 20 (by decide), fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^1 * ((2*1) * ((3*1) * ((5*1) * (((1*x)) * (((-x - 3) - 1) * (((-x - 3) - (1*x)) * (((1*x) + (-x - 3)) * (((1*x) - 2*1) * (((1*x) - 3*1) * (1)))))))))) = w^2
      have nc : (1 : K) ≠ 0 := one_ne_zero
      refine divideSquare 1 _ (24*x^2 + 132*x + 144) nc ?_
      linear_combination (36*x^2 + 198*x + 216) * q

set_option maxHeartbeats 1100000 in
lemma line36 (h : Outside x y) (hl : x+y+3 = 0) : Isolated x y 36 := by
  have e : y = -x-3 := by linear_combination hl
  have r := h.curve
  rw [e] at r
  have nz : (x+3)*(x+2)*(x+1)*x ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero h.X.plus3 h.X.plus2) h.X.plus1) h.X.center)
  have fac : (x+3)*(x+2)*(x+1)*x * ((5*x^3-9*x^2+118*x+96)) = 0 := by
    calc
      _ = 4 * F x - F (-x-3) := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row20 h remn (by linear_combination hl)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
lemma row22 (h : Outside x y) (q : 11*x^3-46*x^2+65*x-18 = 0) (hv : y+2*x-3 = 0) : Isolated x y 38 := by
  have he : 1*y = (-2*x + 3) := by linear_combination hv
  have hd : (1 : K) ≠ 0 := one_ne_zero
  refine ⟨1,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 1 x (-2*x + 3) j ≠ 0 := by
    rw [← he]
    exact early h 1 hd j hj
  have cross : ((-2*x + 3) - (1*x) - 2*1) ≠ 0 := by
    have nc : (28 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar h.ok 28 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-99*x^2 + 381*x - 458) * hz + (-27) * q
  have n23 := cross
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 38 maskA = [0,2,3,5,6,7,9,11,13,14,23] by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 2 (by decide),small 3 (by decide),small 5 (by decide),small 6 (by decide),small 7 (by decide),small 9 (by decide),small 11 (by decide),small 13 (by decide),small 14 (by decide),n23, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^1 * ((2*1) * ((5*1) * ((7*1) * (((-2*x + 3)) * (((1*x) - 1) * (((1*x) + 1) * (((-2*x + 3) + 1) * (((1*x) + (-2*x + 3)) * (((1*x) + 2*1) * (((-2*x + 3) - 2*1) * (((-2*x + 3) - (1*x) - 2*1) * (1)))))))))))) = w^2
      have nc : (121 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 121 (by decide +kernel)
      refine divideSquare 121 _ (24220*x^2 - 59500*x + 19320) nc ?_
      linear_combination (2236080*x^5 - 2574880*x^4 - 16340940*x^3 + 105840*x^2 + 62636980*x - 24836280) * q
  · rw [show adj 38 maskB = [5,7,8,11,13,17] by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 5 (by decide),small 7 (by decide),small 8 (by decide),small 11 (by decide),small 13 (by decide),small 17 (by decide), fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * (((-2*x + 3)) * (((1*x) + 1) * (((-2*x + 3) - 1) * (((1*x) + (-2*x + 3)) * (((1*x) + 2*1) * (((-2*x + 3) + 1 - (1*x)) * (1))))))) = w^2
      have nc : (11 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 11 (by decide +kernel)
      refine divideSquare 11 _ (-46*x^2 + 142*x + 48) nc ?_
      linear_combination (-132*x^3 - 46*x^2 + 1066*x + 840) * q

set_option maxHeartbeats 1100000 in
lemma line38 (h : Outside x y) (hl : 2*x+y-3 = 0) : Isolated x y 38 := by
  have e : y = -2*x+3 := by linear_combination hl
  have r := h.curve
  rw [e] at r
  have nz : 2*2*3*x*(x-1)*(x-2)*(x-3) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.unit.n2 h.unit.n2) h.unit.n3) h.X.center) h.X.minus1) h.X.minus2) h.X.minus3)
  have fac : 2*2*3*x*(x-1)*(x-2)*(x-3) * ((11*x^3-46*x^2+65*x-18)) = 0 := by
    calc
      _ = 4 * F x - F (-2*x+3) := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row22 h remn (by linear_combination hl)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
lemma row23 (h : Outside x y) (q : 11*x^3+46*x^2+65*x+18 = 0) (hv : y+2*x+3 = 0) : Isolated x y 39 := by
  have he : 1*y = (-2*x - 3) := by linear_combination hv
  have hd : (1 : K) ≠ 0 := one_ne_zero
  refine ⟨1,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 1 x (-2*x - 3) j ≠ 0 := by
    rw [← he]
    exact early h 1 hd j hj
  have cross : ((-2*x - 3) + 2*1 - (1*x)) ≠ 0 := by
    have nc : (28 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar h.ok 28 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (99*x^2 + 381*x + 458) * hz + (27) * q
  have n24 := cross
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 39 maskA = [0,2,3,5,6,7,8,11,12,15,24] by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 2 (by decide),small 3 (by decide),small 5 (by decide),small 6 (by decide),small 7 (by decide),small 8 (by decide),small 11 (by decide),small 12 (by decide),small 15 (by decide),n24, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^1 * ((2*1) * ((5*1) * ((7*1) * (((-2*x - 3)) * (((1*x) - 1) * (((1*x) + 1) * (((-2*x - 3) - 1) * (((1*x) + (-2*x - 3)) * (((1*x) - 2*1) * (((-2*x - 3) + 2*1) * (((-2*x - 3) + 2*1 - (1*x)) * (1)))))))))))) = w^2
      have nc : (121 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 121 (by decide +kernel)
      refine divideSquare 121 _ (24220*x^2 + 59500*x + 19320) nc ?_
      linear_combination (2236080*x^5 + 2574880*x^4 - 16340940*x^3 - 105840*x^2 + 62636980*x + 24836280) * q
  · rw [show adj 39 maskB = [5,6,9,11,12,16] by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 5 (by decide),small 6 (by decide),small 9 (by decide),small 11 (by decide),small 12 (by decide),small 16 (by decide), fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * (((-2*x - 3)) * (((1*x) - 1) * (((-2*x - 3) + 1) * (((1*x) + (-2*x - 3)) * (((1*x) - 2*1) * (((-2*x - 3) - (1*x) - 1) * (1))))))) = w^2
      have nc : (11 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 11 (by decide +kernel)
      refine divideSquare 11 _ (-46*x^2 - 142*x + 48) nc ?_
      linear_combination (-132*x^3 + 46*x^2 + 1066*x - 840) * q

set_option maxHeartbeats 1100000 in
lemma line39 (h : Outside x y) (hl : 2*x+y+3 = 0) : Isolated x y 39 := by
  have e : y = -2*x-3 := by linear_combination hl
  have r := h.curve
  rw [e] at r
  have nz : 2*2*3*(x+3)*(x+2)*(x+1)*x ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.unit.n2 h.unit.n2) h.unit.n3) h.X.plus3) h.X.plus2) h.X.plus1) h.X.center)
  have fac : 2*2*3*(x+3)*(x+2)*(x+1)*x * ((11*x^3+46*x^2+65*x+18)) = 0 := by
    calc
      _ = 4 * F x - F (-2*x-3) := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row23 h remn (by linear_combination hl)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
lemma row24 (h : Outside x y) (q : 73*x^3-3*x^2-313*x-45 = 0) (hv : 2*y-x-3 = 0) : Isolated x y 40 := by
  have he : 2*y = (x + 3) := by linear_combination hv
  have hd : (2 : K) ≠ 0 := h.unit.n2
  refine ⟨2,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 2 x (x + 3) j ≠ 0 := by
    rw [← he]
    exact early h 2 hd j hj
  have cross : (2*(2*x) + (x + 3) - 2)*(2*(2*x) - (x + 3) - 2)*(4*(2*x) + 9*2 - (x + 3)) ≠ 0 := by
    have nc : (1284096000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar h.ok 1284096000 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (16233083*x^2 - 5128508*x - 62157103) * hz + (-23348955*x^2 - 9371266*x + 75059705) * q
  obtain ⟨cross,n43⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n34⟩ := mul_ne_zero_iff.mp cross
  have n29 := cross
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 40 maskA = [2,6,13,15,19,29,34] by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 2 (by decide),small 6 (by decide),small 13 (by decide),small 15 (by decide),small 19 (by decide),n29,n34, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (2 : K)^1 * ((5*2) * (((2*x) - 2) * (((2*x) + 2*2) * (((x + 3) + 2*2) * (((2*x) + (x + 3) + 2) * ((2*(2*x) + (x + 3) - 2) * ((2*(2*x) - (x + 3) - 2) * (1)))))))) = w^2
      have nc : (73 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 73 (by decide +kernel)
      refine divideSquare 73 _ (7480*x^2 + 14400*x - 4600) nc ?_
      linear_combination (-262800*x^3 - 2165760*x^2 - 1453840*x + 2845600) * q
  · rw [show adj 40 maskB = [0,4,10,12,13,15,18,29,43] by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 4 (by decide),small 10 (by decide),small 12 (by decide),small 13 (by decide),small 15 (by decide),small 18 (by decide),n29,n43, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (2 : K)^1 * ((2*2) * (((2*x)) * (((x + 3) - (2*x)) * (((2*x) - 2*2) * (((2*x) + 2*2) * (((x + 3) + 2*2) * (((2*x) + (x + 3) - 2) * ((2*(2*x) + (x + 3) - 2) * ((4*(2*x) + 9*2 - (x + 3)) * (1)))))))))) = w^2
      have nc : (5329 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 5329 (by decide +kernel)
      refine divideSquare 5329 _ (-620160*x^2 - 1818240*x - 472320) nc ?_
      linear_combination (2614194240*x^5 + 17560291328*x^4 - 22278137664*x^3 - 127719268352*x^2 - 54576178944*x - 4957470720) * q

set_option maxHeartbeats 1100000 in
lemma line40 (h : Outside x y) (hl : 2*y-x-3 = 0) : Isolated x y 40 := by
  have e : 2*y = x+3 := by linear_combination hl
  have r := double h.curve
  rw [e] at r
  have nz : 7*(x+3)*(x+1)*(x-1)*(x-3) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.unit.n7 h.X.plus3) h.X.plus1) h.X.minus1) h.X.minus3)
  have fac : 7*(x+3)*(x+1)*(x-1)*(x-3) * ((73*x^3-3*x^2-313*x-45)) = 0 := by
    calc
      _ = 512 * F x - G (x+3) := by unfold G F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row24 h remn hl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
lemma row25 (h : Outside x y) (q : 73*x^3+3*x^2-313*x+45 = 0) (hv : 2*y-x+3 = 0) : Isolated x y 41 := by
  have he : 2*y = (x - 3) := by linear_combination hv
  have hd : (2 : K) ≠ 0 := h.unit.n2
  refine ⟨2,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 2 x (x - 3) j ≠ 0 := by
    rw [← he]
    exact early h 2 hd j hj
  have cross : (2*(2*x) + (x - 3) + 2)*(2*(2*x) + 2 - (x - 3))*(4*(2*x) - (x - 3) - 9*2) ≠ 0 := by
    have nc : (1284096000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar h.ok 1284096000 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-16233083*x^2 - 5128508*x + 62157103) * hz + (23348955*x^2 - 9371266*x - 75059705) * q
  obtain ⟨cross,n44⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n33⟩ := mul_ne_zero_iff.mp cross
  have n30 := cross
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 41 maskA = [2,7,12,14,18,30,33] by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 2 (by decide),small 7 (by decide),small 12 (by decide),small 14 (by decide),small 18 (by decide),n30,n33, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (2 : K)^1 * ((5*2) * (((2*x) + 2) * (((2*x) - 2*2) * (((x - 3) - 2*2) * (((2*x) + (x - 3) - 2) * ((2*(2*x) + (x - 3) + 2) * ((2*(2*x) + 2 - (x - 3)) * (1)))))))) = w^2
      have nc : (73 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 73 (by decide +kernel)
      refine divideSquare 73 _ (7480*x^2 - 14400*x - 4600) nc ?_
      linear_combination (-262800*x^3 + 2165760*x^2 - 1453840*x - 2845600) * q
  · rw [show adj 41 maskB = [0,4,10,12,13,14,19,30,44] by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 4 (by decide),small 10 (by decide),small 12 (by decide),small 13 (by decide),small 14 (by decide),small 19 (by decide),n30,n44, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (2 : K)^1 * ((2*2) * (((2*x)) * (((x - 3) - (2*x)) * (((2*x) - 2*2) * (((2*x) + 2*2) * (((x - 3) - 2*2) * (((2*x) + (x - 3) + 2) * ((2*(2*x) + (x - 3) + 2) * ((4*(2*x) - (x - 3) - 9*2) * (1)))))))))) = w^2
      have nc : (5329 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 5329 (by decide +kernel)
      refine divideSquare 5329 _ (-620160*x^2 + 1818240*x - 472320) nc ?_
      linear_combination (2614194240*x^5 - 17560291328*x^4 - 22278137664*x^3 + 127719268352*x^2 - 54576178944*x + 4957470720) * q

set_option maxHeartbeats 1100000 in
lemma line41 (h : Outside x y) (hl : 2*y-x+3 = 0) : Isolated x y 41 := by
  have e : 2*y = x-3 := by linear_combination hl
  have r := double h.curve
  rw [e] at r
  have nz : 7*(x+3)*(x+1)*(x-1)*(x-3) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.unit.n7 h.X.plus3) h.X.plus1) h.X.minus1) h.X.minus3)
  have fac : 7*(x+3)*(x+1)*(x-1)*(x-3) * ((73*x^3+3*x^2-313*x+45)) = 0 := by
    calc
      _ = 512 * F x - G (x-3) := by unfold G F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row25 h remn hl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
lemma row27 (h : Outside x y) (q : 39*x^3+240*x^2+491*x+330 = 0) (hv : y-4*x-9 = 0) : Isolated x y 43 := by
  have he : 1*y = (4*x + 9) := by linear_combination hv
  have hd : (1 : K) ≠ 0 := one_ne_zero
  refine ⟨1,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 1 x (4*x + 9) j ≠ 0 := by
    rw [← he]
    exact early h 1 hd j hj
  have cross : ((4*x + 9) - (1*x) - 2*1)*((4*x + 9) + 2*1 - (1*x))*((1*x) + (4*x + 9) - 2*1)*((1*x) + (4*x + 9) + 2*1)*(2*(1*x) + (4*x + 9) + 1)*(2*(4*x + 9) - (1*x) - 3*1) ≠ 0 := by
    have nc : (29541811200 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar h.ok 29541811200 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-570847407*x^2 - 2494652025*x - 2809110298) * hz + (138320717850*x^5 + 1608083917110*x^4 + 7298800471788*x^3 + 16223161489108*x^2 + 17692061540154*x + 7570641773750) * q
  obtain ⟨cross,n40⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n30⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n26⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n25⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n24⟩ := mul_ne_zero_iff.mp cross
  have n23 := cross
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 43 maskA = [0,2,4,7,17,20,23,24,25,30] by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 2 (by decide),small 4 (by decide),small 7 (by decide),small 17 (by decide),small 20 (by decide),n23,n24,n25,n30, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * ((2*1) * ((5*1) * (((1*x)) * (((1*x) + 1) * (((4*x + 9) + 1 - (1*x)) * (((1*x) - 3*1) * (((4*x + 9) - (1*x) - 2*1) * (((4*x + 9) + 2*1 - (1*x)) * (((1*x) + (4*x + 9) - 2*1) * ((2*(1*x) + (4*x + 9) + 1) * (1))))))))))) = w^2
      have nc : (169 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 169 (by decide +kernel)
      refine divideSquare 169 _ (100520*x^2 + 359760*x + 323400) nc ?_
      linear_combination (-5931900*x^5 - 25187760*x^4 + 41575560*x^3 + 220334160*x^2 + 373522100*x + 316932000) * q
  · rw [show adj 43 maskB = [2,4,10,12,15,16,17,20,25,26,40] by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 2 (by decide),small 4 (by decide),small 10 (by decide),small 12 (by decide),small 15 (by decide),small 16 (by decide),small 17 (by decide),small 20 (by decide),n25,n26,n40, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^1 * ((5*1) * (((1*x)) * (((4*x + 9) - (1*x)) * (((1*x) - 2*1) * (((4*x + 9) + 2*1) * (((4*x + 9) - (1*x) - 1) * (((4*x + 9) + 1 - (1*x)) * (((1*x) - 3*1) * (((1*x) + (4*x + 9) - 2*1) * (((1*x) + (4*x + 9) + 2*1) * ((2*(4*x + 9) - (1*x) - 3*1) * (1)))))))))))) = w^2
      have nc : (6591 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 6591 (by decide +kernel)
      refine divideSquare 6591 _ (6328080*x^2 + 25550360*x + 29040000) nc ?_
      linear_combination (-105261565500*x^7 - 667254220425*x^6 + 331740419985*x^5 + 8723717486055*x^4 + 9619875745935*x^3 - 24591497572770*x^2 - 35431209919600*x + 2555520000000) * q

set_option maxHeartbeats 1100000 in
lemma line43 (h : Outside x y) (hl : 4*x-y+9 = 0) : Isolated x y 43 := by
  have e : y = 4*x+9 := by linear_combination -hl
  have r := h.curve
  rw [e] at r
  have nz : 2*2*3*7*(x+3)*(x+3)*(x+2) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.unit.n2 h.unit.n2) h.unit.n3) h.unit.n7) h.X.plus3) h.X.plus3) h.X.plus2)
  have fac : 2*2*3*7*(x+3)*(x+3)*(x+2) * ((5*x+8)*(39*x^3+240*x^2+491*x+330)) = 0 := by
    calc
      _ = F (4*x+9) - 4 * F x := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  rcases mul_eq_zero.mp remn with z | z
  · exact row03 h z (by linear_combination 4 * z - 5 * hl)
  · exact row27 h z (by linear_combination -hl)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
lemma row28 (h : Outside x y) (q : 39*x^3-240*x^2+491*x-330 = 0) (hv : y-4*x+9 = 0) : Isolated x y 44 := by
  have he : 1*y = (4*x - 9) := by linear_combination hv
  have hd : (1 : K) ≠ 0 := one_ne_zero
  refine ⟨1,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 1 x (4*x - 9) j ≠ 0 := by
    rw [← he]
    exact early h 1 hd j hj
  have cross : ((4*x - 9) - (1*x) - 2*1)*((4*x - 9) + 2*1 - (1*x))*((1*x) + (4*x - 9) - 2*1)*((1*x) + (4*x - 9) + 2*1)*(2*(1*x) + (4*x - 9) - 1)*(2*(4*x - 9) + 3*1 - (1*x)) ≠ 0 := by
    have nc : (29541811200 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar h.ok 29541811200 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-570847407*x^2 + 2494652025*x - 2809110298) * hz + (138320717850*x^5 - 1608083917110*x^4 + 7298800471788*x^3 - 16223161489108*x^2 + 17692061540154*x - 7570641773750) * q
  obtain ⟨cross,n41⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n29⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n26⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n25⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n24⟩ := mul_ne_zero_iff.mp cross
  have n23 := cross
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 44 maskA = [0,2,4,6,16,21,23,24,26,29] by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 2 (by decide),small 4 (by decide),small 6 (by decide),small 16 (by decide),small 21 (by decide),n23,n24,n26,n29, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * ((2*1) * ((5*1) * (((1*x)) * (((1*x) - 1) * (((4*x - 9) - (1*x) - 1) * (((1*x) + 3*1) * (((4*x - 9) - (1*x) - 2*1) * (((4*x - 9) + 2*1 - (1*x)) * (((1*x) + (4*x - 9) + 2*1) * ((2*(1*x) + (4*x - 9) - 1) * (1))))))))))) = w^2
      have nc : (169 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 169 (by decide +kernel)
      refine divideSquare 169 _ (100520*x^2 - 359760*x + 323400) nc ?_
      linear_combination (-5931900*x^5 + 25187760*x^4 + 41575560*x^3 - 220334160*x^2 + 373522100*x - 316932000) * q
  · rw [show adj 44 maskB = [2,4,10,13,14,16,17,21,25,26,41] by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 2 (by decide),small 4 (by decide),small 10 (by decide),small 13 (by decide),small 14 (by decide),small 16 (by decide),small 17 (by decide),small 21 (by decide),n25,n26,n41, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^1 * ((5*1) * (((1*x)) * (((4*x - 9) - (1*x)) * (((1*x) + 2*1) * (((4*x - 9) - 2*1) * (((4*x - 9) - (1*x) - 1) * (((4*x - 9) + 1 - (1*x)) * (((1*x) + 3*1) * (((1*x) + (4*x - 9) - 2*1) * (((1*x) + (4*x - 9) + 2*1) * ((2*(4*x - 9) + 3*1 - (1*x)) * (1)))))))))))) = w^2
      have nc : (6591 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 6591 (by decide +kernel)
      refine divideSquare 6591 _ (6328080*x^2 - 25550360*x + 29040000) nc ?_
      linear_combination (-105261565500*x^7 + 667254220425*x^6 + 331740419985*x^5 - 8723717486055*x^4 + 9619875745935*x^3 + 24591497572770*x^2 - 35431209919600*x - 2555520000000) * q

set_option maxHeartbeats 1100000 in
lemma line44 (h : Outside x y) (hl : 4*x-y-9 = 0) : Isolated x y 44 := by
  have e : y = 4*x-9 := by linear_combination -hl
  have r := h.curve
  rw [e] at r
  have nz : 2*2*3*7*(x-2)*(x-3)*(x-3) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.unit.n2 h.unit.n2) h.unit.n3) h.unit.n7) h.X.minus2) h.X.minus3) h.X.minus3)
  have fac : 2*2*3*7*(x-2)*(x-3)*(x-3) * ((5*x-8)*(39*x^3-240*x^2+491*x-330)) = 0 := by
    calc
      _ = F (4*x-9) - 4 * F x := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  rcases mul_eq_zero.mp remn with z | z
  · exact row04 h z (by linear_combination 4 * z - 5 * hl)
  · exact row28 h z (by linear_combination -hl)

set_option maxHeartbeats 3500000 in
lemma isolate (h : Outside x y) (i : ℕ) (hi : i < 48)
    (he : testAt 1 x y i = 0) : Isolated x y i := by
  by_cases low : i < 23
  · exact (early h 1 one_ne_zero i low (by rw [one_mul]; exact he)).elim
  interval_cases i
  · apply line23 h
    change y - (1*x) - 2*1 = 0 at he
    linear_combination he
  · apply line24 h
    change y + 2*1 - (1*x) = 0 at he
    linear_combination he
  · apply line25 h
    change (1*x) + y - 2*1 = 0 at he
    linear_combination he
  · apply line26 h
    change (1*x) + y + 2*1 = 0 at he
    linear_combination he
  · refine ⟨1,one_ne_zero,?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl|rfl
    · rw [show adj 27 maskA = [] by decide +kernel]
      exact ⟨by simp, 1, by simp⟩
    · rw [show adj 27 maskB = [] by decide +kernel]
      exact ⟨by simp, 1, by simp⟩
  · apply line28 h
    change 4*(1*x) - y = 0 at he
    linear_combination he
  · apply line29 h
    change 2*(1*x) + y - 1 = 0 at he
    linear_combination he
  · apply line30 h
    change 2*(1*x) + y + 1 = 0 at he
    linear_combination he
  · apply line31 h
    change 2*y - (1*x) - 1 = 0 at he
    linear_combination he
  · apply line32 h
    change 2*y + 1 - (1*x) = 0 at he
    linear_combination he
  · apply line33 h
    change 2*(1*x) + 1 - y = 0 at he
    linear_combination he
  · apply line34 h
    change 2*(1*x) - y - 1 = 0 at he
    linear_combination he
  · apply line35 h
    change (1*x) + y - 3*1 = 0 at he
    linear_combination he
  · apply line36 h
    change (1*x) + y + 3*1 = 0 at he
    linear_combination he
  · refine ⟨1,one_ne_zero,?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl|rfl
    · rw [show adj 37 maskA = [] by decide +kernel]
      exact ⟨by simp, 1, by simp⟩
    · rw [show adj 37 maskB = [] by decide +kernel]
      exact ⟨by simp, 1, by simp⟩
  · apply line38 h
    change 2*(1*x) + y - 3*1 = 0 at he
    linear_combination he
  · apply line39 h
    change 2*(1*x) + y + 3*1 = 0 at he
    linear_combination he
  · apply line40 h
    change 2*y - (1*x) - 3*1 = 0 at he
    linear_combination he
  · apply line41 h
    change 2*y + 3*1 - (1*x) = 0 at he
    linear_combination he
  · refine ⟨1,one_ne_zero,?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl|rfl
    · rw [show adj 42 maskA = [] by decide +kernel]
      exact ⟨by simp, 1, by simp⟩
    · rw [show adj 42 maskB = [] by decide +kernel]
      exact ⟨by simp, 1, by simp⟩
  · apply line43 h
    change 4*(1*x) + 9*1 - y = 0 at he
    linear_combination he
  · apply line44 h
    change 4*(1*x) - y - 9*1 = 0 at he
    linear_combination he
  · refine ⟨1,one_ne_zero,?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl|rfl
    · rw [show adj 45 maskA = [] by decide +kernel]
      exact ⟨by simp, 1, by simp⟩
    · rw [show adj 45 maskB = [] by decide +kernel]
      exact ⟨by simp, 1, by simp⟩
  · refine ⟨1,one_ne_zero,?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl|rfl
    · rw [show adj 46 maskA = [] by decide +kernel]
      exact ⟨by simp, 1, by simp⟩
    · rw [show adj 46 maskB = [] by decide +kernel]
      exact ⟨by simp, 1, by simp⟩
  · refine ⟨1,one_ne_zero,?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl|rfl
    · rw [show adj 47 maskA = [] by decide +kernel]
      exact ⟨by simp, 1, by simp⟩
    · rw [show adj 47 maskB = [] by decide +kernel]
      exact ⟨by simp, 1, by simp⟩

lemma units {p : ℕ} [Fact p.Prime] (large : 7 < p) : UnitsOK (ZMod p) := by
  have nz (k : ℕ) (hk : 0 < k) (small : k ≤ 7) : (k : ZMod p) ≠ 0 := by
    intro h
    exact (small.trans_lt large).not_ge
      (Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff k p).mp h))
  exact ⟨by simpa using nz 2 (by decide) (by decide),
    by simpa using nz 3 (by decide) (by decide),
    by simpa using nz 5 (by decide) (by decide),
    by simpa using nz 7 (by decide) (by decide)⟩

end OMA.Exc.Sections

namespace OMA.Exc

lemma gridCases {p : ℕ} [Fact p.Prime] (z : ZMod p) (h : Sections.F z = 0) :
    z= -3 ∨ z= -2 ∨ z= -1 ∨ z=0 ∨ z=1 ∨ z=2 ∨ z=3 := by
  rw [show Sections.F z = (z+3)*(z+2)*(z+1)*z*(z-1)*(z-2)*(z-3) by
    unfold Sections.F; ring] at h
  simpa only [mul_eq_zero, add_eq_zero_iff_eq_neg, sub_eq_zero, or_assoc] using h

lemma outsideChar {p : ℕ} [Fact p.Prime] (hp : 5<p)
    (sm : ¬(p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=31 ∨ p=73)) :
    (21950398470 : ZMod p) ≠ 0 := by
  have pp : p.Prime := Fact.out
  have h : ¬ p ∣ 21950398470 := by
    intro hd
    rw [show 21950398470 = 2*3*5*7*11*13*17*19*31*73 from rfl] at hd
    simp only [pp.dvd_mul, Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 19),
      Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 31),
      Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 73)] at hd
    omega
  simpa only [Nat.cast_ofNat] using mt (ZMod.natCast_eq_zero_iff 21950398470 p).mp h

lemma castCurve {p : ℕ} [Fact p.Prime] (x : ℕ) :
    ((F x : ℤ) : ZMod p) = Sections.F (x : ZMod p) := by
  simp only [F, Sections.F, Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_natCast,
    Int.cast_one, Int.cast_ofNat]

set_option maxHeartbeats 2600000 in
lemma solve {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9))) : Out X Y p := by
  have e := intCurve gap le eq
  have c : Sections.F (Y:ZMod p) = 4 * Sections.F (X:ZMod p) := by
    rw [← castCurve, ← castCurve, e, Int.cast_mul, Int.cast_ofNat]
  by_cases z : Sections.F (X:ZMod p) = 0
  · have z' : Sections.F (Y:ZMod p) = 0 := by rw [c,z,mul_zero]
    rcases gridCases _ z with a|a|a|a|a|a|a <;> rcases gridCases _ z' with b|b|b|b|b|b|b
    · exact atPt0 hp gap le eq a b
    · exact atPt1 hp gap le eq a b
    · exact atPt2 hp gap le eq a b
    · exact atPt3 hp gap le eq a b
    · exact atPt4 hp gap le eq a b
    · exact atPt5 hp gap le eq a b
    · exact atPt6 hp gap le eq a b
    · exact atPt7 hp gap le eq a b
    · exact atPt8 hp gap le eq a b
    · exact atPt9 hp gap le eq a b
    · exact atPt10 hp gap le eq a b
    · exact atPt11 hp gap le eq a b
    · exact atPt12 hp gap le eq a b
    · exact atPt13 hp gap le eq a b
    · exact atPt14 hp gap le eq a b
    · exact atPt15 hp gap le eq a b
    · exact atPt16 hp gap le eq a b
    · exact atPt17 hp gap le eq a b
    · exact atPt18 hp gap le eq a b
    · exact atPt19 hp gap le eq a b
    · exact atPt20 hp gap le eq a b
    · exact atPt21 hp gap le eq a b
    · exact atPt22 hp gap le eq a b
    · exact atPt23 hp gap le eq a b
    · exact atPt24 hp gap le eq a b
    · exact atPt25 hp gap le eq a b
    · exact atPt26 hp gap le eq a b
    · exact atPt27 hp gap le eq a b
    · exact atPt28 hp gap le eq a b
    · exact atPt29 hp gap le eq a b
    · exact atPt30 hp gap le eq a b
    · exact atPt31 hp gap le eq a b
    · exact atPt32 hp gap le eq a b
    · exact atPt33 hp gap le eq a b
    · exact atPt34 hp gap le eq a b
    · exact atPt35 hp gap le eq a b
    · exact atPt36 hp gap le eq a b
    · exact atPt37 hp gap le eq a b
    · exact atPt38 hp gap le eq a b
    · exact atPt39 hp gap le eq a b
    · exact atPt40 hp gap le eq a b
    · exact atPt41 hp gap le eq a b
    · exact atPt42 hp gap le eq a b
    · exact atPt43 hp gap le eq a b
    · exact atPt44 hp gap le eq a b
    · exact atPt45 hp gap le eq a b
    · exact atPt46 hp gap le eq a b
    · exact atPt47 hp gap le eq a b
    · exact atPt48 hp gap le eq a b
  by_cases rat : Rat (X:ZMod p) Y
  · rcases rat with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    · exact atPt49 hp gap le eq a b
    · exact atPt50 hp gap le eq a b
    · exact atPt51 hp gap le eq a b
    · exact atPt52 hp gap le eq a b
  by_cases sm : p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=31 ∨ p=73
  · apply smallAway hp gap le e _ rat sm
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, castCurve]
    exact z
  have h6 : p ≠ 6 := by
    intro h
    have pp : p.Prime := Fact.out
    rw [h] at pp
    exact (by decide : ¬Nat.Prime 6) pp
  have u := Sections.units (p:=p) (by omega)
  have nz : Sections.F (Y:ZMod p) ≠ 0 := by
    rw [c, show (4 : ZMod p) = 2*2 by ring]
    exact mul_ne_zero (mul_ne_zero u.n2 u.n2) z
  exact connect gap le (Sections.isolate ⟨u,c,Sections.away z,Sections.away nz,rat,outsideChar hp sm⟩)

end OMA.Exc

open OMA.Exc

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1_H2_R1_H2_R1.H3 := by
  intro n m gap eq p prime hp _bad X Y L _hit
  have : Fact p.Prime := ⟨prime⟩
  have gg : X+7≤Y := by unfold X Y; omega
  have lim := OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1_H2_R1_H2_R1.limit (n:=n) (m:=m) eq
  have le : Y+4≤2*X := by unfold X Y; omega
  obtain ⟨r,I,U,w,hr,hw,hi,hs⟩ := solve hp gg le eq
  refine ⟨r,I,U,w,hr,by omega,hw,hi,?_⟩
  intro t ht
  have h3 : p ≠ 3 := by omega
  have h5 : p ≠ 5 := by omega
  have hm : t.1 ∈ ([maskA,maskB] : List ℕ) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht ⊢
    rcases ht with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  simpa only [if_neg h3, if_neg h5, pow_zero, mul_one] using hs t.1 hm

