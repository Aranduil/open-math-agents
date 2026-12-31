import OMAReductions.R_oeis_a049048_R1

/-!
# A signed interval test for David Wilson's conjecture (OEIS A049048)

Fix i < j. For primes between j and 2j reflect j to r = p-1-j.
The joint hit is equivalent to the i! test and one interval product
between i and r, with sign determined by r. Use the direct interval
if it is shorter. Above 2j the direct interval always suffices.
-/
-- Reduction oeis-a049048.R1.H2.R1 of step oeis-a049048.R1.H2
-- Credit: @kumagi

namespace OMA.R_oeis_a049048_R1_H2_R1

open Nat Finset

lemma mirror {p j r : ℕ} [Fact p.Prime] (hj : j < p) (hr : r = p-1-j) :
    (j.factorial : ZMod p) = 1 ↔ (r.factorial : ZMod p) = (-1)^(r+1) := by
  have tail (n : ℕ) (hn : n < p) :
      ((p-1).descFactorial n : ZMod p) = (-1)^n * n.factorial := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [descFactorial_succ,Nat.cast_mul,ih (by omega),factorial_succ,Nat.cast_mul,
        show p-1-n = p-(n+1) by omega,Nat.cast_sub (by omega),ZMod.natCast_self,pow_succ]
      ring
  have h := factorial_mul_descFactorial (show r ≤ p-1 by omega)
  rw [show p-1-r = j by omega] at h
  have e := congrArg (fun x : ℕ => (x : ZMod p)) h
  simp only [Nat.cast_mul,tail r (by omega),ZMod.wilsons_lemma] at e
  have sq : (-1:ZMod p)^r * (-1)^r = 1 := by
    rw [← mul_pow,neg_mul_neg,one_mul,one_pow]
  constructor
  · intro hj'
    rw [hj',one_mul] at e
    have he := congrArg (fun x : ZMod p => (-1)^r * x) e
    rw [← mul_assoc,sq,one_mul,← pow_succ] at he
    exact he
  · intro hr'
    rw [hr',pow_succ,← mul_assoc ((-1 : ZMod p)^r),sq,one_mul,mul_neg_one] at e
    exact neg_injective e

lemma segment {p a b : ℕ} (h : a ≤ b) :
    (a.factorial : ZMod p) * (↑((a+1).ascFactorial (b-a)) : ZMod p) = b.factorial := by
  rw [← Nat.cast_mul,factorial_mul_ascFactorial,Nat.add_sub_of_le h]

lemma signedInterval {p i r : ℕ} [Fact p.Prime]
    (hi : (i.factorial : ZMod p) = 1) :
    (r.factorial : ZMod p) = (-1)^(r+1) ↔
      ((min i r + 1).ascFactorial (max i r - min i r) : ZMod p) = (-1)^(r+1) := by
  rcases le_total i r with h|h
  · have e := segment (p := p) h
    rw [hi,one_mul] at e
    rw [min_eq_left h,max_eq_right h,e]
  · rw [min_eq_right h,max_eq_left h]
    have e := (segment (p := p) h).trans hi
    have sq : (-1:ZMod p)^(r+1) * (-1)^(r+1) = 1 := by
      rw [← mul_pow,neg_mul_neg,one_mul,one_pow]
    constructor
    · intro he
      rw [he] at e
      exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (e.trans sq.symm)
    · intro he
      rw [he] at e
      exact mul_right_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (e.trans sq.symm)

lemma filters {p i r : ℕ} [Fact p.Prime] (hb : 251 < p) (hi : 2 ≤ i)
    (hip : i+1 < p) (hrp : r+1 < p)
    (he : ((min i r + 1).ascFactorial (max i r - min i r) : ZMod p) = (-1)^(r+1)) :
    let d := max i r - min i r
    (d = 0 → Odd r) ∧ d ≠ 1 ∧
      (d = 2 → IsSquare (1 + 4 * (-1 : ZMod p)^(r+1))) ∧
      (d = 4 → IsSquare (1 + (-1 : ZMod p)^(r+1))) := by
  dsimp only
  have sq : ((-1:ZMod p)^(r+1))^2 = 1 := by
    rw [sq,← mul_pow,neg_mul_neg,one_mul,one_pow]
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    by_contra hn
    have ho : Odd (r+1) := (Nat.not_odd_iff_even.mp hn).add_odd (by decide : Odd 1)
    rw [h,ascFactorial_zero,Nat.cast_one,ho.neg_one_pow] at he
    have hh : ((2 : ℕ) : ZMod p) = 0 := by
      rw [show (2:ℕ) = 1+1 by rfl,Nat.cast_add,Nat.cast_one]
      exact eq_neg_iff_add_eq_zero.mp he
    exact Nat.not_dvd_of_pos_of_lt (by decide) (show 2 < p by omega)
      ((ZMod.natCast_eq_zero_iff _ _).mp hh)
  · intro h
    rw [h,ascFactorial_succ,ascFactorial_zero,add_zero,mul_one,show min i r+1 = max i r by omega] at he
    rw [← he] at sq
    rcases sq_eq_one_iff.mp sq with h1|h1
    · have e : max i r ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using h1)
      have := Nat.le_of_dvd (show 0 < max i r-1 by omega) e.symm.dvd'
      omega
    · have e : ((max i r+1 : ℕ) : ZMod p) = 0 := by rw [Nat.cast_add,Nat.cast_one,h1,neg_add_cancel]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (show max i r+1 < p by omega)
        ((ZMod.natCast_eq_zero_iff _ _).mp e)
  · intro h
    rw [← he,h]
    refine ⟨2*((min i r : ℕ) : ZMod p)+3,?_⟩
    simp only [ascFactorial_succ,ascFactorial_zero,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      Nat.cast_zero]
    ring
  · intro h
    rw [← he,h]
    let x : ZMod p := (min i r : ℕ)
    refine ⟨(x+1)*(x+4)+1,?_⟩
    unfold x
    simp only [ascFactorial_succ,ascFactorial_zero,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      Nat.cast_zero,Nat.cast_ofNat]
    ring

lemma five {p : ℕ} [Fact p.Prime] (hb : 251 < p) (hs : IsSquare (5 : ZMod p)) :
    p % 5 = 1 ∨ p % 5 = 4 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
    (p := 5) (q := p) (by decide) (by omega)).mpr (by simpa using hs)
  obtain ⟨x,hx⟩ := h
  have test : ∀ a : ZMod 5, (a*a).val = 0 ∨ (a*a).val = 1 ∨ (a*a).val = 4 := by decide
  have hval := test x
  rw [← hx,ZMod.val_natCast] at hval
  have hp := (Fact.out : Nat.Prime p)
  have hn : p % 5 ≠ 0 := by
    intro hz
    have h' := hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero hz)
    omega
  exact hval.resolve_left hn

lemma third {p : ℕ} [Fact p.Prime] (hb : 251 < p) (x : ZMod p)
    (he : x*(x+1) = -1) : p % 3 = 1 := by
  have h0 : x ≠ 0 := by intro h; simp [h] at he
  have h1 : x ≠ 1 := by
    intro h
    rw [h] at he
    have hh : ((3 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination he
    exact Nat.not_dvd_of_pos_of_lt (by decide) (show 3 < p by omega)
      ((ZMod.natCast_eq_zero_iff _ _).mp hh)
  have h3 : x^3 = 1 := by linear_combination (x-1)*he
  have ho : orderOf x = 3 := orderOf_eq_prime h3 h1
  have hd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h0)
  rw [ho] at hd
  omega

lemma residues {p i r : ℕ} [Fact p.Prime] (hb : 251 < p)
    (he : ((min i r + 1).ascFactorial (max i r - min i r) : ZMod p) = (-1)^(r+1))
    (h2 : max i r - min i r = 2 → IsSquare (1 + 4 * (-1 : ZMod p)^(r+1)))
    (h4 : max i r - min i r = 4 → IsSquare (1 + (-1 : ZMod p)^(r+1))) :
    let d := max i r - min i r
    (d = 2 → if Odd r then p % 5 = 1 ∨ p % 5 = 4 else p % 3 = 1) ∧
    (d = 4 → if Odd r then p % 8 = 1 ∨ p % 8 = 7 else p % 5 = 1 ∨ p % 5 = 4) := by
  dsimp only
  constructor
  · intro hd
    split
    next ho =>
      have h := h2 hd
      rw [(ho.add_odd (by decide : Odd 1)).neg_one_pow] at h
      norm_num at h
      exact five hb h
    next ho =>
      have hodd := (Nat.not_odd_iff_even.mp ho).add_odd (by decide : Odd 1)
      rw [hd,hodd.neg_one_pow] at he
      apply third hb (↑(min i r + 1 : ℕ))
      simp only [ascFactorial_succ,ascFactorial_zero,add_zero,mul_one,Nat.cast_mul,
        Nat.cast_add,Nat.cast_one] at he ⊢
      rwa [mul_comm]
  · intro hd
    split
    next ho =>
      have h := h4 hd
      rw [(ho.add_odd (by decide : Odd 1)).neg_one_pow] at h
      apply (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).mp
      convert h using 1
      norm_num
    next ho =>
      have hodd := (Nat.not_odd_iff_even.mp ho).add_odd (by decide : Odd 1)
      rw [hd,hodd.neg_one_pow] at he
      let x : ZMod p := (min i r : ℕ)
      have hs : ((x+1)*(x+4)+1)^2 = 0 := by
        unfold x
        simp only [ascFactorial_succ,ascFactorial_zero,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
          Nat.cast_zero,Nat.cast_ofNat] at he
        linear_combination he
      have hz := sq_eq_zero_iff.mp hs
      apply five hb
      refine ⟨2*x+5,?_⟩
      linear_combination -4*hz

def H1 : Prop := ∀ i j : ℕ, 2 ≤ i → i+3 ≤ j →
    let A := fun p : ℕ =>
      let r := p-1-j
      let d := max i r - min i r
      251 < p ∧ j < p ∧ p ≤ 2*j ∧ p ∈ (i.factorial-1).primeFactors ∧
      (d = 0 → Odd r) ∧ d ≠ 1 ∧
      (d = 2 → if Odd r then p % 5 = 1 ∨ p % 5 = 4 else p % 3 = 1) ∧
      (d = 4 → if Odd r then p % 8 = 1 ∨ p % 8 = 7 else p % 5 = 1 ∨ p % 5 = 4) ∧
      (if d ≤ j-i then ((min i r+1).ascFactorial d : ZMod p) = (-1)^(r+1)
       else ((i+1).ascFactorial (j-i) : ZMod p) = 1)
    ∀ p q, A p → A q → p = q

def H2 : Prop := ∀ i j : ℕ, 2 ≤ i → i+3 ≤ j →
    let B := fun p : ℕ => 251 < p ∧ 2*j < p ∧
      p ∈ (Nat.gcd (i.factorial-1) ((i+1).ascFactorial (j-i)-1)).primeFactors
    ∀ p q, B p → B q → p = q

def H3 : Prop := ∀ i j : ℕ, 2 ≤ i → i+3 ≤ j →
    let A := fun p : ℕ =>
      let r := p-1-j
      let d := max i r - min i r
      251 < p ∧ j < p ∧ p ≤ 2*j ∧ p ∈ (i.factorial-1).primeFactors ∧
      (d = 0 → Odd r) ∧ d ≠ 1 ∧
      (d = 2 → if Odd r then p % 5 = 1 ∨ p % 5 = 4 else p % 3 = 1) ∧
      (d = 4 → if Odd r then p % 8 = 1 ∨ p % 8 = 7 else p % 5 = 1 ∨ p % 5 = 4) ∧
      (if d ≤ j-i then ((min i r+1).ascFactorial d : ZMod p) = (-1)^(r+1)
       else ((i+1).ascFactorial (j-i) : ZMod p) = 1)
    let B := fun p : ℕ => 251 < p ∧ 2*j < p ∧
      p ∈ (Nat.gcd (i.factorial-1) ((i+1).ascFactorial (j-i)-1)).primeFactors
    ∀ p q, A p → ¬ B q

lemma oneCast {n p : ℕ} (hn : 0 < n) :
    (n : ZMod p) = 1 ↔ p ∣ n-1 := by
  rw [← Nat.cast_one (R := ZMod p),ZMod.natCast_eq_natCast_iff,Nat.ModEq.comm,
    Nat.modEq_iff_dvd' hn]

lemma factPos {i : ℕ} (hi : 2 ≤ i) : 0 < i.factorial-1 := by
  have h := Nat.factorial_le (n := i) (m := 2) hi
  norm_num at h
  omega

lemma blockPos {i j : ℕ} (hg : i+3 ≤ j) : 0 < (i+1).ascFactorial (j-i)-1 := by
  obtain ⟨k,h⟩ : ∃ k, j-i = k+1 := ⟨j-i-1,by omega⟩
  rw [h,ascFactorial_succ]
  have hp := ascFactorial_pos i k
  have hk : 2 ≤ k := by omega
  have := Nat.mul_le_mul_left (i+1+k) hp
  omega

lemma nearTest {i j : ℕ} (hi : 2 ≤ i) (hg : i+3 ≤ j) (p : ℕ) :
    let A := fun p : ℕ =>
      let r := p-1-j
      let d := max i r - min i r
      251 < p ∧ j < p ∧ p ≤ 2*j ∧ p ∈ (i.factorial-1).primeFactors ∧
      (d = 0 → Odd r) ∧ d ≠ 1 ∧
      (d = 2 → if Odd r then p % 5 = 1 ∨ p % 5 = 4 else p % 3 = 1) ∧
      (d = 4 → if Odd r then p % 8 = 1 ∨ p % 8 = 7 else p % 5 = 1 ∨ p % 5 = 4) ∧
      (if d ≤ j-i then ((min i r+1).ascFactorial d : ZMod p) = (-1)^(r+1)
       else ((i+1).ascFactorial (j-i) : ZMod p) = 1)
    let C := fun p : ℕ => 251 < p ∧ j < p ∧ p.Prime ∧
      p ∣ i.factorial-1 ∧ p ∣ (i+1).ascFactorial (j-i)-1
    A p ↔ C p ∧ p ≤ 2*j := by
  dsimp only
  by_cases h : 251 < p ∧ j < p ∧ p ≤ 2*j ∧ p ∈ (i.factorial-1).primeFactors
  · obtain ⟨hb,hj,hp2,hmem⟩ := h
    obtain ⟨hp,hf,_⟩ := mem_primeFactors.mp hmem
    let _ : Fact p.Prime := ⟨hp⟩
    let r := p-1-j
    have hr : r+1 < p := by unfold r;omega
    have hfi := (oneCast (p := p) (factorial_pos i)).mpr hf
    have e := segment (p := p) (show i ≤ j by omega)
    rw [hfi,one_mul] at e
    have eqv : ((i+1).ascFactorial (j-i) : ZMod p) = 1 ↔
        ((min i r + 1).ascFactorial (max i r - min i r) : ZMod p) = (-1)^(r+1) := by
      rw [e,mirror hj (show r = p-1-j from rfl),signedInterval hfi]
    constructor
    · rintro ⟨_,_,_,_,_,_,_,_,ht⟩
      refine ⟨⟨hb,hj,hp,hf,(oneCast (ascFactorial_pos i (j-i))).mp ?_⟩,hp2⟩
      split at ht
      · exact eqv.mpr ht
      · exact ht
    · rintro ⟨⟨_,_,_,_,hd⟩,_⟩
      have hdirect := (oneCast (ascFactorial_pos i (j-i))).mpr hd
      have hs := eqv.mp hdirect
      obtain ⟨a,b,c,d⟩ := filters hb hi (by omega) hr hs
      obtain ⟨c',d'⟩ := residues hb hs c d
      exact ⟨hb,hj,hp2,hmem,a,b,c',d',by split <;> assumption⟩
  · constructor
    · rintro ⟨a,b,c,d,_⟩
      exact (h ⟨a,b,c,d⟩).elim
    · rintro ⟨⟨a,b,c,d,_⟩,e⟩
      exact (h ⟨a,b,e,mem_primeFactors.mpr ⟨c,d,(factPos hi).ne'⟩⟩).elim

lemma farTest {i j : ℕ} (hi : 2 ≤ i) (p : ℕ) :
    let B := fun p : ℕ => 251 < p ∧ 2*j < p ∧
      p ∈ (Nat.gcd (i.factorial-1) ((i+1).ascFactorial (j-i)-1)).primeFactors
    let C := fun p : ℕ => 251 < p ∧ j < p ∧ p.Prime ∧
      p ∣ i.factorial-1 ∧ p ∣ (i+1).ascFactorial (j-i)-1
    B p ↔ C p ∧ 2*j < p := by
  dsimp only
  constructor
  · rintro ⟨hb,hp,hm⟩
    obtain ⟨hpr,hd,_⟩ := mem_primeFactors.mp hm
    exact ⟨⟨hb,by omega,hpr,(Nat.dvd_gcd_iff.mp hd).1,(Nat.dvd_gcd_iff.mp hd).2⟩,hp⟩
  · rintro ⟨⟨a,_,c,d,e⟩,f⟩
    exact ⟨a,f,mem_primeFactors.mpr ⟨c,Nat.dvd_gcd d e,(Nat.gcd_pos_of_pos_left _ (factPos hi)).ne'⟩⟩

/-- Recover all the side conditions of the parent from membership
in a common pair of hits at two primes. -/
lemma noPair (h : OMA.R_oeis_a049048_R1.H2) {i j : ℕ} (hi : 2 ≤ i) (hg : i+3 ≤ j) :
    let C := fun p : ℕ => 251 < p ∧ j < p ∧ p.Prime ∧
      p ∣ i.factorial-1 ∧ p ∣ (i+1).ascFactorial (j-i)-1
    ∀ p q, C p → C q → p = q := by
  intro C p q hp hq
  have ordered (x y : ℕ) (hx : C x) (hy : C y) (hxy : x < y) : False := by
    obtain ⟨xb,xj,xp,xf,xd⟩ := hx
    obtain ⟨_,_,yp,yf,yd⟩ := hy
    have co := (Nat.coprime_primes xp yp).mpr hxy.ne
    have four (l : ℕ) (hl : l.Prime) (hb : 251 < l)
        (hd : l ∣ (i+1).ascFactorial (j-i)-1) (he : j = i+4) :
        l % 8 = 1 ∨ l % 8 = 7 := by
      have ht := ((Nat.modEq_iff_dvd' (Nat.ascFactorial_pos i (j-i))).mpr hd).symm
      rw [show j-i = 4 by omega] at ht
      exact OMA.R_oeis_a049048_R1.four_gap_prime hl (by omega) (dvd_refl _) ht
    have bound := le_min
      (Nat.le_of_dvd (factPos hi) (co.mul_dvd_of_dvd_of_dvd xf yf))
      (Nat.le_of_dvd (blockPos hg) (co.mul_dvd_of_dvd_of_dvd xd yd))
    exact h x y i j xp yp xb hxy hi hg xj (four x xp xb xd) (four y yp (by omega) yd)
      bound xf xd yf yd
  exact le_antisymm (le_of_not_gt (ordered q p hq hp)) (le_of_not_gt (ordered p q hp hq))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a049048_R1.H2 := by
  intro ha hb hc p q i j hp hq hbig hpq hi hg hj _ _ _ hfi hbi hfj hbj
  apply hpq.ne
  by_cases hps : p ≤ 2*j
  · have a := (nearTest hi hg p).mpr ⟨⟨hbig,hj,hp,hfi,hbi⟩,hps⟩
    by_cases hqs : q ≤ 2*j
    · exact ha i j hi hg p q a
        ((nearTest hi hg q).mpr ⟨⟨by omega,by omega,hq,hfj,hbj⟩,hqs⟩)
    · exact (hc i j hi hg p q a
        ((farTest (j := j) hi q).mpr ⟨⟨by omega,by omega,hq,hfj,hbj⟩,by omega⟩)).elim
  · exact hb i j hi hg p q
      ((farTest (j := j) hi p).mpr ⟨⟨hbig,hj,hp,hfi,hbi⟩,by omega⟩)
      ((farTest (j := j) hi q).mpr ⟨⟨by omega,by omega,hq,hfj,hbj⟩,by omega⟩)

theorem exact_split : OMA.R_oeis_a049048_R1.H2 ↔ H1 ∧ H2 ∧ H3 := by
  refine ⟨fun h => ?_,fun ⟨a,b,c⟩ => main a b c⟩
  refine ⟨?_,?_,?_⟩
  · intro i j hi hg
    dsimp only
    intro p q a b
    exact noPair h hi hg p q ((nearTest hi hg p).mp a).1 ((nearTest hi hg q).mp b).1
  · intro i j hi hg
    dsimp only
    intro p q a b
    exact noPair h hi hg p q ((farTest (j := j) hi p).mp a).1 ((farTest (j := j) hi q).mp b).1
  · intro i j hi hg
    dsimp only
    intro p q a b
    obtain ⟨hp,sp⟩ := (nearTest hi hg p).mp a
    obtain ⟨hq,sq⟩ := (farTest (j := j) hi q).mp b
    exact (lt_of_le_of_lt sp sq).ne (noPair h hi hg p q hp hq)

end OMA.R_oeis_a049048_R1_H2_R1
