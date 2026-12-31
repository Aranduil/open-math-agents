import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1

-- Credit: @KoukiHama
/-!
The product formula for positive rational integers, with the local signs
given by their explicit Jacobi symbol formulas. We prove multiplicativity
and reduce to pairs of primes by induction. The case of two distinct odd
primes is quadratic reciprocity. No assertion about the local geometry of
the degree-seven curve is used.
-/
namespace SevenSigns
open Finset

def v (p a : ℕ) := a.factorization p
def u (p a : ℕ) := a / p^(v p a)
def h (p a b : ℕ) : ℤ :=
  if p=2 then qrSign (u p a) (u p b) * jacobiSym 2 (u p a)^(v p b) *
    jacobiSym 2 (u p b)^(v p a)
  else jacobiSym (-1) p^(v p a * v p b) * jacobiSym (u p a) p^(v p b) *
    jacobiSym (u p b) p^(v p a)

variable {p a b c : ℕ}

theorem vmul (p : ℕ) (ha : 0 < a) (hb : 0 < b) :
    v p (a*b) = v p a + v p b := by
  unfold v
  rw [Nat.factorization_mul ha.ne' hb.ne']
  rfl

theorem recover (hp : p.Prime) (ha : 0 < a) : p^(v p a)*u p a = a :=
  Nat.mul_div_cancel' ((hp.pow_dvd_iff_le_factorization ha.ne').mpr le_rfl)

theorem umul (hp : p.Prime) (ha : 0 < a) (hb : 0 < b) :
    u p (a*b) = u p a * u p b := by
  apply Nat.mul_left_cancel (show 0 < p^(v p (a*b)) from Nat.pow_pos hp.pos)
  rw [recover hp (Nat.mul_pos ha hb), vmul p ha hb, pow_add, mul_mul_mul_comm,
    recover hp ha, recover hp hb]

theorem odd_unit (ha : 0 < a) : Odd (u 2 a) := by
  have nd : ¬2 ∣ u 2 a := by
    intro bad
    have t : 2^(v 2 a + 1) ∣ a := by
      rw [pow_succ]
      exact (Nat.mul_dvd_mul_left _ bad).trans (dvd_of_eq (recover Nat.prime_two ha))
    have t' : v 2 a + 1 ≤ v 2 a :=
      (Nat.prime_two.pow_dvd_iff_le_factorization ha.ne').mp t
    omega
  rw [Nat.odd_iff]
  omega

theorem comm (p : ℕ) (ha : 0 < a) (hb : 0 < b) : h p a b = h p b a := by
  by_cases e : p=2
  · subst p
    simp only [h,↓reduceIte]
    rw [qrSign.symm (odd_unit ha) (odd_unit hb)]
    ring
  · simp only [h,if_neg e,Nat.mul_comm (v p a) (v p b)]
    ring

theorem mul (hp : p.Prime) (ha : 0 < a) (hb : 0 < b) (c : ℕ) :
    h p (a*b) c = h p a c * h p b c := by
  by_cases e : p=2
  · subst p
    have s : u 2 a ≠ 0 := by have i := Nat.odd_iff.mp (odd_unit ha); omega
    have t : u 2 b ≠ 0 := by have i := Nat.odd_iff.mp (odd_unit hb); omega
    simp only [h,↓reduceIte,umul hp ha hb,vmul 2 ha hb,qrSign.mul_left,
      jacobiSym.mul_right' 2 s t,
      mul_pow,pow_add]
    ring
  · simp only [h,if_neg e,umul hp ha hb,vmul p ha hb,Nat.cast_mul,
      jacobiSym.mul_left,mul_pow,add_mul,pow_add]
    ring

theorem one (p b : ℕ) : h p 1 b = 1 := by
  have r : v p 1 = 0 := by simp [v]
  have z : u p 1 = 1 := by simp [u,r]
  simp [h,r,z,qrSign,jacobiSym.one_left,jacobiSym.one_right]

theorem diag (hp : p.Prime) : v p p = 1 ∧ u p p = 1 :=
  ⟨hp.factorization_self,by rw [u,show v p p = 1 from hp.factorization_self,
      pow_one,Nat.div_self hp.pos]⟩

theorem away (hp : p.Prime) (ha : a.Prime) (e : p ≠ a) :
    v p a = 0 ∧ u p a = a := by
  have h : v p a = 0 := Nat.factorization_eq_zero_of_not_dvd
    (hp.coprime_iff_not_dvd.mp ((Nat.coprime_primes hp ha).mpr e))
  exact ⟨h,by simp [u,h]⟩

theorem neither (hp : p.Prime) (ha : a.Prime) (hb : b.Prime)
    (e : p ≠ 2) (s : p ≠ a) (t : p ≠ b) : h p a b = 1 := by
  simp [h,e,(away hp ha s).1,(away hp hb t).1]

theorem single (hp : p.Prime) (ha : a.Prime) (e : p ≠ 2) (s : p ≠ a) :
    h p p a = jacobiSym a p := by
  obtain ⟨i,j⟩ := diag hp
  obtain ⟨k,l⟩ := away hp ha s
  simp [h,e,i,j,k,l]

theorem double (hp : p.Prime) (e : p ≠ 2) : h p p p = jacobiSym (-1) p := by
  obtain ⟨i,j⟩ := diag hp
  simp [h,e,i,j,jacobiSym.one_left]

theorem odd_pair (ha : a.Prime) (hb : b.Prime) (s : a ≠ 2) (t : b ≠ 2) :
    h 2 a b = qrSign a b := by
  obtain ⟨i,j⟩ := away Nat.prime_two ha s.symm
  obtain ⟨k,l⟩ := away Nat.prime_two hb t.symm
  simp [h,i,j,k,l]

theorem two_pair (hb : b.Prime) (t : b ≠ 2) : h 2 2 b = jacobiSym 2 b := by
  obtain ⟨i,j⟩ := diag Nat.prime_two
  obtain ⟨k,l⟩ := away Nat.prime_two hb t.symm
  simp [h,i,j,k,l,qrSign,jacobiSym.one_left]

theorem two_two : h 2 2 2 = 1 := by
  obtain ⟨i,j⟩ := diag Nat.prime_two
  simp [h,i,j,qrSign,jacobiSym.one_right]

end SevenSigns

namespace SevenSigns
open Finset
variable {a b : ℕ} {S : Finset ℕ}

theorem odd_square (ha : Odd a) : qrSign a a = jacobiSym (-1) a := by
  unfold qrSign
  have h := Nat.odd_iff.mp ha
  by_cases e : a%4=1
  · rw [ZMod.χ₄_nat_one_mod_four e,jacobiSym.one_left,jacobiSym.at_neg_one ha,
      ZMod.χ₄_nat_one_mod_four e]
  · rw [ZMod.χ₄_nat_three_mod_four (show a%4=3 by omega)]

theorem cancel_jacobi (ha : a.Prime) (hb : b.Prime) (e : a ≠ b) :
    jacobiSym a b ^ 2 = 1 := by
  apply jacobiSym.sq_one
  rw [Int.gcd_natCast_natCast]
  exact (Nat.coprime_primes ha hb).mpr e

theorem two_product (hb : b.Prime) (ps : ∀ p ∈ S, Nat.Prime p)
    (m2 : 2 ∈ S) (mb : b ∈ S) : ∏ p ∈ S, h p 2 b = 1 := by
  rw [← Finset.prod_erase_mul _ _ m2]
  by_cases e : b=2
  · subst b
    rw [two_two,mul_one]
    apply Finset.prod_eq_one
    intro p hp
    obtain ⟨t,u⟩ := mem_erase.mp hp
    exact neither (ps p u) Nat.prime_two Nat.prime_two t t t
  · have i : b ∈ S.erase 2 := mem_erase.mpr ⟨e,mb⟩
    rw [Finset.prod_eq_single_of_mem b i]
    · rw [comm b (by decide) hb.pos,single hb Nat.prime_two e e,two_pair hb e]
      change jacobiSym 2 b * jacobiSym 2 b = 1
      rw [←pow_two]
      exact cancel_jacobi Nat.prime_two hb (Ne.symm e)
    · intro p hp k
      obtain ⟨t,u⟩ := mem_erase.mp hp
      exact neither (ps p u) Nat.prime_two hb t t k

theorem prime_product (ha : a.Prime) (hb : b.Prime)
    (ps : ∀ p ∈ S, Nat.Prime p) (m2 : 2 ∈ S) (ma : a ∈ S) (mb : b ∈ S) :
    ∏ p ∈ S, h p a b = 1 := by
  by_cases s : a=2
  · subst a
    exact two_product hb ps m2 mb
  by_cases t : b=2
  · subst b
    simp_rw [comm _ ha.pos (show 0<2 by decide)]
    exact two_product ha ps m2 ma
  have aa := ha.odd_of_ne_two s
  have bb := hb.odd_of_ne_two t
  have ia : a ∈ S.erase 2 := mem_erase.mpr ⟨s,ma⟩
  rw [←Finset.prod_erase_mul _ _ m2,←Finset.prod_erase_mul _ _ ia,
    odd_pair ha hb s t]
  by_cases e : b=a
  · subst b
    have unit : ∏ p ∈ (S.erase 2).erase a, h p a a = 1 := by
      apply Finset.prod_eq_one
      intro p hp
      obtain ⟨k,u⟩ := mem_erase.mp hp
      obtain ⟨l,v⟩ := mem_erase.mp u
      exact neither (ps p v) ha ha l k k
    rw [unit,one_mul,double ha s,←odd_square aa,←pow_two,qrSign.sq_eq_one aa aa]
  · have ib : b ∈ (S.erase 2).erase a :=
      mem_erase.mpr ⟨e,mem_erase.mpr ⟨t,mb⟩⟩
    rw [Finset.prod_eq_single_of_mem b ib]
    · rw [comm b ha.pos hb.pos,single hb ha t e,single ha hb s (Ne.symm e),
        jacobiSym.quadratic_reciprocity' bb aa]
      calc
        _ = jacobiSym a b ^ 2 * qrSign a b ^ 2 := by ring
        _ = 1 := by rw [cancel_jacobi ha hb (Ne.symm e),qrSign.sq_eq_one aa bb,one_mul]
    · intro p hp j
      obtain ⟨k,u⟩ := mem_erase.mp hp
      obtain ⟨l,v⟩ := mem_erase.mp u
      exact neither (ps p v) ha hb l k j

theorem reduce_primes (f : ℕ → ℤ) (base : f 1 = 1)
    (mult : ∀ a b : ℕ, 0 < a → 0 < b → f (a*b) = f a * f b)
    (onprime : ∀ p ∈ S, Nat.Prime p → f p = 1) (n : ℕ) :
    0 < n → (∀ p : ℕ, Nat.Prime p → p ∣ n → p ∈ S) → f n = 1 := by
  induction n using induction_on_primes with
  | zero => intro h;omega
  | one => intro _ _;exact base
  | prime_mul p a hp ih =>
    intro h hs
    have ha : 0 < a := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at h;omega)
    rw [mult p a hp.pos ha,onprime p (hs p hp (dvd_mul_right p a)) hp,one_mul]
    exact ih ha (fun q hq t => hs q hq (t.trans (dvd_mul_left a p)))

def total (S : Finset ℕ) (a b : ℕ) := ∏ p ∈ S, h p a b

theorem total_one (S : Finset ℕ) (b : ℕ) : total S 1 b = 1 := by simp [total,one]

theorem total_mul (ps : ∀ p ∈ S, Nat.Prime p) (b c : ℕ) (ha : 0 < a)
    (hb : 0 < b) : total S (a*b) c = total S a c * total S b c := by
  rw [total,total,total,←prod_mul_distrib]
  exact prod_congr rfl (fun p hp => mul (ps p hp) ha hb c)

theorem total_symm (S : Finset ℕ) (ha : 0 < a) (hb : 0 < b) :
    total S a b = total S b a :=
  prod_congr rfl (fun p _ => comm p ha hb)

theorem reciprocity (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (S : Finset ℕ)
    (ps : ∀ p ∈ S, Nat.Prime p) (hs : ∀ p : ℕ, Nat.Prime p → p ∣ 2*a*b → p ∈ S) :
    ∏ p ∈ S, h p a b = 1 := by
  have m2 : 2 ∈ S := hs 2 Nat.prime_two ((dvd_mul_right 2 a).trans (dvd_mul_right _ b))
  have va : ∀ p : ℕ, Nat.Prime p → p ∣ a → p ∈ S :=
    fun p hp t => hs p hp ((t.trans (dvd_mul_left a 2)).trans (dvd_mul_right _ b))
  have vb : ∀ p : ℕ, Nat.Prime p → p ∣ b → p ∈ S :=
    fun p hp t => hs p hp (t.trans (dvd_mul_left b _))
  refine reduce_primes (fun n => total S n b) (total_one S b)
    (fun _ y => total_mul ps y b) ?_ a ha va
  intro p mp hp
  rw [total_symm S hp.pos hb]
  refine reduce_primes (fun n => total S n p) (total_one S p)
    (fun _ y => total_mul ps y p) ?_ b hb vb
  exact fun q mq hq => prime_product hq hp ps m2 mq mp

end SevenSigns

namespace SevenSigns
open Finset

theorem list_support (L : List ℕ) (pos : ∀ a ∈ L, 0 < a) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧ ({2,3,5,7} : Finset ℕ) ⊆ S ∧
       ∀ p : ℕ, Nat.Prime p → ∀ a ∈ L, p ∣ a → p ∈ S := by
  let T : Finset ℕ := {2,3,5,7}
  refine ⟨T ∪ L.toFinset.biUnion Nat.primeFactors,?_,subset_union_left,?_⟩
  · intro p hp
    rcases mem_union.mp hp with k|k
    · exact (by decide +kernel : ∀ t ∈ ({2,3,5,7} : Finset ℕ), Nat.Prime t) p k
    obtain ⟨a,_,d⟩ := mem_biUnion.mp k
    exact Nat.prime_of_mem_primeFactors d
  · intro p hp x hx dv
    exact mem_union.mpr (Or.inr (mem_biUnion.mpr
      ⟨x,List.mem_toFinset.mpr hx,hp.mem_primeFactors dv (pos x hx).ne'⟩))

theorem entry (L : List ℕ) (i : ℕ) : L.getD i 1 ∈ L ∨ L.getD i 1 = 1 := by
  by_cases t : i < L.length
  · left
    rw [List.getD_eq_getElem L 1 t]
    exact List.getElem_mem _
  · exact Or.inr (List.getD_eq_default L 1 (Nat.le_of_not_gt t))

theorem support_at (L : List ℕ) (pos : ∀ x ∈ L, 0 < x) (S : Finset ℕ)
    (support : ∀ p : ℕ, Nat.Prime p → ∀ a ∈ L, p ∣ a → p ∈ S) (i : ℕ) :
    0 < L.getD i 1 ∧ ∀ p : ℕ, Nat.Prime p → p ∣ L.getD i 1 → p ∈ S := by
  rcases entry L i with r|r
  · exact ⟨pos _ r,fun p hp => support p hp _ r⟩
  · rw [r]
    exact ⟨by decide,fun _ hp d => (hp.not_dvd_one d).elim⟩

theorem all_masks (L : List ℕ) (pos : ∀ x ∈ L, 0 < x) (mask d : ℕ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧ ({2,3,5,7} : Finset ℕ) ⊆ S ∧
      (∀ p : ℕ, Nat.Prime p → ∀ x ∈ L, p ∣ x → p ∈ S) ∧
      (∏ p ∈ S, ∏ i ∈ range d, ∏ j ∈ range (i+1),
        if mask.testBit (i*(i+1)/2+j) then h p (L.getD i 1) (L.getD j 1) else 1) = 1 := by
  obtain ⟨S,pr,small,support⟩ := list_support L pos
  refine ⟨S,pr,small,support,?_⟩
  have m2 := small (show 2 ∈ ({2,3,5,7} : Finset ℕ) by decide)
  rw [Finset.prod_comm]
  apply prod_eq_one
  intro i _
  rw [Finset.prod_comm]
  apply prod_eq_one
  intro j _
  by_cases t : mask.testBit (i*(i+1)/2+j) = true
  · simp only [if_pos t]
    obtain ⟨a,va⟩ := support_at L pos S support i
    obtain ⟨b,vb⟩ := support_at L pos S support j
    apply reciprocity _ _ a b S pr
    intro p hp dv
    rcases hp.dvd_mul.mp dv with h1|h1
    · rcases hp.dvd_mul.mp h1 with h2|h2
      · rcases (Nat.dvd_prime Nat.prime_two).mp h2 with e|e
        · exact (hp.ne_one e).elim
        · exact e.symm ▸ m2
      · exact va p hp h2
    · exact vb p hp h1
  · simp [t]

end SevenSigns

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1.H1 := by
  exact SevenSigns.all_masks
