import OMAReductions.R_oeis_a071387_R1

/-!
# Descent to a closed prime support for OEIS A071387, step R1.H2

A prime missing from x but present in φ(x) permits descent to a proper
divisor. Maximize a divisor a avoiding that prime in φ(a). The cofactor
is coprime to *every* preimage of φ(a), so all collisions lift.
This removes the extra first powers in the minimal case of R2.
Background: K. Ford, The distribution of totients, §7.
-/
-- Reduction oeis-a071387.R1.H2.R3 of step oeis-a071387.R1.H2
-- Credit: @kumagi

namespace OMA.R_oeis_a071387_R1_H2_R3

open Nat Finset

def H1 : Prop := ∀ x q : ℕ, 0 < x → 2520 ∣ x → q.Prime → q ∣ x.totient → ¬ q ∣ x →
    ∃ a b : ℕ, 0 < a ∧ a < x ∧ 2520 ∣ a ∧ x = a * b ∧
      ∀ y : ℕ, y.totient = a.totient → y.Coprime b

lemma descent : H1 := by
  intro x q hx hd hq hφ hmiss
  have hbase : ¬ q ∣ (2520 : ℕ).totient := by
    have e : (2520 : ℕ).totient = 576 := by
      rw [show (2520 : ℕ) = 2^3 * 3^2 * 5 * 7 by decide,
        totient_mul (by decide), totient_mul (by decide), totient_mul (by decide),
        totient_prime_pow prime_two (by decide), totient_prime_pow prime_three (by decide),
        totient_prime (by decide : Nat.Prime 5), totient_prime (by decide : Nat.Prime 7)]
      decide
    rw [e]
    intro hh
    exact hmiss ((hq.dvd_of_dvd_pow (show q ∣ 2520^2 from hh.trans (by decide))).trans hd)
  let D := x.divisors.filter fun a => 2520 ∣ a ∧ ¬ q ∣ a.totient
  have hn : D.Nonempty := ⟨2520, mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨hd,hx.ne'⟩,dvd_refl _,hbase⟩⟩
  let a := D.max' hn
  obtain ⟨ha,hd',havoid⟩ := mem_filter.mp (show a ∈ D from D.max'_mem hn)
  have hax := (Nat.mem_divisors.mp ha).1
  have hap := Nat.pos_of_dvd_of_pos hax hx
  have hlt : a < x := lt_of_le_of_ne (Nat.le_of_dvd hx hax)
    (fun e => havoid (e.symm ▸ hφ))
  obtain ⟨b,he⟩ := hax
  refine ⟨a,b,hap,hlt,hd',he,?_⟩
  intro y hy
  apply Nat.coprime_of_dvd
  intro p hp hpy hpb
  have hpa : p*a ∣ x := by rw [he,mul_comm p]; exact Nat.mul_dvd_mul_left a hpb
  have hgood : ¬ q ∣ (p*a).totient := by
    by_cases h : p ∣ a
    · rw [totient_mul_of_prime_of_dvd hp h]
      intro hh
      exact hmiss (((hq.dvd_mul.mp hh).resolve_right havoid).trans (h.trans (he ▸ dvd_mul_right a b)))
    · rw [totient_mul_of_prime_of_not_dvd hp h]
      intro hh
      apply havoid
      rw [← hy]
      apply dvd_trans ((hq.dvd_mul.mp hh).resolve_right havoid)
      rw [← totient_prime hp]
      exact totient_dvd_of_dvd hpy
  have hmem : p*a ∈ D := mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨hpa,hx.ne'⟩,hd'.trans (dvd_mul_left a p),hgood⟩
  exact (not_lt_of_ge (D.le_max' _ hmem)) (by
    change a < p*a
    simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hap)


-- Product parametrization, insertion/deletion, and 12-divisibility lemmas
-- Source: reductions/oeis-a071387.R1.H2.R2.lean on upstream main
-- Credit: @minimumnz
lemma shape {u : ℕ} {S : Finset ℕ} (hu : 0 < u) (hS : ∀ p ∈ S, p.Prime)
    (hs : u.primeFactors ⊆ S) :
    0 < u * ∏ p ∈ S, p ∧ (u * ∏ p ∈ S, p).primeFactors = S ∧
      (u * ∏ p ∈ S, p).totient = u * ∏ p ∈ S, (p-1) := by
  have hpos : 0 < ∏ p ∈ S, p := prod_pos fun p hp => (hS p hp).pos
  have he : (u * ∏ p ∈ S, p).primeFactors = S := by
    rw [primeFactors_mul hu.ne' hpos.ne',primeFactors_prod hS,union_eq_right.mpr hs]
  refine ⟨Nat.mul_pos hu hpos,he,?_⟩
  rw [totient_eq_div_primeFactors_mul,he,Nat.mul_div_cancel _ hpos]

lemma split_pos {x : ℕ} (hx : 0 < x) :
    ∃ u : ℕ, 0 < u ∧ u.primeFactors ⊆ x.primeFactors ∧ x = u * ∏ p ∈ x.primeFactors, p := by
  obtain ⟨u,h⟩ := prod_primeFactors_dvd x
  refine ⟨u, Nat.pos_of_ne_zero (by intro he;rw [he,mul_zero] at h;omega),?_,by rw [mul_comm];exact h⟩
  intro p hp
  obtain ⟨hpr,hd,_⟩ := mem_primeFactors.mp hp
  exact mem_primeFactors.mpr ⟨hpr,h ▸ dvd_mul_of_dvd_right hd _,hx.ne'⟩

lemma partner_iff {u : ℕ} {S : Finset ℕ} (hu : 0 < u) (hS : ∀ p ∈ S, p.Prime)
    (hs : u.primeFactors ⊆ S) :
    (∃ y : ℕ, 1 ≤ y ∧ y ≠ u * ∏ p ∈ S, p ∧
      y.totient = (u * ∏ p ∈ S, p).totient) ↔
    ∃ (T : Finset ℕ) (v : ℕ), T ≠ S ∧ (∀ p ∈ T, p.Prime) ∧ 0 < v ∧
      v.primeFactors ⊆ T ∧ v * (∏ p ∈ T, (p-1)) = u * ∏ p ∈ S, (p-1) := by
  obtain ⟨_,he,hφ⟩ := shape hu hS hs
  constructor
  · rintro ⟨y,hy,hne,hh⟩
    obtain ⟨v,hv,hsub,hyv⟩ := split_pos hy
    have hT : ∀ p ∈ y.primeFactors, p.Prime := fun _ hp => (mem_primeFactors.mp hp).1
    have eq := (shape hv hT hsub).2.2
    rw [← hyv,hh,hφ] at eq
    refine ⟨_,v,?_,hT,hv,hsub,eq.symm⟩
    intro h
    rw [h] at eq hyv
    have hp : 0 < ∏ p ∈ S, (p-1) := prod_pos fun p hp => Nat.sub_pos_of_lt (hS p hp).one_lt
    exact hne (by rw [hyv,Nat.mul_right_cancel hp eq.symm])
  · rintro ⟨T,v,hne,hT,hv,ht,hh⟩
    obtain ⟨hp,he',hφ'⟩ := shape hv hT ht
    refine ⟨_,hp,?_,by rw [hφ',hφ,hh]⟩
    intro h
    exact hne (by rw [← he',h,he])

lemma closed {u : ℕ} {S : Finset ℕ} (hu : 0 < u) (hS : ∀ p ∈ S, p.Prime)
    (hs : u.primeFactors ⊆ S)
    (uniq : ∀ (T : Finset ℕ) (v : ℕ), (∀ p ∈ T, p.Prime) → 0 < v →
      v.primeFactors ⊆ T → v * (∏ p ∈ T, (p-1)) = u * ∏ p ∈ S, (p-1) → T = S) :
    (∀ p : ℕ, p.Prime → p-1 ∣ u → p ∈ u.primeFactors) ∧
    (∀ p ∈ S \ u.primeFactors, ¬ (p-1).primeFactors ⊆ S) := by
  have remove (p : ℕ) (hp : p ∈ S \ u.primeFactors)
      (hm : (p-1).primeFactors ⊆ S) : False := by
    obtain ⟨h,hn⟩ := mem_sdiff.mp hp
    have h1 := (hS p h).one_lt
    have hpos : 0 < p-1 := by omega
    have he : S.erase p = S := by
      apply uniq _ (u*(p-1)) (fun q hq => hS q (mem_of_mem_erase hq)) (Nat.mul_pos hu hpos)
      · rw [primeFactors_mul hu.ne' hpos.ne']
        intro q hq
        rcases mem_union.mp hq with hh|hh
        · exact mem_erase.mpr ⟨fun hqp => hn (hqp ▸ hh),hs hh⟩
        · have := Nat.le_of_dvd hpos (mem_primeFactors.mp hh).2.1
          exact mem_erase.mpr ⟨by omega,hm hh⟩
      · rw [mul_assoc,mul_prod_erase S (fun q => q-1) h]
    exact notMem_erase p S (he.symm ▸ h)
  refine ⟨?_,remove⟩
  intro p hp hd
  have hin : p ∈ S := by
    by_contra hh
    obtain ⟨v,hv⟩ := hd
    have hv0 : 0 < v := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hv;omega)
    have he : insert p S = S := by
      apply uniq _ v _ hv0
      · intro q hq
        exact mem_insert_of_mem (hs (mem_primeFactors.mpr ⟨(mem_primeFactors.mp hq).1,
          by rw [hv];exact dvd_mul_of_dvd_right (mem_primeFactors.mp hq).2.1 _,hu.ne'⟩))
      · rw [prod_insert hh,hv];ring
      · intro q hq
        rcases mem_insert.mp hq with rfl|hq
        · exact hp
        · exact hS _ hq
    exact hh (by rw [← he];exact mem_insert_self _ _)
  by_contra hn
  apply remove p (mem_sdiff.mpr ⟨hin,hn⟩)
  intro q hq
  exact hs (mem_primeFactors.mpr ⟨(mem_primeFactors.mp hq).1,
    (mem_primeFactors.mp hq).2.1.trans hd,hu.ne'⟩)

lemma strip {p a x u : ℕ} (hp : p.Prime) (hx : 0 < x)
    (he : x = u * ∏ r ∈ x.primeFactors, r) (hd : p*p^a ∣ x) : p^a ∣ u := by
  have hm : p ∈ x.primeFactors := mem_primeFactors.mpr
    ⟨hp,(dvd_mul_right _ _).trans hd,hx.ne'⟩
  have hc : p.Coprime (∏ r ∈ x.primeFactors.erase p, r) := by
    apply Nat.Coprime.prod_right
    intro r hr
    obtain ⟨hne,hmem⟩ := mem_erase.mp hr
    exact hp.coprime_iff_not_dvd.mpr fun h =>
      hne ((prime_dvd_prime_iff_eq hp (mem_primeFactors.mp hmem).1).mp h).symm
  rw [he,← mul_prod_erase _ (fun i => i) hm, mul_left_comm u] at hd
  exact (hc.pow_left a).dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_left hp.pos hd)

lemma twelve {x u : ℕ} (hx : 0 < x) (he : x = u * ∏ r ∈ x.primeFactors, r)
    (hd : 2520 ∣ x) : 12 ∣ u := by
  have h4 := strip (a:=2) prime_two hx he (dvd_trans (by decide) hd)
  have h3 := strip (a:=1) prime_three hx he (dvd_trans (by decide) hd)
  omega

lemma recover {u : ℕ} (h12 : 12 ∣ u)
    (hc : ∀ p : ℕ, p.Prime → p-1 ∣ u → p ∈ u.primeFactors) :
    2520 ∣ u * ∏ p ∈ u.primeFactors, p := by
  have hs : ({2,3,5,7} : Finset ℕ) ⊆ u.primeFactors := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> exact hc _ (by decide) (dvd_trans (by decide) h12)
  have hd : 210 ∣ ∏ p ∈ u.primeFactors, p := by
    rw [show 210 = ∏ p ∈ ({2,3,5,7} : Finset ℕ), p by decide]
    exact Finset.prod_dvd_prod_of_subset _ _ (fun p => p) hs
  exact Nat.mul_dvd_mul h12 hd

-- End of lemmas adapted from R2.

/-- Balanced exchange on a support closed both under predecessor factors
and under insertion with p-1 dividing u. Only newly added and removed
primes enter the balance. Newly added primes must occur to the first power. -/
def H2 : Prop := ∀ u : ℕ, 0 < u → 12 ∣ u →
    (∀ p : ℕ, p.Prime → p-1 ∣ u → p ∈ u.primeFactors) →
    (∀ p ∈ u.primeFactors, (p-1).primeFactors ⊆ u.primeFactors) →
    ∃ (T : Finset ℕ) (v : ℕ), (T \ u.primeFactors).Nonempty ∧
      (∀ p ∈ T, p.Prime ∧ (p-1).primeFactors ⊆ u.primeFactors) ∧
      0 < v ∧ v.primeFactors ⊆ T ∩ u.primeFactors ∧
      v * (∏ p ∈ T \ u.primeFactors, (p-1)) = u * ∏ p ∈ u.primeFactors \ T, (p-1)

lemma balance {S T : Finset ℕ} {u v : ℕ} (hs : ∀ p ∈ S, p.Prime) :
    v * (∏ p ∈ T \ S, (p-1)) = u * (∏ p ∈ S \ T, (p-1)) ↔
    v * (∏ p ∈ T, (p-1)) = u * (∏ p ∈ S, (p-1)) := by
  have hpos : 0 < ∏ p ∈ S ∩ T, (p-1) :=
    prod_pos fun p hp => Nat.sub_pos_of_lt (hs p (mem_inter.mp hp).1).one_lt
  rw [← prod_inter_mul_prod_sdiff T S (fun p => p-1),
      ← prod_inter_mul_prod_sdiff S T (fun p => p-1),inter_comm T S,
      mul_left_comm v, mul_left_comm u]
  exact ⟨congrArg (_ * ·), Nat.mul_left_cancel hpos⟩

/-- On an input with no missing prime, uniqueness identifies the radical
of x with that of the multiplier u. -/
lemma core (h : H2) (x : ℕ) (hx : 0 < x) (hd : 2520 ∣ x)
    (hc : ∀ q : ℕ, q.Prime → q ∣ x.totient → q ∣ x) :
    ∃ y : ℕ, 1 ≤ y ∧ y ≠ x ∧ y.totient = x.totient := by
  obtain ⟨u,hu,hs,he⟩ := split_pos hx
  have h12 := twelve hx he hd
  let S := x.primeFactors
  have hS : ∀ p ∈ S, p.Prime := fun _ hp => (mem_primeFactors.mp hp).1
  have down : ∀ p ∈ S, (p-1).primeFactors ⊆ S := by
    intro p hp q hq
    obtain ⟨hpr,hdiv,_⟩ := mem_primeFactors.mp hq
    refine mem_primeFactors.mpr ⟨hpr,hc _ hpr (hdiv.trans ?_),hx.ne'⟩
    rw [← totient_prime (hS _ hp)]
    exact totient_dvd_of_dvd (mem_primeFactors.mp hp).2.1
  change x = u * ∏ p ∈ S, p at he
  rw [he,partner_iff hu hS hs]
  by_contra hn
  have uniq : ∀ (T : Finset ℕ) (v : ℕ), (∀ p ∈ T, p.Prime) → 0 < v →
      v.primeFactors ⊆ T → v * (∏ p ∈ T, (p-1)) = u * ∏ p ∈ S, (p-1) → T = S :=
    fun T v ht hv hv' e => by_contra fun ne => hn ⟨T,v,ne,ht,hv,hv',e⟩
  obtain ⟨hi,ho⟩ := closed hu hS hs uniq
  have eq : S = u.primeFactors := Subset.antisymm (by
    intro p hp
    by_contra hno
    exact ho p (mem_sdiff.mpr ⟨hp,hno⟩) (down p hp)) hs
  rw [eq] at down
  obtain ⟨T,v,⟨p,hp⟩,ht,hv,hs',e⟩ := h u hu h12 hi down
  rw [← eq] at hp e
  have et := uniq T v (fun r hr => (ht r hr).1) hv
    (fun _ hr => (mem_inter.mp (hs' hr)).1) ((balance hS).mp e)
  exact (mem_sdiff.mp hp).2 (et ▸ (mem_sdiff.mp hp).1)


/-- The exchange is also necessary. On the closed support, the entire
product is smooth over S. A different support cannot just lose primes:
each lost prime would have to divide v. -/
lemma necessary (h : ∀ x : ℕ, 1 ≤ x → 2520 ∣ x →
    ∃ y : ℕ, 1 ≤ y ∧ y ≠ x ∧ y.totient = x.totient) : H2 := by
  intro u hu h12 hi down
  let S := u.primeFactors
  have hs : ∀ p ∈ S, p.Prime := fun _ hp => (mem_primeFactors.mp hp).1
  obtain ⟨T,v,hne,ht,hv,htv,e⟩ := (partner_iff hu hs Subset.rfl).mp
    (h _ (shape hu hs Subset.rfl).1 (recover h12 hi))
  have smooth (q : ℕ) (hq : q.Prime) (hd : q ∣ v * ∏ p ∈ T, (p-1)) : q ∈ S := by
    rw [e] at hd
    rcases hq.dvd_mul.mp hd with hqu|hprod
    · exact mem_primeFactors.mpr ⟨hq,hqu,hu.ne'⟩
    obtain ⟨p,hp,hqp⟩ := (hq.prime.dvd_finsetProd_iff (fun p : ℕ => p-1)).mp hprod
    exact down p hp (mem_primeFactors.mpr
      ⟨hq,hqp,(Nat.sub_pos_of_lt (hs p hp).one_lt).ne'⟩)
  have bal := (balance hs).mpr e
  refine ⟨T,v,?_,?_,hv,?_,bal⟩
  · by_contra hn
    have hem : T \ S = ∅ := not_nonempty_iff_eq_empty.mp hn
    rw [hem,prod_empty,mul_one] at bal
    apply hne
    apply Subset.antisymm
    · intro q hq
      by_contra hm
      exact hn ⟨q,mem_sdiff.mpr ⟨hq,hm⟩⟩
    · apply Subset.trans _ htv
      exact primeFactors_mono (by rw [bal]; exact dvd_mul_right _ _) hv.ne'
  · intro p hp
    refine ⟨ht p hp,?_⟩
    intro q hq
    obtain ⟨hq',hd,_⟩ := mem_primeFactors.mp hq
    exact smooth _ hq' (hd.trans (dvd_mul_of_dvd_right
      (dvd_prod_of_mem (fun r : ℕ => r-1) hp) _))
  · intro q hq
    obtain ⟨hq',hd,_⟩ := mem_primeFactors.mp hq
    exact mem_inter.mpr ⟨htv hq,smooth _ hq' (dvd_mul_of_dvd_left hd _)⟩

theorem main : H1 → H2 → OMA.R_oeis_a071387_R1.H2 := by
  intro h1 h2 x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx hd
    by_cases hc : ∀ q : ℕ, q.Prime → q ∣ x.totient → q ∣ x
    · exact core h2 x hx hd hc
    push Not at hc
    obtain ⟨q,hq,hφ,hm⟩ := hc
    obtain ⟨a,b,ha,hl,hda,e,hb⟩ := h1 x q hx hd hq hφ hm
    obtain ⟨y,hy,hne,he⟩ := ih a hl ha hda
    have bp : 0 < b := Nat.pos_of_dvd_of_pos (show b ∣ x by rw [e]; exact dvd_mul_left _ _) hx
    refine ⟨y*b,Nat.mul_pos hy bp,?_,?_⟩
    · rw [e]
      exact fun h => hne (Nat.mul_right_cancel bp h)
    · rw [e,totient_mul (hb y he),totient_mul (hb a rfl),he]

/-- The combinatorial exchange statement alone is equivalent to the
2520 branch of the conjecture. -/
theorem exchange_iff : H2 ↔ OMA.R_oeis_a071387_R1.H2 :=
  ⟨main descent, necessary⟩

end OMA.R_oeis_a071387_R1_H2_R3
