import OMAStatements.S_oeis_a260418_c2

/-
# Multiplicity for the quartic plus binary norm in OEIS A260418

Credit: @retiredrats
Source: https://oeis.org/A260418
Part (i). In the primitive tail it suffices to check a condition on
the prime exponents in residuals, or in two factors of one residual.
In the latter case composition with either sign supplies two different
solutions, even though both have the same quartic coordinate.
-/

namespace OMA.R_oeis_a260418_c2_R1
open OMA.S_oeis_a260418_c2

def H1 : Prop :=
  ∀ n : ℕ, n ∈ ([0,4,54,159,289,999,1175,1404,16391,39688] : List ℕ) → a n = 1

def H2 : Prop :=
  ∀ n : ℕ, n < 524288 → n ∉ ([0,4,54,159,289,999,1175,1404,16391,39688] : List ℕ) →
    1 < a n

def H3 : Prop :=
  ∀ n : ℕ, 524288 ≤ n →
    (∀ d m : ℕ, 1 < d → 39688 < m → 12*n+5 ≠ d^4*(12*m+5)) →
    let good := fun r : ℕ => ¬ IsSquare r ∧
      ∀ p ∈ r.primeFactors, p%4=3 → Even (padicValNat p r)
    (∃ x u r s : ℕ, x ≠ u ∧ 12*n+5 = 4*x^4+r ∧ 12*n+5 = 4*u^4+s ∧ good r ∧ good s) ∨
    (∃ x r s : ℕ, 12*n+5 = 4*x^4+r*s ∧ ¬ IsSquare (r*s) ∧ good r ∧ good s)

theorem two_iff (n : ℕ) :
    1 < a n ↔
    ∃ x y z u v w : ℕ, 0 < y ∧ 0 < z ∧ 0 < v ∧ 0 < w ∧
       12*n+5 = 4*x^4+4*y^2+z^2 ∧ 12*n+5 = 4*u^4+4*v^2+w^2 ∧
       (x,y,z) ≠ (u,v,w) := by
  unfold a
  rw [Finset.one_lt_card]
  constructor
  · rintro ⟨⟨x,y,z⟩,hp,⟨u,v,w⟩,hq,d⟩
    simp only [Finset.mem_filter] at hp hq
    exact ⟨x,y,z,u,v,w,hp.2.1,hp.2.2.1,hq.2.1,hq.2.2.1,hp.2.2.2,hq.2.2.2,d⟩
  · rintro ⟨x,y,z,u,v,w,hy,hz,hv,hw,e,f,d⟩
    have bounds (i j k : ℕ) (p : 12*n+5=4*i^4+4*j^2+k^2) :
        i < 12*n+6 ∧ j < 12*n+6 ∧ k < 12*n+6 := by
      have := Nat.le_self_pow (by decide : 4 ≠ 0) i
      have := Nat.le_self_pow (by decide : 2 ≠ 0) j
      have := Nat.le_self_pow (by decide : 2 ≠ 0) k
      omega
    refine ⟨(x,y,z),Finset.mem_filter.mpr ⟨?_,hy,hz,e⟩,
      (u,v,w),Finset.mem_filter.mpr ⟨?_,hv,hw,f⟩,d⟩
    · simpa only [Finset.mem_product,Finset.mem_range] using bounds x y z e
    · simpa only [Finset.mem_product,Finset.mem_range] using bounds u v w f

theorem lift_four {d m n : ℕ} (up : 1 < d)
    (e : 12*n+5 = d^4*(12*m+5)) (h : 1 < a m) : 1 < a n := by
  obtain ⟨x,y,z,u,v,w,hy,hz,hv,hw,p,q,ne⟩ := (two_iff m).mp h
  refine (two_iff n).mpr ⟨d*x,d^2*y,d^2*z,d*u,d^2*v,d^2*w,
    by positivity,by positivity,by positivity,by positivity,?_,?_,?_⟩
  · rw [e,p];ring
  · rw [e,q];ring
  · simp only [ne_eq,Prod.mk.injEq] at ne ⊢
    rintro ⟨c,b,f⟩
    exact ne ⟨Nat.eq_of_mul_eq_mul_left (by positivity) c,
       Nat.eq_of_mul_eq_mul_left (by positivity) b,Nat.eq_of_mul_eq_mul_left (by positivity) f⟩

theorem positive {r y z : ℕ} (ns : ¬ IsSquare r) (e : r = 4*y^2+z^2) :
    0 < y ∧ 0 < z := by
  constructor
  · by_contra! h
    have : y = 0 := by omega
    exact ns ⟨z,by rw [e,this];ring⟩
  · by_contra! h
    have : z = 0 := by omega
    exact ns ⟨2*y,by rw [e,this];ring⟩

theorem orient {r : ℕ} (odd : r%2 = 1) (ns : ¬ IsSquare r)
    (good : ∀ p ∈ r.primeFactors, p%4=3 → Even (padicValNat p r)) :
    ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ r = 4*y^2+z^2 := by
  obtain ⟨i,j,h⟩ := Nat.eq_sq_add_sq_iff.mpr good
  have aux : i%2=0 ∨ j%2=0 := by
    rw [h,Nat.add_mod,Nat.pow_mod i 2 2,Nat.pow_mod j 2 2] at odd
    by_contra! bad
    rw [show i%2=1 by omega,show j%2=1 by omega] at odd
    contradiction
  rcases aux with v|v
  · have t : r = 4*(i/2)^2+j^2 := by
      nth_rw 1 [h,show i=2*(i/2) by omega]
      ring
    exact ⟨i/2,j,(positive ns t).1,(positive ns t).2,t⟩
  · have t : r = 4*(j/2)^2+i^2 := by
      nth_rw 1 [h,show j=2*(j/2) by omega]
      ring
    exact ⟨j/2,i,(positive ns t).1,(positive ns t).2,t⟩

theorem difference (p q : ℕ) : ∃ k : ℕ, k^2+2*p*q = p^2+q^2 := by
  rcases le_total p q with h|h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨k,by ring⟩
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨k,by ring⟩

theorem compose {n x r s : ℕ} (e : 12*n+5 = 4*x^4+r*s) (ns : ¬ IsSquare (r*s))
    {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (f : r = 4*a^2+b^2) (g : s = 4*c^2+d^2) : 1 < OMA.S_oeis_a260418_c2.a n := by
  obtain ⟨z,hz⟩ := difference (4*a*c) (b*d)
  obtain ⟨v,hv⟩ := difference (a*d) (b*c)
  have p : r*s = 4*(a*d+b*c)^2+z^2 := by rw [f,g];nlinarith only [hz]
  have q : r*s = 4*v^2+(4*a*c+b*d)^2 := by rw [f,g];nlinarith only [hv]
  obtain ⟨j,k⟩ := positive ns p
  obtain ⟨u,w⟩ := positive ns q
  refine (two_iff n).mpr ⟨x,a*d+b*c,z,x,v,4*a*c+b*d,j,k,u,w,
    by rw [e,p,add_assoc],by rw [e,q,add_assoc],?_⟩
  intro eq
  have eq' : a*d+b*c=v := (Prod.mk.inj (Prod.mk.inj eq).2).1
  nlinarith only [hv,congrArg (· ^ 2) eq',show 0 < a*d*(b*c) by positivity]

theorem tail (h : H3) (n : ℕ) (hn : 524288 ≤ n)
    (prim : ∀ d m : ℕ, 1 < d → 39688 < m → 12*n+5 ≠ d^4*(12*m+5)) :
    1 < a n := by
  rcases h n hn prim with ⟨x,u,r,s,d,e,f,h1,h2⟩ | ⟨x,r,s,e,ns,h1,h2⟩
  · obtain ⟨y,z,hy,hz,p⟩ := orient (by omega) h1.1 h1.2
    obtain ⟨v,w,hv,hw,q⟩ := orient (by omega) h2.1 h2.2
    exact (two_iff n).mpr ⟨x,y,z,u,v,w,hy,hz,hv,hw,
      by rw [e,p,add_assoc],by rw [f,q,add_assoc],fun he => d (congrArg Prod.fst he)⟩
  · have o : r*s%2=1 := by omega
    rw [Nat.mul_mod] at o
    have ro : r%2=1 := by
      by_contra bad
      rw [show r%2=0 by omega,zero_mul] at o
      contradiction
    have so : s%2=1 := by rw [ro,one_mul] at o;omega
    obtain ⟨a,b,ha,hb,p⟩ := orient ro h1.1 h1.2
    obtain ⟨c,d,hc,hd,q⟩ := orient so h2.1 h2.2
    exact compose e ns ha hb hc hd p q

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a260418_c2.main := by
  intro h1 h2 h3
  let L : List ℕ := [0,4,54,159,289,999,1175,1404,16391,39688]
  have many (n : ℕ) (hn : n ∉ L) : 1 < a n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases small : n < 524288
      · exact h2 n small hn
      by_cases prim : ∀ d m : ℕ, 1 < d → 39688 < m → 12*n+5 ≠ d^4*(12*m+5)
      · exact tail h3 n (by omega) prim
      push Not at prim
      obtain ⟨d,m,hd,hm,he⟩ := prim
      have lt : 12*m+5 < d^4*(12*m+5) := by
        have h := Nat.le_self_pow (by decide : 4 ≠ 0) d
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right
          (show 1 < d^4 by omega) (show 0 < 12*m+5 by omega)
      refine lift_four hd he (ih m (by omega) ?_)
      intro inside
      simp [L] at inside
      omega
  constructor
  · intro n
    by_cases e : n ∈ L
    · rw [h1 n e];decide
    · exact Nat.lt_trans (by decide) (many n e)
  · intro n
    have equiv : n ∈ L ↔ n ∈ ({0,4,54,159,289,999,1175,1404,16391,39688} : Finset ℕ) := by
      simp [L]
    rw [← equiv]
    exact ⟨fun e => Classical.byContradiction fun out => (many n out).ne e.symm,h1 n⟩

end OMA.R_oeis_a260418_c2_R1
