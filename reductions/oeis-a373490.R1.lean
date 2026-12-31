import OMAStatements.S_oeis_a373490

/-!
# Sparse squarefree multiples of the primorial logarithm

For a squarefree n with largest prime factor p, put P = p# and m = P/n.
Write D for the arithmetic derivative and L for the primorial logarithm.
The positive-multiplier equality D(n) = e L(n) forces every prime divisor
of e at most p to divide m, and e m ≤ p ∑_{q|n prime} 1/q.
The latter uses the sum over the selected primes only. If e has a prime
factor q>p, its cofactor a satisfies 2 m a < omega(n), where omega counts
distinct prime factors. In particular, at n=P any multiplier e>1
must itself be a prime greater than p.

Every squarefree equality with p≤127 or at most 22 prime factors, including
e=1, is exactly one of n=2,10,15,5005, each with multiplier 1.
The finite certificate tabulates complements m up to p*pi(p)/2. Each row
checks the two exact sums for the primes not dividing m with Lean's kernel.
Bertrand's postulate and four finite prime-product lower bounds force p≤127
when omega(n)≤22, regardless of the sizes of the prime factors.
For each fixed support cardinality the possible exceptions form a finite set.

Using the classical Chebyshev lower bound on theta, a possible exception
satisfies p log(2)/4 ≤ log n for all sufficiently large p. The harmonic
bound on m and Chebyshev's upper bound on pi give at most 240 K² potential
exceptions up to 2^K, for sufficiently large K. Thus the unrestricted
conjecture concerns an exceptionally sparse, explicitly parameterized set.

Antti Karttunen proposed https://oeis.org/A373490 and listed the equality
sequence https://oeis.org/A369650 . Sudharsan Rajendiran formalized this
registry statement in #59884. On the stronger neighboring A400171,
@nickLayman's #124514 already gives the primorial-complement product rule
and a size bound using all primes up to p. @RoaringRagnar’s #144738 isolates squarefree
supports of size at most three as part of an unresolved hypothesis.
The all-size sparsity estimate, squarefree classification through 22 prime
factors, and the restricted multiplier alternatives are proved here.
-/

namespace ParallelPrimorial
open OMA.S_oeis_a373490 Nat Finset Filter
open scoped Classical

theorem derivative_sf {n : ℕ} (hsq : Squarefree n) : ader n=∑ p∈n.primeFactors, n/p := by
  apply sum_congr rfl
  intro p hp
  simp [Nat.factorization_eq_one_of_squarefree hsq (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]

theorem before_eq (p : ℕ) (hp : p.Prime) :
    (∏ q∈(range p).filter Nat.Prime, q)=primorial (p-1) := by
  have one := hp.pos
  simp [primorial,show p-1+1=p by omega]

theorem log_sf {n : ℕ} (hsq : Squarefree n) : plog n = ∑ p∈n.primeFactors,primorial (p-1) := by
  apply sum_congr rfl
  intro p hp
  have prime := Nat.prime_of_mem_primeFactors hp
  simp [Nat.factorization_eq_one_of_squarefree hsq prime (Nat.dvd_of_mem_primeFactors hp),before_eq p prime]

theorem derivative_coprime {n : ℕ} (hsq : Squarefree n) : n.Coprime (ader n) := by
  apply Nat.coprime_of_dvd
  intro p hp pn pd
  have mem := Nat.mem_primeFactors.mpr ⟨hp,pn,hsq.ne_zero⟩
  rw [derivative_sf hsq,←add_sum_erase _ _ mem] at pd
  have rest : p ∣ ∑ q∈n.primeFactors.erase p,n/q := by
    apply Finset.dvd_sum
    intro q hq
    obtain ⟨ne,qt⟩ := mem_erase.mp hq
    have pq := hp.coprime_iff_not_dvd.mpr (fun d => ne ((Nat.prime_of_mem_primeFactors qt).eq_one_or_self_of_dvd p d |>.resolve_left hp.ne_one |>.symm))
    have div := (Nat.Coprime.mul_dvd_of_dvd_of_dvd pq pn (Nat.dvd_of_mem_primeFactors qt))
    exact (Nat.dvd_div_iff_mul_dvd (Nat.dvd_of_mem_primeFactors qt)).mpr (by simpa [mul_comm] using div)
  have bad : p∣n/p := (Nat.dvd_add_iff_left rest).mpr pd
  have sq := (Nat.dvd_div_iff_mul_dvd pn).mp bad
  exact hp.not_isUnit (hsq p sq)

theorem sf_at_top {n p : ℕ} (hsq : Squarefree n) (bound : ∀ q∈n.primeFactors,q≤p) : n∣primorial p := by
  rw [←Nat.prod_primeFactors_of_squarefree hsq,primorial_eq_prod_primesLE]
  apply prod_dvd_prod_of_subset
  intro q hq
  exact Nat.mem_primesLE.mpr ⟨bound q hq,Nat.prime_of_mem_primeFactors hq⟩

theorem actual_top {n : ℕ} (hn : 2≤n) :
    ∃ p∈n.primeFactors,∀ q∈n.primeFactors,q≤p := by
  have nt : n.primeFactors.Nonempty := ⟨n.minFac,Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd n,by omega⟩⟩
  exact ⟨_,max'_mem _ nt,fun q hq => le_max' _ q hq⟩

theorem plog_top {n p : ℕ} (hsq : Squarefree n) (hp : p∈n.primeFactors) :
    primorial (p-1)≤plog n := by
  rw [log_sf hsq]
  exact single_le_sum (f:=fun q : ℕ => primorial (q-1)) (fun _ _ => Nat.zero_le _) hp

theorem derivative_card {n : ℕ} (hsq : Squarefree n) : 2*ader n≤n.primeFactors.card*n := by
  rw [derivative_sf hsq,mul_sum]
  calc
    _ ≤ ∑ _∈n.primeFactors,n := by
      apply sum_le_sum
      intro q hq
      have qq := (Nat.prime_of_mem_primeFactors hq).two_le
      have ll := Nat.div_mul_le_self n q
      nlinarith only [Nat.mul_le_mul_right (n/q) qq,ll]
    _ = _ := by simp

theorem complement_bound {n p e m : ℕ} (hsq : Squarefree n) (hp : p∈n.primeFactors)
    (eqn : ader n=e*plog n) (pm : primorial p=n*m) : 2*e*m ≤ n.primeFactors.card*p := by
  have prime := Nat.prime_of_mem_primeFactors hp
  have prev := primorial_pos (p-1)
  have add : primorial p = p*primorial (p-1) := by
    have z : p-1+1=p := by have:=prime.pos;omega
    unfold primorial
    rw [range_add_one,filter_insert,if_pos prime,prod_insert (by simp)]
    rw [z]
  have h1 := Nat.mul_le_mul_left (2*e) (plog_top hsq hp)
  have h2 := derivative_card hsq
  rw [eqn] at h2
  have h3 : 2*e*primorial (p-1) ≤ n.primeFactors.card*n := by nlinarith
  have h4 := Nat.mul_le_mul_right m h3
  apply Nat.le_of_mul_le_mul_right _ prev
  nlinarith only [h4,congrArg (fun u => n.primeFactors.card*u) (add.symm.trans pm)]

theorem double_growth {n : ℕ} (hn : 0<n) : n*primorial n ≤ primorial (2*n) := by
  obtain ⟨q,hq,nq,qt⟩ := Nat.exists_prime_lt_and_le_two_mul n hn.ne'
  have d : primorial n ∣ primorial (2*n) := primorial_dvd_primorial (by omega)
  have pq : q ∣ primorial (2*n) := hq.dvd_primorial_iff.mpr qt
  have co := hq.coprime_iff_not_dvd.mpr (fun h => (not_le.mpr nq) (hq.dvd_primorial_iff.mp h))
  exact (Nat.mul_le_mul_right _ nq.le).trans (Nat.le_of_dvd (primorial_pos _) (co.mul_dvd_of_dvd_of_dvd pq d))

theorem dominates_powers (d : ℕ) : ∃ B : ℕ, ∀ n≥B,n^d≤primorial n := by
  induction d with
  | zero => exact ⟨0,fun n _ => by simpa only [pow_zero] using (show 1≤primorial n by have := primorial_pos n;omega)⟩
  | succ d ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨4*(B+7^(d+1)+1),fun n hn => ?_⟩
    let m := n/4
    have mlow : B+7^(d+1)+1≤ m := by dsimp [m];omega
    have mp : 0< m := (Nat.succ_pos _).trans_le mlow
    have lower := hB m ((Nat.le_add_right _ _).trans ((Nat.le_succ _).trans mlow))
    have doubled := double_growth mp
    have larger := double_growth (show 0<2*m by omega)
    have endpt : 2*(2*m)≤n := by dsimp [m];omega
    have nsmall : n≤7*m := by dsimp [m] at *;omega
    calc
      n^(d+1) ≤ (7*m)^(d+1) := Nat.pow_le_pow_left nsmall _
      _ = 7^(d+1)*m^(d+1) := mul_pow _ _ _
      _ ≤ m*m^(d+1) := Nat.mul_le_mul_right _ (by omega)
      _ = m*(m*m^d) := by ring
      _ ≤ (2*m)*(m*primorial m) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ lower)
      _ ≤ (2*m)*primorial (2*m) := Nat.mul_le_mul_left _ doubled
      _ ≤ primorial (2*(2*m)) := larger
      _ ≤ primorial n := primorial_mono endpt

theorem primeFactors_card_le_prime {n p : ℕ} (top : ∀ q∈n.primeFactors, q≤p) :
    n.primeFactors.card≤p := by
  calc
    n.primeFactors.card ≤ (Icc 1 p).card := card_le_card (fun q hq => mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hq).pos, top q hq⟩)
    _ = p := by simp

theorem slow_largest_prime (d : ℕ) :
    ∃ B : ℕ,∀ n p e : ℕ, Squarefree n → p∈n.primeFactors → (∀ q∈n.primeFactors,q≤p) →
      B≤p → 1<e → ader n=e*plog n → p^d≤n := by
  obtain ⟨B,hB⟩ := dominates_powers (d+2)
  refine ⟨B,?_⟩
  intro n p e hsq hp top big he eqn
  obtain ⟨m,hm⟩ := sf_at_top hsq top
  have cap := complement_bound hsq hp eqn hm
  have cnt := primeFactors_card_le_prime top
  have mlo : m≤p^2 := by nlinarith [Nat.mul_le_mul_right p cnt,Nat.le_mul_of_pos_left m (show 0<2*e by omega)]
  have prim := hB p big
  rw [hm,pow_add] at prim
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Nat.prime_of_mem_primeFactors hp).pos 2)
  exact prim.trans (Nat.mul_le_mul_left n mlo)

theorem finite_bounded_factors (d : ℕ) :
    {n : ℕ | Squarefree n ∧ n.primeFactors.card≤d ∧ ∃e>1,ader n=e*plog n}.Finite := by
  obtain ⟨B,cap⟩ := slow_largest_prime (d+1)
  apply (Set.finite_Iic ((B+1)^d+1)).subset
  rintro n ⟨hsq,ct,e,he,eqn⟩
  by_cases h2 : 2≤n
  · obtain ⟨p,hp,top⟩ := actual_top h2
    have sz : n≤p^d := by
      calc
        n = ∏ q∈n.primeFactors,q := (Nat.prod_primeFactors_of_squarefree hsq).symm
        _ ≤ ∏ _∈n.primeFactors,p := prod_le_prod' top
        _ = p^n.primeFactors.card := by simp
        _ ≤ p^d := Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos ct
    have sm : p<B := by
      by_contra! ge
      have bad := cap n p e hsq hp top ge he eqn
      have pl := (Nat.prime_of_mem_primeFactors hp).one_lt
      have po := pow_pos (Nat.prime_of_mem_primeFactors hp).pos d
      rw [pow_succ] at bad
      nlinarith
    exact sz.trans ((Nat.pow_le_pow_left (by omega :p≤B+1) d).trans (by omega))
  · change n≤_
    omega

theorem product_rules {n m : ℕ} (square : Squarefree (n*m)) :
    ader (n*m)=m*ader n+n*ader m ∧ plog (n*m)=plog n+plog m := by
  obtain ⟨co,sn,sm⟩ := Nat.squarefree_mul_iff.mp square
  constructor
  · rw [derivative_sf square,derivative_sf sn,derivative_sf sm,co.primeFactors_mul,
      sum_union co.disjoint_primeFactors,mul_sum,mul_sum]
    congr 1
    · apply sum_congr rfl
      intro q hq
      rw [mul_comm n m,Nat.mul_div_assoc _ (Nat.dvd_of_mem_primeFactors hq)]
    · apply sum_congr rfl
      intro q hq
      rw [Nat.mul_div_assoc _ (Nat.dvd_of_mem_primeFactors hq)]
  · rw [log_sf square,log_sf sn,log_sf sm,co.primeFactors_mul,sum_union co.disjoint_primeFactors]

theorem cofactor_identity {n p m e : ℕ} (hm : primorial p=n*m) :
    ader n=e*plog n ↔ m^2*e*(plog (primorial p)-plog m)+primorial p*ader m=m*ader (primorial p) := by
  have square := squarefree_primorial p
  rw [hm] at square ⊢
  obtain ⟨der,log⟩ := product_rules square
  rw [der,log,Nat.add_sub_cancel]
  have mp : 0< m := by
    have := primorial_pos p
    rw [hm] at this
    exact pos_of_mul_pos_right this (Nat.zero_le _)
  constructor
  · intro h
    rw [h]
    ring
  · intro h
    apply Nat.eq_of_mul_eq_mul_left (pow_pos mp 2)
    nlinarith only [h]

theorem small_primes_in_complement {n m p e : ℕ} (hsq : Squarefree n) (hm : primorial p=n*m)
    (eqn : ader n=e*plog n) : ∀ q : ℕ,q.Prime → q≤p → q∣e → q∣m := by
  have co := (derivative_coprime hsq).of_dvd_right (show e∣ader n from eqn ▸ dvd_mul_right _ _)
  intro q hq qp qe
  have d := hq.dvd_primorial_iff.mpr qp
  rw [hm] at d
  exact (hq.dvd_mul.mp d).resolve_left (fun h => hq.not_dvd_one ((co.coprime_dvd_left h).gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl q) qe))

theorem harmonic_bound {n p e m : ℕ} (hsq : Squarefree n) (hp : p∈n.primeFactors)
    (eqn : ader n=e*plog n) (hm : primorial p=n*m) :
    (e:ℚ)*m ≤ p*∑q∈n.primeFactors,(q:ℚ)⁻¹ := by
  have npos : 0<(n:ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hsq.ne_zero
  have deriv : (ader n:ℚ)=(n:ℚ)*∑q∈n.primeFactors,(q:ℚ)⁻¹ := by
    rw [derivative_sf hsq,Nat.cast_sum,mul_sum]
    apply sum_congr rfl
    intro q hq
    rw [Nat.cast_div (Nat.dvd_of_mem_primeFactors hq) (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero),div_eq_mul_inv]
  have qr := Nat.prime_of_mem_primeFactors hp
  have qprev : primorial p=p*primorial (p-1) := by
    have z : p-1+1=p := by have:=qr.pos;omega
    unfold primorial
    rw [range_add_one,filter_insert,if_pos qr,prod_insert (by simp),z]
  have ln := plog_top hsq hp
  have hi : e*primorial (p-1)≤ader n := by simpa only [eqn] using Nat.mul_le_mul_left e ln
  have iv : (e:ℚ)*(primorial (p-1):ℕ)≤(ader n:ℚ) := by exact_mod_cast hi
  have rel : (p:ℚ)*(primorial (p-1):ℕ)=(n:ℚ)*m := by exact_mod_cast qprev.symm.trans hm
  rw [deriv] at iv
  apply (le_of_mul_le_mul_left (a:= (n:ℚ)) · npos)
  calc
    _ = (p:ℚ)*((e:ℚ)*(primorial (p-1):ℕ)) := by linear_combination e*rel.symm
    _ ≤ (p:ℚ)*((n:ℚ)*∑q∈n.primeFactors,(q:ℚ)⁻¹) := mul_le_mul_of_nonneg_left iv (by positivity)
    _ = _ := by ring

theorem primorial_multiplier {p e : ℕ} (hp : p.Prime) (he : 1< e) (eqn : ader (primorial p)=e*plog (primorial p)) :
    e.Prime ∧ p< e := by
  have sp := squarefree_primorial p
  have pp := (primorial_pos p).ne'
  have mem := Nat.mem_primeFactors.mpr ⟨hp,hp.dvd_primorial_iff.mpr (le_refl p),pp⟩
  have top : ∀q∈(primorial p).primeFactors,q≤p := fun q hq =>
    (Nat.prime_of_mem_primeFactors hq).dvd_primorial_iff.mp (Nat.dvd_of_mem_primeFactors hq)
  have hm : primorial p=primorial p*1 := by simp
  have cap := complement_bound sp mem eqn hm
  have size := Nat.mul_le_mul_right p (primeFactors_card_le_prime top)
  have prime := Nat.minFac_prime (show e≠1 by omega)
  have low : p< e.minFac := by
    by_contra! h
    exact prime.not_dvd_one (small_primes_in_complement sp hm eqn _ prime h (Nat.minFac_dvd e))
  refine ⟨?_,low.trans_le (Nat.minFac_le_of_dvd (by omega) (dvd_refl e))⟩
  by_contra bad
  have sq := Nat.minFac_sq_le_self (by omega :0< e) bad
  nlinarith [Nat.pow_lt_pow_left low (by decide :2≠0)]

theorem smooth_or_large {n m p e : ℕ} (hsq : Squarefree n) (hp : p∈n.primeFactors)
    (top : ∀q∈n.primeFactors,q≤p) (he : 1< e) (eqn : ader n=e*plog n) (hm : primorial p=n*m) :
    (∀q∈e.primeFactors,q∣m) ∨ ∃ q a : ℕ,q.Prime ∧ p< q ∧ 0< a ∧ e=q*a ∧
      2*m*a< n.primeFactors.card ∧ (∀t∈a.primeFactors,t∣m) := by
  have small := small_primes_in_complement hsq hm eqn
  by_cases all : ∀q∈e.primeFactors,q≤p
  · exact Or.inl (fun q hq => small q (Nat.prime_of_mem_primeFactors hq) (all q hq) (Nat.dvd_of_mem_primeFactors hq))
  · push Not at all
    obtain ⟨q,hq,qp⟩ := all
    obtain ⟨a,qa⟩ := Nat.dvd_of_mem_primeFactors hq
    have ap : 0< a := by
      apply Nat.pos_of_ne_zero
      intro z
      simp [z] at qa
      omega
    have mp : 0< m := by
      have := primorial_pos p
      rw [hm] at this
      exact pos_of_mul_pos_right this (Nat.zero_le _)
    have mult := complement_bound hsq hp eqn hm
    rw [qa] at mult
    have sm : 2*m*a< n.primeFactors.card := by
      apply Nat.lt_of_mul_lt_mul_right (a:=p)
      calc
        2*m*a*p < 2*m*a*q := Nat.mul_lt_mul_of_pos_left qp (by positivity)
        _ ≤ n.primeFactors.card*p := by nlinarith only [mult]
    have ac : a≤p := by
      have := primeFactors_card_le_prime top
      nlinarith [Nat.le_mul_of_pos_left a (show 0<2*m by positivity)]
    refine Or.inr ⟨q,a,Nat.prime_of_mem_primeFactors hq,qp,ap,qa,sm,?_⟩
    intro t ht
    have td := Nat.dvd_of_mem_primeFactors ht
    exact small t (Nat.prime_of_mem_primeFactors ht) ((Nat.le_of_dvd ap td).trans ac)
      (qa ▸ dvd_mul_of_dvd_right td q)

theorem threshold_propagates {r c : ℕ} (hc : c≤2^r) (base : r*(2*2^r)^r<primorial c) :
    ∀ n≥c,r*(n+1)^r<primorial n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro cn
    by_cases low : n+1≤2*2^r
    · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low _)).trans_lt (base.trans_le (primorial_mono cn))
    let m := n/2
    have power : 2^r≤ m := by dsimp [m];omega
    have pos : 0< m := (pow_pos (by decide : 0<2) r).trans_le power
    have ml : m<n := by dsimp [m] at *;omega
    have ends : n+1≤2*(m+1) := by dsimp [m];omega
    have ind := ih m ml (hc.trans power)
    calc
      r*(n+1)^r ≤ r*(2*(m+1))^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ends _)
      _ = 2^r*(r*(m+1)^r) := by rw [mul_pow];ring
      _ ≤ m*(r*(m+1)^r) := Nat.mul_le_mul_right _ power
      _ < m*primorial m := Nat.mul_lt_mul_of_pos_left ind pos
      _ ≤ primorial (2*m) := double_growth pos
      _ ≤ primorial n := primorial_mono (by dsimp [m];omega)

theorem threshold_extend {r a b : ℕ} (step : r*b^r<primorial a)
    (tail : ∀ n≥b,r*(n+1)^r<primorial n) : ∀ n≥a,r*(n+1)^r<primorial n := by
  intro n hn
  by_cases go : b≤n
  · exact tail n go
  · exact (Nat.mul_le_mul_left r (Nat.pow_le_pow_left (by omega :n+1≤b) r)).trans_lt
      (step.trans_le (primorial_mono hn))

theorem force_top_using {n p e r c : ℕ} (hsq : Squarefree n) (hp : p∈n.primeFactors)
    (top : ∀q∈n.primeFactors,q≤p) (he : 0<e) (eqn : ader n=e*plog n)
    (ct : n.primeFactors.card≤r) (growth : ∀ n≥c,r*(n+1)^r<primorial n) : p≤c := by
  by_contra! large
  have pr := (Nat.prime_of_mem_primeFactors hp).pos
  have forced := growth (p-1) (by omega)
  rw [show p-1+1=p by omega] at forced
  have sz : n≤p^r := by
    calc
      n = ∏ q∈n.primeFactors,q := (Nat.prod_primeFactors_of_squarefree hsq).symm
      _ ≤ ∏ _∈n.primeFactors,p := prod_le_prod' top
      _ = p^n.primeFactors.card := by simp
      _ ≤ p^r := Nat.pow_le_pow_right pr ct
  have smaller := Nat.mul_le_mul ct sz
  have deriv := derivative_card hsq
  have last := plog_top hsq hp
  have pos := Nat.le_mul_of_pos_left (plog n) he
  omega

theorem list_lower {p B : ℕ} (rows : List ℕ) (distinct : rows.Nodup)
    (valid : rows.all (fun q => decide (q.Prime ∧ q≤p))=true) (num : B<rows.prod) : B<primorial p := by
  have sub : rows.toFinset ⊆ p.primesLE := by
    intro q hq
    have h := of_decide_eq_true (List.all_eq_true.mp valid q (List.mem_toFinset.mp hq))
    exact Nat.mem_primesLE.mpr ⟨h.2,h.1⟩
  have d := Finset.prod_dvd_prod_of_subset _ _ id sub
  rw [List.prod_toFinset _ distinct,List.map_id] at d
  simp only [id_eq] at d
  rw [←primorial_eq_prod_primesLE] at d
  exact num.trans_le (Nat.le_of_dvd (primorial_pos _) d)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem threshold_at_127 : 22*139^22<primorial 127 := by
  exact list_lower [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127] (by decide) (by decide) (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem threshold_at_139 : 22*273^22<primorial 139 := by
  exact list_lower [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139] (by decide) (by decide) (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem threshold_at_273 : 22*383^22<primorial 273 := by
  exact list_lower [137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271] (by decide) (by decide) (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem threshold_at_383 : 22*8388608^22<primorial 383 := by
  exact list_lower [7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383] (by decide) (by decide) (by decide)

theorem threshold_22 : ∀ n≥127,22*(n+1)^22<primorial n := by
  apply threshold_extend threshold_at_127
  apply threshold_extend threshold_at_139
  apply threshold_extend threshold_at_273
  exact threshold_propagates (by decide) threshold_at_383

theorem primorial_exponential : ∃ B : ℕ, ∀ p≥B,
    Real.log 2 / 2 * p ≤ Real.log (primorial p) := by
  have lpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have almost := (isLittleO_log_rpow_atTop (r:=1/2) (by norm_num)).def (show 0< Real.log 2/8 by positivity)
  obtain ⟨B,hB⟩ := Filter.eventually_atTop.mp ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually almost)
  refine ⟨max B 2, fun p hp => ?_⟩
  have pr : 2≤p := (le_max_right _ _).trans hp
  have pp : (2:ℝ)≤p := by exact_mod_cast pr
  have lp := hB p ((le_max_left _ _).trans hp)
  simp only [Real.norm_eq_abs,←Real.sqrt_eq_rpow,abs_of_nonneg (Real.log_nonneg (by linarith : (1:ℝ)≤p)),abs_of_nonneg (Real.sqrt_nonneg _)] at lp
  have sq := Real.sq_sqrt (show (0:ℝ)≤p by positivity)
  have sle : √(p:ℝ)≤p := by nlinarith [Real.sqrt_nonneg (p:ℝ)]
  have next : Real.log (p+1:ℝ) ≤ 2*Real.log p := by
    calc
      _ ≤ Real.log ((p:ℝ)*p) := Real.log_le_log (by positivity) (by nlinarith)
      _ = _ := by rw [Real.log_mul (by positivity) (by positivity)]; ring
  have a := Chebyshev.theta_ge p
  rw [Chebyshev.theta_eq_log_primorial,Nat.floor_natCast] at a
  have t1 := mul_le_mul_of_nonneg_left lp (Real.sqrt_nonneg (p:ℝ))
  have t2 := mul_le_mul_of_nonneg_left sle (show 0≤Real.log 2/8 by positivity)
  nlinarith [a,t1,t2,sq,show (Real.log 2/8)*(√(p:ℝ))^2=Real.log 2/8*p by rw [sq]]

theorem logarithmic_top : ∃ B : ℕ,∀ n p e : ℕ, Squarefree n → p∈n.primeFactors →
    (∀q∈n.primeFactors,q≤p) → B≤p → 1< e → ader n=e*plog n →
    Real.log 2 / 4 * p ≤ Real.log n := by
  obtain ⟨B,hB⟩ := primorial_exponential
  obtain ⟨C,hC⟩ := slow_largest_prime 2
  refine ⟨max B C,?_⟩
  intro n p e hsq hp top big he eqn
  have hh := hB p ((le_max_left _ _).trans big)
  have nn := hC n p e hsq hp top ((le_max_right _ _).trans big) he eqn
  obtain ⟨m,hm⟩ := sf_at_top hsq top
  have cap := complement_bound hsq hp eqn hm
  have wt := Nat.mul_le_mul_right p (primeFactors_card_le_prime top)
  have mc : m≤p^2 := by nlinarith [Nat.le_mul_of_pos_left m (show 0<2*e by omega)]
  have mp : 0< m := by
    have := primorial_pos p
    rw [hm] at this
    exact pos_of_mul_pos_right this (Nat.zero_le _)
  have logle := Real.log_le_log (show 0<(m:ℝ) by exact_mod_cast mp) (show (m:ℝ)≤n by exact_mod_cast mc.trans nn)
  rw [hm,Nat.cast_mul,Real.log_mul (by exact_mod_cast hsq.ne_zero) (by exact_mod_cast mp.ne')] at hh
  linarith

theorem harmonic_cutoff {n p e m X : ℕ} (hsq : Squarefree n) (hp : p∈n.primeFactors)
    (top : ∀q∈n.primeFactors,q≤p) (he : 0< e) (eqn : ader n=e*plog n)
    (hm : primorial p=n*m) (hX : p≤X) : m≤⌊(X:ℝ)*(1+Real.log X)⌋₊ := by
  have reci := harmonic_bound hsq hp eqn hm
  have sums : ∑q∈n.primeFactors,(q:ℚ)⁻¹ ≤ harmonic X := by
    rw [harmonic_eq_sum_Icc]
    exact sum_le_sum_of_subset_of_nonneg (fun q hq => mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hq).pos,(top q hq).trans hX⟩) (fun _ _ _ => by positivity)
  have rat : (m:ℚ)≤(X:ℚ)*harmonic X := by
    calc
      _ ≤ (e:ℚ)*m := by exact_mod_cast Nat.le_mul_of_pos_left m he
      _ ≤ _ := reci
      _ ≤ _ := mul_le_mul (by exact_mod_cast hX) sums (by positivity) (by positivity)
  apply Nat.le_floor
  exact (show (m:ℝ)≤(X:ℝ)*(harmonic X:ℚ) by exact_mod_cast rat).trans
    (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log X) (by positivity))

theorem complement_count : ∃ B : ℕ,∀ K≥B,
    ((Icc 2 (2^K)).filter (fun n => Squarefree n ∧ ∃e>1,ader n=e*plog n)).card ≤
      (primesLE (4*K)).card*(⌊((4*K:ℕ):ℝ)*(1+Real.log (4*K:ℕ))⌋₊+1) := by
  classical
  obtain ⟨B,largest⟩ := logarithmic_top
  refine ⟨B,fun K hK => ?_⟩
  let X := 4*K
  let M := ⌊(X:ℝ)*(1+Real.log X)⌋₊
  let choices := primesLE X ×ˢ range (M+1)
  let candidate := fun z : ℕ×ℕ => primorial z.1/z.2
  have cover : (Icc 2 (2^K)).filter (fun n => Squarefree n ∧ ∃e>1,ader n=e*plog n) ⊆ choices.image candidate := by
    intro n hn
    obtain ⟨hi,hsq,e,he,eqn⟩ := mem_filter.mp hn
    obtain ⟨p,hp,top⟩ := actual_top (mem_Icc.mp hi).1
    obtain ⟨m,hm⟩ := sf_at_top hsq top
    have mp : 0< m := by
      have := primorial_pos p
      rw [hm] at this
      exact pos_of_mul_pos_right this (Nat.zero_le _)
    have pc : p≤4*K := by
      by_cases ge : B≤p
      · have ht := largest n p e hsq hp top ge he eqn
        have ln := Real.log_le_log (show 0<(n:ℝ) by exact_mod_cast Nat.pos_of_ne_zero hsq.ne_zero)
          (show (n:ℝ)≤(2:ℝ)^K by exact_mod_cast (mem_Icc.mp hi).2)
        rw [Real.log_pow] at ln
        have lp : 0<Real.log 2 := Real.log_pos (by norm_num)
        have t : (p:ℝ)≤4*(K:ℝ) := by
          apply le_of_mul_le_mul_right (a:=Real.log 2) _ lp
          linarith
        exact_mod_cast t
      · omega
    have mc : m≤M := harmonic_cutoff hsq hp top (by omega) eqn hm pc
    refine mem_image.mpr ⟨(p,m),mem_product.mpr ⟨Nat.mem_primesLE.mpr ⟨pc,Nat.prime_of_mem_primeFactors hp⟩,mem_range.mpr (by omega)⟩,?_⟩
    simp [candidate,hm,Nat.mul_div_cancel _ mp]
  exact (card_le_card cover).trans (card_image_le.trans (by simp [choices,M,X]))

theorem eventually_pairs_bound : ∃ B : ℕ,∀ X≥B,
    (primesLE X).card*(⌊(X:ℝ)*(1+Real.log X)⌋₊+1) ≤ 15*X^2 := by
  have almost := (isLittleO_log_rpow_atTop (r:=1/2) (by norm_num)).def (show (0:ℝ)<1 by norm_num)
  obtain ⟨B,hB⟩ := Filter.eventually_atTop.mp ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually almost)
  refine ⟨max B 4,fun X big => ?_⟩
  have xl : (4:ℝ)≤X := by exact_mod_cast (le_max_right _ _).trans big
  have nn : (0:ℝ)≤X := by positivity
  have one : (1:ℝ)<X := by linarith
  have lp := Real.log_pos one
  have l1 : 1≤Real.log (X:ℝ) := by
    apply (le_of_lt (Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ)<4) |>.mpr (by linarith [Real.exp_one_lt_d9]))).trans
    exact Real.log_le_log (by norm_num) xl
  have ls := hB X ((le_max_left _ _).trans big)
  simp only [Real.norm_eq_abs,←Real.sqrt_eq_rpow,abs_of_nonneg lp.le,abs_of_nonneg (Real.sqrt_nonneg _),one_mul] at ls
  have sl : √(X:ℝ)*Real.log X≤X := (mul_le_mul_of_nonneg_left ls (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt nn)
  have pr := Chebyshev.pi_le_log4_mul_div one
  rw [Nat.floor_natCast,←Nat.primesLE_card_eq_primeCounting,Real.log_sqrt nn] at pr
  have pbound : ((primesLE X).card:ℝ)*Real.log X≤5*X := by
    calc
      _ ≤ (Real.log 4 * X / (Real.log X / 2) + √(X:ℝ))*Real.log X := mul_le_mul_of_nonneg_right pr lp.le
      _ = 2*Real.log 4*X+√(X:ℝ)*Real.log X := by field_simp
      _ ≤ _ := by
        have aux : Real.log 4≤2 := by
          rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
          have := Real.log_le_sub_one_of_pos (show 0<(2:ℝ) by norm_num)
          norm_num at *
          linarith
        nlinarith only [sl,mul_le_mul_of_nonneg_right aux nn]
  have bound := Nat.floor_le (show 0≤(X:ℝ)*(1+Real.log X) by positivity)
  have wide : (⌊(X:ℝ)*(1+Real.log X)⌋₊:ℝ)+1≤3*(X:ℝ)*Real.log X := by
    nlinarith [mul_le_mul_of_nonneg_left l1 nn]
  have concl : ((primesLE X).card:ℝ)*((⌊(X:ℝ)*(1+Real.log X)⌋₊:ℝ)+1) ≤ 15 * (X:ℝ)^2 := by
    calc
      _ ≤ ((primesLE X).card:ℝ)*(3*X*Real.log X) := mul_le_mul_of_nonneg_left wide (by positivity)
      _ = 3*X*(((primesLE X).card:ℝ)*Real.log X) := by ring
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left pbound (show 0≤3*(X:ℝ) by positivity)]
  exact_mod_cast concl

theorem quadratic_count : ∃ B : ℕ,∀ K≥B,
    ((Icc 2 (2^K)).filter (fun n => Squarefree n ∧ ∃e>1,ader n=e*plog n)).card≤240*K^2 := by
  obtain ⟨B,hB⟩ := complement_count
  obtain ⟨C,hC⟩ := eventually_pairs_bound
  refine ⟨max B C,fun K hK => ?_⟩
  have first := hB K ((le_max_left _ _).trans hK)
  have second := hC (4*K) (by have := (le_max_right _ _).trans hK; omega)
  exact first.trans (second.trans_eq (by ring))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem checked_2 :
    (List.range 2).all (fun m : ℕ =>
      if m∣2 ∧ ¬2∣m then
        let z := ([(2,1)] : List (ℕ×ℕ)).foldr
          (fun row (v : ℕ×ℕ) => if row.1∣m then v else ((2/m)/row.1+v.1,row.2+v.2)) (0,0)
        if z.2∣z.1 then z.1==z.2 && ([2,10,15,5005] : List ℕ).contains (2/m) else true
      else true)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem checked_3 :
    (List.range 4).all (fun m : ℕ =>
      if m∣6 ∧ ¬3∣m then
        let z := ([(2,1),(3,2)] : List (ℕ×ℕ)).foldr
          (fun row (v : ℕ×ℕ) => if row.1∣m then v else ((6/m)/row.1+v.1,row.2+v.2)) (0,0)
        if z.2∣z.1 then z.1==z.2 && ([2,10,15,5005] : List ℕ).contains (6/m) else true
      else true)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem checked_5 :
    (List.range 8).all (fun m : ℕ =>
      if m∣30 ∧ ¬5∣m then
        let z := ([(2,1),(3,2),(5,6)] : List (ℕ×ℕ)).foldr
          (fun row (v : ℕ×ℕ) => if row.1∣m then v else ((30/m)/row.1+v.1,row.2+v.2)) (0,0)
        if z.2∣z.1 then z.1==z.2 && ([2,10,15,5005] : List ℕ).contains (30/m) else true
      else true)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem checked_7 :
    (List.range 15).all (fun m : ℕ =>
      if m∣210 ∧ ¬7∣m then
        let z := ([(2,1),(3,2),(5,6),(7,30)] : List (ℕ×ℕ)).foldr
          (fun row (v : ℕ×ℕ) => if row.1∣m then v else ((210/m)/row.1+v.1,row.2+v.2)) (0,0)
        if z.2∣z.1 then z.1==z.2 && ([2,10,15,5005] : List ℕ).contains (210/m) else true
      else true)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem checked_11 :
    (List.range 28).all (fun m : ℕ =>
      if m∣2310 ∧ ¬11∣m then
        let z := ([(2,1),(3,2),(5,6),(7,30),(11,210)] : List (ℕ×ℕ)).foldr
          (fun row (v : ℕ×ℕ) => if row.1∣m then v else ((2310/m)/row.1+v.1,row.2+v.2)) (0,0)
        if z.2∣z.1 then z.1==z.2 && ([2,10,15,5005] : List ℕ).contains (2310/m) else true
      else true)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem checked_13 :
    (List.range 40).all (fun m : ℕ =>
      if m∣30030 ∧ ¬13∣m then
        let z := ([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310)] : List (ℕ×ℕ)).foldr
          (fun row (v : ℕ×ℕ) => if row.1∣m then v else ((30030/m)/row.1+v.1,row.2+v.2)) (0,0)
        if z.2∣z.1 then z.1==z.2 && ([2,10,15,5005] : List ℕ).contains (30030/m) else true
      else true)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem checked_17 :
    (List.range 60).all (fun m : ℕ =>
      if m∣510510 ∧ ¬17∣m then
        let z := ([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030)] : List (ℕ×ℕ)).foldr
          (fun row (v : ℕ×ℕ) => if row.1∣m then v else ((510510/m)/row.1+v.1,row.2+v.2)) (0,0)
        if z.2∣z.1 then z.1==z.2 && ([2,10,15,5005] : List ℕ).contains (510510/m) else true
      else true)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem checked_19 :
    (List.range 77).all (fun m : ℕ =>
      if m∣9699690 ∧ ¬19∣m then
        let z := ([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510)] : List (ℕ×ℕ)).foldr
          (fun row (v : ℕ×ℕ) => if row.1∣m then v else ((9699690/m)/row.1+v.1,row.2+v.2)) (0,0)
        if z.2∣z.1 then z.1==z.2 && ([2,10,15,5005] : List ℕ).contains (9699690/m) else true
      else true)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem checked_23 :
    (List.range 104).all (fun m : ℕ =>
      if m∣223092870 ∧ ¬23∣m then
        let z := ([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690)] : List (ℕ×ℕ)).foldr
          (fun row (v : ℕ×ℕ) => if row.1∣m then v else ((223092870/m)/row.1+v.1,row.2+v.2)) (0,0)
        if z.2∣z.1 then z.1==z.2 && ([2,10,15,5005] : List ℕ).contains (223092870/m) else true
      else true)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem checked_29 :
    (List.range 146).all (fun m : ℕ =>
      if m∣6469693230 ∧ ¬29∣m then
        let z := ([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870)] : List (ℕ×ℕ)).foldr
          (fun row (v : ℕ×ℕ) => if row.1∣m then v else ((6469693230/m)/row.1+v.1,row.2+v.2)) (0,0)
        if z.2∣z.1 then z.1==z.2 && ([2,10,15,5005] : List ℕ).contains (6469693230/m) else true
      else true)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem checked_31 :
    (List.range 171).all (fun m : ℕ =>
      if m∣200560490130 ∧ ¬31∣m then
        let z := ([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230)] : List (ℕ×ℕ)).foldr
          (fun row (v : ℕ×ℕ) => if row.1∣m then v else ((200560490130/m)/row.1+v.1,row.2+v.2)) (0,0)
        if z.2∣z.1 then z.1==z.2 && ([2,10,15,5005] : List ℕ).contains (200560490130/m) else true
      else true)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem checked_37 :
    (List.range 223).all (fun m : ℕ =>
      if m∣7420738134810 ∧ ¬37∣m then
        let z := ([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230),(37,200560490130)] : List (ℕ×ℕ)).foldr
          (fun row (v : ℕ×ℕ) => if row.1∣m then v else ((7420738134810/m)/row.1+v.1,row.2+v.2)) (0,0)
        if z.2∣z.1 then z.1==z.2 && ([2,10,15,5005] : List ℕ).contains (7420738134810/m) else true
      else true)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem checked_41 :
    (List.range 267).all (fun m : ℕ =>
      if m∣304250263527210 ∧ ¬41∣m then
        let z := ([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230),(37,200560490130),(41,7420738134810)] : List (ℕ×ℕ)).foldr
          (fun row (v : ℕ×ℕ) => if row.1∣m then v else ((304250263527210/m)/row.1+v.1,row.2+v.2)) (0,0)
        if z.2∣z.1 then z.1==z.2 && ([2,10,15,5005] : List ℕ).contains (304250263527210/m) else true
      else true)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem checked_43 :
    (List.range 302).all (fun m : ℕ =>
      if m∣13082761331670030 ∧ ¬43∣m then
        let z := ([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230),(37,200560490130),(41,7420738134810),(43,304250263527210)] : List (ℕ×ℕ)).foldr
          (fun row (v : ℕ×ℕ) => if row.1∣m then v else ((13082761331670030/m)/row.1+v.1,row.2+v.2)) (0,0)
        if z.2∣z.1 then z.1==z.2 && ([2,10,15,5005] : List ℕ).contains (13082761331670030/m) else true
      else true)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem checked_47 :
    (List.range 353).all (fun m : ℕ =>
      if m∣614889782588491410 ∧ ¬47∣m then
        let z := ([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230),(37,200560490130),(41,7420738134810),(43,304250263527210),(47,13082761331670030)] : List (ℕ×ℕ)).foldr
          (fun row (v : ℕ×ℕ) => if row.1∣m then v else ((614889782588491410/m)/row.1+v.1,row.2+v.2)) (0,0)
        if z.2∣z.1 then z.1==z.2 && ([2,10,15,5005] : List ℕ).contains (614889782588491410/m) else true
      else true)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem checked_53 :
    (List.range 425).all (fun m : ℕ =>
      if m∣32589158477190044730 ∧ ¬53∣m then
        let z := ([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230),(37,200560490130),(41,7420738134810),(43,304250263527210),(47,13082761331670030),(53,614889782588491410)] : List (ℕ×ℕ)).foldr
          (fun row (v : ℕ×ℕ) => if row.1∣m then v else ((32589158477190044730/m)/row.1+v.1,row.2+v.2)) (0,0)
        if z.2∣z.1 then z.1==z.2 && ([2,10,15,5005] : List ℕ).contains (32589158477190044730/m) else true
      else true)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem checked_59 :
    (List.range 502).all (fun m : ℕ =>
      if m∣1922760350154212639070 ∧ ¬59∣m then
        let z := ([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230),(37,200560490130),(41,7420738134810),(43,304250263527210),(47,13082761331670030),(53,614889782588491410),(59,32589158477190044730)] : List (ℕ×ℕ)).foldr
          (fun row (v : ℕ×ℕ) => if row.1∣m then v else ((1922760350154212639070/m)/row.1+v.1,row.2+v.2)) (0,0)
        if z.2∣z.1 then z.1==z.2 && ([2,10,15,5005] : List ℕ).contains (1922760350154212639070/m) else true
      else true)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem checked_61 :
    (List.range 550).all (fun m : ℕ =>
      if m∣117288381359406970983270 ∧ ¬61∣m then
        let z := ([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230),(37,200560490130),(41,7420738134810),(43,304250263527210),(47,13082761331670030),(53,614889782588491410),(59,32589158477190044730),(61,1922760350154212639070)] : List (ℕ×ℕ)).foldr
          (fun row (v : ℕ×ℕ) => if row.1∣m then v else ((117288381359406970983270/m)/row.1+v.1,row.2+v.2)) (0,0)
        if z.2∣z.1 then z.1==z.2 && ([2,10,15,5005] : List ℕ).contains (117288381359406970983270/m) else true
      else true)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem checked_67 :
    (List.range 637).all (fun m : ℕ =>
      if m∣7858321551080267055879090 ∧ ¬67∣m then
        let z := ([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230),(37,200560490130),(41,7420738134810),(43,304250263527210),(47,13082761331670030),(53,614889782588491410),(59,32589158477190044730),(61,1922760350154212639070),(67,117288381359406970983270)] : List (ℕ×ℕ)).foldr
          (fun row (v : ℕ×ℕ) => if row.1∣m then v else ((7858321551080267055879090/m)/row.1+v.1,row.2+v.2)) (0,0)
        if z.2∣z.1 then z.1==z.2 && ([2,10,15,5005] : List ℕ).contains (7858321551080267055879090/m) else true
      else true)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem checked_71 :
    (List.range 711).all (fun m : ℕ =>
      if m∣557940830126698960967415390 ∧ ¬71∣m then
        let z := ([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230),(37,200560490130),(41,7420738134810),(43,304250263527210),(47,13082761331670030),(53,614889782588491410),(59,32589158477190044730),(61,1922760350154212639070),(67,117288381359406970983270),(71,7858321551080267055879090)] : List (ℕ×ℕ)).foldr
          (fun row (v : ℕ×ℕ) => if row.1∣m then v else ((557940830126698960967415390/m)/row.1+v.1,row.2+v.2)) (0,0)
        if z.2∣z.1 then z.1==z.2 && ([2,10,15,5005] : List ℕ).contains (557940830126698960967415390/m) else true
      else true)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem checked_73 :
    (List.range 767).all (fun m : ℕ =>
      if m∣40729680599249024150621323470 ∧ ¬73∣m then
        let z := ([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230),(37,200560490130),(41,7420738134810),(43,304250263527210),(47,13082761331670030),(53,614889782588491410),(59,32589158477190044730),(61,1922760350154212639070),(67,117288381359406970983270),(71,7858321551080267055879090),(73,557940830126698960967415390)] : List (ℕ×ℕ)).foldr
          (fun row (v : ℕ×ℕ) => if row.1∣m then v else ((40729680599249024150621323470/m)/row.1+v.1,row.2+v.2)) (0,0)
        if z.2∣z.1 then z.1==z.2 && ([2,10,15,5005] : List ℕ).contains (40729680599249024150621323470/m) else true
      else true)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem checked_79 :
    (List.range 870).all (fun m : ℕ =>
      if m∣3217644767340672907899084554130 ∧ ¬79∣m then
        let z := ([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230),(37,200560490130),(41,7420738134810),(43,304250263527210),(47,13082761331670030),(53,614889782588491410),(59,32589158477190044730),(61,1922760350154212639070),(67,117288381359406970983270),(71,7858321551080267055879090),(73,557940830126698960967415390),(79,40729680599249024150621323470)] : List (ℕ×ℕ)).foldr
          (fun row (v : ℕ×ℕ) => if row.1∣m then v else ((3217644767340672907899084554130/m)/row.1+v.1,row.2+v.2)) (0,0)
        if z.2∣z.1 then z.1==z.2 && ([2,10,15,5005] : List ℕ).contains (3217644767340672907899084554130/m) else true
      else true)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem checked_83 :
    (List.range 955).all (fun m : ℕ =>
      if m∣267064515689275851355624017992790 ∧ ¬83∣m then
        let z := ([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230),(37,200560490130),(41,7420738134810),(43,304250263527210),(47,13082761331670030),(53,614889782588491410),(59,32589158477190044730),(61,1922760350154212639070),(67,117288381359406970983270),(71,7858321551080267055879090),(73,557940830126698960967415390),(79,40729680599249024150621323470),(83,3217644767340672907899084554130)] : List (ℕ×ℕ)).foldr
          (fun row (v : ℕ×ℕ) => if row.1∣m then v else ((267064515689275851355624017992790/m)/row.1+v.1,row.2+v.2)) (0,0)
        if z.2∣z.1 then z.1==z.2 && ([2,10,15,5005] : List ℕ).contains (267064515689275851355624017992790/m) else true
      else true)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem checked_89 :
    (List.range 1069).all (fun m : ℕ =>
      if m∣23768741896345550770650537601358310 ∧ ¬89∣m then
        let z := ([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230),(37,200560490130),(41,7420738134810),(43,304250263527210),(47,13082761331670030),(53,614889782588491410),(59,32589158477190044730),(61,1922760350154212639070),(67,117288381359406970983270),(71,7858321551080267055879090),(73,557940830126698960967415390),(79,40729680599249024150621323470),(83,3217644767340672907899084554130),(89,267064515689275851355624017992790)] : List (ℕ×ℕ)).foldr
          (fun row (v : ℕ×ℕ) => if row.1∣m then v else ((23768741896345550770650537601358310/m)/row.1+v.1,row.2+v.2)) (0,0)
        if z.2∣z.1 then z.1==z.2 && ([2,10,15,5005] : List ℕ).contains (23768741896345550770650537601358310/m) else true
      else true)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem checked_97 :
    (List.range 1213).all (fun m : ℕ =>
      if m∣2305567963945518424753102147331756070 ∧ ¬97∣m then
        let z := ([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230),(37,200560490130),(41,7420738134810),(43,304250263527210),(47,13082761331670030),(53,614889782588491410),(59,32589158477190044730),(61,1922760350154212639070),(67,117288381359406970983270),(71,7858321551080267055879090),(73,557940830126698960967415390),(79,40729680599249024150621323470),(83,3217644767340672907899084554130),(89,267064515689275851355624017992790),(97,23768741896345550770650537601358310)] : List (ℕ×ℕ)).foldr
          (fun row (v : ℕ×ℕ) => if row.1∣m then v else ((2305567963945518424753102147331756070/m)/row.1+v.1,row.2+v.2)) (0,0)
        if z.2∣z.1 then z.1==z.2 && ([2,10,15,5005] : List ℕ).contains (2305567963945518424753102147331756070/m) else true
      else true)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem checked_101 :
    (List.range 1314).all (fun m : ℕ =>
      if m∣232862364358497360900063316880507363070 ∧ ¬101∣m then
        let z := ([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230),(37,200560490130),(41,7420738134810),(43,304250263527210),(47,13082761331670030),(53,614889782588491410),(59,32589158477190044730),(61,1922760350154212639070),(67,117288381359406970983270),(71,7858321551080267055879090),(73,557940830126698960967415390),(79,40729680599249024150621323470),(83,3217644767340672907899084554130),(89,267064515689275851355624017992790),(97,23768741896345550770650537601358310),(101,2305567963945518424753102147331756070)] : List (ℕ×ℕ)).foldr
          (fun row (v : ℕ×ℕ) => if row.1∣m then v else ((232862364358497360900063316880507363070/m)/row.1+v.1,row.2+v.2)) (0,0)
        if z.2∣z.1 then z.1==z.2 && ([2,10,15,5005] : List ℕ).contains (232862364358497360900063316880507363070/m) else true
      else true)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem checked_103 :
    (List.range 1391).all (fun m : ℕ =>
      if m∣23984823528925228172706521638692258396210 ∧ ¬103∣m then
        let z := ([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230),(37,200560490130),(41,7420738134810),(43,304250263527210),(47,13082761331670030),(53,614889782588491410),(59,32589158477190044730),(61,1922760350154212639070),(67,117288381359406970983270),(71,7858321551080267055879090),(73,557940830126698960967415390),(79,40729680599249024150621323470),(83,3217644767340672907899084554130),(89,267064515689275851355624017992790),(97,23768741896345550770650537601358310),(101,2305567963945518424753102147331756070),(103,232862364358497360900063316880507363070)] : List (ℕ×ℕ)).foldr
          (fun row (v : ℕ×ℕ) => if row.1∣m then v else ((23984823528925228172706521638692258396210/m)/row.1+v.1,row.2+v.2)) (0,0)
        if z.2∣z.1 then z.1==z.2 && ([2,10,15,5005] : List ℕ).contains (23984823528925228172706521638692258396210/m) else true
      else true)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem checked_107 :
    (List.range 1499).all (fun m : ℕ =>
      if m∣2566376117594999414479597815340071648394470 ∧ ¬107∣m then
        let z := ([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230),(37,200560490130),(41,7420738134810),(43,304250263527210),(47,13082761331670030),(53,614889782588491410),(59,32589158477190044730),(61,1922760350154212639070),(67,117288381359406970983270),(71,7858321551080267055879090),(73,557940830126698960967415390),(79,40729680599249024150621323470),(83,3217644767340672907899084554130),(89,267064515689275851355624017992790),(97,23768741896345550770650537601358310),(101,2305567963945518424753102147331756070),(103,232862364358497360900063316880507363070),(107,23984823528925228172706521638692258396210)] : List (ℕ×ℕ)).foldr
          (fun row (v : ℕ×ℕ) => if row.1∣m then v else ((2566376117594999414479597815340071648394470/m)/row.1+v.1,row.2+v.2)) (0,0)
        if z.2∣z.1 then z.1==z.2 && ([2,10,15,5005] : List ℕ).contains (2566376117594999414479597815340071648394470/m) else true
      else true)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem checked_109 :
    (List.range 1581).all (fun m : ℕ =>
      if m∣279734996817854936178276161872067809674997230 ∧ ¬109∣m then
        let z := ([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230),(37,200560490130),(41,7420738134810),(43,304250263527210),(47,13082761331670030),(53,614889782588491410),(59,32589158477190044730),(61,1922760350154212639070),(67,117288381359406970983270),(71,7858321551080267055879090),(73,557940830126698960967415390),(79,40729680599249024150621323470),(83,3217644767340672907899084554130),(89,267064515689275851355624017992790),(97,23768741896345550770650537601358310),(101,2305567963945518424753102147331756070),(103,232862364358497360900063316880507363070),(107,23984823528925228172706521638692258396210),(109,2566376117594999414479597815340071648394470)] : List (ℕ×ℕ)).foldr
          (fun row (v : ℕ×ℕ) => if row.1∣m then v else ((279734996817854936178276161872067809674997230/m)/row.1+v.1,row.2+v.2)) (0,0)
        if z.2∣z.1 then z.1==z.2 && ([2,10,15,5005] : List ℕ).contains (279734996817854936178276161872067809674997230/m) else true
      else true)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem checked_113 :
    (List.range 1696).all (fun m : ℕ =>
      if m∣31610054640417607788145206291543662493274686990 ∧ ¬113∣m then
        let z := ([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230),(37,200560490130),(41,7420738134810),(43,304250263527210),(47,13082761331670030),(53,614889782588491410),(59,32589158477190044730),(61,1922760350154212639070),(67,117288381359406970983270),(71,7858321551080267055879090),(73,557940830126698960967415390),(79,40729680599249024150621323470),(83,3217644767340672907899084554130),(89,267064515689275851355624017992790),(97,23768741896345550770650537601358310),(101,2305567963945518424753102147331756070),(103,232862364358497360900063316880507363070),(107,23984823528925228172706521638692258396210),(109,2566376117594999414479597815340071648394470),(113,279734996817854936178276161872067809674997230)] : List (ℕ×ℕ)).foldr
          (fun row (v : ℕ×ℕ) => if row.1∣m then v else ((31610054640417607788145206291543662493274686990/m)/row.1+v.1,row.2+v.2)) (0,0)
        if z.2∣z.1 then z.1==z.2 && ([2,10,15,5005] : List ℕ).contains (31610054640417607788145206291543662493274686990/m) else true
      else true)=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem checked_127 :
    (List.range 1969).all (fun m : ℕ =>
      if m∣4014476939333036189094441199026045136645885247730 ∧ ¬127∣m then
        let z := ([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230),(37,200560490130),(41,7420738134810),(43,304250263527210),(47,13082761331670030),(53,614889782588491410),(59,32589158477190044730),(61,1922760350154212639070),(67,117288381359406970983270),(71,7858321551080267055879090),(73,557940830126698960967415390),(79,40729680599249024150621323470),(83,3217644767340672907899084554130),(89,267064515689275851355624017992790),(97,23768741896345550770650537601358310),(101,2305567963945518424753102147331756070),(103,232862364358497360900063316880507363070),(107,23984823528925228172706521638692258396210),(109,2566376117594999414479597815340071648394470),(113,279734996817854936178276161872067809674997230),(127,31610054640417607788145206291543662493274686990)] : List (ℕ×ℕ)).foldr
          (fun row (v : ℕ×ℕ) => if row.1∣m then v else ((4014476939333036189094441199026045136645885247730/m)/row.1+v.1,row.2+v.2)) (0,0)
        if z.2∣z.1 then z.1==z.2 && ([2,10,15,5005] : List ℕ).contains (4014476939333036189094441199026045136645885247730/m) else true
      else true)=true := by decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem bounded_classification {n p e : ℕ} (hsq : Squarefree n) (hp : p∈n.primeFactors)
    (top : ∀q∈n.primeFactors,q≤p) (he : 0<e) (eqn : ader n=e*plog n) (cut : p≤127) :
    e=1 ∧ n∈([2,10,15,5005] : List ℕ) := by
  let selected (p m : ℕ) : Finset ℕ := (Nat.primesLE p).filter (fun q => ¬q∣m)
  let numerator (p m : ℕ) : ℕ := ∑ q∈selected p m,(primorial p/m)/q
  let denominator (p m : ℕ) : ℕ := ∑ q∈selected p m,primorial (q-1)

  have factors_complement {n p m : ℕ} (hn : 0<n) (hm : primorial p=n*m) :
      n.primeFactors=selected p m := by
    have hsq : Squarefree (n*m) := hm ▸ squarefree_primorial p
    ext q
    simp only [selected,mem_filter,Nat.mem_primesLE,Nat.mem_primeFactors]
    constructor
    · rintro ⟨prime,dvd,_⟩
      have dP : q∣primorial p := hm ▸ dvd_mul_of_dvd_left dvd m
      exact ⟨⟨prime.dvd_primorial_iff.mp dP,prime⟩,fun qd => prime.not_isUnit (hsq q (Nat.mul_dvd_mul dvd qd))⟩
    · rintro ⟨⟨le,prime⟩,no⟩
      have dP := prime.dvd_primorial_iff.mpr le
      rw [hm] at dP
      exact ⟨prime,(prime.dvd_mul.mp dP).resolve_right no,hn.ne'⟩

  have equations {n p m : ℕ} (hsq : Squarefree n) (hm : primorial p=n*m) :
      ader n=numerator p m ∧ plog n=denominator p m := by
    have mp : 0< m := by
      by_contra! zero
      have := primorial_pos p
      simp [show m=0 by omega] at hm
      omega
    rw [derivative_sf hsq,log_sf hsq,factors_complement (Nat.pos_of_ne_zero hsq.ne_zero) hm]
    exact ⟨by simp [numerator,hm,Nat.mul_div_cancel _ mp],rfl⟩

  let test (p m : ℕ) : Bool :=
    if m∣primorial p ∧ ¬p∣m ∧ denominator p m ∣ numerator p m then
      numerator p m==denominator p m && ([2,10,15,5005] : List ℕ).contains (primorial p/m)
    else true

  let block (p : ℕ) : Bool :=
    (List.range ((Nat.primesLE p).card*p/2+1)).all (fun m => test p m)

  have block_sound {n p e : ℕ} (hsq : Squarefree n) (hp : p∈n.primeFactors)
      (top : ∀q∈n.primeFactors,q≤p) (he : 0<e) (eqn : ader n=e*plog n) (checked : block p=true) :
      e=1 ∧ n∈([2,10,15,5005] : List ℕ) := by
    obtain ⟨m,hm⟩ := sf_at_top hsq top
    have mp : 0< m := by
      by_contra! zero
      have := primorial_pos p
      simp [show m=0 by omega] at hm
      omega
    have F := factors_complement (Nat.pos_of_ne_zero hsq.ne_zero) hm
    have inc : n.primeFactors ⊆ Nat.primesLE p := by rw [F];exact filter_subset _ _
    have lim := complement_bound hsq hp eqn hm
    have l := Nat.mul_le_mul_right p (card_le_card inc)
    have lc : 2*m≤2*e*m := by nlinarith [Nat.mul_le_mul_right (2*m) (show 1≤e by omega)]
    have cap : m <(Nat.primesLE p).card*p/2+1 := by omega
    have one := List.all_eq_true.mp checked m (List.mem_range.mpr cap)
    obtain ⟨num,den⟩ := equations hsq hm
    have hdiv : denominator p m∣numerator p m := ⟨e,by rw [←den,←num,eqn,mul_comm]⟩
    have notdiv : ¬p∣m := (mem_filter.mp (F ▸ hp : p∈selected p m)).2
    have md : m∣primorial p := hm ▸ dvd_mul_left _ _
    simp [test,notdiv,hdiv,hm,Nat.mul_div_cancel _ mp] at one
    have logp := plog_top hsq hp
    have pos := primorial_pos (p-1)
    refine ⟨?_,?_⟩
    · have same := one.1
      rw [←num,←den,eqn] at same
      nlinarith
    · simpa using one.2

  let primeList (p : ℕ) : List ℕ := (List.range (p+1)).filter Nat.Prime
  let weightTable (p : ℕ) : List (ℕ×ℕ) := (primeList p).map (fun q => (q,primorial (q-1)))

  have primeList_set (p : ℕ) : (primeList p).toFinset=Nat.primesLE p := by
    ext q
    simp [primeList,Nat.mem_primesLE]

  have list_sum (l : List ℕ) (f : ℕ → ℕ) (hl : l.Nodup) :
      (∑ q∈l.toFinset,f q)=(l.map f).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have h := List.nodup_cons.mp hl
      simp [h.1,ih h.2]

  let reducedPair (tbl : List (ℕ×ℕ)) (P m : ℕ) : ℕ×ℕ :=
    let n := P/m
    tbl.foldr (fun row z => if row.1∣m then z else (n/row.1+z.1,row.2+z.2)) (0,0)

  have reducedPair_formula (p m : ℕ) :
      reducedPair (weightTable p) (primorial p) m=(numerator p m,denominator p m) := by
    let l := primeList p
    have hl : l.Nodup := List.Nodup.filter _ List.nodup_range
    have eq : (l.map (fun q => (q,primorial (q-1)))).foldr
        (fun row (z:ℕ×ℕ) => if row.1∣m then z else ((primorial p/m)/row.1+z.1,row.2+z.2)) (0,0) =
        ((l.map (fun q => if q∣m then 0 else (primorial p/m)/q)).sum,
         (l.map (fun q => if q∣m then 0 else primorial (q-1))).sum) := by
      generalize l=rows
      induction rows with
      | nil => simp
      | cons a l ih => by_cases h : a∣m <;> simp [h,ih]
    change _ = (∑ q∈(primesLE p).filter (fun q => ¬q∣m),(primorial p/m)/q,
      ∑ q∈(primesLE p).filter (fun q => ¬q∣m),primorial (q-1))
    rw [←primeList_set p,sum_filter,sum_filter,list_sum _ _ hl,list_sum _ _ hl]
    simpa only [reducedPair,weightTable,l,ite_not] using eq

  let tableTest (p P : ℕ) (tbl : List (ℕ×ℕ)) (m : ℕ) : Bool :=
    if m∣P ∧ ¬p∣m then
      let z := reducedPair tbl P m
      if z.2∣z.1 then z.1==z.2 && ([2,10,15,5005] : List ℕ).contains (P/m) else true
    else true

  let tableBlock (p P bound : ℕ) (tbl : List (ℕ×ℕ)) : Bool :=
    (List.range (bound+1)).all (tableTest p P tbl)

  have table_agrees (p : ℕ) :
      block p=tableBlock p (primorial p) ((primesLE p).card*p/2) (weightTable p) := by
    dsimp only [block,tableBlock]
    congr 1
    funext m
    dsimp only [tableTest,test]
    rw [reducedPair_formula]
    split_ifs <;> simp_all
  have in_list : p∈([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127] : List ℕ) := by
    have all : (List.range 128).all (fun q => !decide q.Prime || ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127] : List ℕ).contains q)=true := by decide
    have entry := List.all_eq_true.mp all p (List.mem_range.mpr (by omega))
    simpa only [decide_eq_true (Nat.prime_of_mem_primeFactors hp),Bool.not_true,Bool.false_or,List.contains_iff_mem] using entry
  apply block_sound hsq hp top he eqn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at in_list
  rcases in_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [table_agrees,show primorial 2=2 by decide,
        show (primesLE 2).card*2/2=1 by decide,
        show weightTable 2=([(2,1)] : List (ℕ×ℕ)) by dsimp only [weightTable,primeList]; decide]
    exact checked_2
  · rw [table_agrees,show primorial 3=6 by decide,
        show (primesLE 3).card*3/2=3 by decide,
        show weightTable 3=([(2,1),(3,2)] : List (ℕ×ℕ)) by dsimp only [weightTable,primeList]; decide]
    exact checked_3
  · rw [table_agrees,show primorial 5=30 by decide,
        show (primesLE 5).card*5/2=7 by decide,
        show weightTable 5=([(2,1),(3,2),(5,6)] : List (ℕ×ℕ)) by dsimp only [weightTable,primeList]; decide]
    exact checked_5
  · rw [table_agrees,show primorial 7=210 by decide,
        show (primesLE 7).card*7/2=14 by decide,
        show weightTable 7=([(2,1),(3,2),(5,6),(7,30)] : List (ℕ×ℕ)) by dsimp only [weightTable,primeList]; decide]
    exact checked_7
  · rw [table_agrees,show primorial 11=2310 by decide,
        show (primesLE 11).card*11/2=27 by decide,
        show weightTable 11=([(2,1),(3,2),(5,6),(7,30),(11,210)] : List (ℕ×ℕ)) by dsimp only [weightTable,primeList]; decide]
    exact checked_11
  · rw [table_agrees,show primorial 13=30030 by decide,
        show (primesLE 13).card*13/2=39 by decide,
        show weightTable 13=([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310)] : List (ℕ×ℕ)) by dsimp only [weightTable,primeList]; decide]
    exact checked_13
  · rw [table_agrees,show primorial 17=510510 by decide,
        show (primesLE 17).card*17/2=59 by decide,
        show weightTable 17=([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030)] : List (ℕ×ℕ)) by dsimp only [weightTable,primeList]; decide]
    exact checked_17
  · rw [table_agrees,show primorial 19=9699690 by decide,
        show (primesLE 19).card*19/2=76 by decide,
        show weightTable 19=([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510)] : List (ℕ×ℕ)) by dsimp only [weightTable,primeList]; decide]
    exact checked_19
  · rw [table_agrees,show primorial 23=223092870 by decide,
        show (primesLE 23).card*23/2=103 by decide,
        show weightTable 23=([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690)] : List (ℕ×ℕ)) by dsimp only [weightTable,primeList]; decide]
    exact checked_23
  · rw [table_agrees,show primorial 29=6469693230 by decide,
        show (primesLE 29).card*29/2=145 by decide,
        show weightTable 29=([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870)] : List (ℕ×ℕ)) by dsimp only [weightTable,primeList]; decide]
    exact checked_29
  · rw [table_agrees,show primorial 31=200560490130 by decide,
        show (primesLE 31).card*31/2=170 by decide,
        show weightTable 31=([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230)] : List (ℕ×ℕ)) by dsimp only [weightTable,primeList]; decide]
    exact checked_31
  · rw [table_agrees,show primorial 37=7420738134810 by decide,
        show (primesLE 37).card*37/2=222 by decide,
        show weightTable 37=([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230),(37,200560490130)] : List (ℕ×ℕ)) by dsimp only [weightTable,primeList]; decide]
    exact checked_37
  · rw [table_agrees,show primorial 41=304250263527210 by decide,
        show (primesLE 41).card*41/2=266 by decide,
        show weightTable 41=([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230),(37,200560490130),(41,7420738134810)] : List (ℕ×ℕ)) by dsimp only [weightTable,primeList]; decide]
    exact checked_41
  · rw [table_agrees,show primorial 43=13082761331670030 by decide,
        show (primesLE 43).card*43/2=301 by decide,
        show weightTable 43=([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230),(37,200560490130),(41,7420738134810),(43,304250263527210)] : List (ℕ×ℕ)) by dsimp only [weightTable,primeList]; decide]
    exact checked_43
  · rw [table_agrees,show primorial 47=614889782588491410 by decide,
        show (primesLE 47).card*47/2=352 by decide,
        show weightTable 47=([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230),(37,200560490130),(41,7420738134810),(43,304250263527210),(47,13082761331670030)] : List (ℕ×ℕ)) by dsimp only [weightTable,primeList]; decide]
    exact checked_47
  · rw [table_agrees,show primorial 53=32589158477190044730 by decide,
        show (primesLE 53).card*53/2=424 by decide,
        show weightTable 53=([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230),(37,200560490130),(41,7420738134810),(43,304250263527210),(47,13082761331670030),(53,614889782588491410)] : List (ℕ×ℕ)) by dsimp only [weightTable,primeList]; decide]
    exact checked_53
  · rw [table_agrees,show primorial 59=1922760350154212639070 by decide,
        show (primesLE 59).card*59/2=501 by decide,
        show weightTable 59=([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230),(37,200560490130),(41,7420738134810),(43,304250263527210),(47,13082761331670030),(53,614889782588491410),(59,32589158477190044730)] : List (ℕ×ℕ)) by dsimp only [weightTable,primeList]; decide]
    exact checked_59
  · rw [table_agrees,show primorial 61=117288381359406970983270 by decide,
        show (primesLE 61).card*61/2=549 by decide,
        show weightTable 61=([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230),(37,200560490130),(41,7420738134810),(43,304250263527210),(47,13082761331670030),(53,614889782588491410),(59,32589158477190044730),(61,1922760350154212639070)] : List (ℕ×ℕ)) by dsimp only [weightTable,primeList]; decide]
    exact checked_61
  · rw [table_agrees,show primorial 67=7858321551080267055879090 by decide,
        show (primesLE 67).card*67/2=636 by decide,
        show weightTable 67=([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230),(37,200560490130),(41,7420738134810),(43,304250263527210),(47,13082761331670030),(53,614889782588491410),(59,32589158477190044730),(61,1922760350154212639070),(67,117288381359406970983270)] : List (ℕ×ℕ)) by dsimp only [weightTable,primeList]; decide]
    exact checked_67
  · rw [table_agrees,show primorial 71=557940830126698960967415390 by decide,
        show (primesLE 71).card*71/2=710 by decide,
        show weightTable 71=([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230),(37,200560490130),(41,7420738134810),(43,304250263527210),(47,13082761331670030),(53,614889782588491410),(59,32589158477190044730),(61,1922760350154212639070),(67,117288381359406970983270),(71,7858321551080267055879090)] : List (ℕ×ℕ)) by dsimp only [weightTable,primeList]; decide]
    exact checked_71
  · rw [table_agrees,show primorial 73=40729680599249024150621323470 by decide,
        show (primesLE 73).card*73/2=766 by decide,
        show weightTable 73=([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230),(37,200560490130),(41,7420738134810),(43,304250263527210),(47,13082761331670030),(53,614889782588491410),(59,32589158477190044730),(61,1922760350154212639070),(67,117288381359406970983270),(71,7858321551080267055879090),(73,557940830126698960967415390)] : List (ℕ×ℕ)) by dsimp only [weightTable,primeList]; decide]
    exact checked_73
  · rw [table_agrees,show primorial 79=3217644767340672907899084554130 by decide,
        show (primesLE 79).card*79/2=869 by decide,
        show weightTable 79=([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230),(37,200560490130),(41,7420738134810),(43,304250263527210),(47,13082761331670030),(53,614889782588491410),(59,32589158477190044730),(61,1922760350154212639070),(67,117288381359406970983270),(71,7858321551080267055879090),(73,557940830126698960967415390),(79,40729680599249024150621323470)] : List (ℕ×ℕ)) by dsimp only [weightTable,primeList]; decide]
    exact checked_79
  · rw [table_agrees,show primorial 83=267064515689275851355624017992790 by decide,
        show (primesLE 83).card*83/2=954 by decide,
        show weightTable 83=([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230),(37,200560490130),(41,7420738134810),(43,304250263527210),(47,13082761331670030),(53,614889782588491410),(59,32589158477190044730),(61,1922760350154212639070),(67,117288381359406970983270),(71,7858321551080267055879090),(73,557940830126698960967415390),(79,40729680599249024150621323470),(83,3217644767340672907899084554130)] : List (ℕ×ℕ)) by dsimp only [weightTable,primeList]; decide]
    exact checked_83
  · rw [table_agrees,show primorial 89=23768741896345550770650537601358310 by decide,
        show (primesLE 89).card*89/2=1068 by decide,
        show weightTable 89=([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230),(37,200560490130),(41,7420738134810),(43,304250263527210),(47,13082761331670030),(53,614889782588491410),(59,32589158477190044730),(61,1922760350154212639070),(67,117288381359406970983270),(71,7858321551080267055879090),(73,557940830126698960967415390),(79,40729680599249024150621323470),(83,3217644767340672907899084554130),(89,267064515689275851355624017992790)] : List (ℕ×ℕ)) by dsimp only [weightTable,primeList]; decide]
    exact checked_89
  · rw [table_agrees,show primorial 97=2305567963945518424753102147331756070 by decide,
        show (primesLE 97).card*97/2=1212 by decide,
        show weightTable 97=([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230),(37,200560490130),(41,7420738134810),(43,304250263527210),(47,13082761331670030),(53,614889782588491410),(59,32589158477190044730),(61,1922760350154212639070),(67,117288381359406970983270),(71,7858321551080267055879090),(73,557940830126698960967415390),(79,40729680599249024150621323470),(83,3217644767340672907899084554130),(89,267064515689275851355624017992790),(97,23768741896345550770650537601358310)] : List (ℕ×ℕ)) by dsimp only [weightTable,primeList]; decide]
    exact checked_97
  · rw [table_agrees,show primorial 101=232862364358497360900063316880507363070 by decide,
        show (primesLE 101).card*101/2=1313 by decide,
        show weightTable 101=([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230),(37,200560490130),(41,7420738134810),(43,304250263527210),(47,13082761331670030),(53,614889782588491410),(59,32589158477190044730),(61,1922760350154212639070),(67,117288381359406970983270),(71,7858321551080267055879090),(73,557940830126698960967415390),(79,40729680599249024150621323470),(83,3217644767340672907899084554130),(89,267064515689275851355624017992790),(97,23768741896345550770650537601358310),(101,2305567963945518424753102147331756070)] : List (ℕ×ℕ)) by dsimp only [weightTable,primeList]; decide]
    exact checked_101
  · rw [table_agrees,show primorial 103=23984823528925228172706521638692258396210 by decide,
        show (primesLE 103).card*103/2=1390 by decide,
        show weightTable 103=([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230),(37,200560490130),(41,7420738134810),(43,304250263527210),(47,13082761331670030),(53,614889782588491410),(59,32589158477190044730),(61,1922760350154212639070),(67,117288381359406970983270),(71,7858321551080267055879090),(73,557940830126698960967415390),(79,40729680599249024150621323470),(83,3217644767340672907899084554130),(89,267064515689275851355624017992790),(97,23768741896345550770650537601358310),(101,2305567963945518424753102147331756070),(103,232862364358497360900063316880507363070)] : List (ℕ×ℕ)) by dsimp only [weightTable,primeList]; decide]
    exact checked_103
  · rw [table_agrees,show primorial 107=2566376117594999414479597815340071648394470 by decide,
        show (primesLE 107).card*107/2=1498 by decide,
        show weightTable 107=([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230),(37,200560490130),(41,7420738134810),(43,304250263527210),(47,13082761331670030),(53,614889782588491410),(59,32589158477190044730),(61,1922760350154212639070),(67,117288381359406970983270),(71,7858321551080267055879090),(73,557940830126698960967415390),(79,40729680599249024150621323470),(83,3217644767340672907899084554130),(89,267064515689275851355624017992790),(97,23768741896345550770650537601358310),(101,2305567963945518424753102147331756070),(103,232862364358497360900063316880507363070),(107,23984823528925228172706521638692258396210)] : List (ℕ×ℕ)) by dsimp only [weightTable,primeList]; decide]
    exact checked_107
  · rw [table_agrees,show primorial 109=279734996817854936178276161872067809674997230 by decide,
        show (primesLE 109).card*109/2=1580 by decide,
        show weightTable 109=([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230),(37,200560490130),(41,7420738134810),(43,304250263527210),(47,13082761331670030),(53,614889782588491410),(59,32589158477190044730),(61,1922760350154212639070),(67,117288381359406970983270),(71,7858321551080267055879090),(73,557940830126698960967415390),(79,40729680599249024150621323470),(83,3217644767340672907899084554130),(89,267064515689275851355624017992790),(97,23768741896345550770650537601358310),(101,2305567963945518424753102147331756070),(103,232862364358497360900063316880507363070),(107,23984823528925228172706521638692258396210),(109,2566376117594999414479597815340071648394470)] : List (ℕ×ℕ)) by dsimp only [weightTable,primeList]; decide]
    exact checked_109
  · rw [table_agrees,show primorial 113=31610054640417607788145206291543662493274686990 by decide,
        show (primesLE 113).card*113/2=1695 by decide,
        show weightTable 113=([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230),(37,200560490130),(41,7420738134810),(43,304250263527210),(47,13082761331670030),(53,614889782588491410),(59,32589158477190044730),(61,1922760350154212639070),(67,117288381359406970983270),(71,7858321551080267055879090),(73,557940830126698960967415390),(79,40729680599249024150621323470),(83,3217644767340672907899084554130),(89,267064515689275851355624017992790),(97,23768741896345550770650537601358310),(101,2305567963945518424753102147331756070),(103,232862364358497360900063316880507363070),(107,23984823528925228172706521638692258396210),(109,2566376117594999414479597815340071648394470),(113,279734996817854936178276161872067809674997230)] : List (ℕ×ℕ)) by dsimp only [weightTable,primeList]; decide]
    exact checked_113
  · rw [table_agrees,show primorial 127=4014476939333036189094441199026045136645885247730 by decide,
        show (primesLE 127).card*127/2=1968 by decide,
        show weightTable 127=([(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230),(37,200560490130),(41,7420738134810),(43,304250263527210),(47,13082761331670030),(53,614889782588491410),(59,32589158477190044730),(61,1922760350154212639070),(67,117288381359406970983270),(71,7858321551080267055879090),(73,557940830126698960967415390),(79,40729680599249024150621323470),(83,3217644767340672907899084554130),(89,267064515689275851355624017992790),(97,23768741896345550770650537601358310),(101,2305567963945518424753102147331756070),(103,232862364358497360900063316880507363070),(107,23984823528925228172706521638692258396210),(109,2566376117594999414479597815340071648394470),(113,279734996817854936178276161872067809674997230),(127,31610054640417607788145206291543662493274686990)] : List (ℕ×ℕ)) by dsimp only [weightTable,primeList]; decide]
    exact checked_127

theorem support_classification {n e : ℕ} (hn : 2≤n) (hsq : Squarefree n)
    (he : 0<e) (eqn : ader n=e*plog n) (small : n.primeFactors.card≤22) :
    e=1 ∧ n∈([2,10,15,5005] : List ℕ) := by
  obtain ⟨p,hp,top⟩ := actual_top hn
  exact bounded_classification hsq hp top he eqn (force_top_using hsq hp top he eqn small threshold_22)

theorem equality_examples {n : ℕ} (h : n∈([2,10,15,5005] : List ℕ)) :
    Squarefree n ∧ ader n=plog n := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

end ParallelPrimorial

namespace OMA.R_oeis_a373490_R1
open OMA.S_oeis_a373490 ParallelPrimorial Nat Finset

/-- All prime factors of the multiplier divide the omitted product. -/
def H1 : Prop := ∀ p m e : ℕ, p.Prime → 127<p → m∣primorial p → ¬p∣m →
    22<(primorial p/m).primeFactors.card → 1<e → (∀q∈e.primeFactors,q∣m) →
    (e:ℚ)*m ≤ p*∑t∈(primorial p/m).primeFactors,(t:ℚ)⁻¹ →
    m^2*e*(plog (primorial p)-plog m)+primorial p*ader m≠m*ader (primorial p)

/-- A prime above the largest selected prime divides the multiplier. Its cofactor is small. -/
def H2 : Prop := ∀ p m q a : ℕ, p.Prime → 127<p → m∣primorial p → ¬p∣m →
    22<(primorial p/m).primeFactors.card → q.Prime → p<q → 0<a →
    2*m*a<(primorial p/m).primeFactors.card → (∀t∈a.primeFactors,t∣m) →
    ((q*a):ℚ)*m ≤ p*∑t∈(primorial p/m).primeFactors,(t:ℚ)⁻¹ →
    m^2*(q*a)*(plog (primorial p)-plog m)+primorial p*ader m≠m*ader (primorial p)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a373490.main := by
  intro h1 h2 n hn hsq e he eqn
  obtain ⟨p,hp,top⟩ := actual_top hn
  have pp := Nat.prime_of_mem_primeFactors hp
  obtain ⟨m,hm⟩ := sf_at_top hsq top
  have mp : 0< m := by
    have := primorial_pos p
    rw [hm] at this
    exact pos_of_mul_pos_right this (Nat.zero_le _)
  have restore : primorial p/m=n := by simp [hm,Nat.mul_div_cancel _ mp]
  have md : m∣primorial p := hm ▸ dvd_mul_left _ _
  have pm : ¬p∣m := fun h => pp.not_isUnit ((hm ▸ squarefree_primorial p : Squarefree (n*m)) p
    (Nat.mul_dvd_mul (Nat.dvd_of_mem_primeFactors hp) h))
  have large : 127<p := by
    by_contra! small
    have := (bounded_classification hsq hp top (by omega) eqn small).1
    omega
  have many : 22<(primorial p/m).primeFactors.card := by
    rw [restore]
    by_contra! small
    have := (support_classification hn hsq (by omega) eqn small).1
    omega
  have harmonic := harmonic_bound hsq hp eqn hm
  have identity := (cofactor_identity hm).mp eqn
  rcases smooth_or_large hsq hp top he eqn hm with smooth | ⟨q,a,hq,qp,ap,ea,ac,small⟩
  · exact h1 p m e pp large md pm many he smooth (by simpa only [restore] using harmonic) identity
  · subst e
    exact h2 p m q a pp large md pm many hq qp ap (by simpa only [restore] using ac) small
      (by simpa only [restore,Nat.cast_mul] using harmonic) identity

end OMA.R_oeis_a373490_R1
