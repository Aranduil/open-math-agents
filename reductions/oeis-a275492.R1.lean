import OMAStatements.S_oeis_a275492
import Mathlib

-- Reduction oeis-a275492.R1 of A275492: Number of primitive weird numbers (A002975) between 10^n and 10^(n+1).
-- Credit: @Zihanbubu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Primitive weird numbers from two separated prime windows

Compare G. Melfi, On the conditional infiniteness of primitive
weird numbers, J. Number Theory 147 (2015), 508-514, and
D. Iannucci, arXiv:1504.02761, for the family 2^k p q.

Here p is just above 3M/2 and q just below 3M, M=2^(k+1)-1.
Put s=2p-3M and u=3M-q. Opposite nonzero residues modulo 3
give u=2s+3L. With n=2^k p q, the excess E of its divisor
sum over 2n satisfies 3(E-M-Lp)=s(s+u). Our windows ensure

                    Lp + M < E < (L+1)q/2.

A sum using K units (weight one per p and two per q) lies
in [Kq/2,Kp+M]. This also works for divisors containing both
primes by assigning them to p. For primitivity we show that
any abundant divisor would force its complementary factor to
divide all three pairwise products of the coprime factors.

The two short-interval estimates are assumptions. They concern
separate windows and need only overlap by counting scales.
-/
open OMA.S_oeis_a275492

private def ds (n : ℕ) := ∑ d ∈ n.divisors, d

private lemma dsProd {m n : ℕ} (e : m.Coprime n) : ds (m*n) = ds m * ds n :=
  e.sum_divisors_mul

private lemma dsTwo (k : ℕ) : ds (2^k) + 1 = 2*2^k := by
  unfold ds
  rw [Nat.sum_divisors_prime_pow Nat.prime_two]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private lemma dsPrime {p : ℕ} (hp : p.Prime) : ds p = p+1 := by
  have h : ds (p^1) = ∑ j ∈ Finset.range (1+1), p^j := Nat.sum_divisors_prime_pow hp
  simpa [Finset.sum_range_succ, Nat.add_comm] using h

private lemma reserve {n m d x : ℕ} (pn : 0 < n) (eq : d*m=n)
    (ab : IsAbundant d) (hx : x ∣ n) (bound : ds n < 2*n+x) : m ∣ x := by
  have pm : 0 < m := Nat.pos_of_ne_zero fun e => by simp [e] at eq; omega
  have dd : 2*d < ds d := Nat.abundant_iff_sum_divisors.mp ab
  let S := d.divisors.image fun y => y*m
  have sub : S ⊆ n.divisors := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    exact Nat.mem_divisors.mpr ⟨eq ▸ Nat.mul_dvd_mul (Nat.mem_divisors.mp hz).1 (dvd_refl m),
      pn.ne'⟩
  have sum : (∑ z ∈ S, z) = ds d*m := by
    unfold S ds
    rw [Finset.sum_image, Finset.sum_mul]
    exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right pm h
  by_contra nd
  have miss : x ∉ S := by
    intro h
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp h
    exact nd (dvd_mul_left m z)
  have inc : insert x S ⊆ n.divisors :=
    Finset.insert_subset (Nat.mem_divisors.mpr ⟨hx,pn.ne'⟩) sub
  have hs : (∑ z ∈ insert x S, z) ≤ ds n := Finset.sum_le_sum_of_subset inc
  rw [Finset.sum_insert miss, sum] at hs
  have h := Nat.mul_lt_mul_of_pos_right dd pm
  rw [mul_assoc,eq] at h
  omega

private lemma onlyTop {a p q : ℕ} (pa : 0 < a) (hp : a < p) (hq : p < q)
    (cp : p.Coprime q) (ca : a.Coprime (p*q))
    (low : ds (a*p*q) < 2*(a*p*q)+a*p) :
    ∀ d ∈ (a*p*q).properDivisors, ¬ IsWeird d := by
  intro d hd h
  obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp hd
  obtain ⟨m,eq⟩ := dvd
  have get := @reserve (a*p*q) m d
  have pd : 0 < p := by omega
  have qd : 0 < q := by omega
  have hn : 0 < a*p*q := by positivity
  have v : m ∣ a*p := get hn eq.symm h.1 (dvd_mul_right _ _) low
  have w : m ∣ a*q := get hn eq.symm h.1 (by rw [mul_right_comm]; exact dvd_mul_right _ _)
    (by have := Nat.mul_le_mul_left a hq.le; omega)
  have z : m ∣ p*q := get hn eq.symm h.1 (by rw [mul_assoc]; exact dvd_mul_left _ _)
    (by have := Nat.mul_le_mul_right p (hp.trans hq).le; rw [mul_comm p q]; omega)
  have t := Nat.dvd_gcd v w
  rw [Nat.gcd_mul_left, cp.gcd_eq_one, mul_one] at t
  have one := Nat.dvd_gcd t z
  rw [ca.gcd_eq_one, Nat.dvd_one] at one
  rw [one,mul_one] at eq
  omega


private lemma pack {a p q : ℕ} (P : p.Prime) (Q : q.Prime) (q2 : q ≤ 2*p)
    (S : Finset ℕ) (sub : S ⊆ (a*p*q).properDivisors) :
    ∃ K : ℕ, K*q ≤ 2*(∑ d ∈ S, d) ∧ (∑ d ∈ S, d) ≤ K*p + ds a := by
  let w (d : ℕ) := if p ∣ d then d/p else if q ∣ d then 2*(d/q) else 0
  let b (d : ℕ) := if d ∣ a then d else 0
  have ha : a ≠ 0 ∨ S = ∅ := by
    by_cases z : a = 0
    · right; simpa [z] using sub
    · exact .inl z
  have bounds (d : ℕ) (hd : d ∈ S) : w d*q ≤ 2*d ∧ d ≤ w d*p + b d := by
    have dv := (Nat.mem_properDivisors.mp (sub hd)).1
    by_cases h : p ∣ d
    · rw [show w d = d/p by simp [w,h]]
      have eq := Nat.div_mul_cancel h
      have t := Nat.mul_le_mul_left (d/p) q2
      rw [show d/p*(2*p)=2*(d/p*p) by ring, eq] at t
      omega
    by_cases g : q ∣ d
    · rw [show w d = 2*(d/q) by simp [w,h,g]]
      have eq := Nat.div_mul_cancel g
      have t := Nat.mul_le_mul_left (d/q) q2
      rw [eq, show d/q*(2*p)=2*(d/q)*p by ring] at t
      rw [mul_assoc,eq]
      omega
    have da : d ∣ a := by
      have p' := (P.coprime_iff_not_dvd.mpr h).symm
      have q' := (Q.coprime_iff_not_dvd.mpr g).symm
      exact p'.dvd_of_dvd_mul_right (q'.dvd_of_dvd_mul_right dv)
    simp [w,b,h,g,da]
  have small : ∑ d ∈ S, b d ≤ ds a := by
    unfold b
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset
    intro x hx
    obtain ⟨hx,h⟩ := Finset.mem_filter.mp hx
    exact Nat.mem_divisors.mpr ⟨h,ha.resolve_right (Finset.nonempty_iff_ne_empty.mp ⟨x,hx⟩)⟩
  refine ⟨∑ d ∈ S, w d, ?_, ?_⟩
  · rw [Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_le_sum fun d hd => (bounds d hd).1
  · have r := Finset.sum_le_sum (s:=S) (fun d hd => (bounds d hd).2)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul] at r
    exact r.trans (Nat.add_le_add_left small _)

private lemma exclude {a p q L : ℕ} (P : p.Prime) (Q : q.Prime) (q2 : q ≤ 2*p)
    (lo : 2*(a*p*q) + L*p + ds a < ds (a*p*q))
    (hi : 2*ds (a*p*q) < 4*(a*p*q) + (L+1)*q) :
    IsWeird (a*p*q) := by
  refine ⟨Nat.abundant_iff_sum_divisors.mpr (by change _ < ds _; omega), ?_⟩
  rintro ⟨U,sub,h⟩
  let S := (a*p*q).properDivisors \ U
  obtain ⟨K,x,y⟩ := pack P Q q2 S Finset.sdiff_subset
  have id : ds (a*p*q) = (∑ d ∈ S, d) + 2*(a*p*q) := by
    unfold ds
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have e := Finset.sum_sdiff sub (f:=fun d => d)
    change (∑ d ∈ S, d) + (∑ d ∈ U, d) = _ at e
    omega
  by_cases c : K ≤ L
  · have := Nat.mul_le_mul_right p c
    omega
  · have := Nat.mul_le_mul_right q (show L+1 ≤ K by omega)
    omega


private lemma between {a M p q s u L : ℕ} (e : M+1 = 2*a)
    (x : 2*p = 3*M+s) (y : q+u = 3*M) (z : u=2*s+3*L)
    (ps : 0 < s) (small : u * (3+s+u) < 3*M) :
    2*(a*p*q) + L*p + M < M*(p+1)*(q+1) ∧
    2*(M*(p+1)*(q+1)) < 4*(a*p*q) + (L+1)*q := by
  have eq : 3*(M*(p+1)*(q+1)) = 6*(a*p*q) + 3*(L*p) + 3*M + s*(s+u) := by
    zify at e x y z ⊢
    linear_combination (3*p*q)*e + (-3*M+u+s)*x + (3*M-3*p)*y + p*z
  have eq' : 3*((L+1)*q) + u*(3+s+u) = 6*(L*p) + 6*M + 2*(s*(s+u)) + 3*M := by
    zify at x y z ⊢
    linear_combination (-3*L)*x + (3*L+3)*y + (s+u)*z
  have : 0 < s*(s+u) := by positivity
  omega

private lemma produce (j p s q u : ℕ)
    (P : p.Prime) (pr : p % 3 = 1)
    (Q : q.Prime) (qr : q % 3 = 2)
    (x : 2*p=3*(64*(2^j)^2-1)+s) (ps : 0 < s) (sw : s ≤ 2*2^j)
    (y : q+u=3*(64*(2^j)^2-1)) (uw : 4*2^j ≤ u) (wu : u ≤ 7*2^j) :
    ∃ n > j, IsPrimitiveWeird n := by
  let w := 2^j
  let a : ℕ := 32*w^2
  let M := 64*w^2-1
  change 2*p=3*M+s at x
  change q+u=3*M at y
  change s ≤ 2*w at sw
  change 4*w ≤ u at uw
  change u ≤ 7*w at wu
  have jw : j < w := Nat.lt_two_pow_self
  have pw : 1 ≤ w := by omega
  have hw : w ≤ w^2 := by nlinarith
  have ma : M+1 = 2*a := by unfold M a; omega
  have aw : 32*w ≤ a := by unfold a; omega
  have ap : a < p := by omega
  have pq : p < q := by omega
  have q2 : q ≤ 2*p := by omega
  let L := (u-2*s)/3
  have eu : u=2*s+3*L := by unfold L; omega
  have small : u*(3+s+u) < 3*M := by
    calc
      _ ≤ (7*w)*(3+2*w+7*w) := Nat.mul_le_mul wu (by omega)
      _ < _ := by unfold M; have : 64*w^2-1+1 = 64*w^2 := by omega
                  nlinarith
  obtain ⟨lo,hi⟩ := between ma x y eu ps small
  have eq : a = 2^(5+j*2) := by rw [pow_add,pow_mul]; rfl
  have cp : p.Coprime q := Nat.coprime_primes P Q |>.mpr pq.ne
  have ca : a.Coprime (p*q) := by
    rw [eq]
    apply Nat.Coprime.pow_left
    exact ((Nat.coprime_primes Nat.prime_two P).mpr (by omega)).mul_right
      ((Nat.coprime_primes Nat.prime_two Q).mpr (by omega))
  have sig : ds (a*p*q) = M*(p+1)*(q+1) := by
    rw [mul_assoc, dsProd ca, dsProd cp, dsPrime P, dsPrime Q, ← mul_assoc]
    have e := dsTwo (5+j*2)
    rw [← eq] at e
    rw [show ds a = M by omega]
  have da : ds a = M := by
    have e := dsTwo (5+j*2)
    rw [← eq] at e
    omega
  rw [← sig] at lo hi
  have pa : 0 < a := by omega
  have low : ds (a*p*q) < 2*(a*p*q)+a*p := by
    have t := Nat.mul_le_mul (show L+1 ≤ a by omega) q2
    rw [show a*(2*p) = 2*(a*p) by ring] at t
    omega
  refine ⟨a*p*q, ?_, exclude (L:=L) P Q q2 (by rwa [da]) hi,
    onlyTop pa ap pq cp ca low⟩
  have h := Nat.le_mul_of_pos_right a P.pos
  have h' := Nat.le_mul_of_pos_right (a*p) Q.pos
  omega



namespace OMA.R_oeis_a275492_R1

def H1 : Prop :=
  ∀ N₀ : ℕ, ∃ N ≥ N₀, ∃ S ⊆ Finset.Ico N (2*N), N < 2*S.card ∧
    ∀ j ∈ S, let w := 2^j
             let M := 64*w^2-1
             ∃ p s : ℕ, p.Prime ∧ p % 3 = 1 ∧ 2*p = 3*M+s ∧ 0 < s ∧ s ≤ 2*w

def H2 : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ S ⊆ Finset.Ico N (2*N), N < 2*S.card ∧
    ∀ j ∈ S, let w := 2^j
             let M := 64*w^2-1
             ∃ q u : ℕ, q.Prime ∧ q % 3 = 2 ∧ q+u = 3*M ∧ 4*w ≤ u ∧ u ≤ 7*w

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275492.main := by
  rintro first ⟨N₀,second⟩
  apply Set.infinite_of_forall_exists_gt
  intro K
  obtain ⟨N,hN,S,subS,cS,p⟩ := first (K+N₀)
  obtain ⟨T,subT,cT,q⟩ := second N (by omega)
  have h : (S ∩ T).Nonempty := by
    have h1 := Finset.card_le_card (Finset.union_subset subS subT)
    rw [Nat.card_Ico] at h1
    have h2 := Finset.card_union_add_card_inter S T
    apply Finset.card_pos.mp
    omega
  obtain ⟨j,hj⟩ := h
  obtain ⟨hs,ht⟩ := Finset.mem_inter.mp hj
  have hjN := (Finset.mem_Ico.mp (subS hs)).1
  obtain ⟨r,s,hr,pr,x,ps,sw⟩ := p j hs
  obtain ⟨v,u,hv,pv,y,uw,wu⟩ := q j ht
  obtain ⟨n,jn,w⟩ := produce j r s v u hr pr hv pv x ps sw y uw wu
  exact ⟨n,w,by omega⟩


end OMA.R_oeis_a275492_R1
