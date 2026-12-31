import OMAReductions.R_oeis_a236025_R1_H3_R1

-- Reduction of oeis-a236025.R1.H3.R1.H1
-- Credit: @qtyan0721 (AI-assisted, OpenAI Codex)
-- Prior reduction: @ksepehr, PR 277402. The split of the odd part of k
-- was also used in the public A236025 note by @wzwzwz9394 (2026-12-12).
-- Related motivation: the exponent matrices in magna2645/sigma4-noninjectivity.
-- All allocation, gap and norm arguments below are proved here.

namespace OMA.R_oeis_a236025_R1_H3_R1_H1_R1

/- Each prime power in k² can be assigned to the two factors.
   The only possible common squarefree part of the two allocations is 1 or 2. -/

lemma squareAllocation {h j k : ℕ} (hk : 0 < k) (hh : h*j=k^2) :
    ∃ c a b : ℕ, 0 < c ∧ 0 < a ∧ 0 < b ∧ h=c*a^2 ∧ j=c*b^2 ∧ k=c*a*b := by
  have hj : 0 < h*j := hh.symm ▸ pow_pos hk 2
  have hp : 0 < h := Nat.pos_of_mul_pos_right hj
  obtain ⟨c,a,hc,ha,eq,sf⟩ := Nat.sq_mul_squarefree_of_pos hp
  have eqh : h=c*a^2 := by rw [mul_comm,eq]
  obtain ⟨w,hw⟩ := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp
    (show a^2 ∣ k^2 from ⟨c*j, by rw [← hh,← eq,mul_assoc]⟩)
  rw [← eq,hw,mul_pow,mul_assoc] at hh
  have hw2 := Nat.eq_of_mul_eq_mul_left (pow_pos ha 2) hh
  obtain ⟨b,hb⟩ := sf.isRadical 2 w ⟨j,hw2.symm⟩
  rw [hb,mul_pow,sq c,mul_assoc] at hw2
  have eqj := Nat.eq_of_mul_eq_mul_left hc hw2
  have kb : k=c*a*b := by rw [hw,hb]; ring
  have bp : 0 < b := Nat.pos_of_ne_zero fun z => by rw [z,mul_zero] at kb; omega
  exact ⟨c,a,b,hc,ha,bp,eqh,eqj,kb⟩

lemma opposite {p q l : ℕ} (hp : 1 ≤ p)
    (hd : l ∣ q+1) (hn : l ∣ p*q+1) : l ∣ p-1 := by
  have d := dvd_mul_of_dvd_right hd p
  rw [show p*(q+1)=(p*q+1)+(p-1) by
    rw [mul_add,mul_one]; omega] at d
  exact (Nat.dvd_add_right hn).mp d

lemma splitTable {p q k v : ℕ} (hp : 1 < p) (hq : 1 < q) (hk : 0 < k)
    (hn : k ∣ p*q+1) (hs : (p+1)*(q+1)=(k*v^2)^2) :
    ∃ c a b s t : ℕ, (c=1 ∨ c=2) ∧ 0 < a ∧ 0 < b ∧
      k=c*a*b ∧ p+1=c*a^2*s ∧ q+1=c*b^2*t ∧ s*t=v^4 ∧
      c*b ∣ p-1 ∧ c*a ∣ q-1 := by
  have prod : (p+1)*(q+1)=k^2*v^4 := by rw [hs]; ring
  obtain ⟨h,j,dh,dj,de⟩ := Nat.dvd_mul.mp
    (show k^2 ∣ (p+1)*(q+1) from ⟨v^4,prod⟩)
  obtain ⟨c,a,b,hc,ha,hb,eh,ej,ek⟩ := squareAllocation hk de
  obtain ⟨s,es⟩ := dh
  obtain ⟨t,et⟩ := dj
  have ep : p+1=c*a^2*s := by rw [es,eh]
  have eq : q+1=c*b^2*t := by rw [et,ej]
  have ev : s*t=v^4 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hk 2)
    rw [← prod,es,et,← de]
    ring
  have cp : c*a ∣ p+1 := ⟨a*s, by rw [ep]; ring⟩
  have cq : c*b ∣ q+1 := ⟨b*t, by rw [eq]; ring⟩
  have dx := opposite (by omega : 1 ≤ p) cq
    (dvd_trans (show c*b ∣ k from ⟨a,by rw [ek]; ring⟩) hn)
  have dy := opposite (by omega : 1 ≤ q) cp
    (dvd_trans (show c*a ∣ k from ⟨b,ek⟩) (by rwa [mul_comm q p] : k ∣ q*p+1))
  have dc : c ∣ 2 := by
    have d := Nat.dvd_sub (dvd_trans (dvd_mul_right c a) cp) (dvd_trans (dvd_mul_right c b) dx)
    rwa [show p+1-(p-1)=2 by omega] at d
  exact ⟨c,a,b,s,t,(Nat.dvd_prime Nat.prime_two).mp dc,ha,hb,ek,ep,eq,ev,dx,dy⟩

lemma normIdentity {p q k v y : ℕ} (pp : 0 < p) (hn : p*q+1=k*y^2)
    (hs : (p+1)*(q+1)=(k*v^2)^2) :
    (p*k*v^2)^2 = k*p*(p+1)*y^2 + p*(p^2-1) := by
  have hp : p^2-1+1=p^2 := Nat.sub_add_cancel (by nlinarith)
  have t : (p*k*v^2)^2 + p = k*p*(p+1)*y^2 + p*p^2 := by
    calc
      _ = p^2*((k*v^2)^2)+p := by ring
      _ = p*(p+1)*(p*q+1)+p*p^2 := by rw [← hs]; ring
      _ = _ := by rw [hn]; ring
  nlinarith [congrArg (fun x : ℕ => p*x) hp]


lemma fourthGap {u h p q k x : ℕ}
    (hp : 7 ≤ p) (pq : p < q) (hk : 2 ≤ k) (hh : 0 < h) (close : 9*h < u)
    (hn : p*q+1=k*(x+h)^2) (hs : (p+1)*(q+1)=(k*(u+h)^2)^2)
    (low : k*x^2 ≤ (k*u^2)^2) : 4*p*h < u := by
  have hk' : 0 < k := by omega
  have hu : 0 < u := by omega
  have hv : 0 < u+h := by omega
  have bound : (u+h)^4 ≤ (x+h)^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*k by omega)
    calc
      _ ≤ k*k*(u+h)^4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk)
      _ = (p+1)*(q+1) := by rw [hs]; ring
      _ ≤ 2*(p*q+1) := by nlinarith
      _ = _ := by rw [hn]; ring
  have ux : u^2 ≤ x := by
    have y : (u+h)^2 ≤ x+h := by
      by_contra! z
      have t := Nat.pow_lt_pow_left z (by decide : 2≠0)
      rw [← pow_mul] at t
      exact (not_lt.mpr bound) t
    nlinarith
  have uq : u^2 ≤ q := by
    have y : x+h ≤ q := by
      by_contra! z
      have t := Nat.pow_lt_pow_left z (by decide : 2≠0)
      have lo : (x+h)^2 ≤ k*(x+h)^2 := Nat.le_mul_of_pos_left _ hk'
      nlinarith
    omega
  have xpos : 0 < x := lt_of_lt_of_le (by positivity) ux
  have rel : (x+h)^2*u^2 ≤ x^2*(u^2+3*h^2) := by
    have a : u^2 ≤ x*h := ux.trans (Nat.le_mul_of_pos_right _ hh)
    have b : u ≤ x := by nlinarith
    nlinarith only [Nat.mul_le_mul_left (x*h) a,
      Nat.mul_le_mul_left (h^2) (Nat.pow_le_pow_left b 2)]
  by_contra! bad
  have estimate : (p+1)*(q+1)*u^2 ≤ (p*q+1)*(u^2+4*h*u+h^2) := by
    have a : u^2 ≤ q*h^2 := uq.trans (Nat.le_mul_of_pos_right _ (by positivity))
    nlinarith only [Nat.mul_le_mul_left p a,Nat.mul_le_mul_left (q*u) bad,
      Nat.zero_le (h*u),Nat.zero_le (h^2)]
  have strict : (u^2+3*h^2)*(u^2+4*h*u+h^2) < (u+h)^4 := by
    have d : 4*u*h+h^2 < u^2 := by nlinarith
    nlinarith only [Nat.mul_lt_mul_of_pos_left d (show 0 < h^2 by positivity)]
  have final : (p+1)*(q+1)*u^4 < (p+1)*(q+1)*u^4 := by
    calc
      _ = (p+1)*(q+1)*u^2*u^2 := by ring
      _ ≤ (p*q+1)*(u^2+4*h*u+h^2)*u^2 := Nat.mul_le_mul_right _ estimate
      _ = k*((x+h)^2*u^2)*(u^2+4*h*u+h^2) := by rw [hn]; ring
      _ ≤ k*(x^2*(u^2+3*h^2))*(u^2+4*h*u+h^2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ rel)
      _ = k*x^2*((u^2+3*h^2)*(u^2+4*h*u+h^2)) := by ring
      _ < k*x^2*(u+h)^4 := Nat.mul_lt_mul_of_pos_left strict (by positivity)
      _ ≤ (k*u^2)^2*(u+h)^4 := Nat.mul_le_mul_right _ low
      _ = _ := by rw [hs]; ring
  exact (lt_irrefl _ final)


lemma cubeGrowth {w : ℕ} (hw : 2 ≤ w) {e : ℕ} (he : 2 ≤ e) :
    (e+1)*w^3 ≤ 3*w^(e+1) := by
  induction e, he using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih =>
    calc
      (i+1+1)*w^3 ≤ ((i+1)*w^3)*w := by
        rw [mul_right_comm (i+1)]
        exact Nat.mul_le_mul_right _ (by nlinarith)
      _ ≤ (3*w^(i+1))*w := Nat.mul_le_mul_right _ ih
      _ = 3*w^(i+1+1) := by rw [mul_assoc,← pow_succ]

lemma mixedBound {u v e m p q k : ℕ} (hk : 2 ≤ k) (hu : 0 < u)
    (he : 2 ≤ e) (hm : m < p*q) (hp : 1 < p)
    (hm' : (k*u^2)^(e+1) ≤ (e+1)*(m+1)) (hn : (p+1)*(q+1)=(k*v^2)^2) :
    k*u^6 < 3*v^4 := by
  have w : 2 ≤ k*u^2 := hk.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have b : m+1 < k^2*v^4 := by
    rw [show k^2*v^4=(k*v^2)^2 by ring,← hn]
    nlinarith
  apply Nat.lt_of_mul_lt_mul_left (a := (e+1)*k^2)
  calc
    _ = (e+1)*(k*u^2)^3 := by ring
    _ ≤ 3*(k*u^2)^(e+1) := cubeGrowth w he
    _ ≤ 3*((e+1)*(m+1)) := Nat.mul_le_mul_left _ hm'
    _ < 3*((e+1)*(k^2*v^4)) := Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_left b (by omega)) (by decide)
    _ = _ := by ring


/-- At least one reconstruction parameter has fourth power at most 2(n+1). -/
lemma smallIndex {p q k v c a b : ℕ} (hp : 1 < p) (hq : 1 < q)
    (hc : c=1 ∨ c=2) (ek : k=c*a*b) (hs : (p+1)*(q+1)=(k*v^2)^2) :
    (min a b * v)^4 ≤ 2*(p*q+1) := by
  have le : min a b ^ 2 ≤ k := by
    rw [ek,sq]
    exact (Nat.mul_le_mul (min_le_left a b) (min_le_right a b)).trans
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega)))
  calc
    _ = (min a b ^ 2 * v^2)^2 := by ring
    _ ≤ (k*v^2)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ le) 2
    _ = (p+1)*(q+1) := hs.symm
    _ ≤ 2*(p*q+1) := by nlinarith

open ArithmeticFunction

/-- Two semiprimes. There is no divisor sum or divisor count left.
    The prime pairs interlace and each is reconstructed from the two
    complementary divisors of a fourth power and the two factors of k/c. -/
def H1 : Prop :=
  ∀ k r u v p q P Q c a b s t C A B S T : ℕ,
    1 < k → Squarefree k → 0 < u → u < v → 83*v < r →
    100000000 < P*Q → P*Q < p*q →
    7 ≤ p → p.Prime → P.Prime → Q.Prime → q.Prime →
    p < P → P < Q → Q < q → 4*p*(v-u) < u →
    (c=1 ∨ c=2) → 0 < a → 0 < b → k=c*a*b →
    p+1=c*a^2*s → q+1=c*b^2*t → s*t=v^4 → c*b ∣ p-1 → c*a ∣ q-1 →
    (C=1 ∨ C=2) → 0 < A → 0 < B → k=C*A*B →
    P+1=C*A^2*S → Q+1=C*B^2*T → S*T=u^4 → C*B ∣ P-1 → C*A ∣ Q-1 →
    (min a b * v)^4 ≤ 2*(p*q+1) → (min A B * u)^4 ≤ 2*(P*Q+1) →
    P*Q+1=k*(u+r)^2 → p*q+1=k*(v+r)^2 → False

/-- Only the smaller input has more than four divisors.
    Its coefficient satisfies the cubic restriction in k*u^2. -/
def H2 : Prop :=
  ∀ k r u v e m p q c a b s t : ℕ,
    1 < k → Squarefree k → 0 < u → u < v → 83*v < r →
    2 ≤ e → 100000000 < m → m < p*q → ¬ m.Prime →
    m.divisors.card = 2*(e+1) → m+1=k*(u+r)^2 → sigma 1 m=(k*u^2)^(e+1) →
    k*u^6 < 3*v^4 → 7 ≤ p → p.Prime → q.Prime → p < q → k ∣ p^2-1 →
    (c=1 ∨ c=2) → 0 < a → 0 < b → k=c*a*b →
    p+1=c*a^2*s → q+1=c*b^2*t → s*t=v^4 → c*b ∣ p-1 → c*a ∣ q-1 →
    (min a b * v)^4 ≤ 2*(p*q+1) →
    (p*k*v^2)^2 = k*p*(p+1)*(v+r)^2 + p*(p^2-1) →
    p*q+1=k*(v+r)^2 → False

theorem main : H1 → H2 → OMA.R_oeis_a236025_R1_H3_R1.H1 := by
  intro h₁ h₂ k r u v e m p q d x z hk sf hu uv hr he hm lt mp ct km sm
    hp pp qp pq kd kn _ _ _ _ px qz kv _ ex
  have hs : (p+1)*(q+1)=(k*v^2)^2 := by rw [px,qz,kv]; ring
  obtain ⟨c,a,b,s,t,hc,ha,hb,ek,ep,eq,ev,dx,dy⟩ :=
    splitTable pp.one_lt qp.one_lt (by omega) ⟨_,kn⟩ hs
  have idx := smallIndex pp.one_lt qp.one_lt hc ek hs
  obtain ⟨low,high⟩ := OMA.R_oeis_a236025_R1_H3_R1.Gap.sigma_bounds (by omega : 1 < m)
  by_cases one : e=1
  · obtain ⟨close,_,fac⟩ := ex one
    subst e
    obtain ⟨P,Q,hP,primeP,primeQ,PQ,mPQ,hS⟩ :=
      OMA.R_oeis_a236025_R1_H3_R1.Gap.pq hm mp ct sm
    have ltP : p < P := by omega
    rw [mPQ] at hm lt km
    have ltQ : Q < q := by
      by_contra! bad
      exact (not_le_of_gt lt) (Nat.mul_le_mul ltP.le bad)
    obtain ⟨C,A,B,S,T,hC,hA,hB,eK,eP,eQ,eU,dX,dY⟩ :=
      splitTable primeP.one_lt primeQ.one_lt (by omega) ⟨_,km⟩ hS
    have idx' := smallIndex primeP.one_lt primeQ.one_lt hC eK hS
    have gap : 4*p*(v-u) < u := by
      apply fourthGap (x:=u+r) (q:=q) (k:=k) hp pq hk (by omega) (by omega)
      · rwa [show u+r+(v-u)=v+r by omega]
      · rwa [show u+(v-u)=v by omega]
      · rw [← km,← mPQ]
        exact low.trans_eq sm
    exact h₁ k r u v p q P Q c a b s t C A B S T hk sf hu uv hr hm lt hp pp
      primeP primeQ qp ltP PQ ltQ gap hc ha hb ek ep eq ev dx dy hC hA hB eK
      eP eQ eU dX dY idx idx' km kn
  · have many : 2 ≤ e := by omega
    have hi : (k*u^2)^(e+1) ≤ (e+1)*(m+1) := by
      rw [sm,ct,mul_assoc] at high
      omega
    have cut := mixedBound hk hu many lt pp.one_lt hi hs
    exact h₂ k r u v e m p q c a b s t hk sf hu uv hr many hm lt mp ct km sm
      cut hp pp qp pq kd hc ha hb ek ep eq ev dx dy idx (normIdentity pp.pos kn hs) kn

end OMA.R_oeis_a236025_R1_H3_R1_H1_R1
