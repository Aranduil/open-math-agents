import OMAReductions.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction oeis-a193072.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1 of step oeis-a193072.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Finset OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1 OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.R_oeis_a193072_R2_H2_R1 (prime_dvd_geometric_sum_iff)
open OMA.R_oeis_a193072_R2_H2_R1.PrimitiveDivisors

/-
Delete the row at 3. On the remaining support X let N and D be the
products of the geometric sums and top powers. Remove the power 3^s
from N to obtain M. Write M/D in lowest terms with denominator V.

Each exponent in X is determined by an order at another member of X.
The pair obstruction rowTwoEscape shows that any two rows must also
reach a third member of X. In particular X has at least three elements.

Only the shortest divisor n of the length at 3 above both s and 1 is
needed. It too is an order at a prime in X. Write R = (3^n-1)/2.
If M divides D then the numerator of R/V must be a member of X.
Otherwise the numerator of M/D must be a member of X and R must divide V.
These give two tests on the rows above 3. Neither test requires the word
or an independent choice of the length at 3.

Both tests are finite for each K, calculated without the exponents at
3 and the excess prime w. For this, paidOffThree balances valuations
away from both primes. Compare the weighted product to its power of 3.
If unequal, the gap costs at least a factor w in one direction. If equal,
exactCap repeatedly selects a small prime with a weighted ratio bound.
The local 3-adic cost divides the row length. Combining with the height
estimate for w bounds the exponent at 3 as well. No uniform exclusion
over K is assumed proved.

The product and weight lemmas and the height estimate are from the
preceding reductions by @MonMothma1ABY. The exact-order lemmas come
from the reduction oeis-a193072.R2.H2.R1 by @ddanila.
-/

def H1 : Prop :=
  ∀ (X : Finset ℕ) (g : ℕ → ℕ), 3 ≤ X.card →
    (∀ p ∈ X, 3 < p ∧ Nat.Prime p ∧ 0 < g p ∧
      ∃ q ∈ X, orderOf (p : ZMod q) = 2*g p+1) →
    let G := fun p => ∑ i ∈ range (2*g p+1), p^i
    (∀ p ∈ X, ∀ q ∈ X, p < q → ∃ r ∈ X, r ≠ p ∧ r ≠ q ∧ r ∣ G p * G q) →
    let N := ∏ p ∈ X, G p
    let D := ∏ p ∈ X, p^(2*g p)
    let s := N.factorization 3
    let M := N / 3^s
    let V := D / Nat.gcd M D
    M ∣ D →
    ∀ q ∈ X,
    let n := orderOf (3 : ZMod q)
    1 < n → s < n → Odd n → (∀ m : ℕ, m ∣ n → 1 < m → m < n → m ≤ s) →
    let R : ℕ := ∑ i ∈ range n, 3^i
    let w := R / Nat.gcd R V
    let K := X.card + ∏ p ∈ X.erase w, (2*g p+1)
    let A := (K+K+K*K)*(2*K*K+1)^K + (2*((2*K+1)*(K+1))+1)^2 + (6*K+16)^2
    let J := A + K + K*(6*(A+K)+10)^K
    n ≤ 2*A+1 → g w ≤ J → D ≤ 3^((2*J+2)^(X.card+1)) → w ∉ X

def H2 : Prop :=
  ∀ (X : Finset ℕ) (g : ℕ → ℕ), 3 ≤ X.card →
    (∀ p ∈ X, 3 < p ∧ Nat.Prime p ∧ 0 < g p ∧
      ∃ q ∈ X, orderOf (p : ZMod q) = 2*g p+1) →
    let G := fun p => ∑ i ∈ range (2*g p+1), p^i
    (∀ p ∈ X, ∀ q ∈ X, p < q → ∃ r ∈ X, r ≠ p ∧ r ≠ q ∧ r ∣ G p * G q) →
    let N := ∏ p ∈ X, G p
    let D := ∏ p ∈ X, p^(2*g p)
    let s := N.factorization 3
    let M := N / 3^s
    let V := D / Nat.gcd M D
    let w := M / Nat.gcd M D
    w ∈ X →
    ∀ q ∈ X,
    let n := orderOf (3 : ZMod q)
    1 < n → s < n → Odd n → (∀ m : ℕ, m ∣ n → 1 < m → m < n → m ≤ s) →
    let R : ℕ := ∑ i ∈ range n, 3^i
    let K := X.card + ∏ p ∈ X.erase w, (2*g p+1)
    let A := (K+K+K*K)*(2*K*K+1)^K + (2*((2*K+1)*(K+1))+1)^2 + (6*K+16)^2
    let J := A + K + K*(6*(A+K)+10)^K
    n ≤ 2*A+1 → g w ≤ J → D ≤ 3^((2*J+2)^(X.card+1)) → ¬ R ∣ V

-- The fold is a product, even if a later move is idle.
theorem unpackWord :
    let G (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    let pair (g : ℕ → ℕ) (Z : Finset ℕ) : ℕ × ℕ :=
      (∏ p ∈ Z, G p (g p), ∏ p ∈ Z, p^(2*g p))
    let move := fun (z : ℕ × ℕ) (e : ℕ) =>
      let S := z.1.primeFactors \ z.2.primeFactors
      if h : S.Nonempty then
        let p := S.min' h
        (z.1 * G p e, z.2 * p^(2*e))
      else z
    ∀ (es : List ℕ) (_ : ∀ e ∈ es, 0 < e) (Z : Finset ℕ) (g : ℕ → ℕ)
      (_ : ∀ p ∈ Z, Nat.Prime p ∧ Odd p ∧ 0 < g p),
    ∃ Y : Finset ℕ, ∃ f : ℕ → ℕ, Z ⊆ Y ∧
      (∀ p ∈ Y, Nat.Prime p ∧ Odd p ∧ 0 < f p) ∧
      es.foldl move (pair g Z) = pair f Y ∧
      ∀ J : ℕ, (∀ p ∈ Y, f p ≤ J) → (∀ p ∈ Z, g p ≤ J) ∧
        (pair f Y).1 ≤ (pair g Z).1 ^ ((2*J+2)^es.length) := by
  intro G pair move es
  induction es with
  | nil =>
    intro _ Z g good
    exact ⟨Z, g, Subset.refl _, good, rfl, fun _ h => ⟨h,by simp⟩⟩
  | cons e es ih =>
    intro pos Z g good
    rw [List.foldl_cons]
    have tail : ∀ i ∈ es, 0 < i := fun i m => pos i (List.mem_cons_of_mem _ m)
    have ep := pos e List.mem_cons_self
    let S := (pair g Z).1.primeFactors \ (pair g Z).2.primeFactors
    by_cases h : S.Nonempty
    · let p := S.min' h
      have hm : p ∈ S := min'_mem S h
      obtain ⟨m,n⟩ := mem_sdiff.mp hm
      have pr := (Nat.mem_primeFactors.mp m).1
      have dv := (Nat.mem_primeFactors.mp m).2.1
      have od : Odd p := Odd.of_dvd_nat
        (odd_multiply (fun q => G q (g q)) Z (fun q t => odd_block (good q t).2.1 _)) dv
      have sup : (pair g Z).2.primeFactors = Z :=
        productSupport (g := g) (fun q t => ⟨(good q t).1, (good q t).2.2⟩)
      have pn : p ∉ Z := sup ▸ n
      let f := fun q => if q = p then e else g q
      have fp : f p = e := if_pos rfl
      have eq (q : ℕ) (m : q ∈ Z) : f q = g q :=
        if_neg (by rintro rfl; exact pn m)
      have ok : ∀ q ∈ insert p Z, Nat.Prime q ∧ Odd q ∧ 0 < f q := by
        intro q t
        rcases mem_insert.mp t with rfl|u
        · exact ⟨pr,od,fp.symm ▸ ep⟩
        · rw [eq q u]
          exact good q u
      have step : pair f (insert p Z) = ((pair g Z).1 * G p e, (pair g Z).2 * p^(2*e)) := by
        dsimp only [pair]
        rw [prod_insert pn, prod_insert pn, fp, mul_comm (G p e), mul_comm (p^(2*e))]
        congr 2
        · exact prod_congr rfl (fun q t => by rw [eq q t])
        · exact prod_congr rfl (fun q t => by rw [eq q t])
      have st : move (pair g Z) e = pair f (insert p Z) := by
        rw [step]
        exact dif_pos h
      rw [st]
      obtain ⟨Y,i,sub,hy,xy,bound⟩ := ih tail (insert p Z) f ok
      refine ⟨Y,i,(subset_insert p Z).trans sub,hy,xy,?_⟩
      intro J hj
      obtain ⟨lo,le⟩ := bound J hj
      have ej := lo p (mem_insert_self p Z)
      rw [fp] at ej
      refine ⟨fun q t => (eq q t) ▸ lo q (mem_insert_of_mem t),?_⟩
      have pos : 0 < (pair g Z).1 := prod_pos (fun q _ => geo_pos q (g q))
      have ge : G p e ≤ (pair g Z).1^(2*J+1) :=
        (geo_lt pr.one_lt e).le.trans ((Nat.pow_le_pow_left (Nat.le_of_dvd pos dv) _).trans
          (Nat.pow_le_pow_right pos (by omega)))
      apply le.trans
      rw [List.length_cons,pow_succ',pow_mul,step]
      apply Nat.pow_le_pow_left
      rw [show 2*J+2 = 2*J+1+1 by omega,pow_succ']
      exact Nat.mul_le_mul_left _ ge
    · have st : move (pair g Z) e = pair g Z := dif_neg h
      rw [st]
      obtain ⟨Y,i,sub,hy,xy,bound⟩ := ih tail Z g good
      refine ⟨Y,i,sub,hy,xy,?_⟩
      intro J hj
      obtain ⟨lo,le⟩ := bound J hj
      exact ⟨lo,le.trans (Nat.pow_le_pow_right
        (show 0 < (pair g Z).1 from prod_pos (fun q _ => geo_pos q (g q)))
        (Nat.pow_le_pow_right (by omega) (by simp)))⟩

theorem getBalance :
    let G (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    ∀ {Z : Finset ℕ} {w : ℕ} (g : ℕ → ℕ) (_ : w ∈ Z)
      (_ : ∀ p ∈ Z, Nat.Prime p ∧ Odd p ∧ 0 < g p)
      (_ : w = (∏ p ∈ Z, G p (g p)) /
        Nat.gcd (∏ p ∈ Z, G p (g p)) (∏ p ∈ Z, p^(2*g p))),
    ∃ b : ℕ, 0 < b ∧ b < w ∧ Odd b ∧
      b * (∏ p ∈ Z, G p (g p)) = w * ∏ p ∈ Z, p^(2*g p) := by
  intro G Z w g hw good hn
  let A := ∏ p ∈ Z, G p (g p)
  let B := ∏ p ∈ Z, p^(2*g p)
  let c := Nat.gcd A B
  have hh : B < A := prod_lt_prod_of_nonempty (fun p m => pow_pos (good p m).1.pos _)
    (fun p m => geom_large (good p m).1.pos (good p m).2.2) ⟨w,hw⟩
  have ob : Odd B := odd_multiply _ _ (fun p m => (good p m).2.1.pow)
  have odd : Odd (B/c) := ob.of_dvd_nat (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))
  have pos : 0 < B/c := by obtain ⟨_,t⟩ := odd; omega
  have eq : B/c * A = w * B := by
    change w = A/c at hn
    have ha : A/c*c = A := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have hb : B/c*c = B := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    calc
      _ = B/c * (A/c*c) := by rw [ha]
      _ = A/c * (B/c*c) := mul_left_comm _ _ _
      _ = w*B := by rw [hb,hn]
  exact ⟨B/c,pos,lt_of_mul_lt_mul_right
    ((Nat.mul_lt_mul_of_pos_left hh pos).trans_eq eq) (Nat.zero_le B),odd,eq⟩

-- An exact order greater than one of odd length cannot occur at 3.
theorem orderGap {p q n : ℕ} (pr : Nat.Prime q) (big : 1 < n)
    (ord : orderOf (p : ZMod q) = n) : n < q := by
  let _ : Fact q.Prime := ⟨pr⟩
  have nz : (p : ZMod q) ≠ 0 := by
    intro h
    rw [h, orderOf_zero] at ord
    omega
  have d := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  rw [ord] at d
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt pr.one_lt) d
  omega

theorem forcedOrder {p n m : ℕ} (hp : 3 ≤ p) (od : Odd n)
    (hm : 1 < m) (hd : m ∣ n) :
    ∃ r : ℕ, Nat.Prime r ∧ 3 < r ∧ orderOf (p : ZMod r) = m ∧
      r ∣ ∑ i ∈ range n, p^i := by
  have om := od.of_dvd_nat hd
  obtain ⟨r,pr,eq⟩ := exists_prime_of_exact_odd_order hp hm om
  have b := orderGap pr hm eq
  obtain ⟨j,hj⟩ := om
  exact ⟨r,pr,by omega,eq,prime_dvd_geometric_sum_of_exact_order hm pr eq hd⟩

theorem threeDiv {p e : ℕ} (hp : 3 < p) (pr : Nat.Prime p)
    (hd : 3 ∣ ∑ i ∈ range (2*e+1), p^i) : p%3 = 1 ∧ 3 ∣ 2*e+1 := by
  rcases (prime_dvd_geometric_sum_iff Nat.prime_three).mp hd with x | ⟨ne,d⟩
  · exact x
  exfalso
  have nz : (p : ZMod 3) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro dv
    rcases (Nat.dvd_prime pr).mp dv with a|a <;> omega
  have two : orderOf (p : ZMod 3) ∣ 2 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  rcases (Nat.dvd_prime Nat.prime_two).mp two with ht|ht
  · apply ne
    have hh := orderOf_eq_one_iff.mp ht
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt Nat.prime_three.one_lt] using
      (ZMod.natCast_eq_natCast_iff p 1 3).mp (by simpa using hh)
  · rw [ht] at d
    omega

theorem purePower {x q : ℕ} (pos : 0 < x)
    (only : ∀ r : ℕ, Nat.Prime r → r ∣ x → r = q) :
    ∃ j : ℕ, x = q^j := by
  refine ⟨x.factorization q, Nat.eq_pow_of_factorization_eq_single pos.ne' ?_⟩
  ext r
  rw [Finsupp.single_apply]
  split
  · rename_i h
    rw [h]
  · rename_i ne
    by_cases hr : Nat.Prime r
    · exact Nat.factorization_eq_zero_of_not_dvd (fun hd => ne (only r hr hd).symm)
    · exact Nat.factorization_eq_zero_of_not_prime _ hr

theorem oneReceiver {p q e : ℕ} (hp : 3 < p) (pr : Nat.Prime p) (he : 0 < e)
    (only : ∀ r : ℕ, Nat.Prime r → r ∣ ∑ i ∈ range (2*e+1), p^i → r = 3 ∨ r = q) :
    orderOf (p : ZMod q) = 2*e+1 ∧ 2*e+1 < q ∧
      ((∃ j : ℕ, (∑ i ∈ range (2*e+1), p^i) = q^j) ∨
        (e = 1 ∧ p%3 = 1 ∧ ∃ j : ℕ, p^2+p+1 = 3*q^j)) := by
  have full : 1 < 2*e+1 := by omega
  have od : Odd (2*e+1) := ⟨e,rfl⟩
  have fixed : ∀ m : ℕ, 1 < m → m ∣ 2*e+1 →
      Nat.Prime q ∧ orderOf (p : ZMod q) = m := by
    intro m b d
    obtain ⟨r,hpr,hr,ord,div⟩ := forcedOrder hp.le od b d
    have rq := (only r hpr div).resolve_left hr.ne'
    subst r
    exact ⟨hpr,ord⟩
  obtain ⟨pq,ord⟩ := fixed _ full (dvd_refl _)
  refine ⟨ord,orderGap pq full ord,?_⟩
  by_cases tri : 3 ∣ ∑ i ∈ range (2*e+1), p^i
  · right
    obtain ⟨modp,dv⟩ := threeDiv hp pr tri
    have eq := (fixed 3 (by decide) dv).2
    have en : e = 1 := by omega
    subst e
    have sg : (∑ i ∈ range (2*1+1), p^i) = p^2+p+1 := simpGeom p
    rw [sg] at tri only
    obtain ⟨x,dx⟩ := tri
    obtain ⟨j,dj⟩ := purePower (x:=x) (q:=q) (by omega) (by
      intro r hr rd
      refine (only r hr (by rw [dx]; exact dvd_mul_of_dvd_right rd _)).resolve_left ?_
      intro eqr
      subst r
      have nine : 9 ∣ p^2+p+1 := by
        rw [dx]
        exact Nat.mul_dvd_mul (dvd_refl 3) rd
      have hh := Nat.mod_eq_zero_of_dvd nine
      rw [Nat.add_mod,Nat.add_mod (p^2) p 9,Nat.pow_mod] at hh
      have l : p%9 < 9 := Nat.mod_lt _ (by decide)
      interval_cases p%9 <;> norm_num at hh)
    exact ⟨rfl,modp,j,by rw [dx,dj]⟩
  · exact Or.inl (purePower (geo_pos p e)
      (fun r hr d => (only r hr d).resolve_left (by rintro rfl; exact tri d)))

theorem rowOne {p e : ℕ} (he : 0 < e) :
    (∑ i ∈ range (2*e+1), p^i) ≡ 1 [MOD p] := by
  have h : (∑ i ∈ range (2*e+1), p^i) ≡ p+1 [MOD p^2] := geo_residue p e he
  exact (h.of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0))).trans (by simp [Nat.ModEq])

theorem noPureReturn {p q a b j : ℕ} (hp : 3 < p) (hq : Nat.Prime q)
    (ha : 0 < a) (ord : orderOf (q : ZMod p) = 2*b+1)
    (pure : (∑ i ∈ range (2*a+1), p^i) = q^j)
    (sq : p^2 ∣ ∑ i ∈ range (2*b+1), q^i) : False := by
  have one := rowOne (p:=p) ha
  rw [pure] at one
  have pow : (q : ZMod p)^j = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr one
  have d := orderOf_dvd_of_pow_eq_one pow
  rw [ord] at d
  have idq : (∑ i ∈ range (2*b+1), q^i) * (q-1)+1 = q^(2*b+1) :=
    geom_id hq.one_lt b
  have z : q^(2*b+1) ≡ 1 [MOD p^2] := by
    rw [← idq]
    simpa only [zero_add] using
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left sq (q-1))).add_right 1
  have res : (∑ i ∈ range (2*a+1), p^i) ≡ p+1 [MOD p^2] := geo_residue p a ha
  obtain ⟨k,hk⟩ := d
  rw [pure,hk,pow_mul] at res
  have bad : p+1 ≡ 1 [MOD p^2] := res.symm.trans (by simpa using z.pow k)
  have := bad.eq_of_lt_of_lt (by nlinarith) (by nlinarith)
  omega

theorem firstOrderPow (q u j : ℕ) :
    (u*q+1)^j ≡ j*u*q+1 [MOD q^2] := by
  induction j with
  | zero => simp [Nat.ModEq]
  | succ j ih =>
    rw [pow_succ]
    refine (ih.mul_right (u*q+1)).trans ?_
    have z : j*u^2*q^2 ≡ 0 [MOD q^2] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
    rw [show (j*u*q+1)*(u*q+1) = j*u^2*q^2 + ((j+1)*u*q+1) by ring]
    simpa only [zero_add] using z.add_right ((j+1)*u*q+1)

theorem longReturn {p q j b : ℕ} (hp : 7 ≤ p) (pq : p < q)
    (pr : Nat.Prime q) (hmod : p%3 = 1) (he : p^2+p+1 = 3*q)
    (ord : orderOf (p : ZMod q) = 3) (hb : 0 < b) (len : 2*b+1 < p)
    (pure : (∑ i ∈ range (2*b+1), q^i) = p^j) : False := by
  have one := rowOne (p:=q) hb
  rw [pure] at one
  have pow : (p : ZMod q)^j = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr one
  have d := orderOf_dvd_of_pow_eq_one pow
  rw [ord] at d
  have bound : j < 2*p := by
    have lt : (∑ i ∈ range (2*b+1), q^i) < q^(2*b+1) := geo_lt pr.one_lt b
    rw [pure] at lt
    have b1 := Nat.pow_le_pow_left (show q ≤ p^2 by nlinarith) (2*b+1)
    have b2 := Nat.pow_le_pow_right (show 0 < p^2 by positivity) len.le
    have r := lt.trans_le (b1.trans b2)
    rw [← pow_mul] at r
    exact (Nat.pow_lt_pow_iff_right (by omega : 1 < p)).mp r
  have cube : p^3 = 3*(p-1)*q+1 := by
    have ht : p-1+1=p := by omega
    calc
      p^3 = (p-1)*(p^2+p+1)+1 := by nlinarith [congrArg (fun z => z*(p^2+p+1)) ht]
      _ = _ := by rw [he]; ring
  have res : (∑ i ∈ range (2*b+1), q^i) ≡ q+1 [MOD q^2] := geo_residue q b hb
  rw [pure] at res
  have main : j*(p-1)*q+1 ≡ q+1 [MOD q^2] := by
    obtain ⟨k,hk⟩ := d
    rw [hk,pow_mul,cube] at res
    rw [hk,show 3*k*(p-1) = k*(3*(p-1)) by ring]
    exact (firstOrderPow q (3*(p-1)) k).symm.trans res
  have short : j*(p-1) ≡ 1 [MOD q] := by
    rw [pow_two] at main
    apply Nat.ModEq.mul_right_cancel' pr.ne_zero
    rw [one_mul]
    exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) main
  let r := (p+2)/3
  have er : 3*r = p+2 := by dsimp [r]; omega
  have idr : r * (p-1) + 1 = q := by
    have a : (p-1)+1=p := by omega
    nlinarith [congrArg (fun z => z*(p-1)) er, congrArg (fun z => z*(p+2)) a]
  have z : q ∣ (j+r)*(p-1) := by
    rw [add_mul]
    apply Nat.modEq_zero_iff_dvd.mp
    apply (short.add_right _).trans
    rw [add_comm, idr]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  rcases pr.dvd_mul.mp z with v|v
  · have := Nat.le_of_dvd (by omega : 0 < j+r) v
    nlinarith
  · have := Nat.le_of_dvd (by omega : 0 < p-1) v
    omega

theorem mixedReturn {p q j : ℕ} (hp : 7 ≤ p) (pr : Nat.Prime q)
    (he : p^2+p+1 = 3*q) (ord : orderOf (p : ZMod q) = 3)
    (h : q^2+q+1 = 3*p^j) : False := by
  have t : p^3 ≡ 1 [MOD q] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    rw [← ord, pow_orderOf_eq_one]
  have u : 3*p^j ≡ 1 [MOD q] := by
    rw [← h]
    exact (Nat.modEq_iff_dvd' (by omega : 1 ≤ q^2+q+1)).mpr
      (by rw [Nat.add_sub_cancel]; exact dvd_add (dvd_pow_self _ (by decide)) (dvd_refl _)) |>.symm
  have z := u.pow 3
  rw [mul_pow,← pow_mul,mul_comm j,pow_mul,one_pow] at z
  have bad : 1 ≡ 27 [MOD q] := by
    simpa using z.symm.trans ((t.pow j).mul_left 27)
  have v : q ∣ 26 := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 27)).mp bad
  have big : 13 < q := by nlinarith
  rcases pr.dvd_mul.mp (show q ∣ 2*13 from v) with d|d
  · exact (by omega : ¬ q ≤ 2) (Nat.le_of_dvd (by decide) d)
  · exact big.not_ge (Nat.le_of_dvd (by decide) d)

theorem rowTwoEscape {p q a b : ℕ} (hp : 3 < p) (pq : p < q)
    (pp : Nat.Prime p) (pr : Nat.Prime q) (ha : 0 < a) (hb : 0 < b)
    (cp : ∀ r : ℕ, Nat.Prime r → r ∣ ∑ i ∈ range (2*a+1), p^i → r = 3 ∨ r = q)
    (cq : ∀ r : ℕ, Nat.Prime r → r ∣ ∑ i ∈ range (2*b+1), q^i → r = 3 ∨ r = p) :
    False := by
  obtain ⟨opq,_,ep⟩ := oneReceiver hp pp ha cp
  obtain ⟨oqp,len,eq⟩ := oneReceiver (hp.trans pq) pr hb cq
  have sq : p^2 ∣ ∑ i ∈ range (2*b+1), q^i := by
    have low := (Nat.pow_le_pow_right pr.pos (by omega : 2 ≤ 2*b)).trans_lt
      (geom_large pr.pos hb)
    rcases eq with ⟨j,jj⟩|⟨rfl,_,j,jj⟩
    · rw [jj] at low ⊢
      have : 2 ≤ j := by
        by_contra! lt
        have le := Nat.pow_le_pow_right pp.pos (by omega : j ≤ 1)
        rw [pow_one] at le
        nlinarith
      exact pow_dvd_pow p this
    · rw [show (∑ i ∈ range (2*1+1), q^i) = q^2+q+1 from simpGeom q,jj]
      have : 2 ≤ j := by
        by_contra! lt
        have le := Nat.pow_le_pow_right pp.pos (by omega : j ≤ 1)
        rw [pow_one] at le
        nlinarith
      exact dvd_mul_of_dvd_right (pow_dvd_pow p this) _
  rcases ep with ⟨j,hj⟩|⟨rfl,m,j,hj⟩
  · exact noPureReturn hp pr ha oqp hj sq
  have odd := (pp.mod_two_eq_one_iff_ne_two).mpr (by omega)
  have sev : 7 ≤ p := by omega
  have j1 : j = 1 := by
    by_cases h : j = 0
    · rw [h,pow_zero] at hj
      omega
    by_contra g
    have := Nat.pow_le_pow_right pr.pos (by omega : 2 ≤ j)
    nlinarith
  rw [j1,pow_one] at hj
  rcases eq with ⟨u,hu⟩|⟨_,_,u,hu⟩
  · exact longReturn sev pq pr m hj opq hb len hu
  · exact mixedReturn sev pr hj opq hu

-- The power of three in a row above 3 divides the length.
theorem triCost {p : ℕ} (hp : 3 < p) (pr : Nat.Prime p) (e : ℕ) :
    3^((∑ i ∈ range (2*e+1), p^i).factorization 3) ≤ 2*e+1 := by
  let A := ∑ i ∈ range (2*e+1), p^i
  change 3^(A.factorization 3) ≤ _
  by_cases dv : 3 ∣ A
  · have m := (threeDiv hp pr dv).1
    have dm : 3 ∣ p-1 := Nat.dvd_of_mod_eq_zero (by omega)
    have nd : ¬3 ∣ p := by omega
    have h := padicValNat.pow_sub_pow (by decide : Odd 3)
      pr.one_lt dm nd (by omega : 2*e+1 ≠ 0)
    rw [one_pow] at h
    have idp : A*(p-1) = p^(2*e+1)-1 :=
      geom_sum_mul_of_one_le pr.one_lt.le _
    have hv := congrArg (fun n : ℕ => n.factorization 3) idp
    rw [Nat.factorization_mul (show A ≠ 0 from (geo_pos p e).ne') (by omega), Finsupp.add_apply,
      Nat.factorization_def _ Nat.prime_three, Nat.factorization_def _ Nat.prime_three,
      Nat.factorization_def _ Nat.prime_three, h] at hv
    have ea : A.factorization 3 = (2*e+1).factorization 3 := by
      rw [Nat.factorization_def _ Nat.prime_three,Nat.factorization_def _ Nat.prime_three]
      omega
    rw [ea]
    exact Nat.le_of_dvd (by omega) ((Nat.prime_three.pow_dvd_iff_le_factorization
      (by omega : 2*e+1 ≠ 0)).mpr le_rfl)
  · rw [Nat.factorization_eq_zero_of_not_dvd dv,pow_zero]
    omega

theorem triProduct {X : Finset ℕ} (g y : ℕ → ℕ) {B : ℕ}
    (px : ∀ p ∈ X, 3 < p ∧ Nat.Prime p) (yb : ∀ p, y p ≤ B) :
    let G := fun p => ∑ i ∈ range (2*g p+1), p^i
    3^((∏ p ∈ X, (G p)^(y p)).factorization 3) ≤ (∏ p ∈ X, (2*g p+1))^B := by
  intro G
  have eq : (∏ p ∈ X, (G p)^(y p)).factorization 3 =
      ∑ p ∈ X, y p * (G p).factorization 3 := massVal X G (fun p _ => geo_pos p (g p)) y 3
  rw [eq, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow]
  apply prod_le_prod'
  intro p t
  rw [mul_comm (y p),pow_mul]
  exact (Nat.pow_le_pow_left (triCost (px p t).1 (px p t).2 (g p)) (y p)).trans
    (Nat.pow_le_pow_right (by omega) (yb p))

theorem rowEstimate {p : ℕ} (hp : 1 < p) (e : ℕ) :
    (∑ i ∈ range (2*e+1), p^i)*(p-1) ≤ p^(2*e)*p ∧
    (∑ i ∈ range (2*e+1), p^i) ≤ 2*p^(2*e) := by
  have h : (∑ i ∈ range (2*e+1), p^i)*(p-1) + 1 = p^(2*e+1) := geom_id hp e
  rw [pow_succ] at h
  refine ⟨by omega,?_⟩
  apply le_of_mul_le_mul_right _ (by omega : 0 < p-1)
  rw [mul_assoc, mul_left_comm 2]
  exact (Nat.le_of_lt (Nat.lt_of_succ_le h.le)).trans
    (Nat.mul_le_mul_left _ (by omega))

theorem massEstimate {X : Finset ℕ} (g y : ℕ → ℕ) {B : ℕ}
    (px : ∀ p ∈ X, 1 < p) (yb : ∀ p, y p ≤ B) :
    let G := fun p => ∑ i ∈ range (2*g p+1), p^i
    (∏ p ∈ X, (G p)^(y p)) ≤ (2^B)^X.card * ∏ p ∈ X, (p^(2*g p))^(y p) := by
  intro G
  rw [← prod_const,← prod_mul_distrib]
  apply prod_le_prod'
  intro p t
  apply (Nat.pow_le_pow_left (rowEstimate (px p t) (g p)).2 (y p)).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (yb p))

-- Repeat each pressure bound B times to select a small prime even with weights.
theorem weightedSmall {X : Finset ℕ} (g y : ℕ → ℕ) {B c d : ℕ}
    (px : ∀ p ∈ X, 1 < p) (yb : ∀ p, y p ≤ B) (cd : c < d)
    (he : c * (∏ p ∈ X, (∑ i ∈ range (2*g p+1), p^i)^(y p)) =
          d * ∏ p ∈ X, (p^(2*g p))^(y p)) :
    ∃ p ∈ X, p ≤ X.card*B*d := by
  let F := fun p => p^(2*g p)
  let G := fun p => ∑ i ∈ range (2*g p+1), p^i
  have pg : ∀ p ∈ X, G p ^ y p * (p-1)^B ≤ F p ^ y p * p^B := by
    intro p t
    have l := Nat.pow_le_pow_left (rowEstimate (px p t) (g p)).1 (y p)
    rw [mul_pow,mul_pow] at l
    rw [show (p-1)^B = (p-1)^(y p) * (p-1)^(B-y p) by
      rw [← pow_add,Nat.add_sub_of_le (yb p)],← mul_assoc]
    refine (Nat.mul_le_mul l (Nat.pow_le_pow_left (Nat.sub_le _ _) _)).trans ?_
    rw [mul_assoc,← pow_add,Nat.add_sub_of_le (yb p)]
  have pv : 0 < ∏ p ∈ X, (F p)^(y p) := prod_pos fun p t =>
    pow_pos (pow_pos (Nat.zero_lt_of_lt (px p t)) _) _
  have bd : d * (∏ p ∈ X, (p-1)^B) ≤ c * (∏ p ∈ X, p^B) := by
    apply le_of_mul_le_mul_right _ pv
    have le := prod_le_prod' pg
    rw [prod_mul_distrib,prod_mul_distrib] at le
    change c * (∏ p ∈ X, (G p)^(y p)) = d * ∏ p ∈ X, (F p)^(y p) at he
    rw [mul_right_comm d,← he,mul_assoc,mul_right_comm c (∏ p ∈ X, p^B),mul_assoc c]
    exact Nat.mul_le_mul_left c le
  let T := (X ×ˢ range B).map Nat.pairEquiv.toEmbedding
  let f := fun n : ℕ => (Nat.pairEquiv.symm n).1
  have b : d * (∏ i ∈ T, (f i-1)) ≤ c * (∏ i ∈ T, f i) := by
    simpa [T,f,prod_map,prod_product] using bd
  have mem : ∀ i ∈ T, f i ∈ X := by
    intro i hi
    obtain ⟨⟨p,j⟩,m,rfl⟩ := mem_map.mp hi
    simpa [f] using (mem_product.mp m).1
  obtain ⟨i,mi,_,le⟩ := small_key cd (fun i t => Nat.zero_lt_of_lt (px _ (mem i t))) b
  refine ⟨f i,mem i mi,?_⟩
  exact le.trans ((Nat.div_le_self _ _).trans (by simp [T]))

-- In an exact weighted balance choose small primes until w appears.
-- Only the degrees AWAY from w enter the bound.
theorem exactCap {w K : ℕ} (g y : ℕ → ℕ) (yw : 0 < y w)
    (yb : ∀ p, y p ≤ K) {X : Finset ℕ} {c d : ℕ}
    (hw : w ∈ X) (sz : X.card ≤ K) (cp : 0 < c) (dp : 0 < d)
    (px : ∀ p ∈ X, 1 < p ∧ 0 < g p ∧ (p ≠ w → g p ≤ K))
    (he : c * (∏ p ∈ X, (∑ i ∈ range (2*g p+1), p^i)^(y p)) =
          d * ∏ p ∈ X, (p^(2*g p))^(y p)) :
    w ≤ (K*K*d)^((2*K*K+1)^X.card) := by
  let F := fun p => p^(2*g p)
  let G := fun p => ∑ i ∈ range (2*g p+1), p^i
  have pk : 0 < K := yw.trans_le (yb w)
  suffices ∀ n : ℕ, X.card = n → w ≤ (K*K*d)^((2*K*K+1)^n) from this _ rfl
  intro n
  induction n generalizing X c d with
  | zero =>
    intro h
    have := card_pos.mpr (show X.Nonempty from ⟨w,hw⟩)
    omega
  | succ n ih =>
    intro h
    have bigger : (∏ p ∈ X, (F p)^(y p)) < ∏ p ∈ X, (G p)^(y p) :=
      massLt X w G F (fun p t => pow_pos (Nat.zero_lt_of_lt (px p t).1) _)
        (fun p t => geom_large (Nat.zero_lt_of_lt (px p t).1) (px p t).2.1) hw yw
    have cd := lt_of_mul_lt_mul_right
      ((Nat.mul_lt_mul_of_pos_left bigger cp).trans_eq he) (Nat.zero_le _)
    obtain ⟨p,t,pt⟩ := weightedSmall g y (fun p m => (px p m).1) yb cd he
    have ph : p ≤ K*K*d :=
      pt.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ sz))
    have hpos : 0 < K*K*d := by positivity
    by_cases eq : p = w
    · subst p
      exact ph.trans (Nat.le_self_pow (by positivity) _)
    have pp := Nat.zero_lt_of_lt (px p t).1
    rw [← X.mul_prod_erase (fun p => (G p)^(y p)) t,
        ← X.mul_prod_erase (fun p => (F p)^(y p)) t,← mul_assoc,← mul_assoc] at he
    have ca := card_erase_add_one t
    have bound := ih (mem_erase.mpr ⟨Ne.symm eq,hw⟩) (by omega)
      (Nat.mul_pos cp (pow_pos (geo_pos p (g p)) _))
      (Nat.mul_pos dp (pow_pos (pow_pos pp _) _))
      (fun q m => px q (mem_erase.mp m).2) he (by omega)
    have small : (F p)^(y p) ≤ (K*K*d)^(2*K*K) := by
      unfold F
      rw [← pow_mul]
      exact (Nat.pow_le_pow_left ph _).trans (Nat.pow_le_pow_right hpos
        (Nat.mul_le_mul (Nat.mul_le_mul_left 2 ((px p t).2.2 eq)) (yb p)))
    rw [pow_succ',pow_mul]
    apply bound.trans
    apply Nat.pow_le_pow_left
    rw [pow_succ',← mul_assoc]
    exact Nat.mul_le_mul_left _ small

theorem paidOffThree {Z : Finset ℕ} {w : ℕ} (g : ℕ → ℕ)
    (hw : w ∈ Z)
    (px : ∀ p ∈ Z, Nat.Prime p ∧ Odd p ∧ 0 < g p)
    (dv : (∏ p ∈ Z, ∑ i ∈ range (2*g p+1), p^i) ∣ w * ∏ p ∈ Z, p^(2*g p)) :
    let X := Z.erase 3
    let B := ∏ p ∈ X.erase w, 2*g p
    let G := fun p => ∑ i ∈ range (2*g p+1), p^i
    ∃ y : ℕ → ℕ, 0 < y w ∧ (∀ p, y p ≤ B) ∧
      ∀ q, q ≠ w → q ≠ 3 →
        (∏ p ∈ X, G p^(y p)).factorization q =
          (∏ p ∈ X, (p^(2*g p))^(y p)).factorization q := by
  intro X B G
  let D := fun p => 2*g p
  let A := fun p q => (G p).factorization q
  have sub : X ⊆ Z := erase_subset _ _
  have cap : ∀ q, q ≠ w → q ≠ 3 →
      (∑ p ∈ X, A p q) ≤ if q ∈ X then D q else 0 := by
    intro q ne nt
    have c := valuationCap Z w D G (fun p h => (px p h).1) hw
      (fun p _ => geo_pos p (g p)) dv q ne
    have cv : q ∈ X ↔ q ∈ Z := by simp [X,nt]
    simp only [cv]
    exact (sum_le_sum_of_subset sub).trans c
  obtain ⟨y,yw,yb,ye⟩ := payVector X w D A
    (by
      intro q m
      obtain ⟨ne,mem⟩ := mem_erase.mp m
      simpa only [if_pos mem] using cap q ne (mem_erase.mp mem).1)
    (fun q m => Nat.mul_pos (by decide) (px q (sub (mem_erase.mp m).2)).2.2)
  refine ⟨y,yw,yb,?_⟩
  intro q ne nt
  have eg : (∏ p ∈ X, G p^(y p)).factorization q = ∑ p ∈ X, y p * A p q :=
    massVal X G (fun p _ => geo_pos p (g p)) y q
  have ef : (∏ p ∈ X, (p^(2*g p))^(y p)).factorization q =
      if q ∈ X then D q * y q else 0 :=
    massPrime X D (fun p t => (px p (sub t)).1) y q
  rw [eg,ef]
  split
  · rename_i h
    exact ye q (mem_erase.mpr ⟨ne,h⟩)
  · rename_i h
    have z := cap q ne nt
    rw [if_neg h] at z
    apply Nat.eq_zero_of_le_zero
    calc
      _ ≤ ∑ p ∈ X, B * A p q := sum_le_sum (fun p _ => Nat.mul_le_mul_right _ (yb p))
      _ = 0 := by rw [← mul_sum,Nat.eq_zero_of_le_zero z,mul_zero]

theorem triPowerEq {M N w : ℕ} (pm : 0 < M)
    (tm : M.factorization 3 = 0)
    (eq : ∀ q, q ≠ w → q ≠ 3 → N.factorization q = M.factorization q) :
    ∀ q, q ≠ w → N.factorization q = (3^(N.factorization 3) * M).factorization q := by
  intro q ne
  rw [Nat.factorization_mul (by positivity) pm.ne', Finsupp.add_apply,
    Nat.prime_three.factorization_pow, Finsupp.single_apply]
  by_cases h : q = 3
  · subst q
    simp [tm]
  · simp [Ne.symm h,eq q ne h]

theorem spareCap {X : Finset ℕ} {w K : ℕ} (g y : ℕ → ℕ)
    (hw : w ∈ X) (sz : X.card ≤ K)
    (px : ∀ p ∈ X, 3 < p ∧ Nat.Prime p ∧ 0 < g p ∧ (p ≠ w → g p ≤ K))
    (yw : 0 < y w) (yb : ∀ p, y p ≤ K)
    (eq : ∀ q, q ≠ w → q ≠ 3 →
      (∏ p ∈ X, (∑ i ∈ range (2*g p+1), p^i)^(y p)).factorization q =
        (∏ p ∈ X, (p^(2*g p))^(y p)).factorization q) :
    let L := ∏ p ∈ X, (2*g p+1)
    let C := (K*K*(2^K)^K)^((2*K*K+1)^K)
    w ≤ C ∨ w ≤ L^K := by
  intro L C
  let F := fun p => p^(2*g p)
  let G := fun p => ∑ i ∈ range (2*g p+1), p^i
  let M := ∏ p ∈ X, (F p)^(y p)
  let N := ∏ p ∈ X, (G p)^(y p)
  let r := 3^(N.factorization 3)
  have fp : ∀ p ∈ X, 0 < F p := fun p t => pow_pos (px p t).2.1.pos _
  have mp : 0 < M := prod_pos fun p t => pow_pos (fp p t) _
  have mn : M < N := massLt X w G F fp
    (fun p t => geom_large (px p t).2.1.pos (px p t).2.2.1) hw yw
  have nt : 3 ∉ X := by intro t; exact lt_irrefl 3 (px 3 t).1
  have mt : M.factorization 3 = 0 := by
    have e := massPrime X (fun p => 2*g p) (fun p t => (px p t).2.1) y 3
    rw [if_neg nt] at e
    exact e
  have same : ∀ q, q ≠ w → N.factorization q = (r*M).factorization q :=
    triPowerEq mp mt eq
  have wp := (px w hw).2.1
  have rp : 0 < r := by unfold r; positivity
  have kp := yw.trans_le (yb w)
  have high : N ≤ (2^K)^K*M :=
    (massEstimate g y (fun p t => (px p t).2.1.one_lt) yb).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) sz))
  have h0 : (2^K)^K ≤ K*K*(2^K)^K := Nat.le_mul_of_pos_left _ (by positivity)
  rcases lt_trichotomy N (r*M) with h|h|h
  · right
    have u := onlySurplus w wp (mp.trans mn) h (fun q ne => (same q ne).symm)
    have v := (Nat.mul_le_mul_left w mn.le).trans u
    exact (le_of_mul_le_mul_right v mp).trans
      (triProduct g y (fun p t => ⟨(px p t).1,(px p t).2.1⟩) yb)
  · left
    have e := exactCap g y yw yb hw sz (by decide : 0 < 1) rp
      (fun p t => ⟨(px p t).2.1.one_lt,(px p t).2.2⟩) (by rw [one_mul]; exact h)
    have rb : r ≤ (2^K)^K := le_of_mul_le_mul_right (h.symm.le.trans high) mp
    exact e.trans ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ rb) _).trans
      (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by omega) sz)))
  · left
    have u := onlySurplus w wp (Nat.mul_pos rp mp) h same
    have v := (Nat.mul_le_mul_left w (Nat.le_mul_of_pos_left M rp)).trans (u.trans high)
    exact (le_of_mul_le_mul_right v mp).trans (h0.trans (Nat.le_self_pow (by positivity) _))

theorem growthCut {a n : ℕ} (ap : 0 < a) (h : 2^a ≤ a^n) :
    a < (2*n+1)^2 := by
  let m := Nat.sqrt a
  have lo : m*m ≤ a := Nat.sqrt_le a
  have hi : a < (m+1)*(m+1) := Nat.lt_succ_sqrt a
  have me : m+1 ≤ 2^m := Nat.lt_two_pow_self
  have ae : a ≤ 2^(2*m) := by
    rw [two_mul,pow_add]
    exact hi.le.trans (Nat.mul_le_mul me me)
  have z := h.trans (Nat.pow_le_pow_left ae n)
  rw [← pow_mul] at z
  have et := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp z
  have bound : m ≤ 2*n := by nlinarith
  rw [pow_two]
  exact hi.trans_le (Nat.mul_le_mul (by omega) (by omega))

theorem twoPins {a d w K : ℕ} (ap : 0 < a) (kp : 0 < K)
    (aq : 3^(2*a) ≤ w * ((2*d+1)*K))
    (db : d ≤ K*(6*(a+K)+10)^K)
    (wb : w ≤ (K*K*(2^K)^K)^((2*K*K+1)^K) ∨ w ≤ ((2*d+1)*K)^K) :
    a ≤ (K+K+K*K)*(2*K*K+1)^K + (2*((2*K+1)*(K+1))+1)^2 + (6*K+16)^2 := by
  let V := (K+K+K*K)*(2*K*K+1)^K
  let t := (2*d+1)*K
  by_cases lag : a ≤ V
  · exact lag.trans (by unfold V; omega)
  by_cases small : a ≤ (6*K+16)^2
  · omega
  have hV : (K*K*(2^K)^K)^((2*K*K+1)^K) ≤ 2^a := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_ge lag))
    unfold V
    rw [pow_mul, pow_add, pow_add, pow_mul]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.lt_two_pow_self.le) (Nat.lt_two_pow_self.le))) _
  have wp : w ≤ 2^a*t^K := by
    have tp : 0 < t := by unfold t; positivity
    rcases wb with l|l
    · exact (l.trans hV).trans (Nat.le_mul_of_pos_right _ (by positivity))
    · exact l.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have tp : 2^a ≤ t^(K+1) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2^a)
    rw [← pow_add, ← two_mul, pow_succ t, ← mul_assoc]
    exact (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans
      (aq.trans (Nat.mul_le_mul_right _ wp))
  let H := 6*(a+K)+10
  have hg : H ≤ a^2 := by
    unfold H
    have l : 6*K+16 < a := by nlinarith
    nlinarith
  have hb : t ≤ a^(2*K+1) := by
    have pl : 1 ≤ H^K := Nat.one_le_pow _ _ (by unfold H; omega)
    have step : 2*d+1 ≤ (2*K+1)*H^K := by
      change d ≤ K*H^K at db
      nlinarith
    unfold t
    refine (Nat.mul_le_mul_right K step).trans ?_
    rw [mul_right_comm,pow_succ',pow_mul]
    exact Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left hg _)
  have fin := tp.trans (Nat.pow_le_pow_left hb (K+1))
  rw [← pow_mul] at fin
  have := growthCut ap fin
  omega

-- Delete 3 entirely, keeping the exact amount s which the other rows pay to it.
theorem stripThree {a w b N D : ℕ} (np : 0 < N) (dp : 0 < D) (nd : ¬3 ∣ D)
    (pw : Nat.Prime w) (hw : 3 < w) (bp : 0 < b) (bl : b < w)
    (he : b*((∑ i ∈ range (2*a+1), 3^i)*N) = w*(3^(2*a)*D)) :
    let s := N.factorization 3
    s ≤ 2*a ∧ 3^(2*a) ≤ w*3^s ∧
      ∃ c : ℕ, 0 < c ∧ c < w ∧
       (N / 3^s)*(∑ i ∈ range (2*a+1), 3^i)*c = w*D := by
  intro s
  let R : ℕ := ∑ i ∈ range (2*a+1), 3^i
  have rp : 0 < R := geo_pos 3 a
  have nt : ¬3 ∣ w := by
    intro v
    rcases (Nat.dvd_prime pw).mp v with t|t <;> omega
  have nt' : ¬3 ∣ R := geomNondiv Nat.prime_three a
  have val : b.factorization 3 + s = 2*a := by
    change b*(R*N) = w*(3^(2*a)*D) at he
    have h := congrArg (fun m : ℕ => m.factorization 3) he
    rw [Nat.factorization_mul bp.ne' (Nat.mul_pos rp np).ne',
      Nat.factorization_mul rp.ne' np.ne',
      Nat.factorization_mul pw.ne_zero (by positivity),
      Nat.factorization_mul (by positivity) dp.ne',
      Nat.prime_three.factorization_pow] at h
    simpa [Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nt,
      Nat.factorization_eq_zero_of_not_dvd nt',Nat.factorization_eq_zero_of_not_dvd nd,s] using h
  have l : 3^(b.factorization 3) ∣ b :=
    (Nat.prime_three.pow_dvd_iff_le_factorization bp.ne').mpr le_rfl
  have r : 3^s ∣ N := (Nat.prime_three.pow_dvd_iff_le_factorization np.ne').mpr le_rfl
  have pb : 3^(2*a) ≤ w*3^s := by
    rw [← val, pow_add]
    exact Nat.mul_le_mul_right _ ((Nat.le_of_dvd bp l).trans bl.le)
  refine ⟨by omega,pb,?_⟩
  obtain ⟨c,hc⟩ := l
  have cp : 0 < c := Nat.pos_of_dvd_of_pos (dvd_of_mul_left_eq _ hc.symm) bp
  have cb : c ≤ b := Nat.le_of_dvd bp (dvd_of_mul_left_eq _ hc.symm)
  refine ⟨c,cp,cb.trans_lt bl,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^(2*a))
  change 3^(2*a)*(N / 3^s * R * c) = _
  calc
    _ = (3^(b.factorization 3)*c)*(R*(N / 3^s * 3^s)) := by rw [← val,pow_add]; ring
    _ = b*(R*N) := by rw [Nat.div_mul_cancel r,← hc]
    _ = 3^(2*a)*(w*D) := he.trans (by ring)

theorem criticalLength {a s : ℕ} (ap : 0 < a) (sa : s ≤ 2*a) :
    ∃ n : ℕ, 1 < n ∧ s < n ∧ n ≤ 2*a+1 ∧ Odd n ∧
      (∀ m : ℕ, m ∣ n → 1 < m → m < n → m ≤ s) ∧
      3^s < (∑ i ∈ range n, 3^i) ∧
      (∑ i ∈ range n, 3^i) ∣ (∑ i ∈ range (2*a+1), 3^i) := by
  have hx : ∃ n : ℕ, 1 < n ∧ s < n ∧ n ∣ 2*a+1 := ⟨2*a+1,by omega,by omega,dvd_refl _⟩
  let n := Nat.find hx
  obtain ⟨hn,hs,hd⟩ := Nat.find_spec hx
  change 1 < n at hn
  change s < n at hs
  change n ∣ 2*a+1 at hd
  have od : Odd n := (show Odd (2*a+1) from ⟨a,rfl⟩).of_dvd_nat hd
  refine ⟨n,hn,hs,Nat.le_of_dvd (by omega) hd,od,?_,?_,?_⟩
  · intro m d big lt
    by_contra! h
    exact lt.not_ge (Nat.find_min' hx ⟨big,h,d.trans hd⟩)
  · obtain ⟨j,hj⟩ := od
    rw [hj]
    exact (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : s ≤ 2*j)).trans_lt
      (geom_large (by decide : 0 < 3) (by omega))
  · apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3-1)
    rw [mul_comm (3-1),mul_comm (3-1),
      geom_sum_mul_of_one_le (by decide : 1 ≤ 3),geom_sum_mul_of_one_le (by decide : 1 ≤ 3)]
    exact Nat.pow_sub_one_dvd_pow_sub_one 3 hd

theorem twoBounds {Z : Finset ℕ} {w b : ℕ} (g : ℕ → ℕ)
    (hw : w ∈ Z) (hw3 : 3 < w) (ht : 3 ∈ Z)
    (px : ∀ p ∈ Z, Nat.Prime p ∧ Odd p ∧ 0 < g p)
    (bp : 0 < b) (bl : b < w) (bo : Odd b)
    (he : b*(∏ p ∈ Z, ∑ i ∈ range (2*g p+1), p^i) = w*∏ p ∈ Z, p^(2*g p)) :
    let X := Z.erase 3
    let N := ∏ p ∈ X, ∑ i ∈ range (2*g p+1), p^i
    let D := ∏ p ∈ X, p^(2*g p)
    let s := N.factorization 3
    let K := X.card + ∏ p ∈ X.erase w, (2*g p+1)
    let A := (K+K+K*K)*(2*K*K+1)^K + (2*((2*K+1)*(K+1))+1)^2 + (6*K+16)^2
    let J := A + K + K*(6*(A+K)+10)^K
    g 3 ≤ A ∧ (∀ p ∈ Z, g p ≤ J) ∧ s ≤ 2*g 3 ∧
    (N / 3^s)*(∑ i ∈ range (2*g 3+1), 3^i) ∣ w*D := by
  intro X N D s K A J
  let L := ∏ p ∈ X.erase w, (2*g p+1)
  have lp : 0 < L := prod_pos (by intros; omega)
  have sz : X.card ≤ K := Nat.le_add_right _ _
  have lk : L ≤ K := Nat.le_add_left _ _
  have kp := lp.trans_le lk
  have zc := card_erase_add_one ht
  change X.card+1 = Z.card at zc
  have zk : Z.card ≤ K := by change Z.card ≤ X.card+L; omega
  have sub : X ⊆ Z := erase_subset _ _
  have wx : w ∈ X := mem_erase.mpr ⟨hw3.ne',hw⟩
  have xp : ∀ p ∈ X, 3 < p ∧ Nat.Prime p ∧ 0 < g p := by
    intro p t
    obtain ⟨pr,od,gp⟩ := px p (sub t)
    have ne := (mem_erase.mp t).1
    have mn := pr.two_le
    obtain ⟨i,hi⟩ := od
    exact ⟨by omega,pr,gp⟩
  have xl : ∀ p ∈ X, p ≠ w → g p ≤ K := by
    intro p t ne
    have v : 2*g p+1 ≤ L := single_le_prod' (f:=fun r => 2*g r+1)
      (by intros; omega) (mem_erase.mpr ⟨ne,t⟩)
    omega
  have ages : g w ≤ K*(6*(g 3+K)+10)^K := by
    have e : ∀ p ∈ Z.erase w, g p ≤ (g 3+K)+1 := by
      intro p t
      obtain ⟨ne,m⟩ := mem_erase.mp t
      by_cases h : p = 3
      · rw [h]; omega
      have := xl p (mem_erase.mpr ⟨h,m⟩) ne
      omega
    exact (startAge g hw px he bp bl bo e).trans (Nat.mul_le_mul zk
      (Nat.pow_le_pow_right (by omega) ((card_le_card (erase_subset w Z)).trans zk)))
  have nz : 0 < N := prod_pos fun p _ => geo_pos p (g p)
  have dz : 0 < D := prod_pos fun p t => pow_pos (xp p t).2.1.pos _
  have nd : ¬3 ∣ D := by
    intro t
    have m : 3 ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,t,dz.ne'⟩
    have ef : D.primeFactors = X := productSupport (g:=g) (fun p t => (xp p t).2)
    rw [ef] at m
    exact notMem_erase _ _ m
  have row : b*((∑ i ∈ range (2*g 3+1), 3^i)*N) = w*(3^(2*g 3)*D) := by
    rw [← Z.mul_prod_erase (fun p => ∑ i ∈ range (2*g p+1), p^i) ht,
      ← Z.mul_prod_erase (fun p => p^(2*g p)) ht] at he
    exact he
  obtain ⟨st,at3,c,_,_,hc⟩ := stripThree nz dz nd (px w hw).1 hw3 bp bl row
  have tr : 3^s ≤ (2*g w+1)*K := by
    have u := triProduct (X:=X) g (fun _ => 1) (B:=1)
      (fun p t => ⟨(xp p t).1,(xp p t).2.1⟩) (fun _ => le_rfl)
    simp only [pow_one] at u
    apply u.trans
    rw [← X.mul_prod_erase (fun p => 2*g p+1) wx]
    exact Nat.mul_le_mul_left _ lk
  have dv : (∏ p ∈ Z, ∑ i ∈ range (2*g p+1), p^i) ∣ w*∏ p ∈ Z, p^(2*g p) :=
    ⟨b,he.symm.trans (mul_comm _ _)⟩
  obtain ⟨y,yw,yb,ye⟩ := paidOffThree g hw px dv
  have bK : (∏ p ∈ X.erase w, 2*g p) ≤ K :=
    (prod_le_prod' (fun p _ => Nat.le_succ (2*g p))).trans lk
  have cap := spareCap g y wx sz
    (fun p t => ⟨(xp p t).1,(xp p t).2.1,(xp p t).2.2,xl p t⟩)
    yw (fun p => (yb p).trans bK) ye
  have aa : g 3 ≤ A := by
    apply twoPins (px 3 ht).2.2 kp (at3.trans (Nat.mul_le_mul_left w tr)) ages
    rcases cap with left|right
    · exact Or.inl left
    · right
      apply right.trans
      apply Nat.pow_le_pow_left
      rw [← X.mul_prod_erase (fun p => 2*g p+1) wx]
      exact Nat.mul_le_mul_left _ lk
  refine ⟨aa,?_,st,⟨c,hc.symm⟩⟩
  intro p t
  by_cases h : p = 3
  · rw [h]; unfold J; omega
  by_cases r : p = w
  · rw [r]
    have b' : g w ≤ K*(6*(A+K)+10)^K :=
      ages.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    unfold J
    omega
  have := xl p (mem_erase.mpr ⟨h,t⟩) r
  unfold J
  omega

theorem projectedNumerators {M R w D : ℕ} (mp : 0 < M) (dp : 0 < D)
    (pw : Nat.Prime w) (big : D < M*R) (div : M*R ∣ w*D) :
    let V := D / Nat.gcd M D
    (M ∣ D ∧ R / Nat.gcd R V = w) ∨
    (M / Nat.gcd M D = w ∧ R ∣ V) := by
  intro V
  let z := Nat.gcd M D
  let U := M / z
  have zp : 0 < z := Nat.gcd_pos_of_pos_left D mp
  have un : U*z = M := Nat.div_mul_cancel (Nat.gcd_dvd_left M D)
  have vn : V*z = D := Nat.div_mul_cancel (Nat.gcd_dvd_right M D)
  have up : 0 < U := Nat.div_pos (Nat.le_of_dvd mp (Nat.gcd_dvd_left M D)) zp
  have vp : 0 < V := Nat.div_pos (Nat.le_of_dvd dp (Nat.gcd_dvd_right M D)) zp
  have co : Nat.Coprime U V := Nat.coprime_div_gcd_div_gcd zp
  have d : U*R ∣ w*V := by
    apply Nat.dvd_of_mul_dvd_mul_right zp
    rw [mul_right_comm U,un,mul_assoc w,vn]
    exact div
  have uw := co.dvd_of_dvd_mul_right ((dvd_mul_right U R).trans d)
  rcases (Nat.dvd_prime pw).mp uw with u|u
  · left
    have mz : z = M := by simpa [u] using un
    refine ⟨mz ▸ Nat.gcd_dvd_right M D,?_⟩
    rw [u,one_mul] at d
    have gt : V < R := by
      apply lt_of_mul_lt_mul_right _ zp.le
      rw [vn,mul_comm R,mz]
      exact big
    have rp := vp.trans gt
    have pc := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left V rp)
    have h : R / R.gcd V ∣ w := by
      apply pc.dvd_of_dvd_mul_right
      apply Nat.dvd_of_mul_dvd_mul_right (Nat.gcd_pos_of_pos_left V rp)
      rw [Nat.div_mul_cancel (Nat.gcd_dvd_left R V),mul_assoc,
        Nat.div_mul_cancel (Nat.gcd_dvd_right R V)]
      exact d
    refine ((Nat.dvd_prime pw).mp h).resolve_left ?_
    intro eq
    have hh := Nat.div_mul_cancel (Nat.gcd_dvd_left R V)
    rw [eq,one_mul] at hh
    exact gt.not_ge (hh ▸ Nat.le_of_dvd vp (Nat.gcd_dvd_right R V))
  · right
    rw [u] at d
    exact ⟨u,Nat.dvd_of_mul_dvd_mul_left pw.pos d⟩

theorem largerPrime {X : Finset ℕ} {p q : ℕ} (xp : ∀ r ∈ X, 3 < r ∧ Nat.Prime r)
    (g : ℕ → ℕ) (gp : ∀ r ∈ X, 0 < g r)
    (closed : ∀ r ∈ X, ∀ t : ℕ, Nat.Prime t →
      t ∣ (∑ i ∈ range (2*g r+1), r^i) → t = 3 ∨ t ∈ X)
    (pm : p ∈ X) (qm : q ∈ X) (pq : p < q) :
    let G := fun r => ∑ i ∈ range (2*g r+1), r^i
    ∃ t ∈ X, t ≠ p ∧ t ≠ q ∧ t ∣ G p * G q := by
  intro G
  by_contra! none
  have pp := (xp p pm).2
  have pr := (xp q qm).2
  apply rowTwoEscape (xp p pm).1 pq pp pr (gp p pm) (gp q qm)
  · intro r rr rd
    rcases closed p pm r rr rd with h|h
    · exact Or.inl h
    right
    by_contra nr
    have ne : r ≠ p := by rintro rfl; exact geomNondiv pp _ rd
    exact none r h ne nr (dvd_mul_of_dvd_left rd _)
  · intro r rr rd
    rcases closed q qm r rr rd with h|h
    · exact Or.inl h
    right
    by_contra nr
    have ne : r ≠ q := by rintro rfl; exact geomNondiv pr _ rd
    exact none r h nr ne (dvd_mul_of_dvd_right rd _)

theorem rowProfile {X : Finset ℕ} {w : ℕ} (g : ℕ → ℕ) (hw : w ∈ X)
    (px : ∀ p ∈ X, 3 < p ∧ Nat.Prime p ∧ 0 < g p)
    (closed : ∀ r ∈ X, ∀ t : ℕ, Nat.Prime t →
      t ∣ (∑ i ∈ range (2*g r+1), r^i) → t = 3 ∨ t ∈ X) :
    let G := fun p => ∑ i ∈ range (2*g p+1), p^i
    3 ≤ X.card ∧
    (∀ p ∈ X, 3 < p ∧ Nat.Prime p ∧ 0 < g p ∧
      ∃ q ∈ X, orderOf (p : ZMod q) = 2*g p+1) ∧
    (∀ p ∈ X, ∀ q ∈ X, p < q → ∃ r ∈ X, r ≠ p ∧ r ≠ q ∧ r ∣ G p * G q) := by
  intro G
  have esc := fun p (pm : p ∈ X) q (qm : q ∈ X) (l : p < q) =>
    largerPrime (fun r t => ⟨(px r t).1,(px r t).2.1⟩) g
      (fun r t => (px r t).2.2) closed pm qm l
  have ord (p : ℕ) (t : p ∈ X) :
      ∃ q ∈ X, q ≠ p ∧ orderOf (p : ZMod q) = 2*g p+1 := by
    have gp := (px p t).2.2
    obtain ⟨q,pr,big,eq,d⟩ := forcedOrder (px p t).1.le (show Odd (2*g p+1) from ⟨_,rfl⟩)
      (by omega : 1 < 2*g p+1) (dvd_refl _)
    have ne : q ≠ p := by rintro rfl; exact geomNondiv pr _ d
    exact ⟨q,(closed p t q pr d).resolve_left big.ne',ne,eq⟩
  refine ⟨?_,?_,esc⟩
  · obtain ⟨q,t,ne,_⟩ := ord w hw
    obtain ⟨r,u,rw',rq⟩ : ∃ r ∈ X, r ≠ w ∧ r ≠ q := by
      rcases lt_or_gt_of_ne ne with l|l
      · obtain ⟨r,u,h,i,_⟩ := esc q t w hw l
        exact ⟨r,u,i,h⟩
      · obtain ⟨r,u,h,i,_⟩ := esc w hw q t l
        exact ⟨r,u,h,i⟩
    have eq1 := card_erase_add_one hw
    have eq2 := card_erase_add_one (show q ∈ X.erase w from mem_erase.mpr ⟨ne,t⟩)
    have z : r ∈ (X.erase w).erase q := mem_erase.mpr ⟨rq,mem_erase.mpr ⟨rw',u⟩⟩
    have := card_pos.mpr ⟨r,z⟩
    omega
  · intro p t
    obtain ⟨q,u,_,eq⟩ := ord p t
    exact ⟨(px p t).1,(px p t).2.1,(px p t).2.2,q,u,eq⟩

theorem closeRows (first : H1) (second : H2) {Z : Finset ℕ} {w b : ℕ} (g : ℕ → ℕ)
    (hw : w ∈ Z) (hw3 : 3 < w) (ht : 3 ∈ Z)
    (px : ∀ p ∈ Z, Nat.Prime p ∧ Odd p ∧ 0 < g p)
    (bp : 0 < b) (bl : b < w) (bo : Odd b)
    (he : b*(∏ p ∈ Z, ∑ i ∈ range (2*g p+1), p^i) = w*∏ p ∈ Z, p^(2*g p))
    (bound : ∀ j : ℕ, (∀ p ∈ Z, g p ≤ j) →
      (∏ p ∈ Z, ∑ i ∈ range (2*g p+1), p^i) ≤ 3^((2*j+2)^Z.card)) :
    False := by
  let X := Z.erase 3
  let G := fun p => ∑ i ∈ range (2*g p+1), p^i
  let N := ∏ p ∈ X, G p
  let D := ∏ p ∈ X, p^(2*g p)
  let s := N.factorization 3
  let M := N / 3^s
  let V := D / Nat.gcd M D
  let K := X.card + ∏ p ∈ X.erase w, (2*g p+1)
  let A := (K+K+K*K)*(2*K*K+1)^K + (2*((2*K+1)*(K+1))+1)^2 + (6*K+16)^2
  let J := A + K + K*(6*(A+K)+10)^K
  have sub : X ⊆ Z := erase_subset _ _
  have wx : w ∈ X := mem_erase.mpr ⟨hw3.ne',hw⟩
  have xp : ∀ p ∈ X, 3 < p ∧ Nat.Prime p ∧ 0 < g p := by
    intro p t
    obtain ⟨pr,od,gp⟩ := px p (sub t)
    have ne := (mem_erase.mp t).1
    have mn := pr.two_le
    obtain ⟨i,hi⟩ := od
    exact ⟨by omega,pr,gp⟩
  have closed : ∀ p ∈ Z, ∀ q, Nat.Prime q → q ∣ G p → q ∈ Z :=
    (supportInfo g hw px he).2.1
  obtain ⟨sz,prof,esc⟩ := rowProfile g wx xp (by
    intro p t q pr d
    by_cases eq : q = 3
    · exact Or.inl eq
    · exact Or.inr (mem_erase.mpr ⟨eq,closed p (sub t) q pr d⟩))
  obtain ⟨aB,gB,st,dv⟩ := twoBounds g hw hw3 ht px bp bl bo he
  change g 3 ≤ A at aB
  change ∀ p ∈ Z, g p ≤ J at gB
  change s ≤ 2*g 3 at st
  have dpos : 0 < D := prod_pos fun p t => pow_pos (xp p t).2.1.pos _
  have dn : D < N := prod_lt_prod_of_nonempty (fun p t => pow_pos (xp p t).2.1.pos _)
    (fun p t => geom_large (xp p t).2.1.pos (xp p t).2.2) ⟨w,wx⟩
  have nz := dpos.trans dn
  have hprod : M * 3^s = N := Nat.div_mul_cancel
    ((Nat.prime_three.pow_dvd_iff_le_factorization nz.ne').mpr le_rfl)
  have mp : 0 < M := Nat.pos_of_dvd_of_pos (dvd_of_mul_right_eq _ hprod) nz
  have db : D ≤ 3^((2*J+2)^(X.card+1)) := by
    rw [show X.card+1=Z.card from card_erase_add_one ht]
    exact (dn.le.trans (Nat.le_of_dvd (prod_pos (fun p _ => geo_pos p (g p)))
      (prod_dvd_prod_of_subset X Z G sub))).trans (bound J gB)
  obtain ⟨n,hn,hs,na,od,minimal,rg,dr⟩ := criticalLength (px 3 ht).2.2 st
  let R : ℕ := ∑ i ∈ range n, 3^i
  have nB : n ≤ 2*A+1 := by omega
  have rd : M*R ∣ w*D := (mul_dvd_mul_left M dr).trans dv
  have big : D < M*R := dn.trans (hprod.symm.trans_lt (Nat.mul_lt_mul_of_pos_left rg mp))
  obtain ⟨q,pr,qt,ord,d⟩ := forcedOrder (by decide : 3 ≤ 3) od hn (dvd_refl _)
  have qm : q ∈ X := mem_erase.mpr ⟨qt.ne',closed 3 ht q pr (d.trans dr)⟩
  push_cast at ord
  have gw := gB w hw
  unfold J A K at gw db
  unfold A K at nB
  rcases projectedNumerators mp dpos (px w hw).1 big rd with ⟨md,eq⟩|⟨eq,rv⟩
  · change R / Nat.gcd R V = w at eq
    have test := first X g sz prof esc md q qm
    dsimp only at test
    rw [ord] at test
    rw [← eq] at nB gw db wx
    exact test hn hs od minimal nB gw db wx
  · change M / Nat.gcd M D = w at eq
    rw [← eq] at nB gw db wx
    have test := second X g sz prof esc wx q qm
    dsimp only at test
    rw [ord] at test
    exact test hn hs od minimal nB gw db rv

theorem main : H1 → H2 → OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro first second a ha es pos
  let G (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
  let pair (g : ℕ → ℕ) (Z : Finset ℕ) : ℕ × ℕ :=
    (∏ p ∈ Z, G p (g p), ∏ p ∈ Z, p^(2*g p))
  let move := fun (z : ℕ × ℕ) (e : ℕ) =>
    let S := z.1.primeFactors \ z.2.primeFactors
    if h : S.Nonempty then
      let p := S.min' h
      (z.1 * G p e, z.2 * p^(2*e))
    else z
  let z := es.foldl move (G 3 a, 3^(2*a))
  let w := z.1 / Nat.gcd z.1 z.2
  intro _ _ _ _ _ _ card big _ _ _ mem
  change z.2.primeFactors.card = es.length + 1 at card
  change 3 < w at big
  change w ∈ z.2.primeFactors at mem
  obtain ⟨Z,g,sub,px,eq,bound⟩ := unpackWord es pos {3} (fun _ => a) (by
    intro p hp
    rw [mem_singleton] at hp
    subst p
    exact ⟨Nat.prime_three,by decide,ha⟩)
  have ini : pair (fun _ => a) {3} = (G 3 a, 3^(2*a)) := by simp [pair]
  change es.foldl move (pair (fun _ => a) {3}) = pair g Z at eq
  rw [ini] at eq
  change z = pair g Z at eq
  have sup : z.2.primeFactors = Z := by
    rw [eq]
    exact productSupport (g:=g) (fun p t => ⟨(px p t).1,(px p t).2.2⟩)
  rw [sup] at card mem
  have wt : w = (pair g Z).1 / Nat.gcd (pair g Z).1 (pair g Z).2 := by
    unfold w
    rw [eq]
  obtain ⟨b,bp,bl,bo,he⟩ := getBalance g mem px wt
  apply closeRows first second g mem big (sub (mem_singleton_self _)) px bp bl bo he
  intro j hi
  obtain ⟨lo,h⟩ := bound j hi
  have aj : a ≤ j := lo 3 (mem_singleton_self 3)
  change (pair g Z).1 ≤ (pair (fun _ => a) {3}).1 ^ ((2*j+2)^es.length) at h
  rw [ini] at h
  apply h.trans
  rw [card,pow_succ',pow_mul 3 (2*j+2)]
  exact Nat.pow_le_pow_left ((geo_lt (by decide : 1 < 3) a).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega : 2*a+1 ≤ 2*j+2))) _

end OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

