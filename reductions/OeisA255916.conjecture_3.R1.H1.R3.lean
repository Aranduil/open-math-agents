import OMAReductions.R_OeisA255916_conjecture_3_R1

-- Credit: @kumagi
-- Source: https://oeis.org/A255916, conjecture (ii), sufficiency.
/-! Sieve the residuals by the odd exponents in their prime factorizations.
For the two long rows an obstruction needs a prime at which -3 or -6
is nonsquare. We prove that it suffices to sieve up to the square root. For higher rows we sieve a two-dimensional set of indices. -/

namespace OMA.R_OeisA255916_conjecture_3_R1_H1_R3
open OeisA255916

/-- A triangular slice survives the inert-prime sieve. -/
def H1 : Prop :=
  ∀ k : ℕ, (3,k) ∈ sunPolygonalPairsSet2 → ∀ n : ℕ,
    ∃ y r : ℕ, n = r + Nat.polygonalNumber k y ∧
      ∀ p : ℕ, p.Prime → p^2 ≤ 6*r+1 → Odd ((6*r+1).factorization p) → IsSquare (-3 : ZMod p)

/-- The analogous sieve with discriminant -24. -/
def H2 : Prop :=
  ∀ k : ℕ, (4,k) ∈ sunPolygonalPairsSet2 → ∀ n : ℕ,
    ∃ y r : ℕ, n = r + Nat.polygonalNumber k y ∧
      ∀ p : ℕ, p.Prime → p^2 ≤ 24*r+1 → Odd ((24*r+1).factorization p) → IsSquare (-6 : ZMod p)

/-- For higher rows the sieve runs over pairs of nonnegative indices. -/
def H3 : Prop :=
  ∀ j k : ℕ, (j,k) ∈ sunPolygonalPairsSet2 → 5 ≤ j → ∀ n : ℕ,
    ∃ x y r : ℕ, n = r + Nat.polygonalNumber j x + Nat.polygonalNumber k y ∧
      ∀ p : ℕ, p.Prime → ¬ Odd ((24*r+1).factorization p)

-- The following binary descent and index conversion (descend through row4)
-- are due to @Zihanbubu. Source: https://github.com/lefttosolve2/open-math-agents/pull/298187

theorem descend (A B C : ℤ) (ha : 0 < A)
    (hd : 0 < A*C-B^2) (hu : A*C-B^2 ≤ 6) :
    ∃ x y : ℤ, 0 < A*x^2+2*B*x*y+C*y^2 ∧ A*x^2+2*B*x*y+C*y^2 ≤ 2 := by
  induction h : A.toNat using Nat.strong_induction_on generalizing A B C with
  | h n ih =>
    by_cases small : A ≤ 2
    · exact ⟨1,0,by simpa,by simpa⟩
    let k := (2*B+A)/(2*A)
    let R := B-k*A
    let D := A*k^2-2*B*k+C
    have det : A*D-R^2 = A*C-B^2 := by dsimp [D,R]; ring
    have e : 2*B+A = (2*B+A)%(2*A)+2*A*k := (Int.emod_add_mul_ediv _ _).symm
    have l := Int.emod_nonneg (2*B+A) (show 2*A ≠ 0 by omega)
    have u := Int.emod_lt_of_pos (2*B+A) (show 0 < 2*A by omega)
    have low : 0 ≤ A+2*R := by dsimp [R]; linarith
    have high : 0 ≤ A-2*R := by dsimp [R]; linarith
    have dp : 0 < D := by
      by_contra! h0
      nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le h0]
    have lt : D < A := by
      by_contra! h0
      nlinarith [mul_nonneg low high, mul_le_mul_of_nonneg_left h0 ha.le,
        show 3 ≤ A by omega]
    obtain ⟨x,y,hx,hy⟩ := ih D.toNat (by omega) D R A dp
      (by rw [mul_comm D,det];exact hd) (by rw [mul_comm D,det];exact hu) rfl
    refine ⟨y-k*x,x,?_⟩
    rw [show A*(y-k*x)^2+2*B*(y-k*x)*x+C*x^2 = D*x^2+2*R*x*y+A*y^2 by
      dsimp [D,R];ring]
    exact ⟨hx,hy⟩

theorem mod3 (x : ℤ) : x^2%3=0 ∨ x^2%3=1 := by
  rw [pow_two,Int.mul_emod]
  have h := Int.emod_nonneg x (by decide : (3:ℤ) ≠ 0)
  have k := Int.emod_lt_of_pos x (by decide : (0:ℤ) < 3)
  interval_cases x%3 <;> decide

theorem normRep (N d : ℤ) (hp : 0 < N) (h : N%3=1) (hd : d=3 ∨ d=6)
    (cert : ∃ s q t : ℤ, 0 < q ∧ N=s^2*q ∧ q ∣ t^2+d) :
    ∃ u v : ℤ, u^2+d*v^2=N := by
  obtain ⟨s,q,t,hq,r,c,hc⟩ := cert
  obtain ⟨x,y,lo,hi⟩ := descend q t c hq (by omega) (by omega)
  let u := s*(q*x+t*y)
  let v := s*y
  have en : u^2+d*v^2=N*(q*x^2+2*t*x*y+c*y^2) := by
    dsimp [u,v]
    rw [r]
    linear_combination s^2*y^2*hc
  refine ⟨u,v,?_⟩
  rcases show q*x^2+2*t*x*y+c*y^2=1 ∨ q*x^2+2*t*x*y+c*y^2=2 by omega with e|e
  · simpa [e] using en
  rw [e] at en
  have := mod3 u
  rcases hd with rfl|rfl <;> omega

theorem sign6 (u : ℤ) (h : u^2%6=1) : ∃ z : ℤ, (6*z-1)^2=u^2 := by
  rw [pow_two, Int.mul_emod] at h
  have ok : u%6=1 ∨ u%6=5 := by
    have l := Int.emod_nonneg u (by decide : (6:ℤ) ≠ 0)
    have k := Int.emod_lt_of_pos u (by decide : (0:ℤ) < 6)
    interval_cases u%6 <;> norm_num at *
  rcases ok with f|f
  · exact ⟨(1-u)/6,by rw [show 6*((1-u)/6)-1 = -u by omega];ring⟩
  · exact ⟨(u+1)/6,by rw [show 6*((u+1)/6)-1 = u by omega]⟩

theorem parity (u : ℤ) : u^2%2=u%2 := by
  rw [pow_two,Int.mul_emod]
  have l := Int.emod_nonneg u (by decide : (2:ℤ) ≠ 0)
  have k := Int.emod_lt_of_pos u (by decide : (0:ℤ) < 2)
  interval_cases u%2 <;> decide

theorem pentEq (z : ℤ) : 24*(Nat.generalizedPolygonalNumber 5 z : ℤ)+1=(6*z-1)^2 := by
  unfold Nat.generalizedPolygonalNumber
  rw [if_pos (by decide)]
  norm_num
  have hp : 0 ≤ 3*z^2-z := by
    rcases le_or_gt z 0 with h|h
    · nlinarith
    · nlinarith [show 1 ≤ z by omega]
  have e := parity z
  have hh : 2*((3*z^2-z)/2) = 3*z^2-z := by omega
  rw [max_eq_left (by omega)]
  linarith

theorem natForm (j x : ℕ) :
    2*(Nat.polygonalNumber j x : ℤ) = ((j-2 : ℕ) : ℤ)*x*((x:ℤ)-1)+2*x := by
  cases x with
  | zero => simp
  | succ x =>
    unfold Nat.polygonalNumber
    rw [Nat.succ_sub_one]
    have h : 2 ∣ (j-2)*(x+1)*x := by
      rw [mul_assoc]
      exact dvd_mul_of_dvd_right (by
        rcases Nat.even_or_odd x with h|h
        · exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp h) _
        · exact dvd_mul_of_dvd_left (by obtain ⟨k,hk⟩ := h; exact ⟨k+1,by omega⟩) _) _
    have eq := Nat.mul_div_cancel' h
    have eq' : 2*((((j-2)*(x+1)*x)/2 : ℕ):ℤ) = (((j-2)*(x+1)*x:ℕ):ℤ) := by exact_mod_cast eq
    push_cast at eq' ⊢
    linarith

theorem row3 (r : ℕ) (h : ∃ u v : ℤ, u^2+3*v^2=6*r+1) :
    ∃ z : ℤ, ∃ x : ℕ, Nat.generalizedPolygonalNumber 5 z + Nat.polygonalNumber 3 x=r := by
  obtain ⟨u,v,h⟩ := h
  have e : (u+3*v)^2+3*(u-v)^2=24*r+4 := by linarith
  have odd : (u-v)%2=1 := by have par := parity u; have := parity v; omega
  have e2 : (u-v)^2%2=1 := by rw [parity,odd]
  obtain ⟨z,hz⟩ := sign6 (u+3*v) (by omega)
  obtain ⟨x,hx⟩ : ∃ x : ℕ, (2*(x:ℤ)+1)^2=(u-v)^2 := by
    by_cases p : u-v ≥ 0
    · exact ⟨((u-v)/2).toNat,by rw [show 2*(((u-v)/2).toNat:ℤ)+1 = u-v by omega]⟩
    · exact ⟨((v-u)/2).toNat,by rw [show 2*(((v-u)/2).toNat:ℤ)+1 = -(u-v) by omega];ring⟩
  refine ⟨z,x,?_⟩
  have f := natForm 3 x
  norm_num at f
  have g := pentEq z
  zify
  linarith

theorem row4 (r : ℕ) (h : ∃ u v : ℤ, u^2+6*v^2=24*r+1) :
    ∃ z : ℤ, ∃ x : ℕ, Nat.generalizedPolygonalNumber 5 z + Nat.polygonalNumber 4 x=r := by
  obtain ⟨u,v,h⟩ := h
  obtain ⟨z,hz⟩ := sign6 u (by omega)
  have p : u^2%4=0 ∨ u^2%4=1 := by
    rw [pow_two,Int.mul_emod]
    have a := Int.emod_nonneg u (by decide : (4:ℤ) ≠ 0)
    have b := Int.emod_lt_of_pos u (by decide : (0:ℤ) < 4)
    interval_cases u%4 <;> decide
  have ev : v%2=0 := by have := parity v;omega
  let x := (v/2).natAbs
  have e : (2*(x:ℤ))^2=v^2 := by
    dsimp [x]
    rw [mul_pow,Int.natCast_natAbs, sq_abs, ← mul_pow,show 2*(v/2)=v by omega]
  refine ⟨z,x,?_⟩
  have f := natForm 4 x
  norm_num at f
  have g := pentEq z
  zify
  linarith

/-- Combine the prime tests only over a squarefree modulus. -/
theorem glue (d : ℤ) (q : ℕ) (hs : Squarefree q)
    (hh : ∀ p : ℕ, p.Prime → p ∣ q → IsSquare (-(d : ZMod p))) :
    IsSquare (-(d : ZMod q)) := by
  induction q using Nat.recOnMul with
  | zero => exact (hs.ne_zero rfl).elim
  | one => exact ⟨0, Subsingleton.elim _ _⟩
  | prime p hp => exact hh p hp dvd_rfl
  | mul a b ia ib =>
    have hc := Nat.coprime_of_squarefree_mul hs
    have hab := (Nat.squarefree_mul hc).mp hs
    obtain ⟨x,hx⟩ := ia hab.1 fun p hp ha => hh p hp (dvd_mul_of_dvd_left ha b)
    obtain ⟨y,hy⟩ := ib hab.2 fun p hp hb => hh p hp (dvd_mul_of_dvd_right hb a)
    let e := ZMod.chineseRemainder hc
    refine ⟨e.symm (x,y), e.injective ?_⟩
    rw [map_neg, map_intCast, map_mul, e.apply_symm_apply]
    exact Prod.ext hx hy

theorem kernel_odd {N a q p : ℕ} (ha : 0 < a) (hq : 0 < q) (hs : Squarefree q)
    (he : a^2*q=N) (hp : p.Prime) (hd : p ∣ q) : Odd (N.factorization p) := by
  rw [← he, Nat.factorization_mul (pow_ne_zero 2 ha.ne') hq.ne', Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Nat.factorization_eq_one_of_squarefree hs hp hd]
  exact ⟨a.factorization p, rfl⟩

/-- The sieve produces a global integral norm. The residue 1 mod 3 excludes
the multiplier 2 which binary form reduction might otherwise introduce. -/
theorem sieve_norm (N : ℕ) (hN : 0 < N) (h3 : N % 3 = 1) (d : ℤ) (hd : d = 3 ∨ d = 6)
    (h : ∀ p : ℕ, p.Prime → Odd (N.factorization p) → IsSquare (-(d : ZMod p))) :
    ∃ u v : ℤ, u^2+d*v^2=N := by
  obtain ⟨q,a,hq,ha,he,hs⟩ := Nat.sq_mul_squarefree_of_pos hN
  obtain ⟨x,hx⟩ := glue d q hs fun p hp hv => h p hp (kernel_odd ha hq hs he hp hv)
  have : NeZero q := ⟨hq.ne'⟩
  refine normRep N d (by omega) (by omega) hd ⟨a,q,x.val,by omega,by exact_mod_cast he.symm,?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val, pow_two, ← hx, neg_add_cancel]

theorem sieve_square (N : ℕ) (hN : 0 < N) (h : ∀ p : ℕ, p.Prime → ¬ Odd (N.factorization p)) :
    ∃ a : ℕ, a^2 = N := by
  obtain ⟨q,a,hq,ha,he,hs⟩ := Nat.sq_mul_squarefree_of_pos hN
  have hq1 : q = 1 := by
    by_contra hne
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hne
    exact h p hp (kernel_odd ha hq hs he hp hd)
  exact ⟨a, by simpa [hq1] using he⟩

/-- If a large prime in the squarefree kernel has character -1, reciprocity
forces a second such prime in the smaller cofactor. The square part is stripped
first so that the second obstruction really has odd valuation. -/
theorem small_prime_test {N : ℕ} (hN : 0 < N) {d : ℤ} (hJ : jacobiSym (-d) N = 1)
    (h : ∀ p : ℕ, p.Prime → p^2 ≤ N → Odd (N.factorization p) → IsSquare (-(d : ZMod p))) :
    ∀ p : ℕ, p.Prime → Odd (N.factorization p) → IsSquare (-(d : ZMod p)) := by
  intro p hp ho
  by_cases hs : p^2 ≤ N
  · exact h p hp hs ho
  obtain ⟨q,a,hq,ha,he,hqf⟩ := Nat.sq_mul_squarefree_of_pos hN
  have hd : p ∣ q := by
    by_contra hn
    rw [← he, Nat.factorization_mul (pow_ne_zero 2 ha.ne') hq.ne', Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Nat.factorization_eq_zero_of_not_dvd hn,
      Nat.odd_iff] at ho
    omega
  obtain ⟨m,hm⟩ := hd
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm; omega
  have hqN : q ≤ N := Nat.le_of_dvd hN ⟨a^2, by rw [mul_comm,he]⟩
  have hmp : m < p := by
    by_contra! hle
    apply hs
    rw [sq]
    exact (Nat.mul_le_mul_left p hle).trans (hm ▸ hqN)
  have : Fact p.Prime := ⟨hp⟩
  by_contra bad
  have hjp : jacobiSym (-d) p = -1 :=
    ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr (by simpa using bad)
  rw [← he, pow_two, jacobiSym.mul_right' _ (mul_ne_zero ha.ne' ha.ne') hq.ne',
    jacobiSym.mul_right' _ ha.ne' ha.ne', hm, jacobiSym.mul_right' _ hp.ne_zero hm0, hjp] at hJ
  have hjm : jacobiSym (-d) m = -1 := by
    rcases jacobiSym.trichotomy (-d) a with e|e|e <;> rw [e] at hJ <;> linarith
  obtain ⟨l,hl,hlm,hjl⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hjm
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hlm
  have hlq : l ∣ q := by rw [hm]; exact dvd_mul_of_dvd_right hlm p
  have hls : l^2 ≤ N := by
    rw [sq]
    exact (Nat.mul_le_mul (hle.trans hmp.le) hle).trans (hm ▸ hqN)
  have : Fact l.Prime := ⟨hl⟩
  exact (ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mp hjl)
    (by simpa using h l hl hls (kernel_odd ha hq hqf he hl hlq))

theorem tri_char (r : ℕ) : jacobiSym (-3) (6*r+1) = 1 := by
  rw [jacobiSym.mod_right _ (by rw [Nat.odd_iff]; omega)]
  change jacobiSym (-3) ((6*r+1)%12) = 1
  rcases show (6*r+1)%12 = 1 ∨ (6*r+1)%12 = 7 by omega with h|h <;> rw [h] <;> norm_num

theorem sq_char (r : ℕ) : jacobiSym (-6) (24*r+1) = 1 := by
  rw [jacobiSym.mod_right _ (by rw [Nat.odd_iff]; omega)]
  change jacobiSym (-6) ((24*r+1)%24) = 1
  rw [show (24*r+1)%24 = 1 by omega, jacobiSym.one_right]

/-- At a nonsplit prime a norm divisible by p has both coordinates
divisible by p. This step also works at 2. -/
theorem peel {p : ℕ} (hp : p.Prime) {u v d : ℤ}
    (h : (p:ℤ) ∣ u^2+d*v^2) (bad : ¬ IsSquare (-(d : ZMod p))) :
    (p:ℤ) ∣ u ∧ (p:ℤ) ∣ v := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  push_cast at h
  have hv : (v : ZMod p) = 0 := by
    by_contra hne
    apply bad
    refine ⟨(u : ZMod p) / v, ?_⟩
    rw [← pow_two, div_pow, eq_div_iff (pow_ne_zero 2 hne)]
    linear_combination -h
  rw [hv, zero_pow two_ne_zero, mul_zero, add_zero] at h
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (sq_eq_zero_iff.mp h),
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hv⟩

theorem norm_test (N : ℕ) (hN : 0 < N) (d : ℤ) (u v : ℤ) (h : u^2+d*v^2=N)
    (p : ℕ) (hp : p.Prime) (ho : Odd (N.factorization p)) :
    IsSquare (-(d : ZMod p)) := by
  induction N using Nat.strong_induction_on generalizing u v with
  | h N ih =>
    by_contra bad
    have hd : p ∣ N := by
      by_contra hn
      rw [Nat.factorization_eq_zero_of_not_dvd hn] at ho
      exact (by simp : ¬ Odd (0:ℕ)) ho
    have hz : (p:ℤ) ∣ u^2+d*v^2 := by rw [h]; exact_mod_cast hd
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := peel hp hz bad
    have he : (p:ℤ)^2*(a^2+d*b^2) = N := by linear_combination h
    have hdiv : p^2 ∣ N := by
      have hh : ((p^2:ℕ):ℤ) ∣ (N:ℤ) := ⟨_, by push_cast; exact he.symm⟩
      exact_mod_cast hh
    obtain ⟨m, hm⟩ := hdiv
    have hmpos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm; omega)
    have hlt : m < N := by
      rw [hm]
      exact lt_mul_of_one_lt_left hmpos (one_lt_pow₀ hp.one_lt two_ne_zero)
    have he' : a^2+d*b^2=(m:ℤ) := by
      rw [hm, Nat.cast_mul, Nat.cast_pow] at he
      exact mul_left_cancel₀ (pow_ne_zero 2 (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0)) he
    rw [hm, Nat.factorization_mul (pow_ne_zero 2 hp.ne_zero) hmpos.ne', Finsupp.add_apply,
      Nat.factorization_pow_self hp] at ho
    exact bad (ih m hlt hmpos a b he' (by rw [Nat.odd_iff] at ho ⊢; omega))

theorem norm_iff {N : ℕ} (hN : 0 < N) (h3 : N % 3 = 1) {d : ℤ} (hd : d = 3 ∨ d = 6) :
    (∃ u v : ℤ, u^2+d*v^2=N) ↔
      ∀ p : ℕ, p.Prime → Odd (N.factorization p) → IsSquare (-(d : ZMod p)) :=
  ⟨fun ⟨u,v,h⟩ => norm_test N hN d u v h, sieve_norm N hN h3 d hd⟩

/-- Inverting the triangular transformation requires orienting an odd
square root modulo four before dividing the two coordinates by four. -/
theorem tri_back (z : ℤ) (x : ℕ) :
    ∃ u v : ℤ, u^2+3*v^2 =
      ((6*(Nat.generalizedPolygonalNumber 5 z + Nat.polygonalNumber 3 x)+1 : ℕ):ℤ) := by
  let a := 6*z-1
  let b := 2*(x:ℤ)+1
  have he : ∃ t : ℤ, t^2=b^2 ∧ (a-t)%4=0 := by
    by_cases h : (a-b)%4=0
    · exact ⟨b,rfl,h⟩
    exact ⟨-b,by ring,by dsimp [a,b] at *; omega⟩
  obtain ⟨t,ht,he⟩ := he
  let v := (a-t)/4
  have ha : a=4*v+t := by unfold v; omega
  have hw : (v+t)^2+3*v^2 = (a^2+3*t^2)/4 := by
    rw [ha, show (4*v+t)^2+3*t^2=4*((v+t)^2+3*v^2) by ring]
    omega
  have h := natForm 3 x
  norm_num at h
  refine ⟨v+t,v,?_⟩
  rw [hw,ht]
  push_cast
  have hh : a^2+3*b^2 = 4*(6*((Nat.generalizedPolygonalNumber 5 z:ℤ)+Nat.polygonalNumber 3 x)+1) := by
    dsimp [a,b]
    linarith [pentEq z]
  rw [hh]
  omega

theorem sq_back (z : ℤ) (x : ℕ) :
    ∃ u v : ℤ, u^2+6*v^2 =
      ((24*(Nat.generalizedPolygonalNumber 5 z + Nat.polygonalNumber 4 x)+1 : ℕ):ℤ) := by
  refine ⟨6*z-1,2*(x:ℤ),?_⟩
  have h := natForm 4 x
  norm_num at h
  push_cast
  linarith [pentEq z]

theorem square_back (z : ℤ) (p : ℕ) :
    ¬ Odd ((24*Nat.generalizedPolygonalNumber 5 z+1).factorization p) := by
  have he : 24*Nat.generalizedPolygonalNumber 5 z+1=(6*z-1).natAbs^2 := by
    zify
    rw [sq_abs]
    exact pentEq z
  rw [he, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.odd_iff]
  omega

/-- The three sieve conditions are necessary as well. In particular the
restriction to ordinary nonnegative polygonal indices loses no solutions. -/
theorem necessary (all : OMA.R_OeisA255916_conjecture_3_R1.H1) : H1 ∧ H2 ∧ H3 := by
  refine ⟨?_,?_,?_⟩
  · intro k hk n
    obtain ⟨z,x,y,h⟩ := all (3,k) hk n
    refine ⟨y,_,h.symm,?_⟩
    obtain ⟨u,v,he⟩ := tri_back z x
    intro p hp _ ho
    simpa using norm_test _ (by omega) 3 u v he p hp ho
  · intro k hk n
    obtain ⟨z,x,y,h⟩ := all (4,k) hk n
    refine ⟨y,_,h.symm,?_⟩
    obtain ⟨u,v,he⟩ := sq_back z x
    intro p hp _ ho
    simpa using norm_test _ (by omega) 6 u v he p hp ho
  · intro j k hk _ n
    obtain ⟨z,x,y,h⟩ := all (j,k) hk n
    exact ⟨x,y,_,h.symm,fun p _ => square_back z p⟩

theorem main : H1 → H2 → H3 → OMA.R_OeisA255916_conjecture_3_R1.H1 := by
  intro tri sq rest pair hp n
  obtain ⟨j,k⟩ := pair
  have hj : 3 ≤ j := by
    have all : ∀ v ∈ sunPolygonalPairsSet2, 3 ≤ v.1 := by decide +kernel
    exact all _ hp
  by_cases h3 : j = 3
  · subst j
    obtain ⟨y,r,hr,h⟩ := tri k hp n
    obtain ⟨z,x,hx⟩ := row3 r (by
      simpa using sieve_norm (6*r+1) (by omega) (by omega) 3 (Or.inl rfl)
        (small_prime_test (by omega) (tri_char r) (by simpa using h)))
    exact ⟨z,x,y,by rw [hx,hr]⟩
  by_cases h4 : j = 4
  · subst j
    obtain ⟨y,r,hr,h⟩ := sq k hp n
    obtain ⟨z,x,hx⟩ := row4 r (by
      simpa using sieve_norm (24*r+1) (by omega) (by omega) 6 (Or.inr rfl)
        (small_prime_test (by omega) (sq_char r) (by simpa using h)))
    exact ⟨z,x,y,by rw [hx,hr]⟩
  obtain ⟨x,y,r,hr,h⟩ := rest j k hp (by omega) n
  obtain ⟨a,ha⟩ := sieve_square (24*r+1) (by omega) h
  have he : (a:ℤ)^2 = 24*(r:ℤ)+1 := by exact_mod_cast ha
  obtain ⟨z,hz⟩ := sign6 a (by omega)
  have := pentEq z
  exact ⟨z,x,y,by dsimp; omega⟩

end OMA.R_OeisA255916_conjecture_3_R1_H1_R3
