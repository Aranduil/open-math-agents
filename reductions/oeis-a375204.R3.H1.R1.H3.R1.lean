import OMAReductions.R_oeis_a375204_R3_H1_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A375204 and https://oeis.org/A375202
-- The mod 7 restriction is due to @para1lel in #408805.
namespace OMA.R_oeis_a375204_R3_H1_R1_H3_R1
open OMA.S_oeis_a375204 Finset

-- A direct construction of a prime as a norm for the form x²+xy+y².
-- Differences from a square pigeonhole box have norm less than 3p.
lemma primeNorm (p : ℕ) (hp : p.Prime) (h3 : p%3 ≠ 2) :
    ∃ a b : ℤ, a^2+a*b+b^2 = (p:ℤ) := by
  by_cases eq : p = 3
  · subst p;exact ⟨1,1,by norm_num⟩
  have hn : ¬3 ∣ p := fun d => eq ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp d).symm
  have h1 : 3 ∣ p-1 := by omega
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨g,go⟩ := exists_prime_orderOf_dvd_card (G:=(ZMod p)ˣ) 3 (by rwa [ZMod.card_units])
  let w : ZMod p := g
  have cube : w^3 = 1 := by
    have h := pow_orderOf_eq_one g
    rw [go] at h
    exact congrArg Units.val h
  have nt : w - 1 ≠ 0 := by
    intro h
    have ge : g = 1 := Units.ext (sub_eq_zero.mp h)
    rw [ge,orderOf_one] at go
    omega
  have quad : w^2+w+1=0 := by
    exact (mul_eq_zero.mp (show (w-1)*(w^2+w+1)=0 by linear_combination cube)).resolve_left nt
  let k := Nat.sqrt p
  have kl : (k:ℤ)^2 ≤ p := by
    rw [pow_two];exact_mod_cast Nat.sqrt_le p
  by_cases ke : (k:ℤ)^2=p
  · exact ⟨k,0,by simpa using ke⟩
  let L := Fin (k+1) × Fin (k+1)
  let f : L → ZMod p := fun z => (z.1.val:ZMod p)-w*z.2.val
  obtain ⟨x,y,ne,hit⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    simpa [L,ZMod.card,k] using Nat.lt_succ_sqrt p)
  let a := (x.1.val:ℤ)-y.1.val
  let b := (x.2.val:ℤ)-y.2.val
  have e : (a:ZMod p)=w*b := by
    unfold f at hit
    unfold a b;push_cast
    linear_combination hit
  have dvd : (p:ℤ) ∣ a^2+a*b+b^2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [e]
    linear_combination (b:ZMod p)^2*quad
  have aa : a^2 ≤ (k:ℤ)^2 := by
    have ax : -(k:ℤ) ≤ a := by unfold a;omega
    have ay : a ≤ k := by unfold a;omega
    nlinarith only [mul_nonneg (sub_nonneg.mpr ax) (sub_nonneg.mpr ay)]
  have bb : b^2 ≤ (k:ℤ)^2 := by
    have bx : -(k:ℤ) ≤ b := by unfold b;omega
    have by' : b ≤ k := by unfold b;omega
    nlinarith only [mul_nonneg (sub_nonneg.mpr bx) (sub_nonneg.mpr by')]
  have upper : a^2+a*b+b^2 < 3*(p:ℤ) := by
    nlinarith only [aa,bb,lt_of_le_of_ne kl ke,sq_nonneg (a-b)]
  have pos : 0 < a^2+a*b+b^2 := by
    by_contra! h
    have ha : a=0 := by nlinarith [sq_nonneg (a+b),sq_nonneg b]
    have hb : b=0 := by rw [ha] at h;nlinarith
    unfold a at ha
    unfold b at hb
    exact ne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  obtain ⟨m,hm⟩ := dvd
  have mp : 0 < m := pos_of_mul_pos_right (hm ▸ pos : 0 < (p:ℤ)*m) (by positivity)
  have mt : m < 3 := by
    rw [hm,mul_comm (3:ℤ)] at upper
    exact lt_of_mul_lt_mul_left upper (by positivity)
  refine ⟨a,b,?_⟩
  interval_cases m
  · simpa using hm
  have par : Odd (p:ℤ) := by
    have h := hp.odd_of_ne_two (by omega)
    exact_mod_cast h
  obtain ⟨z,hz⟩ := par
  rcases Int.even_or_odd a with ⟨i,hi⟩|⟨i,hi⟩ <;>
    rcases Int.even_or_odd b with ⟨j,hj⟩|⟨j,hj⟩ <;>
    rw [hi,hj,hz] at hm <;> ring_nf at hm <;> omega

lemma normCriterion (r : ℕ) (hr : 0 < r)
    (good : ∀ p e : ℕ, p.Prime → p%3=2 → p^(2*e+1) ∣ r → p^(2*e+2) ∣ r) :
    ∃ a b : ℤ, a^2+a*b+b^2 = (r:ℤ) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases h1 : r=1
    · exact ⟨1,0,by simp [h1]⟩
    obtain ⟨p,hp,h⟩ := Nat.exists_prime_and_dvd h1
    have pe := hp.one_lt
    by_cases h3 : p%3=2
    · have dvd : p^2 ∣ r := good p 0 hp h3 (by simpa)
      obtain ⟨b,rfl⟩ := dvd
      have bp : 0 < b := Nat.pos_of_mul_pos_left hr
      have bl : b < p^2*b := by
        simpa using Nat.mul_lt_mul_of_pos_right (show 1<p^2 by nlinarith) bp
      have bg : ∀ q e : ℕ, q.Prime → q%3=2 → q^(2*e+1) ∣ b → q^(2*e+2) ∣ b := by
        intro q e hq q3 qe
        by_cases eq : q=p
        · subst q
          have eq1 : 2*(e+1)+1 = 2+(2*e+1) := by omega
          have eq2 : 2*(e+1)+2 = 2+(2*e+2) := by omega
          have d := good p (e+1) hp h3 (by rw [eq1,pow_add];exact Nat.mul_dvd_mul_left _ qe)
          rw [eq2,pow_add] at d
          exact Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < p^2) d
        have cp := hq.coprime_iff_not_dvd.mpr (mt (Nat.prime_dvd_prime_iff_eq hq hp).mp eq)
        exact ((cp.pow_left _).pow_right _).dvd_of_dvd_mul_left
          (good q e hq q3 (dvd_mul_of_dvd_right qe _))
      obtain ⟨x,y,hxy⟩ := ih _ bl bp bg
      refine ⟨p*x,p*y,?_⟩
      push_cast
      linear_combination (p:ℤ)^2*hxy
    obtain ⟨b,rfl⟩ := h
    have bp : 0 < b := Nat.pos_of_mul_pos_left hr
    have bl : b < p*b := by simpa using Nat.mul_lt_mul_of_pos_right pe bp
    have bg : ∀ q e : ℕ, q.Prime → q%3=2 → q^(2*e+1) ∣ b → q^(2*e+2) ∣ b := by
      intro q e hq q3 qe
      have neq : q ≠ p := by rintro rfl;contradiction
      have cp := hq.coprime_iff_not_dvd.mpr (mt (Nat.prime_dvd_prime_iff_eq hq hp).mp neq)
      exact (cp.pow_left _).dvd_of_dvd_mul_left (good q e hq q3 (dvd_mul_of_dvd_right qe _))
    obtain ⟨x,y,hxy⟩ := ih _ bl bp bg
    obtain ⟨a,c,hac⟩ := primeNorm p hp h3
    refine ⟨a*x-c*y,a*y+c*x+c*y,?_⟩
    push_cast
    rw [← hxy,← hac]
    ring
-- The difference coordinates x-y, y-z have norm seven times
-- the input norm. Choose the sign to make the lift integral.
lemma liftNorm (M k : ℕ) (a b : ℤ)
    (eq : 3*(M:ℤ) = 7*(k:ℤ)^2 + 2*(a^2+a*b+b^2)) :
    ∃ x y z : ℤ, x^2+y^2+z^2=7*M ∧ x+y+z=7*k := by
  let A := 2*a-b
  let B := a+3*b
  have e : A^2+A*B+B^2=7*(a^2+a*b+b^2) := by unfold A B;ring
  have d : (3:ℤ) ∣ (7*k-(2*A+B))*(7*k+(2*A+B)) := by
    refine ⟨7*M-2*(A^2+A*B)-B^2,?_⟩
    linear_combination -7*eq + 2*e
  have three : Prime (3:ℤ) := by norm_num
  have build (U V : ℤ) (h : U^2+U*V+V^2=7*(a^2+a*b+b^2))
      (g : (3:ℤ) ∣ 7*k+(2*U+V)) :
      ∃ x y z : ℤ, x^2+y^2+z^2=7*M ∧ x+y+z=7*k := by
    obtain ⟨x,hx⟩ := g
    refine ⟨x,x-U,x-U-V,?_,by linarith⟩
    have i : (x+(x-U)+(x-U-V))^2=(7*(k:ℤ))^2 := by congr 1;linarith
    apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
    linear_combination i + 2*h - 7*eq
  rcases three.dvd_or_dvd d with h|h
  · exact build (-A) (-B) (by linear_combination e) (by rw [show 7*(k:ℤ)+(2*(-A)+ -B)=7*k-(2*A+B) by ring]; exact h)
  · exact build A B e h

lemma positiveTriple (x y z S M : ℤ) (m7 : ¬(7:ℤ) ∣ M)
    (norm : x^2+y^2+z^2 = 7*M) (total : x+y+z = 7*S) (sk : 0 ≤ S)
    (res : ((y.natAbs:ZMod 7) = 2*x.natAbs ∧ (z.natAbs:ZMod 7) = 4*x.natAbs) ∨
      ((y.natAbs:ZMod 7) = 4*x.natAbs ∧ (z.natAbs:ZMod 7) = 2*x.natAbs)) :
    0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z := by
  have cast (t : ℤ) : ((|t|:ℤ):ZMod 7)=(t.natAbs:ZMod 7) := by rw [← Int.natCast_natAbs];simp
  rw [← cast,← cast,← cast] at res
  have A (t u k : ℤ) (e : (t:ZMod 7)=(k:ZMod 7)*u) : (7:ℤ) ∣ t-k*u := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
    push_cast
    exact sub_eq_zero.mpr e
  by_contra! hn
  have div : ((7:ℤ) ∣ x ∧ (7:ℤ) ∣ y ∧ (7:ℤ) ∣ z) := by
    rcases res with ⟨a,b⟩|⟨a,b⟩
    · have f := A |y| |x| 2 (by simpa using a)
      have g := A |z| |x| 4 (by simpa using b)
      simp only [abs_eq_max_neg] at f g
      omega
    · have f := A |y| |x| 4 (by simpa using a)
      have g := A |z| |x| 2 (by simpa using b)
      simp only [abs_eq_max_neg] at f g
      omega
  obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩ := div
  exact m7 ⟨a^2+b^2+c^2,by linarith⟩

lemma barrier (n : ℕ) (x y z : ℤ) (rep : x^2+y^2+z^2=n) (hx : 0 ≤ x) :
    ((a n).toNat:ℤ) ≤ x := by
  classical
  have ex : ∃ v : ℕ, ∃ i j : ℤ, (n:ℤ)=(v:ℤ)^2+i^2+j^2 := ⟨x.toNat,y,z,by rwa [Int.toNat_of_nonneg hx,eq_comm]⟩
  have h : Nat.find ex ≤ x.toNat := Nat.find_min' ex ⟨y,z,by rwa [Int.toNat_of_nonneg hx,eq_comm]⟩
  unfold a
  rw [dif_pos ex,Int.toNat_natCast]
  omega

lemma escape (n : ℕ) (x y z : ℤ) (rep : x^2+y^2+z^2=n)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (small : 3*(x+y+z)^2 ≤ 8*n) : 6*(a n).toNat^2 ≤ n := by
  let h : ℤ := (a n).toNat
  have X : h ≤ x := barrier n x y z rep hx
  have Y : h ≤ y := barrier n y x z (by linarith) hy
  have Z : h ≤ z := barrier n z y x (by linarith) hz
  suffices 6*h^2 ≤ (n:ℤ) by unfold h at this;exact_mod_cast this
  by_contra! high
  have short : x+y+z < 4*h := by
    by_contra! bad
    have hp : 0 ≤ h := by unfold h;positivity
    nlinarith only [small,high,pow_le_pow_left₀ (by positivity : 0 ≤ 4*h) bad 2]
  have le : 3*h ≤ x+y+z := by omega
  have t := mul_pos (show 0 < 4*h-(x+y+z) by omega)
    (show 0 < 3*h+5*((x+y+z)-3*h) by omega)
  have u := mul_nonneg (sub_nonneg.mpr X) (sub_nonneg.mpr Y)
  have v := mul_nonneg (sub_nonneg.mpr X) (sub_nonneg.mpr Z)
  have w := mul_nonneg (sub_nonneg.mpr Y) (sub_nonneg.mpr Z)
  nlinarith only [rep,small,t,u,v,w]

lemma useNorm (M k : ℕ) (a b : ℤ) (m7 : ¬7 ∣ M)
    (norm : 3*(M:ℤ)=7*(k:ℤ)^2+2*(a^2+a*b+b^2))
    (small : 21*k^2 ≤ 8*M)
    (res : ∀ x y z : ℕ, x^2+y^2+z^2=7*M →
       ((y:ZMod 7)=2*x ∧ (z:ZMod 7)=4*x) ∨ ((y:ZMod 7)=4*x ∧ (z:ZMod 7)=2*x)) :
    6*(OMA.S_oeis_a375204.a (7*M)).toNat^2 ≤ 7*M := by
  obtain ⟨x,y,z,e,s⟩ := liftNorm M k a b norm
  have h : x.natAbs^2+y.natAbs^2+z.natAbs^2=7*M := by
    have eq : (x.natAbs:ℤ)^2+(y.natAbs:ℤ)^2+(z.natAbs:ℤ)^2=7*M := by
      simpa only [Int.natCast_natAbs,sq_abs] using e
    exact_mod_cast eq
  have ex : ¬(7:ℤ) ∣ (M:ℤ) := by exact_mod_cast m7
  obtain ⟨X,Y,Z⟩ := positiveTriple x y z k M ex e s (by positivity) (res _ _ _ h)
  apply escape (7*M) x y z (by simpa using e) X Y Z
  rw [s]
  have sk : 21*(k:ℤ)^2 ≤ 8*M := by exact_mod_cast small
  push_cast
  linarith

lemma explicit (n x y z : ℕ) (e : x^2+y^2+z^2=n) (s : 6*x^2 ≤ n) :
    6*(a n).toNat^2 ≤ n := by
  have h := barrier n x y z (by exact_mod_cast e) (by positivity)
  have b : (a n).toNat ≤ x := by exact_mod_cast h
  exact (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left b 2)).trans s

lemma multiples (n : ℕ) (h : 49 ∣ n)
    (exc : ∀ p : ℕ, p.Prime → 7 ≤ p → p^2 ∣ n →
      n/p^2=3 ∨ n/p^2=22 ∨ n/p^2=43 ∨ n/p^2=142 ∨ n/p^2=427) :
    6*(a n).toNat^2 ≤ n := by
  have r := exc 7 (by decide) le_rfl h
  have : n=49*(n/49) := (Nat.mul_div_cancel' h).symm
  norm_num at r
  rcases r with r|r|r|r|r <;> rw [r] at this <;> rw [this]
  · exact explicit _ 1 5 11 (by decide) (by decide)
  · exact explicit _ 3 13 30 (by decide) (by decide)
  · exact explicit _ 1 9 45 (by decide) (by decide)
  · exact explicit _ 1 51 66 (by decide) (by decide)
  · exact explicit _ 3 85 117 (by decide) (by decide)

lemma classes (M : ℕ) (m7 : ¬7 ∣ M) (h4 : ¬4 ∣ 7*M) (h9 : ¬9 ∣ 7*M)
    (h5 : 7*M%5=2 ∨ 7*M%5=3)
    (exc : ∀ p : ℕ, p.Prime → 7 ≤ p → p^2 ∣ 7*M →
      7*M/p^2=3 ∨ 7*M/p^2=22 ∨ 7*M/p^2=43 ∨ 7*M/p^2=142 ∨ 7*M/p^2=427) :
    Squarefree M ∨ ∃ q : ℕ, q.Prime ∧ 7<q ∧ M=61*q^2 := by
  by_cases h : Squarefree M
  · exact Or.inl h
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push Not at h
  obtain ⟨q,prime,qd⟩ := h
  have qp : q.Prime := prime
  rw [← pow_two] at qd
  have q7 : 7<q := by
    by_contra! hq
    have k := qp.two_le
    interval_cases q <;> norm_num at qd <;> omega
  obtain ⟨w,ew⟩ := qd
  have e : 7*M=q^2*(7*w) := by rw [ew];ring
  have rem := exc q qp q7.le ⟨_,e⟩
  have div : 7*M/q^2=7*w := by rw [e,Nat.mul_div_cancel_left _ (by positivity)]
  rw [div] at rem
  right
  exact ⟨q,qp,q7,by rw [ew,show w=61 by omega,mul_comm]⟩

-- A row of a rotation, scaled to length N. Test two signed
-- permutations of (9,11,15) relative to the largest entry.
lemma rowEstimate (x y z N : ℤ) (hn : 0 < N) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (xy : y ≤ x) (xz : z ≤ x) (s : x^2+y^2+z^2=N^2)
    (e : 42*N ≤ 5*|11*x-9*y-15*z|) (f : 42*N ≤ 5*|9*x-11*y-15*z|) :
    998*N ≤ 1000*x ∧ 10*y < N ∧ 10*z < N := by
  have ymax : 3*(y^2+z^2) ≤ 2*N^2 := by
    nlinarith only [s,pow_le_pow_left₀ hy xy 2,pow_le_pow_left₀ hz xz 2]
  have l : 5*(7*y+19*z) < 84*N := by
    have h : (5*(7*y+19*z))^2 < (84*N)^2 := by
      nlinarith only [ymax,sq_nonneg (19*y-7*z),sq_pos_of_pos hn]
    contrapose! h
    exact pow_le_pow_left₀ (by positivity) h 2
  have upper : x ≤ N := by
    by_contra! h
    nlinarith only [s,sq_nonneg y,sq_nonneg z,mul_pos (sub_pos.mpr h) (add_pos_of_nonneg_of_pos hx hn)]
  simp only [abs_eq_max_neg] at e f
  have t : 55*(y+z) ≤ 3*N := by omega
  have b := pow_le_pow_left₀ (by positivity : (0:ℤ) ≤ 55*(y+z)) t 2
  have low : 998*N ≤ 1000*x := by
    by_contra! h
    have g := mul_pos (sub_pos.mpr h) (show 0 < 998*N+1000*x by omega)
    nlinarith only [s,b,g,mul_nonneg hy hz,sq_nonneg N]
  exact ⟨low,by omega,by omega⟩

lemma rowTest (x y z N : ℤ) (hn : 0 < N) (s : x^2+y^2+z^2=N^2)
    (test : ∀ u v w : ℤ, u^2+v^2+w^2=427 → 42*N ≤ 5*|x*u+y*v+z*w|) :
    10*|x| < N ∨ 998*N ≤ 1000*|x| := by
  have sign (a : ℤ) : ∃ i : ℤ, i^2=1 ∧ a*i=|a| := by
    rcases le_total 0 a with e|e
    · exact ⟨1,by norm_num,by simp [abs_of_nonneg e]⟩
    · exact ⟨-1,by norm_num,by simp [abs_of_nonpos e]⟩
  obtain ⟨i,hi,ei⟩ := sign x
  obtain ⟨j,hj,ej⟩ := sign y
  obtain ⟨l,hl,el⟩ := sign z
  have T (u v w : ℤ) (h : u^2+v^2+w^2=427) :
      42*N ≤ 5*abs (|x| *u+|y| *v+|z| *w) := by
    rw [← ei,← ej,← el,mul_assoc,mul_assoc y,mul_assoc z]
    exact test _ _ _ (by simp only [mul_pow,hi,hj,hl,one_mul];exact h)
  by_cases a : |y| ≤ |x|
  · by_cases b : |z| ≤ |x|
    · right
      exact (rowEstimate |x| |y| |z| N hn (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) a b
        (by rwa [sq_abs,sq_abs,sq_abs])
        (by convert T 11 (-9) (-15) (by decide) using 3; ring)
        (by convert T 9 (-11) (-15) (by decide) using 3; ring)).1
    left
    exact (rowEstimate |z| |x| |y| N hn (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (by omega) (by omega)
      (by rw [sq_abs,sq_abs,sq_abs];linarith)
      (by convert T (-9) (-15) 11 (by decide) using 3; ring)
      (by convert T (-11) (-15) 9 (by decide) using 3; ring)).2.1
  left
  by_cases b : |z| ≤ |y|
  · exact (rowEstimate |y| |x| |z| N hn (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (by omega) b
      (by rw [sq_abs,sq_abs,sq_abs];linarith)
      (by convert T (-9) 11 (-15) (by decide) using 3; ring)
      (by convert T (-11) 9 (-15) (by decide) using 3; ring)).2.1
  exact (rowEstimate |z| |x| |y| N hn (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (by omega) (by omega)
    (by rw [sq_abs,sq_abs,sq_abs];linarith)
    (by convert T (-9) (-15) 11 (by decide) using 3; ring)
    (by convert T (-11) (-15) 9 (by decide) using 3; ring)).2.1

lemma halfSum (x y z n : ℤ) (e : x^2+y^2+z^2=4*n) :
    ∃ i j l : ℤ, i^2+j^2+l^2=n ∧ x=2*i := by
  have r (u : ℤ) : (2 ∣ u ∧ 4 ∣ u^2) ∨ 4 ∣ u^2-1 := by
    rcases Int.even_or_odd u with ⟨i,h⟩|⟨i,h⟩
    · left;rw [h];exact ⟨⟨i,by ring⟩,⟨i^2,by ring⟩⟩
    · right;rw [h];exact ⟨i^2+i,by ring⟩
  have : (2:ℤ) ∣ x ∧ (2:ℤ) ∣ y ∧ (2:ℤ) ∣ z := by
    have := r x
    have := r y
    have := r z
    omega
  obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩,⟨l,rfl⟩⟩ := this
  exact ⟨i,j,l,by linarith,rfl⟩

lemma scaledBarrier (q : ℕ) (high : 427*q^2 < 6*(a (427*q^2)).toNat^2)
    (N : ℤ) (form : N=q ∨ N=2*q ∨ N=4*q)
    (x y z : ℤ) (e : x^2+y^2+z^2=427*N^2) : 42*N ≤ 5*|x| := by
  have base (i j l : ℤ) (h : i^2+j^2+l^2=427*(q:ℤ)^2) : 42*(q:ℤ) ≤ 5*|i| := by
    have le := barrier (427*q^2) |i| j l (by rw [sq_abs];push_cast;exact h) (abs_nonneg _)
    have b := pow_le_pow_left₀ (by positivity : (0:ℤ) ≤ (a (427*q^2)).toNat) le 2
    have k : 427*(q:ℤ)^2 < 6*((a (427*q^2)).toNat:ℤ)^2 := by exact_mod_cast high
    by_contra! small
    nlinarith only [b,k,sq_nonneg (q:ℤ),pow_le_pow_left₀ (by positivity : (0:ℤ) ≤ 5*|i|) small.le 2]
  rcases form with rfl|rfl|rfl
  · exact base x y z e
  · obtain ⟨i,j,l,h,rfl⟩ := halfSum x y z (427*(q:ℤ)^2) (by linarith)
    rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<2)]
    linarith [base i j l h]
  · obtain ⟨i,j,l,h,rfl⟩ := halfSum x y z (4*(427*(q:ℤ)^2)) (by linarith)
    obtain ⟨u,v,w,g,rfl⟩ := halfSum i j l (427*(q:ℤ)^2) h
    simp only [abs_mul,abs_of_pos (by decide : (0:ℤ)<2)]
    linarith [base u v w g]

set_option maxHeartbeats 1200000 in
lemma dichotomy (q : ℕ) (high : 427*q^2 < 6*(a (427*q^2)).toNat^2)
    (N : ℤ) (hn : 0 < N) (form : N=q ∨ N=2*q ∨ N=4*q)
    (r s t p : ℤ) (e : r^2+s^2+t^2+p^2=N) :
    10*|2*(r^2+s^2)-N| < N ∨ 998*N ≤ 1000*|2*(r^2+s^2)-N| := by
  subst N
  apply rowTest _ (2*(s*t-r*p)) (2*(s*p+r*t)) _ hn (by ring)
  intro u v w h
  apply scaledBarrier q high _ form _
    (2*(s*t+r*p)*u+(r^2-s^2+t^2-p^2)*v+2*(t*p-r*s)*w)
    (2*(s*p-r*t)*u+2*(t*p+r*s)*v+(r^2-s^2-t^2+p^2)*w)
  linear_combination (r^2+s^2+t^2+p^2)^2*h

lemma sortedFour (q : ℕ) : ∃ a b c d : ℤ,
    a^2+b^2+c^2+d^2=q ∧ 0 ≤ c ∧ 0 ≤ d ∧ c ≤ b ∧ d ≤ b ∧ b ≤ a := by
  obtain ⟨i,j,k,l,e⟩ := Nat.sum_four_squares q
  let u := max i j
  let v := min i j
  let w := max k l
  let t := min k l
  have s : u^2+v^2+w^2+t^2=q := by
    unfold u v w t
    rcases le_total i j with h|h <;> rcases le_total k l with g|g <;>
      simp [h,g] <;> linarith
  refine ⟨max u w,max (min u w) (max v t),min (min u w) (max v t),min v t,?_,
    by omega,by omega,by omega,by unfold u v w t;omega,by unfold u v w t;omega⟩
  have m (x y : ℕ) : (max x y)^2+(min x y)^2=x^2+y^2 := by
    rcases le_total x y with h|h
    · rw [max_eq_right h,min_eq_left h,add_comm]
    · rw [max_eq_left h,min_eq_right h]
  exact_mod_cast (show (max u w)^2+(max (min u w) (max v t))^2+(min (min u w) (max v t))^2+
    (min v t)^2=q by linarith only [s,m u w,m v t,m (min u w) (max v t)])

-- Multiplying a quaternion of norm q by one of three fixed
-- quaternions gives a relatively large first coordinate.
lemma largeFour (q : ℕ) (pos : 0<q) : ∃ N a b c d : ℤ,
    (N=q ∨ N=2*q ∨ N=4*q) ∧ a^2+b^2+c^2+d^2=N ∧ 5*N<9*a^2 := by
  obtain ⟨a,b,c,d,e,hc,hd,cb,db,ba⟩ := sortedFour q
  by_cases h : 5*(q:ℤ)<9*a^2
  · exact ⟨q,a,b,c,d,Or.inl rfl,e,h⟩
  by_cases h' : 5*(2*(q:ℤ))<9*(a+b)^2
  · exact ⟨2*q,a+b,a-b,c+d,c-d,Or.inr (Or.inl rfl),by linarith,h'⟩
  refine ⟨4*q,a+b+c+d,a+b-c-d,a-b+c-d,a-b-c+d,Or.inr (Or.inr rfl),by linarith,?_⟩
  have k : 15*(q:ℤ) ≤ 10*a^2+2*(a+b)^2+3*(a+b+c+d)^2 := by
    nlinarith only [e,mul_nonneg (hc.trans cb) (sub_nonneg.mpr ba),
      mul_nonneg hc (show 0 ≤ a+b-2*c by omega),mul_nonneg hd (show 0 ≤ a+b+c-2*d by omega)]
  linarith only [k,h,h',show 0<(q:ℤ) by omega]

-- A nonzero sum of three squares admits a representation with
-- one entry prime to 3, even if the sum is a high power of 9.
lemma primitiveTriple (N : ℤ) (h : 0<N) (b c d : ℤ) (e : b^2+c^2+d^2=N) :
    ∃ u v w : ℤ, u^2+v^2+w^2=N ∧ ¬3 ∣ u := by
  generalize eg : N.toNat = k
  induction k using Nat.strong_induction_on generalizing N b c d with
  | h k ih =>
    by_cases b3 : 3 ∣ b
    · by_cases c3 : 3 ∣ c
      · by_cases d3 : 3 ∣ d
        · obtain ⟨x,rfl⟩ := b3
          obtain ⟨y,rfl⟩ := c3
          obtain ⟨z,rfl⟩ := d3
          have f : N=9*(x^2+y^2+z^2) := by linarith
          obtain ⟨u,v,w,g,un⟩ := ih (x^2+y^2+z^2).toNat (by omega) _
            (show 0<x^2+y^2+z^2 by omega) x y z rfl rfl
          by_cases t : 3 ∣ u+2*v+2*w
          · exact ⟨-u+2*v+2*w,-2*u+v-2*w,-2*u-2*v+w,by linarith,by omega⟩
          exact ⟨u+2*v+2*w,2*u+v-2*w,2*u-2*v+w,by linarith,t⟩
        exact ⟨d,b,c,by linarith,d3⟩
      exact ⟨c,b,d,by linarith,c3⟩
    exact ⟨b,c,d,e,b3⟩

lemma prepareTriple (a N b c d : ℤ) (h : 0<N) (e : b^2+c^2+d^2=N) :
    ∃ u v w : ℤ, u^2+v^2+w^2=N ∧ 3 ∣ a+u+v := by
  obtain ⟨x,y,z,g,hx⟩ := primitiveTriple N h b c d e
  have alt (m : ℤ) : 3 ∣ m+x ∨ 3 ∣ m-x ∨ 3 ∣ m := by
    have : x%3=1 ∨ x%3=2 := by omega
    have e : m%3=0 ∨ m%3=1 ∨ m%3=2 := by omega
    rcases this with r|r <;> rcases e with t|t|t <;> omega
  have a1 := alt (a+y)
  have a2 := alt (a-y)
  have a3 := alt (a+z)
  have p : 3 ∣ a+x+y ∨ 3 ∣ a-x+y ∨ 3 ∣ a+x-y ∨ 3 ∣ a-x-y ∨
      3 ∣ a+x+z ∨ 3 ∣ a-x+z ∨ 3 ∣ a+y+z := by omega
  rcases p with h|h|h|h|h|h|h
  · exact ⟨x,y,z,g,h⟩
  · exact ⟨-x,y,z,by linarith,by omega⟩
  · exact ⟨x,-y,z,by linarith,by omega⟩
  · exact ⟨-x,-y,z,by linarith,by omega⟩
  · exact ⟨x,z,y,by linarith,h⟩
  · exact ⟨-x,z,y,by linarith,by omega⟩
  exact ⟨y,z,x,by linarith,h⟩

lemma nonsquare (q : ℕ) (pq : q.Prime) (l : 7 < q)
    (N : ℤ) (form : N=q ∨ N=2*q ∨ N=4*q) (r : ℤ) : N ≠ r^2 := by
  intro h
  have t : q ∣ r.natAbs^2 := by
    have e : (q:ℤ) ∣ (r.natAbs:ℤ)^2 := by
      rw [Int.natAbs_sq,← h]
      rcases form with rfl|rfl|rfl <;> simp
    exact_mod_cast e
  have k := pow_dvd_pow_of_dvd (pq.dvd_of_dvd_pow t) 2
  have u : r.natAbs^2 ≤ 4*q ∧ 0 < r.natAbs^2 := by
    have b : (r.natAbs:ℤ)^2 ≤ 4*q ∧ 0 < (r.natAbs:ℤ)^2 := by rw [Int.natAbs_sq];omega
    exact_mod_cast b
  have := Nat.le_of_dvd u.2 k
  nlinarith

-- For every prime q > 7 one can break the barrier at 427*q^2.
-- The argument does not require any congruence assumption on
-- the representations of this integer.
lemma exceptional (q : ℕ) (pq : q.Prime) (l : 7<q) :
    6*(a (427*q^2)).toNat^2 ≤ 427*q^2 := by
  by_contra! high
  obtain ⟨N,r,s,t,p,form,e,h⟩ := largeFour q (by omega)
  have hn : 0 < N := by omega
  have rigid (i j k : ℤ) (f : r^2+i^2+j^2+k^2=N) : 999*N ≤ 1000*(r^2+i^2) := by
    have test := dichotomy q high N hn form r i j k f
    have := sq_nonneg i
    simp only [abs_eq_max_neg] at test
    omega
  have s1 := rigid s t p e
  have s2 := rigid t p s (by linarith)
  have s3 := rigid p s t (by linarith)
  have near : 998*N ≤ 1000*r^2 := by omega
  have ne := nonsquare q pq l N form r
  have pos : 0 < N-r^2 := by
    have := sq_nonneg s
    have := sq_nonneg t
    have := sq_nonneg p
    omega
  obtain ⟨u,v,w,g,z,hz⟩ := prepareTriple r (N-r^2) s t p pos (by omega)
  have changed : (r-2*z)^2+w^2+(u-2*z)^2+(v-2*z)^2=N := by
    linear_combination g - 4*z*hz
  have test := dichotomy q high N hn form (r-2*z) w (u-2*z) (v-2*z) changed
  have a1 : 9*(r-2*z)^2 ≤ 2*r^2+16*(u^2+v^2) := by
    rw [show 9*(r-2*z)^2=(r-2*u-2*v)^2 by linear_combination 2*(3*(r-2*z)+(r-2*u-2*v))*hz]
    nlinarith only [sq_nonneg (r+2*u+2*v),sq_nonneg (u-v)]
  have a2 : r^2 ≤ 18*(r-2*z)^2+16*(u^2+v^2) := by
    rw [show 18*(r-2*z)^2=2*(r-2*u-2*v)^2 by linear_combination 4*(3*(r-2*z)+(r-2*u-2*v))*hz]
    nlinarith only [sq_nonneg (r-4*u-4*v),sq_nonneg (u-v)]
  have := sq_nonneg u
  have := sq_nonneg v
  have := sq_nonneg w
  simp only [abs_eq_max_neg] at test
  omega

-- The code contains 24 bits per certificate. The low six bits give
-- k, followed by two nine-bit entries of the binary form.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
lemma certified (M : ℕ) (lo : 107 < M) (hi : M < 92160)
    (m7 : ¬7 ∣ M) (h4 : ¬4 ∣ 7*M) (h9 : ¬9 ∣ 7*M)
    (h3 : 7*M%3≠2) (h5 : 7*M%5=2 ∨ 7*M%5=3) (h8 : 7*M%8≠7) :
    ∃ k a b : ℕ, 21*k^2 ≤ 8*M ∧ 3*M=7*k^2+2*(a^2+a*b+b^2) := by
  let code : ℕ → ℕ := fun r =>
    if r < 181 then
      if r < 91 then
        if r < 46 then
          if r < 31 then
            if r < 19 then
              24325351542968323062861040274038632878122412585566125669566139765780293079539998199455331865998855093259820395494653640301527493978276567258558803643336451525879235758703897093946967142500755962851519256401728710130263192606224628835907534412531540401724749668929933532744123556457864864509139759740134462046091802045509737167326198356964029962913552605518954651278681558527567026809806119369173771945542040284912578299240754852935007795967115543969082428418367328673424659956724917764064971614075765656121375229339521207554913604200896770739622483466498186645955705407214071637894820253808166888045171873539768980325878012304130005012928259459266186958761268489981830360553396764591889348482009972867716574978309673304529838212975850950548774785409481602795685495462374855918256201155911120235400713446981792065018046904542695985875621913626667733795588315027828743966039572748486586750970093736006961979112901902961767463792324903646048880112604606924453946315575133710471584514171873659120521122576774198332366927859945415795290031505479431769162020988602515893664202345575181704198574999537186774573220462356710825050109558089335336863404918505539760653432572549710676210576461373668120741063431318711053232776065752954508931814737599292480725304167739022263111861609754605957305583860990974140209869501995159994186500065096888660716355965268729590056826427663000298352262464546926418194942961316047851308351266578081917270347308331082472796300233466769948717260222523725698400382771695827457102385585254506031497114267470233020297072282477121311381878059571771574307648123258592647872503067050223580331493847114989680206011378149924421572131702344978176182430534948388297604361477944401316310972171140455813984679687334778942572843418579601700741609333237497513094420154758267738880808589045509971302149825500893150296020859516294856665714393088
            else
              if r < 21 then
                1226653907590235792257937485327108435694977688685422635838653596293656120373814130198368552322235725883734336308026520647719379325781063374543966488783759007392636285210124596981288483354136763369651458754708021247419224644283677189746046019808311920224505182100423235875674624518604899953015933828692260380744117471479146394171004219926063028602758734088465619305836431532041809118282149109181501412936504966054972598558701239779271704608742507008602914443078206888610992019342991002013916689673816495368854754384607271733465877084395671121607442264391047592443549006099921934845833493556640506718447728752709625001149727204726466981582992429972578237673458272441175688715181764989808573747366423209072534494726911723785099522622747755705975245866391067784278124370584759850337493146223653838263212923593783453252848482200071088271047101684366420926039119579113421825299738411939631372714178982380215321854466979903306117239320414318166295668470323312876367199778258391162357095787212727623831709125156129382940339464399614451404396009110605612694464117440882243597104862158763824889621617060502130869774319295624892544287651193646033032865484328204348581629365887586809636090009395306221286549570844803631712672422480375232404931611525412645902436586737305947183187625340122563557067959976853310008255738689162556069343427148382549597333063859012709084039537102386552813342536096030779287654119859578937230623406868458790568891049988706010628133185411494070681537820554284642698198637732714436126849933575416370553510493162836653692301893783629906653873817836836585902823450660554433904209598473776703298470728699617719392585580805633695657027090961327723375558135400390700010004661028862939479656111139221422137966159292643780787382565770271387725239197759586688572941641942272699428343863038304927732198083996059182306055494748807385579520
              else
                24391016909806880257191752483468532008024922380964038306426610765204897571889019440351521751592166272941220408797969094050410545405194507585866286572489938813463370114396499557245869093932045865735593482217829618156681484353395110006371300672525081305776379657926989412073382491372845094767140708145400971651189598201731982241354687911605256396949790740920388680844330376005625610458826503930122762968391300238830224990644391081813956053258458766224539282551731062563808896248906992919061581676246543087293952039139637980064436412297610499295250035638428760081128678491481487285919681984971087887048858006148301863638540224949224533735412203333282291632055157182995742896905328746629527372268235468639942992842516685023605346544725903079249768392825085973376717885253322495068232079427582653646447665401031351319669136899331828000210109902157234951054707102267994323377992401634874269339776727874089893287172049133462639158632263761883337729621467451260674322856766837460906408368270290284291172564682740160643777382621683728897443576805210542301866387832988072032247410251412317548586109509262063437480511028402924599998442570558646348006701464011561217891083424393368194247226983363409493915264922343526450613427053726843896277052855232502196738447680564268404763184581294733662093023662799442618429739080290211574486512429166569687454360118688910145006314032223867190708292774983562512838611321455873011184149416790961899853244466666872221511924985736476747267627451896685741592621087543793285432346920786090678789972171245649268629857566357673516963697711432492955949259355605907083628610477151935227808816493829741132500383581699284948622321363746187550454690904772424991669861104474356321052796331863602266584513653223700249205885542590868119634291542711310566646708977912460719260624571642372449475763779969208146462504017150817178001199857664
          else
            if r < 34 then
              22617452384453093586765581962458163672344819747631883019310556732506948215317170119885866724190027517571281461107860648197869242445518395185073161848484161443098163419589558575228839570602298711948054110514095146418617760109904925349235218461921833779619193542414236772469853614489635733731182277148372533903075387121236503033025620192176395175699938419687130361416082570074679621236864971911398877466454477040088728897849888074463750169386694542502293379386261771830620024063092786387098549814277509366821753479336543596230926530942000805667798653989010301607947849343816567456431083404157868831443107639261578171087178948150229779286525280033958638256002932859702182012272188676759189060329794147278264511193168354905483409333127491945776430096180937168294838017728960534108359857661726688850239556555332813389245400851266015009952565622625692909675729293240372193484304917504458637977296888084899700836526259419471904747942679081060301359768357136568955965403771097528362837907175895084570687106537512522662567270357162347078457849383304277676968110534013196398004610788140004550098689699820524845751165719494688760537112263254700532164095684794941898380606898520451286840080661139316473247131746809524839633960016114914874609979458869167986180683655249626740231159289634262500408266043453927737100236498860902427897740171849358538673890131669249897844372449976960436766319045125183819579028168784043128853540774379581883011677823062971629905107433320249420972618957931798868791810016585955174662397485217214517442156687233255145889228252939314538216100548549423214747853962487796240821357807020342897641875764304848870671906889184826696704211297171140170307987282764989978945674483282077065126690184466594811878400405543959955764472396044001013973518794280240433885965740409472586788442995188672901804725116006317786045224947240663926911509987328
            else
              if r < 39 then
                17884150540435725425132589325449097701465987433168382236206527820853858556405586022710232173125637924082577750574726482965264646826329261072788497662340846873790344878511969251066097204008282282476185843423682130726558420773584309819682868782915038614334334361774112383040705975220546018096645483464163706958871769718114817782584268187252505428096189144129826108380517981290633356545726792583410620243326656163617881775747529513382268304238440943800109393696120868145969150882215404058461409285832850794091253433374081626000829746015709524930793618013068474334970607175218749559802595966638264776871204024071487370376423217774416936871192917173151089083170386355308238397226360521283354651180221771538782655815703941381246148878037388620005889260142138056333692680218363177627337801693106644794879912349143935118646289559146283798357900389215104020431682702822233174528950960971121809040611516371826809996598598261989410800977766915902382286435072386808987528138014276536919399830262333912239630506582184131257114649749306453828736174788675408195064406569161725948705916865487044401574362133252461468161120841352143726275583095960124563558514555676329590055631035550719949566811459660049736644154592625504447323375399459082790481776712465790605970833879831198437484084801704281575456001021579097849055924029591967669438434518678121306804906167824482796475657333969547609364662422628208909870741579884130550183202325626828077863982457818236573673135481456990381469279766969456856416697456262153691673452354214055691020358779189928908047424860197869248982932796732025383283483574738950437044463506707153863843713360613508147180978236137506130738393059924710976152980631744019727983889848106669302427584850580022791266500576707890554700885776963160251617805070942373278676450517411627160923292264766953749794153082839262741127745985620734536006349357056
              else
                19396600146263168359206540204326255145470756798762809713494127908376282295689266528882344713768099744968807929019520290290198791645396352899672072181704221390012568115872379094785374260792524361714870711900078091651880046533164956884484513970672264841458796225106609742721924927035274943236232426828450495884382994291340308116849816511439061429696325033702793861995104239436297997324972483219903388046680372438593336221436672685521263415049541554335692005261130078054834310169291404817579400268149531013333952225654581411774657606322617307765993816649965386441130193736069439495303928675352978386395776697535626611888832199458540979853538367799025609147374579371890737263063581369193555431217525291718892937811844957042645914849288128817406229113160893818797291495515090196154287883724302959752731174759039024209528465455766922026297356660487654101776476683517783594602875253950065527243526233797535078034445460489251901596052072691960398875261484386737527283831515604987656789837799771120555327113488126213779199913936150116006688086468248422565029312201896874950339722624446440021842527925907024963771819752936959754797954411996376233302750544080903089894964356672750701143470877834716404687724217345949277911849934917012967844079633091792966375505694038937408990779746505460305714283965398294634856802008951833693441480703276249701773557132852722499540774885956014963620655021892521844177187776109294490935621950752800255094158984381885483342564800832801550166807253815485612282633343853262393935518192641175006140829883939052634487783741442381192439388958458866946590261712908592294262953080771932442939230415332229483439580375294131380576013549436807114200468440821308511316406048513205447518865244855439533323858045621761133734477834843595670124466473297699478312885195223826774688256616165472693888889607741415609499995271929134471361517846528
        else
          if r < 66 then
            if r < 51 then
              19593849895408989434115253817403263055502386230629219957445830003989223413251966872288429626240818619007218835174483298271835756254487338860433645872302591307790479233988562065504224021153539504883765769979353962793458881402874278705707539465085761922543147845928240734451152686146471968583409551053351122515140446988426853691946439184106252726603069109108979717731815259723051258171906003299403726965344350157039463843718476775056209752598785739607936928626942703818866345272908375782489534930527814194129430615072332039786835948312815458562664371482328300622357712866568568523566464825232825918411563163411398612841458902787200218188388312505722095891978504398816045907259920278675894930869641264480699421023660734393456236521538579477243533803435527723593834270968962975711633035843507083511876550468141595392945274125262123504678458653904845298912412133571315760562049016181668321212891538154454180591991454130961847560255074976379299808664069466141727728932481560643463095566624369367930621003636679422457804127745064403286757136431606045439429986503910974570165762454809883151939810298714721102492450350163901811534035902680980302363420179620476575031041528725087137192757702487562439054978402595545667257928115541628484776552045619387780436320373280668231518497414108233127631956332979076548547408953262203112967663224847405409603675307440148775255079644294347531338028905982460094782245139735469539738373122291272869034993470912813692579762931595057383793933934495552601953022809006311420941301914888119365883307622322230851378649430059466877284113106073481040823951239240850736335488144666435181193707227529461764568846124245629085428617357380036844343677303344632023771457377351522139258823121487315199364365463738458351296433912076906794717482479553724337472543932656025036208619667031553910411324586380726248494556487397646926595147956224
            else
              if r < 61 then
                24194026672117565493032951610627320501894554567334700945492817402038423002848036670967999970781364179432146995145879541425687039111437327412850031316982888305296146379253193722034275064204565955103844429798621425296710404507574289019510701754085357766895997041938493019832821345969167037349164975568357313787200264272383407548030477656779989700233650789182435575049017711848449240271674236476235259199818517592923840033014081998082101412545592269655059635610774057342196140669371268050989962792265484895910508093511954062403352747679854500352227228351931910813395227924305015437731096499483955838466188221275797746508390050576005065779098454022079581184744473949977173346073499500104053089599130936030156945492877106154392273086610675252773153128610155623821564090333445435148236203129919719682277977591319705577318092473646624559538735521455896872871258934453914190609090469479835925703634700123453955429306407461153133734489562857657839356737964228427550000919561708119538337947018217009030553389635549611990390735629298336579581240913960167191380874606014933565292902874441438958311258515229913753917503778353500712931035303958151566589520071500687645281875909200618286193114104503405634965808133997880119224433302422658531182894667196905049121827824692673976671164639480066091850662294556007213083216824488928447079729281431685043032974310090967224484013818570691812652287826925363895434369700501317991895628702793157691041209243223072545044582351905185965267958916759380578581489118122616213972072282257587731239999721884983745597380886680477501770539786634681823693909996796154731461099533192851069592584939110988502297551593056572256655557177048496414802901460588280364421857654684357621313975282426757891142620543076050675925858670050832703702296881639656104830306699176511776372542077682631773410609238387014287448312647711480487589512740864
              else
                1281501973946196500346306282839536003751148213275934694890620132934350683106973461134684282357225059190079691277573431253724749280762780241285079675696367643176875101177692337533570814948990955633185394185724388179100595571830325554506143506559148633894971717250142389579379889099233736730911829530290726141285896520839409566542273098137975709132656970080096266873931229529098573170561505464191783780932044939499372718639271899494128884727835508821035920636806318371439809306780275730620499684058248611154129034249560986646276115838063069253679446353302750306006952883211274863416955072972749646344168529750938436079393982254428336751050576814650214412077272324616212816437161660348390251600602798227560291379110351718313369187037769263449436817282000889258443801988085400644099818873685351516501620984638733671498538681827926364547267583060745298985194580732226568272818175215305484176371550083619449140175663145848149847806093303810131226226602778771421859292721085919675796027096190467035235668188170113697495694234577166215590101929164050806292225984357732955869509726861699248316970464287757974413538032010386677150147147557427072688530203794563167318970904323314847291092460824027140346963043541917017097344762067619270389443633350390466933353636304716109181590856971069671892687677796711685596492780649070049755969446502300844129742420775443859829517285222231356875090200868386555272868308246828528786393714261762055122190062153688660860711025175825659550125777114064582734810329618979522914023905582807049003576052704618250747117545152222452750735244215034455595024204845681896688696294676232062290069642876690450109884122945906341478416401284560919518842416600254843421965453640597284706654257587937886628565899201736680941095666823645386986500556096384285571136298098949524245962248179836734173188012167458280146520753876662732455936
          else
            if r < 69 then
              22617458552873825494461269107130894364751778524423088772905265945841893462969287976325880650968361382756966406874774135354012192720039475738444570112428223570544466594390855013807149191628620253586550923269848711064352188113053128152692102435812548597812375500875758405210787799290683184632278766673368610092684442912524037324683819315256642739369233461846828167625960222901285286212888269823114481834691983105307282941713263299589227565370920078278434701390910752568769990934209096450290228104551704064343483825687174721529608799501158136225528002686953538798830848246108648464423245372335841108046266006809443536757085201139399553748641444602929771803378043458299925868463281384793824802944553439874229251504837715361569878779104289743603504389233669639962511299528797116640013510916531934710687321775787558498531265737461073339008252718375575035330746739484888463693478878473279114821898985781725500823849778420630319960182071216264432008180391540186886047409914591066338616804570739955395285522487799274386868356301358047176377478326794663127181731980654338332683879093711504743617542584794672498939866141625337390476293233872539400906375364855293960251196155310286309364484893281338681421269907808970953019173550563651793474377325006149519627543708219080608338440484438081700398274406693820035510765830619166791067509723821870221244841519441926959909217111586215367193286336637198867195636074743033002257848401092132686919408467523914961790668588994133251556749220765945730255634178313985799851904879282575876887515926458027333899474327172791875901321900176912280145655382200493448290003951543676280124741020158405492638003227309127875338400830877608143349612051745214464042472914931758601061812038269876756339003236293224311827993392367819195828617829284358498095901584429977897271208519404434503628580681335849932771040175514854500355866099712
            else
              if r < 79 then
                24128363426653354284699566830374209508117055309145274150694465378865445250674050253431517429819342126172182995406959014158900041813132973206892980273012105094945200776114828090547658386285146360395502952506071724470404854722124857941584589409039382020180150060679380781259494745172402320246920022397654042822641252140284112382017374152104266206976982541675057173823349967972956703708353289724342519709495605902176177852990408126350473203509098394294561266715200138211416569706560992120925259994512284263512923575543291200454515454236041961891484771640577205005026620785899659354706326393122825334736672841641447155306461138375426660660905364125185403979815131787079988728570007721654974791167478231812807479940142756355037998139943080631560025439414321575270793335442929614227079005246304153544884097022748774694156865652336552696430494779114830069419694678054906593996801312217886524563461551763799021450242430531018327755100964824719730718394548550296403628578475618250980711844780775923797697744794641214437249712543119998201544644329938568629567566075417544491873715129498314723733865059114532262441899029877481227104672735600295037103100252475331498125776154135801066380753527395109293600317969490313534294510027250105406354508513942295385391835198027713890298334878686927200852705308818394678300889853669113663878137126084254381367063358556185566622982368140073408165477522366741418630588108125369644473809071885312786769198743743696699908525676514445491984121577328455248724814342793265718040919406310821262612499683584592256029968102152332070614759151124609825716762066417894956547372178508939265914443342238975812106777332035927927201663692199716917320523951512117897668126532340909146236796722382269184029467570279705719145542945529905774738463888489683868865553509732906572426222290041975754549320029346938119423343915231101764186125893632
              else
                20250908865569062070782102372116551503103096939958366236046401421600244324348077712515184384069487677016268555742272012936079880671963821162024195757358781334623302915666099964590956392071198050462132512411994106390897692340609861920440390052765211281669916801963938722040654891862754749663732372446947933246652330554435737711704813409409139035068630270981857332738418692745912243999035993110902733641392150176865939916954958697555950342786845514717425463622026613597377643147410496588911979158185943050552014996161115102555287529293930535451812791985082817400718320312392514195627083622801435278494667528982502160587279594269568277233933808120880348427659140768084731037010996457787454146096762041896673505172767247095404042678698334515697917329799899966348122695113742017411850403666882836055094871517650056550345382333780357867778498475392284790773667382629908927648553885211115312007411590565876163689673739950235255923427403168153960855557676574304869300978455809445651240142555109535103327120056265976013037167788617317861474849332469981235175616883833818117492963400497200177234408432569965285621935867326226968556230455915889222925187255718480224851960568329066078843271633848047421802822839420193836795604317315520569912943366541683731897749153720083891807366315511526934080121275991936330318836193470077898728703451890495458192672952378618389173209812528615881835477103047691681997240024721018347602846700483465368146296939430534097117517230371598710402812398510696265065020532537984520518740211351351850464459348239523008814561193564651221307027376183165815980679770485293167715109355138948532030672734952625142247707563718060825378280628603648020164639379608560807755671055876284046595807861918473198573864347213243087248700152882854644894163020556407600936915775610287792665459152506001776069410511985855948986110150706717858503623442432
      else
        if r < 139 then
          if r < 109 then
            if r < 94 then
              23931364569861748192405888394812506315198329647742767204701978046060601295425711984646535492597905468634015700768119325816991431253625659324701593477700325716412096516242616438273975862349670204316427582300503173998112986415250566577672141097576957890365146207710257674882153745112074285795723849531735917753646494162636739018519678883478317364706688858742796307972248556657349604522353449500028506019084553994686017923290390978396644096621419982547753355799137273511685194975858519714948511274961841411267842245647465427832350786098608878497732738205184492225418883302662262046321977104326511603493459674712418078832017285917858079912712250889325907295991432604175065300260292662664642288764346339778416243342458221808372824822215344487356008534361407981033170760664515458084711694174794027416649131516539180872756784163337567654996672574761322683237452936394491816097070326816629760013829334691081329994956455047361930559256104643547449077235382790771921899706935681580639368901414334999562288801892543308535222522523096741192274480151615704410555436510810970682346280553592694432197587147125924036573178181521943114917037148603733931875015663505525612070765536933663216136092943792056268352737069876140518214022128529410431532223835202496448781636475966633551408694404514000717622031270501061303244826448399227477800120011567423810173240307958510902424866887853908269015869070582079212173181953472647463793234270766474731800474444852638568688613220189343602628401131415691838339308183709548344480999774686203359675849093870410657875831484131275787972138576729475945863078967486855764728064356570937518200792809847971842719585337817007975662112189803973083313679623929584941175512410461612916425879181659916234567200954640515757266240596260110850445817969620694806490560557836330329286644663856422364054263887381381685858357306079131405980027322368
            else
              if r < 106 then
                20185589832756799894477504425964928012388123982959408342816473040425744681166764167726461532487530974812570789949646749588102845399390215381658810836836325870264033934143206564683430822101303013067395642968398945319843535899746701993387281539101898772295046193993073544558746238735719213833441322651028976211138914484917999725049228131492732569161669763018789468283946867983840117781619686290680593865920299310290065054081225776056473737511981041635485680699889981266724447044462182818752385820045626810942536385263747454403580263171586586356699148232174004195876130657970995532273806348459716018018594598130132323686726539070398927152831972152807887927754358638167314928395861469148964572577572605892557620339955699122170604346219570999218331594710922102228654089511693529429718450330409921203050172106974962069733596883846810793762612772805373524807419383904232058686443843303278631977905415078954836251528163161235034708981926128344201492802106646424784158822020226899208046937815472881236033858968992902353407075869558618059551765626094075300854780856839273908245584252229914353834430356152011996443721063143696978543138713360104960743052892089057018550366115600742083271486726231557065954223693235231097080051889337929144488094021998612430486652600874142298857260397255930999496458583623632759147377661362781933663429693557952934494435430255736170014173307972292959389935949252060097960062258981048456432119374810228988935415127940167214378212227520604110905106172687118680554471020022340104563017042260093760379404284308532866156618934718863392772573100158977676749012298236650200643427025383166261156801122041191550897279695362033422518841899501176775333459338471732221226719549707367116114634271811422353520389328779078135925062463595651615530230468783224574338712941050459081359407638868708522614139844057719257912424734615359994637546684416
              else
                16239863629812792808784025910280772470766542941935109771418468428851760539582080737449508813889546262788848325318353549766427166835108358726786035436728585291627382654337864556372889765094053646956845283807902607865054027145597527514505358032707480975354915827995980406862793353413156632279279444465084216998307573441205170878188079731642551499115598646239341778157225878467712879633423866439347813551884683991058776517745267384050142868367880183806843124539729676147827531332888310966397181732169865859579716138068390376360895698717071328319556304893555024540299814808537628601236848661048860025857904609014707358062221790758333715093714343913045560951287772164100128291671642791631327675008441286024965960480654129006763002437737254666083648997442210419913536463167216544608836600675736707847292703989753839031918305555222554733317028142790435602087267801179674431218892698044269887169041330991577132984262766207097448090261241845280013973013439591240327318537716028496167285520599661636071027471146397593783027304750033138070600345374406327798812266601014278942423490494817059597577215889835468759473124937061234783213206558582066288178602564622243933996132095576321463389669055159589608886670748434103284098579835602997813948441329898488384591077640704583770268682679610643690914479695544657400449433272451857483431197960348044973431617426707446259107011737603718315064927425251544750000860628141697742180592935928896614844995724025561501862271657356904277141473450493776127837362167240462203796590422708838472819253322434518249222771405889191433208610189479448796061751676283337540973597004851680834101396506751723878853074643102109812938362506789386362861301937295926538712251089295816975070074741264917290056215869956011746820128877005078494879075025636466200043441266001620249541983320838802372040367922036831313125467301838825856299740168192
          else
            if r < 111 then
              22420341473226584197285001033274188143120741629303598744253528647780634746395947894604827005277773543374574093549003810344705021666779288731560028347321585692466472016316248007246528920316169223379751491338682571793518666754032638417087687029687018624113191295385828572552907126378733524155093469122782570627876444985728058843205639355861059332746405119561808067860561318982671452478037374432038071221670696783153878805394985691519609955251891957603075040141026125971824403656254770155860553107209609598944169444491061885328057536157492628152392252334625199348068319306924578829471003843905972403785475061634985081984214322935961110899873517926100047232387276649779644023449909075323735934889463098336076438962977516106599690409388133600722588544067376103324547328390784951980643615298634917763504970425919319967175495971730623550528102443428230295424656721414455759644097002792309887519072927416160019158829458031117477799114068861915943026184967423637050428271561218459322007775973133737725810780744490362655079236295407239926104539177088339456363802066704099392994080320640269410460522167237214027602913340322136453908155089068478345355485079135439468769658082057020644401568287632883322992241600225577797799726787014781569168042889794968104615684709259051280505038887606477848211036250414105984601331626935135169089373982044245462366064591743596583222300055118210971274826674438018943929627251613630039472762549353254060799164557688587728172704058092230909737944520168689566039138136818755144767569348944649472216059700530769363883800927742078434971309291212634046130215154019067528419836912490897105397877006929168464634097485014739583123037444950758256824322517216366359850889600943953227214370769955332702653620271545541482802662886237876282191545978565826847578946996867448004612481985722698128015199114035697958492210029426752005067027710213
            else
              if r < 114 then
                19067784273331915405847136170133756419584124579618688522675442076260387519560667845399578444343395196884696781651657504120827698999360160893308884076144310787261683656275775026351349190294984708983268436729412408545267834822520010879301270075237835961767800825371019724637851732977602262581786373755059407115865647365047304040110008098041192826637782423176501719956924998071092774857003606843702480528932457809092266569535096690744772112084508139672756758007201460636090646147788587370642478352710629252616509506513851453620335172038795869145120808989659717162442594144422031957534229300003279009095030999153081421658643385293012426411448070276685128309727362261745253753417832842163054844069880549972981820704136303555531592753962534774475405907320675653337365375189491869290431502276652736687845195009287518343438022016472278216902097883174873757988867090100028121763729650864180038529958518337926967463007142409875042529250632767046711984741299048956914659450794601403735873992361120991597566691606891713738503458135151488516330625807974356319912494304514655556226164565965586013875604595025739433784752234834502895884002316758469788896033291674308436507065824331804550788958889770421267596128664790159564912166735182060254290061122840295096006922945192599376270338362953649233358795752792968153507077420318798803949282819604313719972767775327979475093388727941262779275317016842538057135526103217398172467859034668680044236543092601640088438241241389496717706820176958279019371144034434646980164091358303179859755802481907425413846516976695140081648639011023667720219683896809283488757082065666825465277558956396380767379179664403225121925639691359631544286071569420780075276525244819847671833336405140258676343739850985639573810783772324850425968032818532657928786433627400899780178521910510399336916400996652018983245090366951140954043857600705
              else
                16831857972114527668370388424218047840414348120899713052973878605730124918964314657889369465715717373149361453287365882386092330143586961442985419367492528688663298520781947646952434946186006795291545637738541742222601851878061807829332994562571438625063900293040223721556122935664330149188538082089764754679501623996148967075817668414769480627881037243219618142331581279697989482406126294376764023260707302854460116577256787554357393459971445087038371642023039163891248705589470878663406179952930149374826454592328875949833940866045122113717436165748152178505697300861613419637568714719060726110938192613762049084967366886519522004357718207157086966707398743890383817275671650619388371762759081563748596998945147199049101922939113790960605961079609998716335563110329252679716259485977674388680063342252599372184698845023931535843005502917736237900430784573975718239193304928230208436326296945412235727017695444265253498316799082267302204700139064619410304712766151780871281504485334121300911956983992136272451751548321887449145927711356182102032748141007252001503382939916039370393828800926019881728063369143844854331714629005564789444915628284154927777510790350862202663736993823733305017445647858643659271968395679008865086104624464622895531516181539015686763201877156761492381315188411696799800917061975088358537913873328253985896005416564307701839515742033678652826753037541292524094089106135945898924883642566382719144730164120376693648773764980994488003097569530413353704910299559090851272197047485012310928780907070587744049092166369624869734689876914147153573072703000021239531904985323744332401147602957569544182268620628161900466502747436037055219177850873093880066960525499477958258349968080888073736253257619898533773700950461477004453851130125283913642912611246456909275070016613148359852536197252169683955400311677320245940648252047744
        else
          if r < 154 then
            if r < 141 then
              20514299122402456856305034258667747776275710155046327921900670308175729091411640530059902738377540395022688929005271409244931242119339423401216695680703627968790191313108280727849949667881485964251496872215436728991809503497884437362901562054145574454612912929495360070640939837406064980115084009331634843955365291943021446312853758824463908649900704295954198012695649008988076305210909192848972307907434779856329158900416139788388750059611184610351273712542143041380616125006815909477346468571476803505274215140574175140700188064868789940170466508304089596263813825589327250096186656392934419762944807002859262152187992618176946926074124006576859008395716319271745297612309608440926086871064308690744522263081970699519815481120519524323542974327833232156760010726110733003476724756742695868070740699685598676658378502070333545397353689802996188062139153894770145823860462379581797719994009475926168677527915690811918836680617729813333657134625862859536036981108685134580092729324437123274626589046023147306323841306282598940653004404351928778915112580877975836673029794196700810028997417301441712268109481644592924680054152661591130745837236122160739958890001897042299962994182681778184378488438006485852409000962602429311785443336674257880256869559843087389132742526605884861709454370870378232984057665991439279491570998281676453062651103709458280069859287530851080268624884732095614604238267565770779271337403386642381144687034744255958809234311309059684434290309902053575591069615526257525441521286928562451952323721076733008494845510724209884362836265702113394984665481054471028043516467430312684210484820255828794366663886515150820160561767662362329435990505251079559990761799400231159717579967866688276119641672142387914859654385780175886889141849939303124173269107955605563883036816138211435555021857443305030171350471977649467287747957194757
            else
              if r < 151 then
                16634498072029096188412926291455218784409860551925925064959623894538474344890940220937227009566531906709649503363159184675041973020104625891454457899974044107179927703651809059767126989504689538674449751250075646002503727140396834886294324752289187297390022868289283462716407692057589770856062431695977344722341517942423753905782884866955609173866746126338281633742895655498009312441137868717801848207350487501398491852369998782595238695030175422554429453363591246177312942423075721233881287049650725457543262503962528159633195175139996795333594378249037935136963714752815376986168627654831887409089218115096101135382105760849760364846919337462350096519211400483730063568172320023991239749906475302357952880640843727818036515528483186803501336045752288615892848151661831079037222480536923464101761424830324172045300004404754310005599515804940495700703419689677565569787374598535450526286511110725643032464847428109225810186237844517807960395981915439655153931200399917011190909404896221514792856819604718928948312326268780490290930988666240273318845299952044727153223693384780028842022775975115522778083737990564706298587943028070593531885019051678179499806099826604042283470192508832615223065577832821395407885737624637159310906537729492098911760427901875176883437772168710123118014987539239507052156483179262369621969631397121220479737942822485431102237697704393653928865578752266548545236680363994366354893502462259889528818641610477284663591509005390792506417668573435395600409179932562660172076927541827686287139888143711977536976629308907260365459012401341691412999403664912991577338712090765374753034690583544146607283480682472837891689160217860542430285732160692549450351513078037317358417010635447890717823565335236441609052003918214154361415371359780396028149892170889344201214699449068508998008306110502773035132310493307449227194036257025
              else
                17752584240296133276447456849381579308819850197019435351837708001327359895871303074220509859254077224970012422756219542020891320918390513963680227776968736252717524310803006417122854316380583646169216587724356600130332963389845858866836455390372684991727312286750893301951400446328997545903982533153233694075725202853161284805038387120545028633079053216492694534563964745626514337352257341174471764056642600937976626958653590937665064626247174207342600761542192009026054445664197781134994297045266484674438450973675440109445227192914173488657834549720576412982324003150313728825698864490357313335499746748193562036881958223407098497230259186465199173412092620375397991679907986358876103983634300042442382511596139420223161630344742285913538977713042308735207431077065754816643244397614461231206600447067867345939566952372778591402766946632189740372893040128338642900922044386431394610372080981374542611445817756931485064266037016102045198086226233367270737299232169583638255385547037475471473845507136815543695686627466105893785059593505282140211975759437946282101725834141447338105724300788374178359778650856353347761602792469617700379276690754856424512408190079015076018615339854717062779363533590118190878703773313132950036167465269014386172304297708424921279625406500098381973858696664014198412192058745020110663853948259026208754736662322999838531995102308011274216687284483667644367154262394202238304674146334935435310074956990373555789434685586767900756421223473183724201299491319416392036015173539672648603380758187802967249346805910958419779930205828658338645389376995763702793060815392627514058500346913930776649171910001180348591934288476709533020142675257421178519306584886449864490485237540706332136862639577465299274088813069662169855977528510367568356638914864820338497444027344227931506278927728151274225039995271572311332459611783553
          else
            if r < 166 then
              if r < 159 then
                22946028886909636403067097173314209382884873671196766286216291304403779678815667432660665907592282429225223539546279786172187300530699136202821023000236109719643786505957394350284613789665417362881242767828937071212291574838376533276119042351365091263355419215857905334528415850188763683863774413147577110710421775708775304831349474504706113151773628934744331199651172588372660272011251916067980537423680526622160339835687579960543094667945948193379781208918386416700747950425287999734727650388132114463556986115248228483594926431691140386762909557619873419890560506752420253187280002831410018195519337620081000698721148492940437297795691023214762267413285839496166159796808435085847334325152227555952526654217350405576787978754710802079320458247684689401027656372293671768339232048112029762127453697411809843406420811897241408214329591195797381932493512365128042882341697525154180314552514486892856588115385979281806878738277744572162788103419500100504349271954067883781661034363046602798241952343401436992608480168508841561054108952118593565201428587900240638430612011178852193861062767925515120989936012494032156938108051578654101441967083054082045275232635487828586023096961099730307767388315440089065151029983902793303440330020934077034870220891300885144755968140570860690717193081892745337615006840192528549553247120810467232596644059877485385045319607187890814921942300347413336480496363535409972168987957327783498546462247996489385915739592416000282218520343010461599150460313097840359732002314678532401792946511581632036613297374858290188830115454167254425524675046687026048933881352991860983361949195259317709997096376510098508820902703221978000489700770571894994252794813267087618088998470820750091705887243719579957363736399094188519604526532981690073144537481448100163009742396637948257452341430544929785700329976030886492703314612846592
              else
                1359847238854171036954818631332360216440862838658644858394352577193874788804563849031103411291059756653014022109276983370495818000315683775912142532104811527298684409251677335209615342710723778363735905215520075999104404341906454127747895015437991600175152952912011296679729918145501357605607353921640658939739310117916689491889825385032450751379404343249002374246384387479844601067354123538808277952279213615778157384464541138443163793620396061665581442324110118796540644178368269241117854263382541083855199609541976013772987549707175234409919525266275587483865441293744116607209248530403756030833138292838893286192750852629542054289232259750292859893809060034746651614217865534363460534987150118568025672138317026615840154497817702088404244452841939965993649394070044732901567203740424750148779078748316403886068088254114082361577869753788435732629647281683793883673598106206869520212250472557375491507161703138374254966105607791027646573269575697825907634293173662471199189466603143613621368050235551343335037735955535236450787468294943359120533373766657877053428335647186460124238664521044541501565680857980179916733457521151480828978249170247563513969853511357047972989084394129425085110931598145290290856169303426168848827918741769248317612324561182148854413042984434954500759850513556854002563974718378997788178862186425331368736342417872304236157117548961071331733047945213534773257656020347342903207741469135152051376027242617832450866548412428012154861147437343467789896863183371304108683092077849221027086865499579349597862209782423401134698196028883577298700436598473999593998642960778142647088211907473680545495740758879686208169351971712880093497680561459269264349162602578364070461103329522549815617100293521731088452557755170238755955883104999812997328915337849317111918464049823039528282368542301214444467644368949873930961221
            else
              if r < 174 then
                1089492455616878561023143989339438264979504620663296535827014413705832519736366294076983197291899512614867853870664064873777858005448520050363460616765423223355279738045227811943122957767259389780519514320178637874216611152266176874549981340131393124054701970082865963663422870835767807329677399183868818479360702482204025711018313571924557391369875345234380467229328749704340645398432293993312891337301984366702983182419988566391878742118411333817143813494677839455584902764406074933317788253585858799103997397781007754282121722115043735036041561499643583426212246647548378177200569431026418682419409960158639502069122967419817214784062502197204847292054990151062692010836085536289394833967772660671740895552323369190324105215961723038769616890622612949344622748689608056137726074019807346306405584134347754307032929030966517599074723311273466469463407242265655284734867548980788775649754491061442332068347241367351643781547043290666279730150141019392392851689254654145760394121820945503834906921895777192456119858608863624031076376999548332847448308256553057005980188516576528176144337583930076185564716041940501878105081529594746989858770247899804528123975360415017011318479749667453534673472947765311667170622888155164470190591345498800267866873644357718963080677713150661081258567218379917022300598635988742483144090332579318788437637855654517919832332872851171080820803460920637211700044565068389130756545215794796132674895574178130229594504054308615970095131875980518497556874311865594209349697152670405058111210860777165936336063987045511320694907297499699643375829062540201142015743074637050771942807610088073957157689898399983302937745561839743095128949607812588541646802429975345929375102649508717229849897102430146428428305432718767282295924201588676411976046239417286017602484169897263348797327967129582299610544672243051397415364
              else
                22354672051512854912061231541262400765072137627062463290407279320669734844530556525976274237503714077000304201393853594385867893990318449142411363380691412429367169821090613635609645023527680756598653707505181201962667649802268128338482801163425838200329825306563224345243563380382911462409738412616633430391306047294477882047898621906553326648326172747245663216967210653544505920432955731120233198234175366990220938159871128392227517222257364867477035387692723902967314587933948919173596672561685886362542766345944724962220891308989116369093669249942898516622192604549441293455155527559374385041814172154405862453919226375454595451992522968268549050358919341038312253577522103455080260018859008103875826625251788271099253651804896868920736198926112951434941697039058951481698603622436810832704892266257565200459193065977673486310952681158327678761530499252427711403334222183794773983407446388244601177488031772118241475528405076177880542502262338276658365963687522992561583904880217033003130957917611465303391020413304147384327264908461070120034383208866281075170256985293526447894056833380313540438588958329026767886084546030771245149279658602047051112597852065236771244708657087486659681105290798515344388866740217153158909044191437080388500097576837176915884016112383876298360273050105568706959708069333485247837845911671137655613615731243133308321030338774128071496802568346308189068626797861806507066817259292241113844755609595553331667268923614166558876160731972333275324893493613465577729667316328197551393203652569796431239626937273305067360429308703086415622037971770288111894752222113187030913561571681829731322171149557687094885000314989443957412689169493372594869112443166990635283170488285891052641590193379120171675669625614760912412743130504558760746178734889321332640799589808761204701394573772212293712626224244066934040105557885122
    else
      if r < 274 then
        if r < 226 then
          if r < 211 then
            if r < 186 then
              17686900932205366809854271736194826870230807019075789684756525309807653089398188619864347546895975906260857908833564726275289010946079482855896190424745562287624094318476100925122035913486668081107081255787248943721946017689588077185410434852618976428452195841834681770871093905820498868633742451382860339227854506649696956232448272968977530853729866410248004055268923173397360837257383844641010369320535079401603025185339457066967380757118351098318948265731233335078305063881746621161061091791272210182969844559858752614935853061530536085510270573231420518116550537138301079588499745166730101783664172847293474603190761491932809743553897022082048270709489162128034201234927634489292984722715448642286649286420068765580116406999310889685494004768477354012444636954116553898794997486331325115486781541233669117842224179457941691569362369301338088636701736483581078767967799042247864585028456522976574853162953412506635795515274924984263566165720434432897796654427672573917027000082297334440838134449766074353046534521700545817392046706604231576573421118870816120745764235842171778795382199354966485617154895941747253495793675622659622681847920819793225448060956478073366283549727850603074240871359563132766829091145926913428790223355826547399899640671361340499668752728066308729559968387597827272083383853402602993426991840538519243372978636950592670804842045290616903588190478509130623847388098331354665087537008374766857701212401431435004782683158333583497496439336141569193267640018158325497226247324465178865672938163828226567111239800498540972387165545646732058223865713943286939724674469787228379347937298517316858269745519020322275098537454648180468417470060065894876282442845877577097393327801340544824435418053961984361816855991378249665815483601020783599363029348173444143733166242484793190396918945335598323885056796089131241617441216200961
            else
              if r < 199 then
                18015731110809806384601036578341467801672238678629411252052031525106999526282788173174324703808179602206587644693445654779822323410998955343836660269035169996924700636013349628137155098540328824354875332394160487890935715365605084218910155327026338182313260456620607320956066981653007169556265686939987815487824260016902741823511369955811877228168274723035432697783361900041578941905639501333059575181476202119350830825304875725743808724658580656518994050744302261789742173618364695482903360068352277402776038447960913722045016828931043578964218215404057791846873688400347446449975642477215707839667481013667047516325758185072109331358371465669068645151989096758003741030218408061858778057084705477960164424787394399907530786491495471201518108856334589824459976124160451439610897891872069706601790984701641472057851156534098997125116760396249971988376115969679324859167732275288576317137956477317082199105346255141497155532365831051909446302379529471865742285295080630765426921624270843186107859870841036399798461902626481572403697506549230527013847934472948820589473738417192274604065114616284330326675940007248705866392971210144086010420827378474005948504026563710703185652945184520074940092934863890889433212507281537593322498261018150293048760536515819089415179153368979146094145735965156336885963514777733566059389206104178216722429159725629499852077501021214403626888528388522488571019787466788558878342664694037990027124196882635523582451680055745314164471990762224057010342755811062351934780919641449483790052624672708094873970522086089955150801200958538587351995384795479878798360090845958221849548461971837489205101809897257325193897308841453792028240641412160747928408758898918396840006103071543494485984992906582183783310067320027171693028213768773740258375157507039183509085509808538201277926443950237784317873672594548403208867249881280
              else
                19856892323755995056653597180290862750747527133686108421869397703573335711167339437868388529272524047068787213275713559798943811776456857713427296076674414820918496216125570558769058425860020399597359423604868356142917030290238185437215516451898883316862198755314269123190035190301903241778516806787806263736488496276829735842056674909693460344140331753881153890979666450663418621120040987379016797120881552074703900509472273874078999718330411212428327950332452139218230720474290563099344748617398216413010121680673989874340095634048463142461226316800261265388956729256459314669951488001316885180247340088157506004981160365194420004228102010418798099404288853572886555525798826836748554015731739097405246959319516201448582972118834294780622692721220990247255526519778919266495861239224290623870111194230141297209611393110445669294748998369773868124493915345684679676294052710360674005244878852877398573154514339646674907260196216104604213517276268769225259263976708946112264018331078717284758524792717222244199093326562437838005340976126065940586025778925825022150468461477008734449553001486437921924898924080600071652384454575021364204409334046908522241406568047088670044587687095499524320069749476190602754907617320107607894315747296077931941896944687264069537601617321033001070205215752460385350298868653588549271614277779226994598817514349283395762366574088379696910127337923206313345017062235473457196819548195322430927633384117548637330503633908380922814913029316917576242085931530315676241117318815108307688368541525354653978442498096754855626310480796640868165844390501711823913536312180658062147102886667199503023740780127835247126966444203998836912719370803229382503810088148909713071327372714473943895493322066483638381328198820814429305508306699771990409118757368937268246132172715449072503873265775040824587321670223502204729341371678789
          else
            if r < 214 then
              24456799895917010894019846667020650432030112053750114882664108917562979751889424445718634188921440717418374733016383640498216151003872675142610011711137431236286535503713735088578676302905963381856296859294477385248951945996191918925597550500856857472204751415503511352831831387956319380413295968449882450718574067021399116559931725006014204538880501356242942022828385045091697642160684772766884487788780801762969480803900039461982372609748980038166344311736160458139208264258122149672174540541162213958608551189689534586527972682719810718533823173705070493450716987409903196656542861622615406687270815443956873289640206687687932439864103488537973574345048011189700537201470054388727850769021280214717720158367161075518183053644522182332175330546350473749195841375030529228233525702041792039926897167005616992197077434370592283144762070253259631057276250118002958471115269368858656958409998601376264439039058802038161453063709027226631077104373303339104535567292867219591316837722623585149473502587716048997879563595668733381117983346254818304258935838870721135081665359948158303284079358956521137793084299821578341020259727505925416015877035978343880531315236161867683512899256960019916173768172005444909816894389243821808170451081410678279764219888859231016975913141080596229396030206392860601466279783898229483196137112886349638651062297002148630201209851618026202269756731350479920607012421667815143250587393318205342260376810002774648783083984022488555283018516829539745962523444274920647888877698923454135460151883622779018280643551637877043746565462795500812740050267903380432905260203312514800263484986941968475952506073329499000405278695131817507263111820513849251834803754044911378973041070979625969130903835453736483844045087448945301601507806864237913877018395947976297451878935478381614578558052227513644513423472033852290082158911422657
            else
              if r < 219 then
                16437237138019086400277305994176638443818205444138382169244178064538524121925915155167321751894672583616615040303608540378741739404228949293380545464702377680701233259972188053538768438539339319494936313117806600733372138916118414140823067503016699223110427706944263501961539808725184292034385959234414901170686243587629210907146317087380248715928401902426537888122950070008116602876793847761305096952360735760957880856954466549765895221724779611714642358037691641454517207986640702420096127164208495628319093705070545440849270155120931274545931815003673129140438544582938242669650081823137067896932972021579704866140863188850730909691000417347066093452113579076586200491340255601392812090181924150455456025838598825433887654016568366601227308748729047052031853082246314429133833377888362154046012468739991575238596767385779158061289171465117699262904893417381261216067323495302510484146357709582035489547436202521360643827417130220614927077633019349857715152807119993894473877383120751782327374025226115476430958486906257210101622087369700658386513442730924132461054430493976001422453983136075565356557449588983965782885526569253255799389325105653666577087381431305002748901109579933958475676113629682304359199839908102968274838695929582685254886836839342994688761600487440833329955518727190041396059951931849621933161446695919451709256190408689093438406911308758059054955105414558702565383112160058732418510085096077925183136193090526540301728481744066872145252442467535258936710846518195616993590055852957638700127935190548846603645843592975812017901907838180310048936457791351442876324441149231491490114948849599111947704653494455578760740104094849519269985125920448377614143517747954359996969229430966367709654011805833891116425622409766227282491454009538081669466465128441363176898718918846469715590766878958924496741102154755609777413737185346
              else
                21434609138995376372777219728376638553657355803811037244071610238646542330825809490908797288425284725912330117859755519361134604371794376728526781987570778669947597773372150108657521548660436091956620729191857589039259524348463588017993608198540654499448648851816165537881446622931326783179705823763276114211535007234983199581432213845046265772528763900569451043944324944754756731550382807171124488384187633512648167982026618438362198917799990371769209332777749417000328044624650315021082593496421055882579995194659547068024906640528579334474796882994625931820316282119072355518213211774293545683782946701253462082296959417371241247995326408911223186703667040599802981651025299037850444999620177244206251255006449158323050669175467413194674408967324065268368295567500262757148763109108848996662156709757314285499998125606703261581301279008199639231435357452260667719385078821302117906743364267320994436773693217464796960049958761382621010818922764494276841478013565145698719202472844264334313062829293526098599277491678808029917768243821682450573966371653990890422005287755933687833290634303048628682001513926583754135998999072271797390889466282105325355077200506852262863856331051543677963227023238219949424291523143361862702548371240362706371698053478193323041376808728121465240557041932739415305609189860671806367754779200710735583228351368642971267969098305561804393483778165167305158269551446969827545063924141949143748614800046393513170828125722908623495882010557667903137519775553587207217799547178612785683860890959301519839158259084993554908851363304838947088435514777181427774244051430302548256049747370513688803782931127630742623413134051575823084368270220485875705026515936225702088017127126406425070040966821762692376433209782662279446835141346304181032098762863562118263962642946146223408025774526491241791226602777616009365847760404801
        else
          if r < 246 then
            if r < 229 then
              21434611150749442523881203904876317973512899293957386625190879785351245478386785165485464908247967072895400442250426263787788279354313339396704263274616367561526653586468709137741217862903502632256994701698505174391790119653464361042825305195349979155001310339167249550609575329707129452163908645204330650651390297358334114498363911426954376712802935023620999060866502255251612155450566448676974140392091952411135944197657291641034125668324618888332119639506697218308981968542685303464663709606923114926506316027023942107429338790536210236945852316379465328593339305917570459028581482879703828961428569414933657157424179629232345680622400986479106562263467321724939386119146152251365210764474195289827428009475631829120983329407339326757377625673029753445181514223528970855322754063389970639513310330364278127499042313201326436706804475947202052825513387385004125576438962936373280621901686671946884175895907599974453941498798243258662191763614393908590218802734884005889632609149862670770859838087675672357007656730154259961868532040063758546484840356644085090140830172916063512510778065590970502675200122323259782853359127272474635888555296105303775546067178175173299735895881662292651056953701578510774353251820290393074425026368563484213775671800687324801591492116810186160411783612550059974228462929732696415813056423491310372938673111344018951606210525018610177269915319063973787144987930731003588621251899708678185083256970890270782246162543889555611605940587307700471660650190994274068693387443729132966043007857200026653111817576610421617714894511739585442137466739520382261522409801269444455754661900026961442239140407106645567827917835027999978010112012089442433777663102553246150249151682022081030069173970948459528073042268546936298168882714696945381591655999835103951712228243437304140040618901164087293289872751217181282212605764010306
            else
              if r < 231 then
                1406836651847833664034381784369679228591179782721575352622561952766658613844365104749783739706296592551786755741563786776264404507355609848112276791050841299674875945315873146599353180914867210358813727742453046194009387584923096012559470463060688175868301861556504532396017088108916111895215375966189363065084150540687842634554042800839029499542649689706918275401290539772427916851792624548744750145188035650730982072061146055299876609491932734945316245299048052478338180735384109103249975059529292508776186110890560068072511259414464420919064278611608010765948717762166777967189201629767641020087678863762983867644058416076433150943667559663377199247471989793204136023420013647624960975993479669913172545062363301398309219503869929273179823825655659646335797270235986224918435679529832343902366017928376534024363907279022571990055108355535082314391744709251469146936814807991802807729513020598259331930843175276613790665336596001953032782966980184253074234456505946298727858002719994703165193459744975162737612289983109137876141080153540865689837499864973329634398820016901898722419397351218739994883364239256491281694430616311676256893361147998722160600946952531007365229952373635202617156658953678929045218815301074557550255213204579981885105339440902477273030168234406242166302836209592918157184474536956239338308766324328878113322432225884696632333887665393427610867051691116975944744081376129468326788837894684621494403779006167543496992462673205157852931786559161890600041948817011045428219117335849308146888359368580301322100850210680843391931451374359513204959217728323224158293502983379079488242463948607835072453269808563594029670097782745512626335160411482624437220844286625244902994580666873201737809554636092841063395832061865626554889097641213835588528283253080563399994120665698428413402230143947044697341955705940659178831877
              else
                21171697807407590292492345242610343351128148058140913289959905902064197167332128154990269356994287422295265063034288765027334230985342601613575079103857348097727864763029386783111837589834608156442384504198603916409473480616587222226244348892870608557986459922592814085405782405012668321073731896502181140199126465877031810162783732830619993689694297260316219004333069684512850714720308588869312272919993949245487353885925665873798091916433943257241542383590315352321735567238635150553942102498393609281673838798663009945109152621934870466204612630466287913119076839917315544403320873470586459511123597679592144310083416381122501194390256678586258711193898923216078707758218394390536048642290506865453073209092486585784436446912206322510265917107402431485720017618038137218296146333190759636634225687288152672932583598083203731402165022107651822263468148966903794282407102402201897668260323359631187951504275462881725981254623261147731195206651058346176861436358249391029634530597555649317140347634587748017005652458351327493609855290888242512218379895762502295207529113669369222530159500008371464109652964420048344191775710049568850903715349316816784354641209398186251377350892464998529982667333935460890626209474615247110663294416480891211911553390952508503142079539033099012023991440298624179094789912293825936962261463493387908951110217695298140929790454080607124774964528032115133191393723661252485504845280781212252830640535442362761650464271377371598810819380871573399629468317686249207930918541786766121871394170796078598297089022363787746812244211333158519685748068836694055603779231303952582082762064055699997274988539151906020196182378903864601875887921219220618536419502047261799510952213964238272051829765254086216100392578687219998941934715436314875074175601745173408037024876732836209292555928764563731718974885071141329971932987129856
          else
            if r < 259 then
              24456805931159421015005345371430645718588350129215637068346903539917074697718753695717241951758618296240467959333242957360079740554661141600883269339146799851439082414047307443474881109535410450691935523123482058917676424732355416726882014952764636914783946730548489811789886387362935638803681369037780084948044101009383021990069105511265667878623790069844173629218197855939088467369288057548725796926219477809064468633586837327807166277994265008842848392398787249547503100267541255023827340501740493769096069188998653771626198214326023196626223099960581362360582180107960629134228007822566106213087665359904040269466456834092476185206551279924940075687382558542896930322317953575157146533573936651280330281350989613111644212047909052600141119855517854535133394889047366227149311695210147600002969883260118723036372664283788601040672391012564957157418457524477135550061332182155125816060492167274141647824393835985101401697897831907300032985275438720484125391354682255389179547965526830818196872843438395107595997002467533602586816831233511630321335363775417754729008711926281118141370810814610256698314581443392162574291038231934078243710000393220963670808553771256342368734292095788494827742414112173327921888357512845197178879609717811369454141697762984261939240971983784882452566237602226623722989125101032442561352867326748028862185156162570084550500347488069326982119732675721059391011001482500548550617827003192339232512518243321115555310833013818463927802700557027536409080327210190899914082627039619926770770079576294102272596298347790230064685919937023535761041346720901861710059686057045312961827588089451314020298904203074023867918673646429621829358003274482437944212550912899534003261130881420638634093870645175265164366204945185036678411877549601189329944065893325363223578531667877188187578326235392753679560486498022087923618367930564
            else
              if r < 271 then
                22946039204283723397315773492541972363758499381982422391059464642588360783400426513461518837934967144612763683584709840593589935950223500990616491584246687271703237735119438958776216498439961086610667421520881661460748884245810151336807354528538645516824935459881730569239413708943941505106941224137240974640148866410936890848264378837314193883057592492347735225910656167739444885385559490626638935476030797320206917797940824920442826748759956238546304186544769885212462504145653518057310301155442264615707339797146900663002377580690719169681317233237741913372447068560743925345770762001869934061765948203106953450170544102821980329411906864208689974637402579547673986456082687725422049189410960235556560185470993044201179972622489186175109989841645085207153546203948480238910342500293985384973345828567614136301796466708852812937776575566708399925347375480816007920985393075313883823937336741829876591418412999622453155374674076636803017132793417538187328582852907153011335959813949626780296549016255715994256864768870607584464691040729871353520766416748714331157894167281251115987014903740797710582644847217756000151892323355395491227024656656990300865140333900679531397449096042230700649083681600813685678879237924799874087964959043206757230636603057501667140719851583781367274989468297310050998801798366691442195208095758032718108445863310203495897672762889713573173223720003427648090065626677746867090260957226803573659248140344066720017395187187047639983348430929221217732755849170875134220445020373637968224327554159713315534145370081761656792067623614935391166339193772490784034831378090740897693117950924430926542655838362845051405902458891156947196759505517055793178873350263624809642828181059340789330255967670042038517905626103808851007397312110669754381476345885488079293927752683693520986495545189807618290438857434987403710727593132032
              else
                1418578664629370169358810739920275803643440495426396555711430486142348191164748743198628270945597618223691596880110063269781951339962104159032998333218689240064157938634424310742052532494111582979306161956486303699600238898813828897459019288560059107384634827370175294736977062637663201123893793806390678657860987457977892180731658870292073972718753756659524639597623277105976782072288373422259065732427772710355421679919940043589278884633052467188184294003354895129378332766569607506667140300080222424526457518245482930083401712156413934552379893769211559805629272503672026564638143723596881396143853481191021998393243861347666819039634405344715471421959093967240244722647331145589602514214956458384107343151706359113079509278143128784469719445821427781574029323028926920249534105294989415956577956651559755981238781347144798079612392539678057733542741346532219786506738521255866033242997987163054768707113034649998980806824104611508388219423474716627534620478305994292762518082597626919466198415869426091662488293874234676027177200349010984170080872485533902101446122866536726375417891175583119934623458898397157386020997957950630235301578931859601648928956713759171203361482150216216539875376487483064897410147424144774391407945853670151408543736374723060009955878711047676537835930936752193930017503526318262024201324995612370332961682863638192263198254770218075350434621123813569334341266325157943580101975807617526895199833273303026474261598925346245393124519054135282590478243807615974342565916173516174647642987355827422359026226962666563722170084268819640199673411793243589721226847611741891829612319849839623584777877845460946517716044043183797724261466627579888741860302937995728934311898221769386565513183842770324931270797000343772122213067069747238390252932139235751749304111869664316588188602947014483322443955899178054127812737
      else
        if r < 319 then
          if r < 294 then
            if r < 286 then
              22091775489368506807651543628477293651559584810661260706906197993563166082548841640050210475677688372340604833698605687280290180140784121880041196431183314612184052883573990305321640553068811328765553406477143896543191734090519234496802367953953251040316871901734711795881246155903202412699713775134796133907234168112172233001275973876681662297525260655254072631841811441345363700495491060513819091447565143475640284995013162114521156316278687393459192415210707446872603683331850728879431962212264365825020696184123170495269519675335958609693231074726488055658369237804410772353448572538942113848487690181856760479850600181978669778912963468324587268616421005623126103667348848911966728669073207373911012051695567509501521836590989098089668119211889348274686031760684654396390519488225648893599738555387080027804092268541040530384885517035168703356706185029983360852107832628263470032373660914140992593199323905381630445640585347539940619360593771971431946716776000078367655133493490209802496608634881482487408663494579157337088426407984364332734568788533859366890903238814375717822290387367379572415866229018621463449045463164144840338994840171202619679817508468009938139265273032443433095673771114547740651378951115629043160076383516452083148002468140502976161671774629170918442882266435083630784019100186315429214486612844055796911149095835521220562569430744488784635120796453005031359465981452014865446966007864921942470475358056087590419076750194473735859286701262857572744978694085521347596279954149065738030960323881459672615558895881325842931316599760722290186947037629189129604276137743386105800046115554855383871977523220500559895931570132531318160718955470691731887315108574623573353466628516025587079493507023176684624193401707629695177032925429601044069353669841886373214638971557326465603359524566447005850819471636985658452110395966146
            else
              if r < 291 then
                24194153576727875776901631771146009639203233660014594363722796462213165092280910412780413913676941249433492589789241229895463966417695245831125089574099806155606685446133712142437853744798763201515566301626631414673198926165202063082803215855937767370526178414589596075472866369631527386756797205065513846274344053753616007472842884601284760893062056438097582266032061088347910909647324051559334597230591364724219770433490402863691186055655712910455841399697919418039960747704066914917703409366944618665983462073817906646843797434020275018257830997453638628302914124352022348884370797479900243016192691261172107193325181482290750160850204330617352918616171413843711370277897743051859914436385842232103779872187358895810215082266860113736962768133775181423862336559924559791227227843508635870057269250287535709392724605292476076373894796653099307431112735171782405082738279137248097536665588313484170349395642722941838249488858368425739425500093898168011430515195221352020464507384231266615186412610688889013383138147521547284329167916197562267628053765000751590377827696407297903792741749492968829276166310957079457548073414773229127851677706190623635121007682264790715321738710911111892387793716348889565717373180588847939206429383377104238007510770044418635547891738418615713199332887308570312191734520247991783216212958707039328663958343923054957470289921332383553062074856199490629551890825322323128404237703902456459942229304214508717461046534543856704633754291131305252369636809891022730190748854256160389063440810387021010075852168230787126817541926946838177308736991494301564995726130592990934085118785825021355608674435300995090316665622492411171793678549403260960302109332341779582168452288496211738928286599157193043622422573195556806885627376160766566267942795788641433267703361998067279043013245867383634017582045128689973158558153867524
              else
                24259818982781316976951548757136577965979704559579695060288604329762410041983291765434625937892308209236929516038085092509433740251685670415749848864554846530603330755181164815044198635801520969202466648337524684726661341559547658294067402158443500418800258135976582463722690650338457296393226997749319112122054633665049451444587743705913901689200617069966883606822341011739586330022286438035193258436585138537582995251326158870183571621803640607331143958471413045267265683858586947862764237513408021426063913663282764281225547197869074688989619723599983620219122834055168810828402766769956539992540585214031010998392267343124408650594543201353588673078686181234518998505300528632379497209280743623676473358972401261282349608702849510094547620790641637612125046812128182053054185485293771245646127258060681231833671691275384833483144909755981562563130924636544855724108761687333687396415349064568174986645317015253080513264027349700521690055762746313812272159362637914856222042322607887503235294514747238456247157348490881429610962875460327975067652678193840379734826599906539984502290996773855628438130944125812494598471811648600809002543506770699139311911479882895284355144733415920385369546773961202311717523821054298743972133606093026003165901980623878687895971315272641786774274653549356909704722155754206599629924269171356652607490444459197030995007825991537447853289397232987981290329505115033654407915965297585288424313420424351373065808637263335484443532416716111081059254328067765663152856359917977573825075699691661202223335973787300639749895515163989496817349076151912086749544849484866545506149095931759783914761593429421600352927134162392078445792822903118684347548972169863740564873470892785726354028110335635329496953818067170706362315987608731076790333698972460240291975666954060018779279720132828973797614922859350612512061803365057
          else
            if r < 301 then
              14858478527560636816739365871205155113069255250195742369139487904356381898528704829494247213270888998615489920067874187214552229921344562705316921525428603723100247640222115552098713355743778984235187080256974079635317275327275268291894260938077885274041313955629464927577979872301922951566998280816094704223572788313645383399265436514463841197623556864005280041684051867834074698626927458833628540634359361098780009286618674470957133275299156914161682548015681736225989352563904023037095749280114717461797202342002331514770458708674373923361479796778820371625705318845546410988150798581570885726915830991426848785227983794870269677679829696337872061663951246060934581515866098803552182953046375958649258791802709641510653114384086288594163533629367789167254695739540755377149794222224822932538535084533959517474906255969437182546818529715262009011626405992173547065612713124756932894006456712392283751336838457362178576869988101756435075208888769139933784147388162685462242561340065172110165729480372247476266337009279474348317428773700210843319420345558078474996783352552125828142925035259483895123264532509521923425210007446529046164530115321437160847920966061942427603817290581332204955551629232697858274680857714243839395633065828413449100614656399508434329579490355192509589284765606349172025476932850039497964794736945079291805953751129293793666630012388877060889926432379050450691456381783073609545745309349129988465632854817713183769675846514962786157620368874588869829255657445352009370048129195254715093304324233568620440319406433551136387727294674227255459120276544922720308163462459001133134819112287992038338634686638411207871576986754559898073993944587146601308669999104585943259560855547717548218000156443083608607822019878111925306178863587668857484133677012165810576287107940674486801458513725401064259147250905294598531911933493248
            else
              if r < 309 then
                23603047684780881692536000423674219441490047890052152862736170485212145637077212893320616481855759395880983424230166659364746145318021289017110310866653463284576576543980480976230476177269340322739522867677354183821503678812188414097539858781381426927063260235981736013019369125640115963910092076861580593221758515235639630479921675106369694677533391925618871891304916664775007951534657269760343485293289116618616787780983816640120023888436802616015912423334192991171693607044555612588821115369635296823420648907582869364419698218920694813028466929571040815771627454862264275413074381052269558685549769130145638370443888710305569133374505076517716786625657211961200397120583700552649425330547847933686138293890737841285537917823013510258972503118926040565124365953824272394572616347112463862632675520958717942133794144661722303700397569825832426097091257112308411326191714323707465050050908879294778619921133518504966186298281323007658937747520670034316150773747636004155076030006196400294469920308636127419396813643691706359431623739907851130700741787326378416603617997396378831120452265334990735417786677712215669140276747519814851602905485733114624295978187598271451688558260371697164254151215945867265471698342479006627089712564853406053603208264626872247685852918799862230440567681558660296532502183262293106876028428626412085246932561894117671257697852152356158539624730614536618455144528660784364017339286441676293818943793867615010539898734944253742582125822429837700096899648412012623837586537287482312615607050160228309998411073788893360797649842410799729561110411105331187383167584065060532237576383758211176803638253134302744447559616258930122403339998188717214445583946906900302118120935811412609686135570479342505397333861374983553174877669612964912826279993946311159797797860253455917664950248871925201834337150178470566519926582935552
              else
                17029239136861258811396117414989468643380414000152951512804923521650436062598420001524403968451519285208039314036912656295444175018085212034390005954834855924889532020547234728713798917650276716278904583534542768754571028366602916423848869000482221049489827098525272875663976001990814870757555566948479735412701639169354193830390444886871435449904457167774101231892944024039041264652670871738282502818880794952413588087851665764005073233883045288060419400613592846877612801320937678090019387722490931473583495369195244607003998838289684373660545455816182034793202431418793877566653299634860033640773776525877202129089589191863272063965563148762532713784880777198868338398081831158997557257364300837892480717087902869313493914657312208161390119130102508058136196709669199732132695957012736353143986798925191310411078033121072147969704012566621879978969897321669563863530635302257927156267008752584009410877520671829514716555113489877875694752306606932164776271374208713285352444898782580060157704843898504583973038157239244588875594045480452748266941358117107035040027894021086940987192840024253810999803574872639667563383902533424296677009990739688502424435610062560946957793877946116418107901910976598561093848422837140748622409822095782269174316569401830690661131798924458674969876067303125266190504722386861363001134429961383980735484354246250005443285790696272135236614099288724843500766943128258430791121723882668984678514620784774101166487295084419621484016211691423459791860473643730976512288781899182266123306242137990608640892114994509567001835839865640714786054499038875941962931784606175189580776543569155990854852527537348407494537733675228823616291698952307856470143048727464246481450727841738470640852410489137591203791807081947906475600084705857255394195569287779920218767067764422215797345224696600283728347766481403207053580848988931
        else
          if r < 339 then
            if r < 331 then
              20777331131393630849157426560077438771398642139785259889738940021069459163909890356542021970447545481159011132198060171809793770075897773402464109100338797791916322772076563597473715234474788741882444809304887854904356286868657519317915321515728047902910938431671859007861514881488330383224635408586850083254563989881901343841067919962947134752683940942047485768704300967316806448966199528487727910522247242083861365554067026540491923274039745841025866255141090748302332842736200589343759295686062832741445390145095276237790996957057739195554565702253563529708464961332503156203473699590233736262466655911443253808215082597285135373153551884741895535727940676035649466392871781707571012538840464612040004975144315416044583470119961278592073415080465618834108183744775484220678038181472094547788013670315528153267804268905075961575030082629060486779509275242004651342344113783624002209298004372709015253683041480356403374160771216536850697751687906553244838869026979030757874596738718719098096133040321241403238451285845128121888868746130028766364307264084092773144047691720875188318488895424350928001028098027481160854361921977947712862016298429961476823995488546653135091459216644932549162669542873290613705319666760089084012323680092128323785608685237564701941919968007364003409781324500584892844988408351239462611668498608184226106299891402769063815127001592157754812250637959746520220005293121516320543778476272584685041032477492667281437677121026547237122186342007456764405595230824509442978128482200652195943033548134027892483900027365005927605680733988042460232671017611069929399723450301302416814699616138046255501302294202084378947535435435448806080253954194500254414435971592241814908820150723831941253132223790204251361670823366769006663348251525635092094195527106756141484649714644095276459734399881842988485246057932714837074272309445249
            else
              if r < 334 then
                21434621522862685125563550074340709090690323987872273818708765245109602521440173047613460412440036703608988885322957999286707606477940543402524445631724151978865901720022958115576524600049884412962154044321583057732612643759035030286545883954135409746527254768013596111520404640411160406069213366020584683384133580929851491279210550702215793011419600146234598933325299468925111820846670251149920391779994990347507113518583494265197324079690696298925685052287334003127570340420343843605048964280476413949792795427979840223711360912793852458319242008658788354067020729105633073379330134327066537152533949601807418104284666784655873798245152403142085617530731602191567137394084853269278515988367019706402634381384429728619228750789437446279971717946180326027581842175532123555926487438133265130366266465666469445997758744696081643959542912072854179347715816510404100678549568529455809059161199048517511858186584725796732856400746734298337291726648408540714452613536531980753608331186378195754357684932834545805098511621322192566591430967959737901818852760724218382348504133548366235818921376327220655608329816404006901209192447318057281970612775985813281178218598885838706590790680567727058891926668744608046521077614297659223159870922902445034420321673185238470678123654518756590736050328221301313269029101867520140125481117570900379121227878719871611178774085594875800192033237605978099716241936736012383164002067763312212213062284229971242805437441738467128684878033993580728881880788363752024833685164603069495122400301174571833164378781143936483251903031869847265063777888234065650205576862822318794271669165517947622796223870835057359749745772147251939473485889440807828692559203545373300521501101704372201349293599990699587770997056527715069354690961259339321454292014320713196504473984412184673637528603349191277767359493000869929544226869576197
              else
                869941522757632950584774538858787900401304872821453539808583160095522598461329093426018868249404697611650220835963827157712214541021728700924191071496515706593180022318514146886758604439325766973690252863768404949627605012878707097758148163274026378728685724266974079704655420264298326881949537359865707286172089636465605842763462277699026321177486472428506796821968105227724474286987013357094271062645564363156366845421027552718838485347842526672680787018515640812957436521909044681333441122563999931586984598923956996639428270517774881392069710360712517668968329372526026680296772082910481368193935269713539954990998565290061221597720792894983113759995109581522040492106474013683354549986563598620222107710654538706013002656785941026785802360936350157035370748468386247885861288742322086752070752556563959305873158081951672027092220285198832434610008172725501689243133003216858130487858801866280171989838273255044370309283336806072433037762890680328394304583368770652062352988909587080478108018070976338464120320311482975621457935263944794037843436097139611509185426774826971034064816274002846255989200298120686211490763909827363747638732443934142354970896844018036387273761732739359463976463802571430811829737248572396678919172956597248194262185236443537463627421575681555565745873977507990885223040104858950785729805807290584614715236046957490806210510291292002598621938252699906694324475000893011245859261521921136633413600602000665757090221103253216527013321522235286837105438410081921551686006817161030381228551711697902093664450141843647077928684765875202477117030942074913643721351704112632826632359569536352748264969816808315757773744869513782092256543201847571911099164910847465650962489635430344400319251120926936019103110945495067140252509146393955144139350258030624817516670725528082637720820512835293296422195301817816932057218
          else
            if r < 349 then
              if r < 346 then
                17423868942837076629054584019129339127628352661418243525490330682813975436769053919156760092134957828329441328775666814174619319737357823112297611621481573455138488560432237761216681824857146589933501767750608492915472105796117764334893670697517615390977714665744560287054091979328305152792806999902102882649508254055799440627350828136587950357303552919749641028694086312598251446390024460477798385013928730872194596087678026149828178476592131646841583911733354166565678634077703408892630884544864500739609226379281953004066658569694230030350366417600562248448865871631439779462439440918526526940428374190087478051916703169432831004404390635682253229148243843216498178908042806855884302176861602566301742225461148656927209414181947937037097530884662265486161513826069109359323894519185423128046062117318408195862346824981014679797460672534571302937275177413517530736524177848478459802321942100691671489203668875786656308679269979395170190688657016377803352900095133608072665739026027959892798059259517417652220543483901265027317158300705026346419309526477816030994199161825730696728128280420555937955193931923909181230128253175908860976804205396343763596887621887528213668282743291041909219673702935868450426932319943808264275548181586319886538930515481507155477198839840992425359613139664172906468493490218776771184724896624340539889597442586142896134402526895521807031173127042300279748591019667951897095558101261146374376142142483659051650238096626955070489975762943537491589244347788266002483299804582267669574716140680303939330058155779368824958045448845148206697398738592843461260736656674548942299695547084836736305950276360643645581509528679718890919206596341298761294336983036903284091987917198066126460602138143353688825827341753534429027188521114788305770684545564908089928045753316669813506835963594723003357145459842520250795567711125573
              else
                14924278446434328277550460563495672055157425325938693467795053548092679527186527786347927280803644543286184002797355155933386230024498717233649974210146992037205773804013040409006274872571743626629816673231803634852376064577765644717751652074629610921457592600186303653313033481180513323806209516306871053762910492744110178647298513319885301500035335981918302108678431503371650615138059149589751543843808755089785559100952667058768874073909715707378698365620107552364623027831071413454133854029259965951868986112643372427891452903251845539132660346769933157311175446450528693826249619631564136603890415221804453555024569193599964582711332391776577693686314304004691359715852515395788250735104270175264390718263408890331909090451056578112771850604831972662920909985086402825229684744834576119461971006449119968575274678445123127884895094922107518229501333910495223442746115905118135294428589300169207560248502904851265822557146261169085399196113681682088775804351808750934425961874937556869178227149459266688071649870893321837935304468698061790535132408265457329487571778901100404181148576248227471075958277840824800836294499200844286381376186386028105268788484862695996242974730360985089975107748394570594289921463797623546718087247844940670209890956356359514654871162709983022253374939543534770078772461638325666296123858843315636770120973071112109708895280993301101693520083576946692429120002722841724667569914366954447895443778765761316464429930127047944871965642150175110505549855828515050320292481492776209174349860638738147874464032394299192307798259714111825257212131367017462367197611690939896976056956706218543800345150432456872470288372365136982621880598273749161330268616914998589657776473319533842850992785306448760670339248342309025159272339527753539910893281706827250203467606104757563154781375456532434455269139470085673680676537925700
            else
              if r < 354 then
                18344577383381662155424997304039373156224659497770255733130777303950627292189369699861283603549471834549523701712791290723407457062544103054945613465126670976749583111062699295446101172662231614085928028216911908433045874083821425889659173317863105142656339479562235696677005596918358107310794847283295391799334571482563058880695475923058206686688636140139954491420833184848159153121736247856735881699496645253562434343762865884683259642909187963207380862717406822445318102256599932210160520021797618122959053255864917783411095829044637546492051650160203200564838440172789637936531033720618600979114035653631067286298746186733386512756251438609780916713571044772105486378785603222806372234444027288609352064600209549725417658054924602025220796271509875503606690948690069309590242110260342515947073100403847727725885479470131830104220978862872614943469573023185948041702366193012196513311471412346065668340602319361072514244592872486930349934807925511148270806097018164595773337651472971804877048232119842187701200084925206271943719985929271074120888311607418204943796157979475988521064262617604869444797911923773744446299935114275981624592540316019540159434651228311936239217243622204207915139141693256901878403850943383508299498502168449945475963780757556334022144471015173049329753228776338209401336067928262131832142913603871412827690691053892931708150148307832427203104045391272835361772900369020058762789689062589355119555114452174929730149988819239272049453092667740239307182297393651393363158261221047126819082062459885919768229760828425848679442525259559775361136285219287533849388832686823596426366111018216152477203297476965437096238992248871104012953563278638698545391145265987681390378849678174696994603886515883441133311622274478609005308409922688362048854132297084840914730879649672626587296119207662001181298096465390611114463769068165
              else
                20777337033403759913748967538606549309273478367282668707344846870448379565561040235141034737685871282422824187012795124885045252715163030182688023454086962805148630952323684482903678665560005363276913545321530239425750756100461247067185583409667373586466936354829026836871373407656013126388903864970642975609600638678261280145509929706188136995227582745254492985123146730730979509758948483073671229129811241133036987560014138851729521167447825590382455028262306044903679943231243491234832406538613411224475074673226419404659343975471317191889494751267912734578180761866288753647631872593461409729713165156642279151624088132890889184835750702045398039798104347365541873897441666373154541123143710588246442914808133029810254023548413011057760246960867030914584663156337710817838212249576804200457763322087548333137401125815122816951563773181044729890477925439711118875066870391819528705329875423858906472284968065133972740468919285593897125336450292754778929084451685297420761178843226189446226593727894440446427164857545999421275805318637354158296671472198591946324668375920656137931086372549446885107018194490436203764812430435474082254949728238739528292210117786398413504748920177577456624119340844581637216223707240279510154360132457143252894322082576856965996341648190684919698590868620773146566190280793205757398013293725087376799281246054142322212322778182257640666980657044894168303646186701108491511268047652743352714420472728235434894305068637079585802155971978393969617387998659319846341260765608086343095682583202500907995710679103962725102003846325678527716999984122386023131377740977167177143559402022852613200257484390901350270169142150300881113950709794473381408529267885866620411750312045086752134296574815288296332746753461768551058185069713830376034831162033576214329809137932209497583698933156428714990798938091487941599578076709508
  let ok := fun (i z : ℕ) =>
    let m := i+360*z
    let c := code i >>> (24*z)
    let k := c%64
    let a := (c >>> 15)%512
    let b := (c >>> 6)%512
    107 < m → ¬ 7 ∣ m →
    21*k^2 ≤ 8*m ∧ 3*m=7*k^2+2*(a^2+a*b+b^2)
  have all : ∀ i : Fin 360, ¬4 ∣ 7*i.val → ¬9 ∣ 7*i.val →
      7*i.val%3≠2 → (7*i.val%5=2 ∨ 7*i.val%5=3) → 7*i.val%8≠7 →
      ∀ z : Fin 256, ok i.val z.val := by
    unfold ok code
    decide +kernel
  have cert := all ⟨M%360,by omega⟩ (by dsimp;omega) (by dsimp;omega) (by dsimp;omega)
    (by dsimp;omega) (by dsimp;omega) ⟨M/360,by omega⟩
  dsimp only [ok] at cert
  rw [show M%360+360*(M/360)=M by omega] at cert
  exact ⟨_,_,_,cert lo m7⟩

-- A single index k with the indicated even exponents suffices.
-- The two families of indices M have no mention of the sequence.
def H1 : Prop :=
  ∀ M : ℕ, 92160 ≤ M → Squarefree M → Odd M → ¬7 ∣ M →
    M%3 ≠ 2 → (M%5=1 ∨ M%5=4) → M%8 ≠ 1 →
    ∃ k r : ℕ, 21*k^2 ≤ 8*M ∧ 3*M=7*k^2+2*r ∧
      ∀ p e : ℕ, p.Prime → p%3=2 → p^(2*e+1) ∣ r → p^(2*e+2) ∣ r

def H2 : Prop :=
  ∀ u : ℕ, 46080 ≤ u → Squarefree u → Odd u → ¬7 ∣ u →
    u%3 ≠ 1 → (u%5=2 ∨ u%5=3) →
    ∃ j r : ℕ, 21*j^2 ≤ 4*u ∧ 3*u=14*j^2+r ∧
      ∀ p e : ℕ, p.Prime → p%3=2 → p^(2*e+1) ∣ r → p^(2*e+2) ∣ r

lemma residue (n p k : ℕ) (h : n%p=k) : (n : ZMod p)=(k : ZMod p) := by
  rw [← h]
  conv_lhs => rw [← Nat.div_add_mod n p]
  simp

theorem main : H1 → H2 → OMA.R_oeis_a375204_R3_H1_R1.H3 := by
  intro h1 h2 n large h4 h9 h3 h5 h8 _ h7 exc res
  by_cases sq : 49 ∣ n
  · exact multiples n sq exc
  obtain ⟨M,rfl⟩ := Nat.dvd_of_mod_eq_zero h7
  have m7 : ¬7 ∣ M := by omega
  have c3 : 7*M%3≠2 := by
    intro e
    exact h3 (by simpa using residue _ _ _ e)
  have c5 : 7*M%5=2 ∨ 7*M%5=3 := by
    have h : ((7*M:ℕ):ZMod 5)=2 ∨ ((7*M:ℕ):ZMod 5)=3 := h5
    have t := Nat.mod_lt (7*M) (by decide : 0 < 5)
    generalize f : 7*M%5=i at t
    rw [residue _ _ _ f] at h
    interval_cases i <;> first | decide | (revert h;decide)
  by_cases small : M < 92160
  · obtain ⟨k,a,b,l,e⟩ := certified M (by omega) small m7 h4 h9 c3 c5 h8
    exact useNorm M k a b m7 (by exact_mod_cast e) l res
  rcases classes M m7 h4 h9 c5 exc with sf|⟨q,qp,ql,eq⟩
  case inr =>
    rw [eq,show 7*(61*q^2)=427*q^2 by ring]
    exact exceptional q qp ql
  obtain ⟨k,r,hk,er,good⟩ : ∃ k r : ℕ, 21*k^2 ≤ 8*M ∧ 3*M=7*k^2+2*r ∧
      ∀ p e : ℕ, p.Prime → p%3=2 → p^(2*e+1) ∣ r → p^(2*e+2) ∣ r := by
    rcases Nat.even_or_odd M with ⟨u,eu⟩|odd
    · have su : Squarefree u := sf.squarefree_of_dvd ⟨2,by omega⟩
      obtain ⟨j,r,hj,eq,t⟩ := h2 u (by omega) su (by rw [Nat.odd_iff];omega)
        (by omega) (by omega) (by omega)
      exact ⟨2*j,r,by linarith,by linarith,t⟩
    · exact h1 M (by omega) sf odd m7 (by omega) (by omega) (by omega)
  have hr : 0 < r := by omega
  obtain ⟨x,y,hxy⟩ := normCriterion r hr good
  apply useNorm M k x y m7 _ hk res
  rw [hxy]
  exact_mod_cast er

end OMA.R_oeis_a375204_R3_H1_R1_H3_R1
