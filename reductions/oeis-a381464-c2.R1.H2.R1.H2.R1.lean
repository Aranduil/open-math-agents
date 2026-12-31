import OMAReductions.R_oeis_a381464_c2_R1_H2_R1

-- Reduction oeis-a381464-c2.R1.H2.R1.H2.R1 of step oeis-a381464-c2.R1.H2.R1.H2
-- Credit: @PythonProgrammer77

namespace OMA.R_oeis_a381464_c2_R1_H2_R1_H2_R1

open OMA.S_oeis_a381464_c2 OMA.R_oeis_a381464_c2_R1

/-- Since p also has a history, u < p². Cubing the crossing inequality
and using u³ < v² gives a substantially narrower range for y. -/
lemma power_bound {x y m n q u c d v p : ℕ}
    (hx : 2 ≤ x) (xy : x < y) (_hd : 0 < d)
    (ve : v = d*x^m) (qe : q = d*y^m)
    (hc : 1 ≤ c) (dv : d ∣ c*y^n)
    (eq : (q+c)*y^n = u*d*x^(m+n))
    (hp : 2 ≤ p) (ap : a p = u) (pu : v = p*u) (hu : 2 ≤ u) :
    y^(3*m+n) < c^2*x^(5*m+3*n) := by
  have hy : 0 < y := by omega
  have h : y^(m+n) < u*x^(m+n) := by
    apply Nat.lt_of_mul_lt_mul_left (a := d)
    calc
      d*y^(m+n) = q*y^n := by rw [qe,pow_add,mul_assoc]
      _ < (q+c)*y^n := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = d*(u*x^(m+n)) := by rw [eq]; ring
  have le := Nat.le_of_dvd (by positivity : 0 < c*y^n) dv
  have up : u < p^2 := by
    by_cases fp : st (p-2) p = 0
    · have s := short_free hp fp
      rw [ap] at s
      nlinarith
    obtain ⟨t,_,tp,_,e⟩ := forced_value hp fp
    rw [ap] at e
    nlinarith
  have cube : u^3 < v^2 := by
    rw [pu,mul_pow,show u^3 = u*u^2 by ring]
    exact Nat.mul_lt_mul_of_pos_right up (by positivity)
  apply Nat.lt_of_mul_lt_mul_right (a := y^(2*n))
  calc
    y^(3*m+n)*y^(2*n) = (y^(m+n))^3 := by ring
    _ < (u*x^(m+n))^3 := Nat.pow_lt_pow_left h (by decide)
    _ ≤ (c*y^n*x^m)^2*(x^(m+n))^3 := by
      rw [mul_pow u]
      refine Nat.mul_le_mul_right _ (cube.le.trans (Nat.pow_le_pow_left ?_ 2))
      rw [ve]
      exact Nat.mul_le_mul_right _ le
    _ = c^2*x^(5*m+3*n)*y^(2*n) := by ring

lemma grow {x z m n a b : ℕ} (na : a ≤ n) (diff : n+b ≤ m)
    (init : 81*(x^8)^a*(x^5)^b ≤ (z^4)^a*(z^3)^b)
    (cx : x^8 ≤ z^4) (cz : x^5 ≤ z^3) :
    81*x^(5*m+3*n) ≤ z^(3*m+n) := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le na
  obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le diff
  rw [hw,hu]
  calc
    _ = 81*(x^8)^a*(x^5)^b*((x^8)^u*(x^5)^w) := by ring
    _ ≤ (z^4)^a*(z^3)^b*((z^4)^u*(z^3)^w) :=
      Nat.mul_le_mul init (Nat.mul_le_mul (Nat.pow_le_pow_left cx _) (Nat.pow_le_pow_left cz _))
    _ = _ := by ring

/-- Remove the common factor of the offset and the multiplier.
The complementary factor E is absorbed by u. The quotient B has
no primes in common with D, so it must divide g*x^m. -/
lemma normalize_eq {x y m n q u c d v p : ℕ}
    (hx : 2 ≤ x) (xy : x < y) (cop : x.Coprime y)
    (hd : 0 < d) (ve : v = d*x^m) (qe : q = d*y^m)
    (hc : 1 ≤ c) (dv : d ∣ c*y^n)
    (eq : (q+c)*y^n = u*d*x^(m+n)) (pu : v = p*u) :
    ∃ g C D E B : ℕ, 0 < g ∧ 0 < C ∧ 0 < D ∧ 0 < E ∧ 0 < B ∧
      d = g*D ∧ c = g*C ∧ D.Coprime C ∧ y^n = D*E ∧
      D*y^m+C = B*x^(m+n) ∧ u = E*B ∧ B ∣ g*x^m ∧ E ∣ g*D := by
  let g := d.gcd c
  let D := d/g
  let C := c/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have de : d = g*D := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d c)).symm
  have ce : c = g*C := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d c)).symm
  have dc : D.Coprime C := Nat.coprime_div_gcd_div_gcd hg
  have hD : 0 < D := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at de;omega)
  have hC : 0 < C := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at ce;omega)
  rw [de,ce,mul_assoc] at dv
  obtain ⟨E,he⟩ := dc.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hg dv)
  have hy : 0 < y := by omega
  have hE : 0 < E := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero] at he;exact (by positivity : 0 < y^n).ne' he)
  have ey : E ∣ y^n := ⟨D,he.trans (mul_comm _ _)⟩
  have core : (D*y^m+C)*E = u*x^(m+n) := by
    apply Nat.eq_of_mul_eq_mul_left hd
    calc
      d*((D*y^m+C)*E) = (q+c)*y^n := by rw [qe,de,ce,he];ring
      _ = d*(u*x^(m+n)) := by rw [eq];ring
  obtain ⟨B,hB⟩ := (Nat.Coprime.of_dvd_left ey (cop.symm.pow n (m+n))).dvd_of_dvd_mul_right
    (show E ∣ u*x^(m+n) by rw [← core];exact dvd_mul_left _ _)
  have e : D*y^m+C = B*x^(m+n) := by
    apply Nat.eq_of_mul_eq_mul_right hE
    rw [core,hB];ring
  have pos : 0 < B := Nat.pos_of_ne_zero (by intro h;rw [h,zero_mul] at e;omega)
  have DB : D.Coprime B := by
    apply Nat.Coprime.of_dvd_right (show B ∣ D*y^m+C from ⟨_,e⟩)
    unfold Nat.Coprime
    rw [add_comm, mul_comm D, Nat.gcd_add_mul_right_right]
    exact dc
  have divu : E*B ∣ g*D*x^m := ⟨p, by rw [← de,← ve,pu,hB,mul_comm]⟩
  have bg : B ∣ g*x^m := by
    apply DB.symm.dvd_of_dvd_mul_left
    rw [show D*(g*x^m) = g*D*x^m by ring]
    exact dvd_trans (dvd_mul_left _ _) divu
  exact ⟨g,C,D,E,B,hg,hC,hD,hE,pos,de,ce,dc,he,e,hB,bg,
    (Nat.Coprime.of_dvd_left ey (cop.symm.pow n m)).dvd_of_dvd_mul_right
      (dvd_trans (dvd_mul_right _ _) divu)⟩
lemma cycle {P M L a : ℕ} (l : 0 < L)
    (h : P^(a+L) ≡ P^a [MOD M]) (k : ℕ) :
    P^(a+k) ≡ P^(a+k%L) [MOD M] := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k < L
    · rw [Nat.mod_eq_of_lt small]
    have t := ih (k-L) (by omega)
    rw [Nat.mod_eq_sub_mod (by omega : L ≤ k)]
    apply Nat.ModEq.trans _ t
    have h' := h.mul_right (P^(k-L))
    rw [← pow_add, ← pow_add, show a+L+(k-L) = a+k by omega] at h'
    exact h'

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
lemma sieve :
    ∀ r : Fin 4,
    let (P,x,L,M,F) := ([(3,2,16,85*64*3,64),(2,3,8,5*3*32,3),
      (5,3,108,111568912*81*5,81),(7,3,18,5624*27*7,27)] : List (ℕ × ℕ × ℕ × ℕ × ℕ))[r.val]!
    0 < L ∧ F ∣ M ∧ F ∣ x^8 ∧
    P^(5+L) ≡ P^5 [MOD M] ∧ x^(8+L) ≡ x^8 [MOD M] ∧
    ∀ i : Fin L, ∀ c : Fin 9, (P^(5+i.val)+(c.val+1))%F = 0 →
      ∀ b : Fin 9, (b.val+1)*(c.val+1) ≤ 9 →
      ∀ j : Fin L, (P^(5+i.val)+(c.val+1))%M ≠ ((b.val+1)*x^(8+j.val))%M := by
  decide +kernel

lemma impossible {P x H T b C : ℕ}
    (pair : (P = 3 ∧ x = 2) ∨ (P = 2 ∧ x = 3) ∨ (P = 5 ∧ x = 3) ∨ (P = 7 ∧ x = 3))
    (hH : 5 ≤ H) (hT : 8 ≤ T) (hb : 0 < b) (hc : 0 < C)
    (tiny : b*C ≤ 9) (eq : P^H+C = b*x^T) : False := by
  let rows : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
    [(3,2,16,85*64*3,64),(2,3,8,5*3*32,3),(5,3,108,111568912*81*5,81),(7,3,18,5624*27*7,27)]
  have ex : ∃ r : Fin 4, ∃ L M F : ℕ, rows[r.val]! = (P,x,L,M,F) := by
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨0,16,85*64*3,64,by decide⟩
    · exact ⟨1,8,5*3*32,3,by decide⟩
    · exact ⟨2,108,111568912*81*5,81,by decide⟩
    · exact ⟨3,18,5624*27*7,27,by decide⟩
  obtain ⟨r,L,M,F,e⟩ := ex
  have tab := sieve r
  unfold rows at e
  rw [e] at tab
  obtain ⟨l,fm,fx,ph,xt,test⟩ := tab
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hH
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hT
  have a := (cycle l ph i).add_right C
  have t := (cycle l xt j).mul_left b
  have dvd : F ∣ P^(5+i%L)+C := by
    apply (a.dvd_iff fm).mp
    rw [eq]
    exact dvd_mul_of_dvd_right (dvd_trans fx (Nat.pow_dvd_pow _ (by omega))) _
  have cl : C ≤ 9 := (Nat.le_mul_of_pos_left C hb).trans tiny
  have bl : b ≤ 9 := (Nat.le_mul_of_pos_right b hc).trans tiny
  have test' := test ⟨i%L,Nat.mod_lt _ l⟩ ⟨C-1,by omega⟩
  dsimp only at test'
  rw [Nat.sub_add_cancel hc] at test'
  specialize test' (Nat.mod_eq_zero_of_dvd dvd) ⟨b-1,by omega⟩
  dsimp only at test'
  rw [Nat.sub_add_cancel hb] at test'
  rw [eq] at a
  exact test' tiny ⟨j%L,Nat.mod_lt _ l⟩ (a.symm.trans t)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
lemma early :
    ∀ k : Bool, let m := if k then 3 else 5
    let n := if k then 2 else 3
    ∀ j : Fin 13, let y := j.val
    3 < y → Nat.gcd 3 y = 1 → y^(3*m+n) < 81*3^(5*m+3*n) →
    ∀ t : Fin (y^n+1), y^n % t.val = 0 →
    ∀ C : Fin 9, (t.val*y^m+(C.val+1))%(3^(m+n)) ≠ 0 := by
  decide +kernel

lemma prime_case {P x y m n g C D B k : ℕ}
    (pair : (P = 3 ∧ x = 2) ∨ (P = 2 ∧ x = 3) ∨ (P = 5 ∧ x = 3) ∨ (P = 7 ∧ x = 3))
    (pp : Nat.Prime P) (xp : Nat.Prime x)
    (yk : y = P^k) (hk : 0 < k) (hm : 5 ≤ m) (hn : 3 ≤ n)
    (hg : 0 < g) (hc : 0 < C) (tiny : g*C ≤ 9)
    (dv : D ∣ y^n) (bg : B ∣ g*x^m)
    (eq : D*y^m+C = B*x^(m+n)) : False := by
  rw [yk, ← pow_mul] at dv eq
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow pp).mp dv
  obtain ⟨b,w,bg1,wx,rfl⟩ := Nat.dvd_mul.mp bg
  obtain ⟨r,_,rfl⟩ := (Nat.dvd_prime_pow xp).mp wx
  rw [← pow_add, mul_assoc, ← pow_add] at eq
  have hb : 0 < b := Nat.pos_of_ne_zero (by intro h;rw [h,zero_mul] at eq;omega)
  exact impossible pair (by nlinarith) (by omega) hb hc
    ((Nat.mul_le_mul_right C (Nat.le_of_dvd hg bg1)).trans tiny) eq

lemma classify {i m n : ℕ} (hm : m = Nat.fib (i+3)) (hn : n = Nat.fib (i+2)) :
    (m = 2 ∧ n = 1) ∨ (m = 3 ∧ n = 2) ∨ (m = 5 ∧ n = 3) ∨
    (5 ≤ n ∧ n+3 ≤ m) := by
  subst m n
  rcases i with _|(_|(_|i))
  · decide
  · decide
  · decide
  right;right;right
  have a := Nat.fib_mono (show 5 ≤ i+3+2 by omega)
  have b := Nat.fib_mono (show 4 ≤ i+3+1 by omega)
  rw [show i+3+3=i+3+1+2 by omega,Nat.fib_add_two (n := i+3+1)]
  rw [show Nat.fib 5 = 5 by decide] at a
  rw [show Nat.fib 4 = 3 by decide] at b
  exact ⟨a, (Nat.add_le_add_left b _).trans_eq (Nat.add_comm _ _)⟩

lemma exclude {i m n x y g C D B : ℕ}
    (hm : m = Nat.fib (i+3)) (hn : n = Nat.fib (i+2))
    (hx : 2 ≤ x) (hx2 : m = 2 → 4 ≤ x) (hx3 : m = 3 → 3 ≤ x)
    (xy : x < y) (cop : x.Coprime y) (hg : 0 < g) (hc : 0 < C) (tiny : g*C ≤ 9)
    (dv : D ∣ y^n) (bg : B ∣ g*x^m) (eq : D*y^m+C = B*x^(m+n))
    (bound : y^(3*m+n) < 81*x^(5*m+3*n)) : 4 ≤ x := by
  have hy : 0 < y := by omega
  have sizes := classify hm hn
  by_contra! small
  have cl : C ≤ 9 := (Nat.le_mul_of_pos_left C hg).trans tiny
  have aux := Nat.le_of_dvd (by positivity : 0 < y^n) dv
  have notLarge : ∀ z : ℕ, 81*x^(5*m+3*n) ≤ z^(3*m+n) → y < z := by
    intro z h
    by_contra! bad
    exact (bound.trans_le (h.trans (Nat.pow_le_pow_left bad _))).false
  rcases (show x = 2 ∨ x = 3 by omega) with rfl|rfl
  · have hm' : 5 ≤ m := by omega
    have hn' : 3 ≤ n := by omega
    have lim := notLarge 5 (grow (a := 3) (b := 2) hn' (by omega)
      (by decide) (by decide) (by decide))
    have y3 : y = 3 := by
      interval_cases y
      · rfl
      · exact absurd cop (by decide)
    exact prime_case (P := 3) (k := 1) (by simp) (by decide) (by decide) y3
      (by decide) hm' hn' hg hc tiny dv bg eq
  by_cases earlycase : m = 3 ∨ m = 5
  · have pick : ∃ k : Bool, (if k then 3 else 5) = m ∧ (if k then 2 else 3) = n ∧ y < 13 := by
      rcases earlycase with h|h
      · have hn' : n = 2 := by omega
        exact ⟨true,h.symm,hn'.symm,notLarge 13 (by rw [h,hn'];decide)⟩
      · have hn' : n = 3 := by omega
        exact ⟨false,h.symm,hn'.symm,notLarge 13 (by rw [h,hn'];decide)⟩
    obtain ⟨k,km,kn,l⟩ := pick
    have t := early k
    dsimp only at t
    rw [km,kn] at t
    specialize t ⟨y,l⟩ xy cop bound ⟨D,Nat.lt_succ_of_le aux⟩ (Nat.mod_eq_zero_of_dvd dv) ⟨C-1,by omega⟩
    dsimp only at t
    rw [Nat.sub_add_cancel hc,eq] at t
    exact t (Nat.mod_eq_zero_of_dvd (dvd_mul_left _ _))
  have hm' : 5 ≤ m := by omega
  have hn' : 5 ≤ n := by omega
  have lim := notLarge 10 (grow (a := 5) (b := 3) hn' (by omega)
    (by decide) (by decide) (by decide))
  have pp : ∃ P k : ℕ, (P = 2 ∨ P = 5 ∨ P = 7) ∧ Nat.Prime P ∧ y = P^k ∧ 0 < k := by
    interval_cases y
    · exact ⟨2,2,by decide⟩
    · exact ⟨5,1,by decide⟩
    · exact absurd cop (by decide)
    · exact ⟨7,1,by decide⟩
    · exact ⟨2,3,by decide⟩
    · exact absurd cop (by decide)
  obtain ⟨P,k,p,pr,yk,hk⟩ := pp
  exact prime_case (by omega) pr (by decide) yk hk hm' (by omega) hg hc tiny dv bg eq

/-- The forced case imposes square divisibilities in opposite directions.
A free predecessor instead requires a gap of at most nine. -/
lemma next_forced {m n x y D E B g p t : ℕ}
    (cop : x.Coprime y) (ye : y^n = D*E)
    (dc : D.Coprime B) (e : g*D*x^m = p*(E*B)) (f : E*B = t*p) :
    D ∣ E^2 ∧ x^m ∣ B^2 := by
  have a : g*D*x^m ∣ (E*B)^2 := by
    refine ⟨t,?_⟩
    rw [e,f];ring
  rw [mul_pow] at a
  have ex := Nat.Coprime.of_dvd_right (show E ∣ y^n by rw [ye]; exact dvd_mul_left _ _)
    (cop.pow m n)
  exact ⟨(dc.pow_right 2).dvd_of_dvd_mul_right
    (dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left D g) _) a),
    (ex.pow_right 2).dvd_of_dvd_mul_left (dvd_trans (dvd_mul_left _ _) a)⟩

/- The remaining questions involve only positive integers. In both,
A = E*B and V = g*D*x^m. In the free case V = A(A-h) for some
h in [1,9]. In the forced case A²/V is an integer t with t² < A < t³. -/
def H1 : Prop :=
  ∀ i m n x y g C D E B h : ℕ,
    m = Nat.fib (i+3) → n = Nat.fib (i+2) →
    4 ≤ x → x < y → x.Coprime y →
    0 < g → 0 < C → 0 < D → 0 < E → 0 < B → g*C ≤ 9 →
    y^(3*m+n) < (g*C)^2*x^(5*m+3*n) →
    y^n = D*E → D.Coprime C → E ∣ g*D → B ∣ g*x^m →
    D*y^m+C = B*x^(m+n) →
    1 ≤ h → h ≤ 9 → 2+h ≤ E*B →
    E*B * (E*B-h) ≠ g*D*x^m

def H2 : Prop :=
  ∀ i m n x y g C D E B t : ℕ,
    m = Nat.fib (i+3) → n = Nat.fib (i+2) →
    4 ≤ x → x < y → x.Coprime y →
    0 < g → 0 < C → 0 < D → 0 < E → 0 < B → g*C ≤ 9 →
    y^(3*m+n) < (g*C)^2*x^(5*m+3*n) →
    y^n = D*E → D.Coprime C → E ∣ g*D → B ∣ g*x^m →
    D*y^m+C = B*x^(m+n) → D ∣ E^2 → x^m ∣ B^2 →
    2 ≤ t → t^2 < E*B → E*B < t^3 → t ∣ E*B →
    (E*B)^2 ≠ t*(g*D*x^m)

theorem main : H1 → H2 → OMA.R_oeis_a381464_c2_R1_H2_R1.H2 := by
  intro f z i m n x y d u v q c p hm hn hx hx2 hx3 xy cop hc h9 _ hd dv ve qe hu _ _
    _ _ eq _ _ _ hp pu ap vp _ _
  have bound := power_bound hx xy hd ve qe hc dv eq hp ap vp hu
  obtain ⟨g,C,D,E,B,hg,hC,hD,hE,hB,de,ce,dc,ye,key,ue,bg,eg⟩ :=
    normalize_eq hx xy cop hd ve qe hc dv eq vp
  rw [ce] at h9 bound
  have big := exclude hm hn hx hx2 hx3 xy cop hg hC h9 ⟨E,ye⟩ bg key
    (bound.trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h9 2)))
  rw [de] at ve
  rw [ue] at vp pu ap
  by_cases fp : st (p-2) p = 0
  · have gap := shift_nine hp fp
    rw [ap] at gap
    apply f i m n x y g C D E B (E*B-p) hm hn big xy cop hg hC hD hE hB h9 bound
      ye dc eg bg key (by omega) (by omega) (by omega)
    rw [show E*B-(E*B-p) = p by omega, mul_comm (E*B),← vp,ve]
  obtain ⟨t,ht,tp,atp,e⟩ := forced_value hp fp
  rw [ap] at e
  have db : D.Coprime B := by
    apply Nat.Coprime.of_dvd_right (show B ∣ D*y^m+C from ⟨_,key⟩)
    unfold Nat.Coprime
    rw [add_comm, mul_comm D, Nat.gcd_add_mul_right_right]
    exact dc
  obtain ⟨de2,xb2⟩ := next_forced cop ye db (ve.symm.trans vp) e
  have pt : p < t^2 := by
    by_cases ft : st (t-2) t = 0
    · have s := short_free ht ft
      rw [atp] at s
      nlinarith only [ht,s]
    obtain ⟨r,_,rt,_,a'⟩ := forced_value ht ft
    rw [atp] at a'
    nlinarith only [rt,ht,a']
  apply z i m n x y g C D E B t hm hn big xy cop hg hC hD hE hB h9 bound ye dc eg bg key de2 xb2 ht
  · rw [e,pow_two];exact Nat.mul_lt_mul_of_pos_left tp (by omega)
  · rw [e,show t^3=t*t^2 by ring];exact Nat.mul_lt_mul_of_pos_left pt (by omega)
  · exact ⟨p,e⟩
  · rw [← ve,vp,e];ring

end OMA.R_oeis_a381464_c2_R1_H2_R1_H2_R1
