import OMAReductions.R_oeis_a381464_c2_R1_H2_R1

-- Reduction oeis-a381464-c2.R1.H2.R1.H1.R1 of step oeis-a381464-c2.R1.H2.R1.H1
-- Credit: @PythonProgrammer77

namespace OMA.R_oeis_a381464_c2_R1_H2_R1_H1_R1

open OMA.S_oeis_a381464_c2 OMA.R_oeis_a381464_c2_R1

/-- An integral form of the first-order bound for a power. -/
lemma loss {a b S R : ℕ} (ab : a ≤ b) (step : b*S ≤ a*S + R*b) (k : ℕ) :
    b^k*S ≤ a^k*S + k*R*b^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ]
    calc
      _ = b^k*(b*S) := by ring
      _ ≤ b^k*(a*S+R*b) := Nat.mul_le_mul_left _ step
      _ = b^k*S*a + R*b^k*b := by ring
      _ ≤ (a^k*S + k*R*b^k)*a + R*b^k*b :=
        by gcongr
      _ = a^k*a*S + k*R*b^k*a + R*b^k*b := by ring
      _ ≤ a^k*a*S + k*R*b^k*b + R*b^k*b := by gcongr
      _ = _ := by ring

/-- If the two rational factors lose at most R/S apiece and take a
larger integer A down to at most B, then one unit must be lost. -/
lemma gap {a b c d S R A B m n : ℕ}
    (bp : 0 < b) (dp : 0 < d) (ab : a ≤ b) (cd : c ≤ d)
    (l : b*S ≤ a*S + R*b) (r : d*S ≤ c*S + R*d)
    (lt : B < A) (ineq : A*(a^m*c^n) ≤ B*(b^m*d^n)) :
    S ≤ (m+n)*R*(B+1) := by
  have p : b^m*d^n*S ≤ a^m*c^n*S + (m+n)*R*(b^m*d^n) := by
    calc
      _ = b^m*S*d^n := by ring
      _ ≤ (a^m*S + m*R*b^m)*d^n := Nat.mul_le_mul_right _ (loss ab l m)
      _ = a^m*(d^n*S)+m*R*b^m*d^n := by ring
      _ ≤ a^m*(c^n*S + n*R*d^n)+m*R*b^m*d^n := by
        gcongr
        exact loss cd r n
      _ = a^m*c^n*S + a^m*(n*R*d^n) + m*R*b^m*d^n := by ring
      _ ≤ a^m*c^n*S + b^m*(n*R*d^n) + m*R*b^m*d^n := by gcongr
      _ = _ := by ring
  have aux : (B+1)*(a^m*c^n) ≤ B*(b^m*d^n) :=
    (Nat.mul_le_mul_right _ lt).trans ineq
  apply Nat.le_of_mul_le_mul_left _ (show 0 < b^m*d^n by positivity)
  nlinarith only [Nat.mul_le_mul_left (B+1) p, Nat.mul_le_mul_right S aux]

lemma determinant (i x : ℕ) :
    let m := Nat.fib (i+3)
    let n := Nat.fib (i+2)
    2 ≤ m ∧ 1 ≤ n ∧ n < m ∧
    ∃ s t : ℕ, ((s = x ∧ t = 1) ∨ (s = 1 ∧ t = x)) ∧
      t*x^(m*m) = s*x^(n*(m+n)) := by
  induction i with
  | zero =>
    change 2 ≤ 2 ∧ 1 ≤ 1 ∧ 1 < 2 ∧ _
    refine ⟨by decide,by decide,by decide,x,1,Or.inl ⟨rfl,rfl⟩,?_⟩
    change 1*x^(2*2) = x*x^(1*(2+1))
    ring
  | succ i ih =>
    let m := Nat.fib (i+3)
    let n := Nat.fib (i+2)
    obtain ⟨hm,hn,nm,s,t,sw,e⟩ := ih
    change t*x^(m*m) = s*x^(n*(m+n)) at e
    change 2 ≤ m at hm
    change 1 ≤ n at hn
    change n < m at nm
    dsimp only
    rw [show Nat.fib (i+1+3) = m+n by
      rw [show i+1+3=i+2+2 by omega,Nat.fib_add_two,add_comm],
      show Nat.fib (i+1+2) = m by rfl]
    refine ⟨by omega,by omega,by omega,t,s,?_,?_⟩
    · rcases sw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
    calc
      _ = s*x^(n*(m+n))*x^(m*(m+n)) := by ring
      _ = _ := by rw [← e];ring
lemma normalize_eq {x y m n q u c d : ℕ}
    (hx : 2 ≤ x) (xy : x < y) (cop : x.Coprime y)
    (hd : 0 < d) (qe : q = d*y^m)
    (hc : 1 ≤ c) (dv : d ∣ c*y^n)
    (eq : (q+c)*y^n = u*d*x^(m+n)) :
    ∃ g C D E B : ℕ, 0 < g ∧ 0 < C ∧ 0 < D ∧ 0 < E ∧ 0 < B ∧
      d = g*D ∧ c = g*C ∧ D.Coprime C ∧ y^n = D*E ∧
      D*y^m+C = B*x^(m+n) ∧ u = E*B := by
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
  exact ⟨g,C,D,E,B,hg,hC,hD,hE,pos,de,ce,dc,he,e,hB⟩

lemma ratio {x y m n g C D E B s t u v q : ℕ}
    (det : t*x^(m*m) = s*x^(n*(m+n))) (ye : y^n = D*E)
    (key : D*y^m+C = B*x^(m+n)) (ue : u = E*B) (ve : v = g*D*x^m)
    (qe : q = g*D*y^m) :
    (g^m*D^(2*m+n)*s)*(u^m*(q+g*C)^n) = (B^(m+n)*t)*(v^m*q^n) := by
  rw [qe,ve,ue,show g*D*y^m+g*C = g*(B*x^(m+n)) by rw [← key];ring]
  symm
  calc
    _ = (t*x^(m*m))*B^(m+n)*g^(m+n)*D^(m+n)*(y^n)^m := by ring
    _ = _ := by rw [det,ye];ring

lemma inverse {x y m n g D E Z h s t : ℕ}
    (det : t*x^(m*m) = s*x^(n*(m+n))) (ye : y^n = D*E) :
    (g^n*Z^m*t)*((h*x^(m+n))^m*(E*y^m)^n) =
    (h^m*E^(m+n)*s)*((D*Z)^m*(g*x^(2*m+n))^n) := by
  calc
    _ = (t*x^(m*m))*x^(m*n)*g^n*Z^m*h^m*E^n*(y^n)^m := by ring
    _ = _ := by rw [det,ye];ring

lemma makeZ {x y m n g D E B C h : ℕ}
    (_hD : 0 < D) (hh : 1 ≤ h) (hx : 2 ≤ x)
    (key : D*y^m+C = B*x^(m+n)) (gap' : E*B+h = g*D*x^m) :
    ∃ Z : ℕ, 0 < Z ∧ D*Z = h*x^(m+n)+C*E ∧ E*y^m+Z = g*x^(2*m+n) := by
  have e : D*(E*y^m)+(h*x^(m+n)+C*E) = D*(g*x^(2*m+n)) := by
    calc
      _ = E*(D*y^m+C)+h*x^(m+n) := by ring
      _ = (E*B+h)*x^(m+n) := by rw [key];ring
      _ = _ := by rw [gap'];ring
  have sm : E*y^m < g*x^(2*m+n) := by
    apply Nat.lt_of_mul_lt_mul_left (a := D)
    rw [← e]
    exact Nat.lt_add_of_pos_right (by positivity)
  obtain ⟨Z,hZ⟩ := Nat.exists_eq_add_of_le sm.le
  refine ⟨Z,by omega,?_,hZ.symm⟩
  rw [hZ,mul_add D] at e
  exact (Nat.add_left_cancel e).symm

lemma separated {x y d u v q c m n : ℕ}
    (xy : x < y) (_hd : 0 < d) (nm : n < m)
    (ve : v = d*x^m) (qe : q = d*y^m) (hc : c ≤ 9) (gap' : v ≤ u+9)
    (large : 100 ≤ v) (eq : (q+c)*y^n = u*d*x^(m+n)) : 9*v ≤ q := by
  have pv : 0 < v := by omega
  have px : 0 < x^n := by
    have a : 0 < x^m := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at ve;omega)
    exact lt_of_lt_of_le (by decide : 0 < 1) (Nat.one_le_pow _ _ (by
      by_contra! h
      rw [show x = 0 by omega,zero_pow (by omega : m ≠ 0)] at a
      omega))
  have ratio' : y^n*v ≤ q*x^n := by
    rw [ve,qe]
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le nm.le
    rw [hk,pow_add,pow_add]
    calc
      _ = d*y^n*x^n*x^k := by ring
      _ ≤ d*y^n*x^n*y^k := by gcongr
      _ = _ := by ring
  have size : u*v^2 ≤ (q+c)*q := by
    apply Nat.le_of_mul_le_mul_right _ px
    calc
      _ = u*d*x^(m+n)*v := by rw [ve];ring
      _ = (q+c)*(y^n*v) := by rw [← eq,mul_assoc]
      _ ≤ (q+c)*(q*x^n) := Nat.mul_le_mul_left _ ratio'
      _ = _ := by ring
  by_contra! h
  have cmp := Nat.mul_le_mul (by omega : q+c ≤ 10*v) h.le
  nlinarith only [size,cmp,Nat.mul_lt_mul_of_pos_right (show 90 < u by omega)
    (by positivity : 0 < v^2)]

lemma left_gap {u v q c h A B m n : ℕ} (nm : n < m) (up : 0 < u)
    (qp : 0 < q) (hc : c ≤ 9) (uv : u < v) (big : 9*v ≤ q)
    (e : u+h = v) (eq : A*(u^m*(q+c)^n) = B*(v^m*q^n)) (bp : 0 < B) :
    v ≤ m*h*A := by
  have cross : u*(q+c) ≤ v*q := by
    nlinarith only [Nat.mul_le_mul uv.le hc, big, Nat.mul_le_mul_right q (show u+1 ≤ v from uv)]
  have strict : u^m*(q+c)^n < v^m*q^n := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le nm.le
    have k0 : k ≠ 0 := by omega
    calc
      _ = (u*(q+c))^n*u^k := by rw [hk,mul_pow];ring
      _ < (v*q)^n*v^k := by
        apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left uv k0) (by positivity))
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left cross _)
      _ = _ := by rw [hk,mul_pow];ring
  have ba : B < A := by
    by_contra! h
    exact (lt_of_le_of_lt (Nat.mul_le_mul_right _ h)
      (Nat.mul_lt_mul_of_pos_left strict bp)).ne eq
  have i : A*(u^m*1^0) ≤ B*(v^m*1^0) := by
    simp only [pow_zero,mul_one]
    apply Nat.le_of_mul_le_mul_right _ (show 0 < q^n by positivity)
    rw [mul_assoc,mul_assoc,← eq]
    gcongr
    omega
  have g := gap (show 0 < v by omega) (show 0 < 1 by decide) uv.le (le_refl 1)
    (show v*v ≤ u*v+h*v by rw [← add_mul,e]) (by omega) ba i
  simp only [add_zero] at g
  exact g.trans (Nat.mul_le_mul_left _ ba)

lemma right_gap {x y m n g C D E Z h s t : ℕ}
    (hx : 2 ≤ x) (xy : x < y) (hm : 2 ≤ m) (hg : 0 < g)
    (hc : 0 < C) (hd : 0 < D) (he : 0 < E) (hz : 0 < Z) (hh : 1 ≤ h)
    (ht : 0 < t) (det : t*x^(m*m) = s*x^(n*(m+n))) (ye : y^n = D*E)
    (z1 : D*Z = h*x^(m+n)+C*E) (z2 : E*y^m+Z = g*x^(2*m+n)) :
    x^(m+n) ≤ (m+n)*((h+C)*E)*(h^m*E^(m+n)*s+1) := by
  have hy : 0 < y := by omega
  have less : h*x^(m+n) < D*Z := by rw [z1];exact Nat.lt_add_of_pos_right (by positivity)
  have lt : E*y^m ≤ g*x^(2*m+n) := by omega
  have aux : Z ≤ (h+C)*E*(g*x^m) := by
    apply Nat.le_of_mul_le_mul_left _ hd
    rw [z1]
    have le : x^n ≤ D*E := by rw [← ye];exact Nat.pow_le_pow_left xy.le _
    calc
      _ = h*x^m*x^n+C*E := by rw [pow_add];ring
      _ ≤ h*x^m*(D*E) + C*E*(D*x^m) := by
        exact Nat.add_le_add (Nat.mul_le_mul_left _ le) (Nat.le_mul_of_pos_right _ (by positivity))
      _ = D*((h+C)*E*(1*x^m)) := by ring
      _ ≤ _ := by gcongr;omega
  have eq := inverse (h := h) (g := g) (Z := Z) det ye
  have ba : h^m*E^(m+n)*s < g^n*Z^m*t := by
    apply Nat.lt_of_mul_lt_mul_right (a := (D*Z)^m*(g*x^(2*m+n))^n)
    rw [← eq]
    apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lt n))
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left less (by omega)) (by positivity)
  apply gap (by positivity) (by positivity) less.le lt _ _ ba eq.le
  · rw [z1,add_mul]
    apply Nat.add_le_add_left
    have : x^(m+n) ≤ h*x^(m+n)+C*E := (Nat.le_mul_of_pos_left _ hh).trans less.le |>.trans_eq z1
    exact Nat.mul_le_mul (Nat.mul_le_mul_right E (by omega)) this
  · calc
      _ = E*y^m*x^(m+n)+Z*x^(m+n) := by rw [← z2];ring
      _ ≤ E*y^m*x^(m+n)+(h+C)*E*(g*x^m)*x^(m+n) := by gcongr
      _ = _ := by ring


lemma components {D E P k : ℕ} (pp : Nat.Prime P) (ye : P^k = D*E) :
    D ∣ E ∨ E ∣ D := by
  obtain ⟨a,_,ea⟩ := (Nat.dvd_prime_pow pp).mp (show D ∣ P^k from ⟨E,ye⟩)
  obtain ⟨b,_,eb⟩ := (Nat.dvd_prime_pow pp).mp (show E ∣ P^k from ⟨D,ye.trans (mul_comm _ _)⟩)
  rw [ea,eb]
  rcases le_total a b with h|h
  · exact Or.inl (Nat.pow_dvd_pow _ h)
  · exact Or.inr (Nat.pow_dvd_pow _ h)

lemma shared {D E g B x m h : ℕ}
    (p : 0 < h) (e : E*B+h = g*D*x^m) : D.gcd E ≤ h := by
  have t : D.gcd E ∣ g*D*x^m :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _) _
  rw [← e] at t
  exact Nat.le_of_dvd p ((Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) B)).mp t)
lemma exp_bound {x T k u w r : ℕ} (hx : 2 ≤ x) (ht : 0 < T) (hk : 2 ≤ k)
    (hu : u ≤ 2*(k-1)) (hw : w ≤ r*(k-1))
    (ineq : x^k ≤ k*9^u*T^w*x) : x ≤ 162*T^r := by
  have aux : ∀ i : ℕ, i+1 ≤ 2^i := by
    intro i
    induction i with
    | zero => decide
    | succ i ih => rw [pow_succ];omega
  have l : k ≤ 2^(k-1) := by have := aux (k-1);omega
  have q : x^(k-1) ≤ (162*T^r)^(k-1) := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < x)
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    calc
      _ ≤ _ := ineq
      _ ≤ 2^(k-1)*9^(2*(k-1))*T^(r*(k-1))*x :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul l
        (Nat.pow_le_pow_right (by decide) hu)) (Nat.pow_le_pow_right ht hw))
      _ = _ := by rw [pow_mul,pow_mul,← mul_pow,← mul_pow];rfl
  by_contra! h
  exact (Nat.pow_lt_pow_left h (by omega : k-1 ≠ 0)).not_ge q

lemma d_bound {x m n D g h s : ℕ}
    (hx : 2 ≤ x) (hm : 2 ≤ m) (nm : n < m)
    (hg : 0 < g) (hd : 0 < D) (h9 : h ≤ 9) (g9 : g ≤ 9) (sx : s ≤ x)
    (ineq : g*D*x^m ≤ m*h*(g^m*D^(2*m+n)*s)) : x ≤ 162*D^4 := by
  apply exp_bound (u := m) (w := 2*m+n-1) hx hd hm (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < g*D by positivity)
  refine ineq.trans ?_
  calc
    _ = g*D*(m*h*g^(m-1)*D^(2*m+n-1)*s) := by
      conv => lhs;rw [show 2*m+n = (2*m+n-1)+1 by omega,pow_succ D,
        show m = (m-1)+1 by omega,pow_succ g]
      rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
      ring
    _ ≤ g*D*(m*9*9^(m-1)*D^(2*m+n-1)*x) := by gcongr
    _ = _ := by rw [mul_assoc m 9,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ m)]

lemma e_bound {x m n E C h s : ℕ}
    (hx : 2 ≤ x) (he : 0 < E) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (h9 : h ≤ 9) (c9 : C ≤ 9) (sx : s ≤ x)
    (ineq : x^(m+n) ≤ (m+n)*((h+C)*E)*(h^m*E^(m+n)*s+1)) : x ≤ 162*E^2 := by
  apply exp_bound (u := 2+m) (w := 1+(m+n)) hx he (show 2 ≤ m+n by omega) (by omega) (by omega)
  have aux : h^m*E^(m+n)*s+1 ≤ 2*(9^m*E^(m+n)*x) := by
    have a : h^m*E^(m+n)*s ≤ 9^m*E^(m+n)*x := by gcongr
    have p : 0 < 9^m*E^(m+n)*x := by positivity
    omega
  calc
    _ ≤ _ := ineq
    _ ≤ (m+n)*((9+9)*E)*(2*(9^m*E^(m+n)*x)) := by gcongr
    _ = (m+n)*36*9^m*E^(1+(m+n))*x := by ring
    _ ≤ (m+n)*81*9^m*E^(1+(m+n))*x := by gcongr;decide
    _ = _ := by ring

/-- Two different integer gaps force lower bounds for both divisors
of y^n. This part of the proof has no primality assumption. -/
lemma divisors_large {i m n x y g C D E B h u v q : ℕ}
    (fm : m = Nat.fib (i+3)) (fn : n = Nat.fib (i+2))
    (hx : 2 ≤ x) (xy : x < y) (hg : 0 < g) (hc : 0 < C)
    (hd : 0 < D) (he : 0 < E) (hb : 0 < B)
    (c9 : g*C ≤ 9) (hh : 1 ≤ h) (h9 : h ≤ 9)
    (ue : u = E*B) (ve : v = g*D*x^m) (qe : q = g*D*y^m)
    (ye : y^n = D*E) (key : D*y^m+C = B*x^(m+n)) (e : u+h = v)
    (eq : (q+g*C)*y^n = u*(g*D)*x^(m+n)) :
    x ≤ 162*D^4 ∧ x ≤ 162*E^2 := by
  have a := determinant i x
  dsimp only at a
  rw [← fm,← fn] at a
  obtain ⟨hm,hn,nm,s,t,st,det⟩ := a
  have sx : s ≤ x := by omega
  have ht : 0 < t := by omega
  have gc := (Nat.le_mul_of_pos_right g hc).trans c9
  have cc := (Nat.le_mul_of_pos_left C hg).trans c9
  constructor
  · by_cases large : 100 ≤ v
    · have hy : 0 < y := by omega
      have qp : 0 < q := by rw [qe];positivity
      have big := separated xy (by positivity) nm ve qe c9 (by omega) large eq
      have l := left_gap nm (by rw [ue];positivity) qp c9 (by omega) big e
        (ratio det ye key ue ve qe) (by positivity)
      rw [ve] at l
      exact d_bound hx hm nm hg hd h9 gc sx l
    · have xp : x ≤ v := by
        rw [ve]
        exact (Nat.le_self_pow (by omega : m ≠ 0) x).trans (Nat.le_mul_of_pos_left _ (by positivity))
      have d1 : 0 < D^4 := by positivity
      omega
  · have e' : E*B+h = g*D*x^m := by rw [← ue,← ve,e]
    obtain ⟨Z,hz,z1,z2⟩ := makeZ hd hh hx key e'
    exact e_bound hx he hm hn h9 cc sx
      (right_gap hx xy hm hg hc hd he hz hh ht det ye z1 z2)

lemma prime_bound {y n x D E P k : ℕ} (pp : Nat.Prime P) (pk : y = P^k)
    (ye : y^n = D*E) (ge : D.gcd E ≤ 9)
    (dx : x ≤ 162*D^4) (ex : x ≤ 162*E^2) :
    x ≤ 1062882 ∧ (9 < P → x ≤ 162) := by
  rw [pk,← pow_mul] at ye
  have aux : ∀ a : ℕ, a ∣ P^(k*n) → a ≤ 9 → 9 < P → a ≤ 1 := by
    intro a d ha hp
    obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow pp).mp d
    by_cases z : j = 0
    · simp [z]
    have := Nat.le_self_pow z P
    omega
  rcases components pp ye with d|d
  · have hD := (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left E
      (by have := pp.pos;exact Nat.pos_of_dvd_of_pos (show D ∣ P^(k*n) from ⟨_,ye⟩) (by positivity)))
      (Nat.dvd_gcd (dvd_refl D) d)).trans ge
    constructor
    · exact dx.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hD 4))
    · intro h
      exact dx.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (aux D ⟨_,ye⟩ hD h) 4))
  · have dE : E ∣ P^(k*n) := ⟨_,ye.trans (mul_comm _ _)⟩
    have hE := (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right D
      (by have := pp.pos;exact Nat.pos_of_dvd_of_pos dE (by positivity)))
      (Nat.dvd_gcd d (dvd_refl E))).trans ge
    constructor
    · exact ex.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hE 2)).trans (by decide))
    · intro h
      exact ex.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (aux E dE hE h) 2))

/- Dropping the skipped-value test would make the second question false.
For (m,n,x,y,g,C,D,E,B,h)=(2,1,4,35,6,1,7,5,134,2) the equations hold,
but the free step from 670 to 672 would have to skip 671. -/
lemma obstruction : a 670 = 672 → st (670-2) 670 ≠ 0 := by
  intro a0 f
  have miss := OMA.R_oeis_a381464_c2_R1_H2_R1.skipped (by decide : 2 ≤ 670) f a0
    ⟨1,by decide⟩ (by decide) (by decide)
  exact (by decide +kernel : ¬ ∃ b : Fin (Nat.sqrt 671+1), 2 ≤ b.val ∧ 671 % b.val = 0 ∧
    b.val < 671/b.val ∧ 671/b.val < b.val^2 ∧ (671/b.val ≤ b.val+9 ∨ b.val ∣ 671/b.val)) miss

def H1 : Prop :=
  ∀ i m n x y g C D E B h P k : ℕ,
    Nat.Prime P → y = P^k → x ≤ 1062882 → (9 < P → x ≤ 162) →
    m = Nat.fib (i+3) → n = Nat.fib (i+2) →
    2 ≤ x → (m = 2 → 4 ≤ x) → (m = 3 → 3 ≤ x) → x < y → x.Coprime y →
    0 < g → 0 < C → 0 < D → 0 < E → 0 < B → g*C ≤ 9 → 1 ≤ h → h ≤ 9 →
    y^n = D*E → D.Coprime C → D.gcd E ≤ h → y^m < (g*C)*x^(2*m+n) →
    x ≤ 162*D^4 → x ≤ 162*E^2 →
    D*y^m+C = B*x^(m+n) →
    (∀ l r : ℕ, ((l = E*B ∧ r = h) ∨ (l = g*D*y^m ∧ r = g*C)) →
      ∀ j : Fin 9, 1 ≤ j.val → l+j.val < l+r →
        let N := l+j.val
        ∃ b : Fin (Nat.sqrt N+1), 2 ≤ b.val ∧ N % b.val = 0 ∧ b.val < N/b.val ∧
          N/b.val < b.val^2 ∧ (N/b.val ≤ b.val+9 ∨ b.val ∣ N/b.val)) →
    E*B+h ≠ g*D*x^m

def H2 : Prop :=
  ∀ i m n x y g C D E B h : ℕ,
    (¬ ∃ P k : ℕ, Nat.Prime P ∧ y = P^k) →
    m = Nat.fib (i+3) → n = Nat.fib (i+2) →
    2 ≤ x → (m = 2 → 4 ≤ x) → (m = 3 → 3 ≤ x) → x < y → x.Coprime y →
    0 < g → 0 < C → 0 < D → 0 < E → 0 < B → g*C ≤ 9 → 1 ≤ h → h ≤ 9 →
    y^n = D*E → D.Coprime C → D.gcd E ≤ h → y^m < (g*C)*x^(2*m+n) →
    x ≤ 162*D^4 → x ≤ 162*E^2 →
    D*y^m+C = B*x^(m+n) →
    (∀ l r : ℕ, ((l = E*B ∧ r = h) ∨ (l = g*D*y^m ∧ r = g*C)) →
      ∀ j : Fin 9, 1 ≤ j.val → l+j.val < l+r →
        let N := l+j.val
        ∃ b : Fin (Nat.sqrt N+1), 2 ≤ b.val ∧ N % b.val = 0 ∧ b.val < N/b.val ∧
          N/b.val < b.val^2 ∧ (N/b.val ≤ b.val+9 ∨ b.val ∣ N/b.val)) →
    E*B+h ≠ g*D*x^m

theorem main : H1 → H2 → OMA.R_oeis_a381464_c2_R1_H2_R1.H1 := by
  intro f z i m n x y d u v q c fm fn hx hx2 hx3 xy cop hc c9 lt hd dv ve qe hu uv vq
    _ _ eq fq aq _ fu close _ au
  obtain ⟨h,hv⟩ := Nat.exists_eq_add_of_le uv.le
  have hh : 1 ≤ h := by omega
  have h9 : h ≤ 9 := by omega
  obtain ⟨g,C,D,E,B,hg,hC,hD,hE,hB,de,ce,dc,ye,key,ue⟩ :=
    normalize_eq hx xy cop hd qe hc dv eq
  have skips : ∀ l r : ℕ, ((l = E*B ∧ r = h) ∨ (l = g*D*y^m ∧ r = g*C)) →
      ∀ j : Fin 9, 1 ≤ j.val → l+j.val < l+r →
        let N := l+j.val
        ∃ b : Fin (Nat.sqrt N+1), 2 ≤ b.val ∧ N % b.val = 0 ∧ b.val < N/b.val ∧
          N/b.val < b.val^2 ∧ (N/b.val ≤ b.val+9 ∨ b.val ∣ N/b.val) := by
    intro l r e
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [← ue,← hv]
      exact OMA.R_oeis_a381464_c2_R1_H2_R1.skipped hu fu au
    · rw [← de,← qe,← ce]
      exact OMA.R_oeis_a381464_c2_R1_H2_R1.skipped (by omega) fq aq
  rw [de] at ve qe eq
  rw [ce] at c9 eq lt
  have e : E*B+h = g*D*x^m := by rw [← ue,← ve,hv]
  have ge := shared hh e
  obtain ⟨dx,ex⟩ := divisors_large fm fn hx xy hg hC hD hE hB c9 hh h9 ue ve qe ye key hv.symm eq
  by_cases pp : ∃ P k : ℕ, Nat.Prime P ∧ y = P^k
  · obtain ⟨P,k,pr,pk⟩ := pp
    obtain ⟨mx,mx'⟩ := prime_bound pr pk ye (ge.trans h9) dx ex
    exact f i m n x y g C D E B h P k pr pk mx mx' fm fn hx hx2 hx3 xy cop
      hg hC hD hE hB c9 hh h9 ye dc ge lt dx ex key skips e
  exact z i m n x y g C D E B h pp fm fn hx hx2 hx3 xy cop
    hg hC hD hE hB c9 hh h9 ye dc ge lt dx ex key skips e

end OMA.R_oeis_a381464_c2_R1_H2_R1_H1_R1
