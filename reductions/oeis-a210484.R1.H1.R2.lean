import OMAReductions.R_oeis_a210484_R1

-- Reduction of oeis-a210484.R1.H1
-- Credit: @PythonProgrammer77

/-!
# Square areas of primitive Soddyian triangles

Use the radius parameters r and s of @minimumnz, with r < s.
If s divides a+b, then s = a+b and one of c,d equals r. The two
norm equations would give a nonconstant progression with squares at
0,3,4,7. Below is an elementary descent excluding that pattern.
For the interpretation as four prescribed squares, compare Section 3
of González-Jiménez and Xarles, On a conjecture of Rudin on squares
in arithmetic progressions. The argument here uses only integers.
The separate reduction R1 by @treybeathard-jpg excludes prime powers
on both sides by a different method. Here no_sum applies to composite
s as well, leading to a strict ordering test in the original coordinates.
-/

namespace OMA.R_oeis_a210484_R1_H1_R2

/- Split two positive integers with square ratio, retaining a common
   cofactor and relatively prime square roots. -/
lemma split_ratio {A B i j : ℕ} (hA : 0 < A) (_hB : 0 < B)
    (hi : 0 < i) (hj : 0 < j) (h : A*j^2 = B*i^2) :
    ∃ g m n : ℕ, 0 < g ∧ 0 < m ∧ 0 < n ∧ m.Coprime n ∧
      A = g*m^2 ∧ B = g*n^2 := by
  obtain ⟨m,n,hco,hmi,hnj⟩ := Nat.exists_coprime i j
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hmi; omega)
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hnj; omega)
  have hg := Nat.gcd_pos_of_pos_left j hi
  have h : A*(n * Nat.gcd i j)^2 = B*(m * Nat.gcd i j)^2 := by rw [← hnj, ← hmi]; exact h
  rw [mul_pow, mul_pow, ← mul_assoc, ← mul_assoc] at h
  have h' : A*n^2 = B*m^2 := mul_right_cancel₀ (by positivity : Nat.gcd i j ^ 2 ≠ 0) h
  have hd : m^2 ∣ A := ((hco.pow_left 2).pow_right 2).dvd_of_dvd_mul_right
    (by rw [h']; exact dvd_mul_left _ _)
  obtain ⟨g,hg'⟩ := hd
  rw [mul_comm] at hg'
  refine ⟨g,m,n,Nat.pos_of_ne_zero (by rintro rfl; simp at hg'; omega),hm,hn,hco,hg',?_⟩
  apply mul_right_cancel₀ (by positivity : m^2 ≠ 0)
  rw [← h', hg']
  ring

lemma sq8 (x : ℕ) : x^2%8=0 ∨ x^2%8=1 ∨ x^2%8=4 := by
  rw [Nat.pow_mod]
  have := Nat.mod_lt x (show 0 < 8 by decide)
  interval_cases x%8 <;> decide

lemma sq7 (x : ℕ) : x^2%7=0 ∨ x^2%7=1 ∨ x^2%7=2 ∨ x^2%7=4 := by
  rw [Nat.pow_mod]
  have := Nat.mod_lt x (show 0 < 7 by decide)
  interval_cases x%7 <;> decide

lemma common48 {p q m n g : ℕ} (_hq : 0 < q) (hco : p.Coprime q)
    (hg : 0 < g) (hcop : m.Coprime n)
    (hp : p^2 = q^2 + g*m^2) (hn : p^2 = 49*q^2 + g*n^2) :
    g = 1 ∨ g = 3 ∨ g = 4 ∨ g = 12 ∨ g = 16 ∨ g = 48 := by
  have cg : g.Coprime (q^2) := by
    have c := (hco.pow_left 2).pow_right 2
    rw [hp, Nat.coprime_self_add_left] at c
    exact c.of_dvd_left (dvd_mul_right g _)
  have dvd : g ∣ 48 := by
    apply cg.dvd_of_dvd_mul_right
    have le : n^2 ≤ m^2 := by
      apply le_of_mul_le_mul_left _ hg
      omega
    exact ⟨m^2-n^2, by rw [Nat.mul_sub]; omega⟩
  have hcases : g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 6 ∨ g = 8 ∨ g = 12 ∨ g = 16 ∨
        g = 24 ∨ g = 48 := by
    have := Nat.le_of_dvd (show 0 < 48 by decide) dvd
    revert dvd
    interval_cases g <;> decide
  have even : 2 ∣ g → q^2%8 = 1 ∧ p^2%8 = 1 := by
    intro h
    have cn : ¬ 2 ∣ q^2 := fun hq' =>
      absurd (Nat.dvd_one.mp (by rw [← cg.gcd_eq_one]; exact Nat.dvd_gcd h hq')) (by decide : 2 ≠ 1)
    have cp : ¬ 2 ∣ p^2 := by
      rw [hp, ← Nat.dvd_add_iff_left (dvd_mul_of_dvd_left h (m^2))]
      exact cn
    have := sq8 p
    have := sq8 q
    omega
  have mn : ¬ (2 ∣ m^2 ∧ 2 ∣ n^2) := by
    rintro ⟨h,h'⟩
    have hd := Nat.dvd_gcd h h'
    rw [((hcop.pow_left 2).pow_right 2).gcd_eq_one] at hd
    exact absurd hd (by decide)
  have sm := sq8 m
  have sn := sq8 n
  have he : ¬ (g = 2 ∨ g = 6 ∨ g = 8 ∨ g = 24) := by
    intro h
    obtain ⟨h1,h2⟩ := even (by omega)
    rcases h with rfl|rfl|rfl|rfl <;> omega
  omega

/- A square ratio (P²-Q²)/(P²-49Q²) yields two right triangles
   with the same hypotenuse. The size of their smaller leg is tracked. -/
set_option maxHeartbeats 850000 in
lemma normalize_pair {P Q i j : ℕ} (hQ : 0 < Q) (hP : 7*Q < P)
    (hi : 0 < i) (hj : 0 < j)
    (hr : P^2*j^2 + 49*Q^2*i^2 = P^2*i^2 + Q^2*j^2) :
    ∃ a b r s : ℕ, 0 < b ∧ 0 < r ∧ 0 < s ∧
      a^2 = b^2 + r^2 ∧ a^2 = 49*b^2 + s^2 ∧
      (b ≤ Q ∨ 3*b^2+49*Q^2 ≤ P^2) := by
  obtain ⟨p,q,co,hp,hq⟩ := Nat.exists_coprime P Q
  let z := P.gcd Q
  have hz : 0 < z := Nat.gcd_pos_of_pos_right P hQ
  change P = p*z at hp
  change Q = q*z at hq
  have hq0 : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hq; omega)
  have hp0 : 7*q < p := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le z)
    rw [mul_assoc, ← hq, ← hp]
    exact hP
  have hr' : p^2*j^2 + 49*q^2*i^2 = p^2*i^2 + q^2*j^2 := by
    rw [hp,hq] at hr
    apply mul_right_cancel₀ (by positivity : z^2 ≠ 0)
    linear_combination hr
  have he : (p^2-q^2)*j^2 = (p^2-49*q^2)*i^2 := by
    rw [Nat.sub_mul,Nat.sub_mul]
    omega
  have hl : q^2 < p^2 := by nlinarith only [hp0,hq0]
  have hl' : 49*q^2 < p^2 := by nlinarith only [hp0,hq0]
  obtain ⟨g,m,n,hg,hm,hn,cm,em,en⟩ :=
    split_ratio (Nat.sub_pos_of_lt hl) (Nat.sub_pos_of_lt hl') hi hj he
  have ep : p^2 = q^2+g*m^2 := by omega
  have eq : p^2 = 49*q^2+g*n^2 := by omega
  have hcase := common48 hq0 co hg cm ep eq
  have hx : (∃ e : ℕ, 0 < e ∧ g = e^2) ∨ (∃ e : ℕ, 0 < e ∧ g = 3*e^2) := by
    rcases hcase with rfl|rfl|rfl|rfl|rfl|rfl
    · exact Or.inl ⟨1,by decide,rfl⟩
    · exact Or.inr ⟨1,by decide,rfl⟩
    · exact Or.inl ⟨2,by decide,rfl⟩
    · exact Or.inr ⟨2,by decide,rfl⟩
    · exact Or.inl ⟨4,by decide,rfl⟩
    · exact Or.inr ⟨4,by decide,rfl⟩
  rcases hx with ⟨e,he',rfl⟩|⟨e,he',rfl⟩
  · refine ⟨p,q,e*m,e*n,hq0,by positivity,by positivity,by rw [mul_pow,ep],
      by rw [mul_pow,eq],Or.inl ?_⟩
    exact Nat.le_of_dvd hQ ⟨z,hq⟩
  · refine ⟨7*(e*m),e*n,4*p,28*q,by positivity,by omega,by positivity,?_,?_,Or.inr ?_⟩
    · apply Nat.eq_of_mul_eq_mul_left (show 0 < 3 by decide)
      linear_combination eq - 49*ep
    · apply Nat.eq_of_mul_eq_mul_left (show 0 < 3 by decide)
      linear_combination 49*eq - 49*ep
    · rw [hp,hq,mul_pow p,mul_pow q,eq]
      nlinarith only [Nat.mul_le_mul_left (3*e^2*n^2) (show 1 ≤ z^2 by exact pow_pos hz 2)]

/- A small absolute bound for the start of the descent. -/
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma large_legs {u v M N : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hM : M^2 = u^2+9*v^2) (hN : N^2 = u^2+16*v^2)
    (hle : u^2 ≤ 12*v^2) : 12 < u ∧ 14 < v := by
  by_contra h
  have hm : 3*v+1 ≤ M := by nlinarith
  have hv' : v ≤ 23 := by
    by_contra! h'
    have : u ≤ 12 := by omega
    nlinarith
  have hu' : u ≤ 48 := by
    by_contra! h'
    have : v ≤ 14 := by omega
    nlinarith
  have tab : ((List.range 49).all (fun a =>
      (List.range 24).all (fun b =>
        decide (0 < a → 0 < b →
          (Nat.sqrt (a^2+9*b^2))^2 = a^2+9*b^2 →
          (Nat.sqrt (a^2+16*b^2))^2 ≠ a^2+16*b^2)))) = true := by
    decide +kernel
  have t := List.all_eq_true.mp (List.all_eq_true.mp tab u
    (List.mem_range.mpr (by omega))) v (List.mem_range.mpr (by omega))
  have k := of_decide_eq_true t hu hv
  rw [← hM, ← hN, pow_two M, pow_two N, Nat.sqrt_eq, Nat.sqrt_eq] at k
  exact k (pow_two M) (pow_two N)

/- Passing to the other pair of legs. The only possible common
   nonsquare factor would be 7, excluded because -9 is not a square
   modulo 7. -/
lemma both_squares {a b r u v : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) (hv : 0 < v) (co : u.Coprime v)
    (he : a^2 = b^2+r^2) (h : r*u*v = b*(u^2+12*v^2)) :
    ∃ M N : ℕ, M^2 = u^2+9*v^2 ∧ N^2 = u^2+16*v^2 := by
  let A := u^2+9*v^2
  let B := u^2+16*v^2
  have hB : 0 < B := by unfold B; positivity
  have den : b^2*(A*B) = (a*u*v)^2 := by
    dsimp [A,B]
    symm
    linear_combination (u^2*v^2)*he + (r*u*v+b*(u^2+12*v^2))*h
  have eq : A*(b*B)^2 = B*(a*u*v)^2 := by rw [← den]; ring
  obtain ⟨g,m,n,hg,hm,hn,_,em,en⟩ := split_ratio
    (by unfold A; positivity) hB (by positivity) (by positivity) eq
  dsimp [A,B] at em en
  have cg : g.Coprime (v^2) := by
    apply Nat.coprime_of_dvd
    intro p hp hpg hpv
    have hp' : p ∣ u^2 := by
      apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hpv 9)).mpr
      rw [em]
      exact dvd_mul_of_dvd_left hpg _
    have dx := Nat.dvd_gcd (hp.dvd_of_dvd_pow hp') (hp.dvd_of_dvd_pow hpv)
    rw [co.gcd_eq_one] at dx
    exact hp.ne_one (Nat.dvd_one.mp dx)
  have d : g ∣ 7 := by
    apply cg.dvd_of_dvd_mul_right
    exact ⟨n^2-m^2, by rw [Nat.mul_sub]; omega⟩
  rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp d with rfl|rfl
  · exact ⟨m,n,by simpa using em.symm,by simpa using en.symm⟩
  · have hv' : ¬7 ∣ v^2 := by
      intro h'
      have dx := Nat.dvd_gcd (dvd_refl 7) h'
      rw [cg.gcd_eq_one] at dx
      exact absurd dx (by decide)
    have su := sq7 u
    have sv := sq7 v
    omega

lemma leg_ratio {b r s : ℕ} (hb : 0 < b) (_hs : 0 < s)
    (hr : r^2 = 48*b^2+s^2) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u.Coprime v ∧ u^2 ≤ 12*v^2 ∧
      r*u*v = b*(u^2+12*v^2) ∧ u*v ≤ 12*b := by
  have hsr : s < r := by nlinarith
  obtain ⟨u,v,co,hu,hv⟩ := Nat.exists_coprime (r-s) (2*b)
  have hu' : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at hu; omega)
  have hv' : 0 < v := Nat.pos_of_ne_zero (by rintro rfl; simp at hv; omega)
  have rel : r*v = s*v+2*b*u := by
    have e : (r-s)*v=2*b*u := calc
      _ = (u*Nat.gcd (r-s) (2*b))*v := congrArg (· * v) hu
      _ = (v*Nat.gcd (r-s) (2*b))*u := by ring
      _ = _ := congrArg (· * u) hv.symm
    rw [Nat.sub_mul] at e
    have := Nat.mul_le_mul_right v hsr.le
    omega
  have plus : (r+s)*u=24*b*v := by
    apply mul_left_cancel₀ (by positivity : 2*b ≠ 0)
    linear_combination v*hr - (r+s)*rel
  have main : r*u*v = b*(u^2+12*v^2) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
    linear_combination u*rel+v*plus
  have size : u^2 ≤ 12*v^2 := by
    apply le_of_mul_le_mul_left _ hb
    have aux : s*u*v + b*u^2 = b*(12*v^2) := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
      linear_combination v*plus-u*rel
    omega
  have vd : v ∣ b := by
    apply (co.symm.pow_right 2).dvd_of_dvd_mul_right
    apply (Nat.dvd_add_iff_left (show v ∣ b*(12*v^2) by exact ⟨b*12*v,by ring⟩)).mpr
    rw [← Nat.left_distrib, ← main]
    exact dvd_mul_left _ _
  have ud : u ∣ 12*b := by
    apply (co.pow_right 2).dvd_of_dvd_mul_right
    apply (Nat.dvd_add_iff_right (show u ∣ b*u^2 by exact ⟨b*u,by ring⟩)).mpr
    rw [show b*u^2+12*b*v^2 = r*u*v by rw [main]; ring]
    exact ⟨r*v,by ring⟩
  exact ⟨u,v,hu',hv',co,size,main,Nat.le_of_dvd (by positivity)
    (co.mul_dvd_of_dvd_of_dvd ud (dvd_mul_of_dvd_right vd 12))⟩

set_option maxHeartbeats 800000 in
lemma descend_via_sum {M N u v b : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hM : M^2 = u^2+9*v^2) (hN : N^2 = u^2+16*v^2)
    (hle : u^2 ≤ 12*v^2) (hsz : u*v ≤ 12*b) :
    ∃ a' b' r' s' : ℕ, 0 < b' ∧ 0 < r' ∧ 0 < s' ∧
      a'^2 = b'^2+r'^2 ∧ a'^2 = 49*b'^2+s'^2 ∧ b' < b := by
  obtain ⟨hu',hv'⟩ := large_legs hu hv hM hN hle
  have hp : 7*v < M+N := by
    have : 3*v < M := by nlinarith only [hu,hM]
    have : 4*v < N := by nlinarith only [hu,hN]
    omega
  let P := M+N
  have hP : 0 < P := by unfold P; omega
  have hsum : P^4+49*v^4 = (2*u*P)^2+50*P^2*v^2 := by
    dsimp [P]
    linear_combination (2*(M+N)^2+N^2+7*v^2)*hM - M^2*hM +
      (2*(M+N)^2+M^2)*hN - (N^2+7*v^2)*hN
  let i := P^2-v^2
  have hi : 0 < i := by
    apply Nat.sub_pos_of_lt
    exact Nat.pow_lt_pow_left (by unfold P; omega) (by decide)
  have rel : P^2*(2*u*P)^2+49*v^2*i^2=P^2*i^2+v^2*(2*u*P)^2 := by
    have hpi : P^2=i+v^2 := by dsimp [i] at *; omega
    have t : (2*u*P)^2+48*v^2*i=i^2 := by
      rw [show P^4=(P^2)^2 by ring, hpi] at hsum
      symm
      linear_combination hsum
    rw [hpi]
    linear_combination i*t
  obtain ⟨a',b',r',s',hb',hr',hs',h1,h2,case'⟩ :=
    normalize_pair hv hp hi (by positivity : 0 < 2*u*P) rel
  refine ⟨a',b',r',s',hb',hr',hs',h1,h2,?_⟩
  rcases case' with h|h
  · nlinarith only [h,hu',hv,hsz]
  · have hb : 6*b' ≤ 7*u := by
      have aux : 12*(M+N)^2 ≤ 49*u^2+588*v^2 := by
        zify at hM hN ⊢
        nlinarith only [sq_nonneg ((4:ℤ)*M - 3*N),hM,hN]
      nlinarith only [aux,h]
    nlinarith only [hb,hv',hu,hsz]

/-- No positive pair of right triangles on legs b,7b has a common
    hypotenuse. Each repetition strictly decreases b. -/
theorem no_legs (b : ℕ) : ∀ a r s : ℕ, 0 < b → 0 < r → 0 < s →
    a^2 = b^2+r^2 → a^2 = 49*b^2+s^2 → False := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a r s hb _ hs h1 h2
    have ha : 0 < a := by nlinarith only [hb,h1]
    have he : r^2 = 48*b^2+s^2 := by omega
    obtain ⟨u,v,hu,hv,co,le,e,size⟩ := leg_ratio hb hs he
    obtain ⟨M,N,hM,hN⟩ := both_squares ha hb hu hv co h1 e
    obtain ⟨a',b',r',s',hb',hr',hs',h1',h2',hlt⟩ :=
      descend_via_sum hu hv hM hN le size
    exact ih b' hlt a' r' s' hb' hr' hs' h1' h2'

/- Four squares at indices 0,3,4,7 force a constant progression. -/
set_option maxHeartbeats 600000 in
theorem no_progression (x r s y : ℕ) (hrs : r < s)
    (h1 : x^2 + 3*s^2 = 4*r^2) (h2 : y^2 + 3*r^2 = 4*s^2) : False := by
  let q := s-r
  have hq : 0 < q := Nat.sub_pos_of_lt hrs
  have he : s = r+q := by dsimp [q]; omega
  have hlt : 7*q < x+y := by
    have eu : y^2 + 7*r^2 = x^2+7*s^2 := by omega
    have lower : 6*s ≤ 7*r := by nlinarith only [h1]
    have : 7*q < y := by
      nlinarith only [he,lower,hq,h2,show 6*q ≤ r by omega]
    omega
  have hp : 0 < x+y := by omega
  have rel : (x+y)^2*(x+y)^2+49*q^2*(s+r)^2 =
      (x+y)^2*(s+r)^2+q^2*(x+y)^2 := by
    have u : y^2+7*r^2=x^2+7*s^2 := by omega
    have v : x^2+y^2=r^2+s^2 := by omega
    zify at u v he ⊢
    rw [show (q:ℤ)=s-r by omega]
    linear_combination 2*(x+y)^2*v - ((y:ℤ)^2-x^2+7*(s^2-r^2))*u
  obtain ⟨a,b,m,n,hb,hm,hn,ha,hb',_⟩ :=
    normalize_pair hq hlt (by omega : 0 < s+r) hp rel
  exact no_legs b a m n hb hm hn ha hb'

/- A whole radius cannot lie on the opposite sum. -/
set_option maxHeartbeats 700000 in
lemma no_sum {a b c d r s : ℕ} (hb : 0 < b) (ha : b ≤ a)
    (hd : 0 < d) (_hc : d ≤ c) (hrs : r < s)
    (hv : a^2+a*b+b^2 = r^2) (hw : c^2+c*d+d^2 = s^2)
    (eq : a*b*(a+b)*r = c*d*(c+d)*s) (hs : s = a+b) : False := by
  have hs' : 0 < s := by omega
  have prod : a*b*r = c*d*(c+d) := by
    apply mul_right_cancel₀ hs'.ne'
    rw [← eq]
    rw [hs]
    ring
  have hz : (r:ℤ)^3 - (s:ℤ)^2*r + (c:ℤ)*d*(c+d) = 0 := by
    zify at hv prod hs
    rw [hs]
    linear_combination -(r:ℤ)*hv - prod
  have he : ((r:ℤ)-c)*(r-d)*(r+c+d)=0 := by
    zify at hw
    linear_combination hz - (r:ℤ)*hw
  have sub : (a-b)^2 + 3*s^2 = 4*r^2 := by
    zify [ha] at hv hs ⊢
    rw [hs]
    linear_combination 4*hv
  rcases mul_eq_zero.mp he with h|h
  · rcases mul_eq_zero.mp h with h|h
    · apply no_progression _ _ _ (c+2*d) hrs sub
      rw [show r = c by omega]
      linear_combination 4*hw
    · apply no_progression _ _ _ (2*c+d) hrs sub
      rw [show r = d by omega]
      linear_combination 4*hw
  · omega

lemma no_divides {a b c d r s : ℕ} (hb : 0 < b) (ha : b ≤ a)
    (hd : 0 < d) (hc : d ≤ c) (hrs : r < s)
    (hv : a^2+a*b+b^2 = r^2) (hw : c^2+c*d+d^2 = s^2)
    (eq : a*b*(a+b)*r = c*d*(c+d)*s) :
    ¬ s ∣ a ∧ ¬ s ∣ b ∧ ¬ s ∣ a+b := by
  have ar : a < r := by nlinarith
  refine ⟨fun h => by have := Nat.le_of_dvd (by omega : 0 < a) h; omega,
    fun h => by have := Nat.le_of_dvd hb h; omega,?_⟩
  rintro ⟨k,hk⟩
  have : k = 1 := by
    have : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hk; omega)
    by_contra h
    have := Nat.mul_le_mul_left s (by omega : 2 ≤ k)
    omega
  rw [this,mul_one] at hk
  exact no_sum hb ha hd hc hrs hv hw eq hk.symm

lemma radii_coprime {a b r : ℕ} (co : a.Coprime b)
    (hv : a^2+a*b+b^2 = r^2) : (a*b*(a+b)).Coprime r := by
  have ca : a.Coprime (r^2) := by
    rw [show r^2 = b^2+a*(a+b) by rw [← hv]; ring, Nat.coprime_add_mul_left_right]
    exact co.pow_right 2
  have cb : b.Coprime (r^2) := by
    rw [show r^2 = a^2+b*(a+b) by rw [← hv]; ring, Nat.coprime_add_mul_left_right]
    exact co.symm.pow_right 2
  have cc : (a+b).Coprime (r^2) := by
    rw [show r^2 = b^2+a*(a+b) by rw [← hv]; ring, Nat.coprime_add_mul_right_right]
    exact (Nat.coprime_add_self_left.mpr co).pow_right 2
  exact Nat.Coprime.of_dvd_right (by rw [pow_two]; exact dvd_mul_right r r)
    (Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr ⟨ca,cb⟩,cc⟩)

lemma second_prime {s p L T : ℕ} (hp : p.Prime) (hl : p ∣ L) (hc : L.Coprime T)
    (hs : s ∣ L*T) (hn : ¬ s ∣ L) : ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ q ∣ s := by
  have hgt : s.gcd T ≠ 1 := fun h =>
    hn ((Nat.coprime_iff_gcd_eq_one.mpr h).dvd_of_dvd_mul_right hs)
  obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd hgt
  refine ⟨q,hq,?_,dq.trans (Nat.gcd_dvd_left s T)⟩
  rintro rfl
  exact hp.coprime_iff_not_dvd.mp (hc.of_dvd_left hl) (dq.trans (Nat.gcd_dvd_right s T))

/-- The larger norm root has at least two distinct prime factors. -/
theorem two_primes {a b c d r s p : ℕ} (hb : 0 < b) (ha : b ≤ a)
    (co : a.Coprime b) (hd : 0 < d) (hc : d ≤ c) (hrs : r < s)
    (hv : a^2+a*b+b^2 = r^2) (hw : c^2+c*d+d^2 = s^2)
    (hp : p.Prime) (hp' : p ∣ a*b*(a+b))
    (eq : a*b*(a+b)*r = c*d*(c+d)*s) :
    ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ q ∣ s := by
  obtain ⟨na,nb,nab⟩ := no_divides hb ha hd hc hrs hv hw eq
  have h := radii_coprime co hv
  rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left] at h
  have dv : s ∣ a*b*(a+b)*r := by rw [eq]; exact dvd_mul_left _ _
  rw [hp.dvd_mul, hp.dvd_mul] at hp'
  rcases hp' with (pa|pb)|pab
  · apply second_prime (T := b*(a+b)*r) hp pa _ _ na
    · simp only [Nat.coprime_mul_iff_right]
      exact ⟨⟨co,Nat.coprime_self_add_right.mpr co⟩,h.1.1⟩
    · convert dv using 1; ring
  · apply second_prime (T := a*(a+b)*r) hp pb _ _ nb
    · simp only [Nat.coprime_mul_iff_right]
      exact ⟨⟨co.symm,Nat.coprime_add_self_right.mpr co.symm⟩,h.1.2⟩
    · convert dv using 1; ring
  · apply second_prime (T := a*b*r) hp pab _ _ nab
    · simp only [Nat.coprime_mul_iff_right]
      exact ⟨⟨Nat.coprime_self_add_left.mpr co.symm,Nat.coprime_add_self_left.mpr co⟩,h.2⟩
    · convert dv using 1; ring

set_option maxHeartbeats 750000 in
lemma order_roots {a b c d r s : ℕ} (hb : 0 < b) (ha : b ≤ a)
    (hd : 0 < d) (hc : d ≤ c) (hrs : r < s)
    (hv : a^2+a*b+b^2 = r^2) (hw : c^2+c*d+d^2 = s^2)
    (eq : a*b*(a+b)*r = c*d*(c+d)*s) :
    s^3*d < r^3*b ∧ ((a+b < s ∧ r < c) ∨ (s < a+b ∧ c < r)) := by
  have ne : s ≠ a+b := no_sum hb ha hd hc hrs hv hw eq
  have br : b < r := by nlinarith only [hv,hb,ha]
  have rp : 0 < r := by omega
  have sp : 0 < s := by omega
  have sd : 3*d^2 ≤ s^2 := by nlinarith only [hd,hc,hw]
  have sr2 : r^2 < s^2 := by nlinarith only [hrs]
  zify at hb ha hd hc hrs hv hw eq ne br rp sp sd sr2 ⊢
  have e : (r:ℤ)*b*(r^2-b^2) = (s:ℤ)*d*(s^2-d^2) := by
    linear_combination eq - (r:ℤ)*b*hv + (s:ℤ)*d*hw
  have db : (d:ℤ) < b := by
    by_contra! h
    have hh : 0 ≤ (s:ℤ)^2-d^2-d*b-b^2 := by
      nlinarith only [sd,h,hb,hd]
    have hlt : (b:ℤ)*(r^2-b^2) < (d:ℤ)*(s^2-d^2) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) hh,
        mul_pos hb (sub_pos.mpr sr2)]
    have ht : 0 < (d:ℤ)*(s^2-d^2) := mul_pos hd (by nlinarith only [sd,hd])
    nlinarith only [e,mul_lt_mul_of_pos_left hlt rp,mul_lt_mul_of_pos_right hrs ht]
  have mult : (s:ℤ)*d < (r:ℤ)*b := by
    by_contra! h
    have hlt : (r:ℤ)^2-b^2 < (s:ℤ)^2-d^2 := by nlinarith only [sr2,db,hd]
    have hpos : 0 < (r:ℤ)^2-b^2 := by nlinarith only [br,hb]
    linarith only [e,mul_le_mul_of_nonneg_right h hpos.le,
      mul_lt_mul_of_pos_left hlt (mul_pos sp hd)]
  have bound : (s:ℤ)^3*d < (r:ℤ)^3*b := by
    have hl : (d:ℤ)^2 < (b:ℤ)^2 := by nlinarith only [db,hd]
    linarith only [e,mul_lt_mul_of_pos_right mult (show 0 < (b:ℤ)^2 by positivity),
      mul_lt_mul_of_pos_left hl (mul_pos sp hd)]
  refine ⟨bound,?_⟩
  let t : ℤ := a+b
  let F : ℤ := t^2+t*s+s^2-r^2
  have ht : 0 < t := by unfold t; omega
  have hf : 0 < F := by
    unfold F
    linarith only [sr2, sq_nonneg t,mul_pos ht sp]
  have fact : (r:ℤ)*(t-s)*F = (s:ℤ)*(r-c)*(r-d)*(r+c+d) := by
    dsimp [F,t]
    linear_combination eq + (r:ℤ)*(a+b)*hv + (s:ℤ)*r*hw
  have hrd : 0 < (r:ℤ)-d := by omega
  have hsum : 0 < (r:ℤ)+c+d := by omega
  rcases lt_or_gt_of_ne ne with h|h
  · right
    refine ⟨h,?_⟩
    by_contra! he
    have hl := mul_pos (mul_pos rp (show 0 < t-s by dsimp [t]; omega)) hf
    have hr := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos sp.le (sub_nonpos.mpr he)) hrd.le) hsum.le
    exact (not_lt_of_ge hr) (fact ▸ hl)
  · left
    refine ⟨h,?_⟩
    by_contra! he
    have hl := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg rp
      (show t-s < 0 by dsimp [t]; omega)) hf
    have hr := mul_nonneg (mul_nonneg (mul_nonneg sp.le (sub_nonneg.mpr he)) hrd.le) hsum.le
    exact (not_lt_of_ge hr) (fact ▸ hl)

/-- Crossings in which the larger radius exceeds the smaller parameter sum. -/
def H1 : Prop := ∀ a b c d r s p q : ℕ, 0 < b → b ≤ a → a.Coprime b →
  0 < d → d ≤ c → c.Coprime d → r < s →
  a^2+a*b+b^2 = r^2 → c^2+c*d+d^2 = s^2 →
  p.Prime → p % 3 = 1 → p ∣ a*b*(a+b) → p ∣ s →
  q.Prime → q ≠ p → q ∣ s → s^3*d < r^3*b → a+b < s → r < c →
  a*b*(a+b)*r ≠ c*d*(c+d)*s

/-- The opposite ordering forces both c and d to be below r. -/
def H2 : Prop := ∀ a b c d r s p q : ℕ, 0 < b → b ≤ a → a.Coprime b →
  0 < d → d ≤ c → c.Coprime d → r < s →
  a^2+a*b+b^2 = r^2 → c^2+c*d+d^2 = s^2 →
  p.Prime → p % 3 = 1 → p ∣ a*b*(a+b) → p ∣ s →
  q.Prime → q ≠ p → q ∣ s → s^3*d < r^3*b → s < a+b → c < r →
  a*b*(a+b)*r ≠ c*d*(c+d)*s

theorem main : H1 → H2 → OMA.R_oeis_a210484_R1.H1 := by
  intro h1 h2 a b c d r s p hb ha co hd hc co' hrs hv hw hp hp3 hp' hps eq
  obtain ⟨q,hq,ne,hqs⟩ := two_primes hb ha co hd hc hrs hv hw hp hp' eq
  obtain ⟨bound,ord⟩ := order_roots hb ha hd hc hrs hv hw eq
  rcases ord with ⟨h,k⟩|⟨h,k⟩
  · exact h1 a b c d r s p q hb ha co hd hc co' hrs hv hw hp hp3 hp' hps hq ne hqs bound h k eq
  · exact h2 a b c d r s p q hb ha co hd hc co' hrs hv hw hp hp3 hp' hps hq ne hqs bound h k eq

end OMA.R_oeis_a210484_R1_H1_R2
