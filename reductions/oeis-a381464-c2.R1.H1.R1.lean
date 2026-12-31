import OMAReductions.R_oeis_a381464_c2_R1

-- Reduction oeis-a381464-c2.R1.H1.R1 of step oeis-a381464-c2.R1.H1
-- Credit: @PythonProgrammer77

namespace OMA.R_oeis_a381464_c2_R1_H1_R1

open OMA.S_oeis_a381464_c2 OMA.R_oeis_a381464_c2_R1

/-- Every skipped integer is a product of a previous pair, even without any
assumption that all conflicts up to now have been avoided. -/
lemma skipped {i h : ℕ} (hi : 2 ≤ i) (free : st (i-2) i = 0) (ai : a i = h) :
    ∀ j : Fin 9, 1 ≤ j.val → i+j.val < h →
      let n := i+j.val
      ∃ b : Fin (Nat.sqrt n+1), 2 ≤ b.val ∧ n % b.val = 0 ∧ b.val < n/b.val ∧
      n/b.val < b.val^2 ∧ (n/b.val ≤ b.val+9 ∨ b.val ∣ n/b.val) := by
  intro j hj hjh
  obtain ⟨v,_,_,hv,miss⟩ := choice_free_spec free
  rw [choice_eq_a hi, ai] at hv
  obtain ⟨m,hm,mi,am,_⟩ := pre_history hi (by omega : i ≤ i+j.val)
    (miss j.val hj (by omega))
  obtain ⟨b,hb,bm,ab,mb⟩ :=
    forced_value hm (distant_target_forced hm mi (by omega : i < i+j.val) free am)
  have eq : i+j.val = b*m := am.symm.trans mb
  have aux : m < b^2 ∧ (m ≤ b+9 ∨ b ∣ m) := by
    by_cases fb : st (b-2) b = 0
    · have h1 := short_free hb fb
      have h2 := shift_nine hb fb
      rw [ab] at h1 h2
      exact ⟨by nlinarith, Or.inl h2⟩
    obtain ⟨p,_,pb,_,e⟩ := forced_value hb fb
    rw [ab] at e
    exact ⟨by nlinarith, Or.inr ⟨p, by rw [e, mul_comm]⟩⟩
  have root : b ≤ Nat.sqrt (i+j.val) := Nat.le_sqrt.mpr (by nlinarith)
  refine ⟨⟨b, by omega⟩, hb, ?_⟩
  change (i+j.val)%b = 0 ∧ b < (i+j.val)/b ∧ (i+j.val)/b < b^2 ∧
    ((i+j.val)/b ≤ b+9 ∨ b ∣ (i+j.val)/b)
  simp only [eq, Nat.mul_div_cancel_left m (by omega : 0 < b)]
  exact ⟨Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _), bm, aux⟩
set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma initial :
    let gap := fun (i h : ℕ) => ∀ j : Fin 9, 1 ≤ j.val → i+j.val < h →
      let n := i+j.val
      ∃ b : Fin (Nat.sqrt n+1), 2 ≤ b.val ∧ n % b.val = 0 ∧ b.val < n/b.val ∧
      n/b.val < b.val^2 ∧ (n/b.val ≤ b.val+9 ∨ b.val ∣ n/b.val)
    ∀ r : Fin 101, ∀ q : Fin r.val, 2 ≤ q.val →
    ((r.val < 2*q.val ∧ r.val ≤ q.val+9) ∨ (q.val ∣ r.val ∧ r.val < q.val^2)) →
    ∀ j : Fin 9,
    let d := j.val+1
    let t := (Nat.sqrt (4*q.val*r.val^2+d^2)-d)/2
    r.val < t → t+d < q.val*r.val → t*(t+d) = q.val*r.val^2 →
    (r.val < 2*q.val → gap q.val r.val) → gap t (t+d) → False := by
  decide +kernel

lemma lower {q r t d : ℕ} (hq : 2 ≤ q) (qr : q < r) (rt : r < t)
    (aq : a q = r) (ft : st (t-2) t = 0) (atd : a t = t+d)
    (hd : 1 ≤ d) (hd' : d ≤ 9) (cap : t+d < q*r)
    (sq : (2*t+d)^2 = 4*q*r^2 + d^2) (eq : t*(t+d) = q*r^2) : 100 < r := by
  by_contra! hr
  have test := initial
  have cond : (r < 2*q ∧ r ≤ q+9) ∨ (q ∣ r ∧ r < q^2) := by
    by_cases f : st (q-2) q = 0
    · rw [← aq]
      exact Or.inl ⟨short_free hq f, shift_nine hq f⟩
    obtain ⟨p,_,pq,_,e⟩ := forced_value hq f
    rw [aq] at e
    exact Or.inr ⟨⟨p, by rw [e, mul_comm]⟩, by nlinarith⟩
  have root : (Nat.sqrt (4*q*r^2+d^2)-d)/2 = t := by
    rw [← sq, pow_two, Nat.sqrt_eq]
    omega
  specialize test ⟨r, by omega⟩ ⟨q, qr⟩ hq cond ⟨d-1, by omega⟩
  dsimp only at test
  rw [show d-1+1 = d by omega, root] at test
  apply test rt cap eq _ (skipped (by omega) ft atd)
  intro small
  apply skipped hq _ aq
  by_contra f
  obtain ⟨p,hp,_,_,e⟩ := forced_value hq f
  rw [aq] at e
  nlinarith

set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma forced_initial :
    let gap := fun (i h : ℕ) => ∀ j : Fin 9, 1 ≤ j.val → i+j.val < h →
      let n := i+j.val
      ∃ b : Fin (Nat.sqrt n+1), 2 ≤ b.val ∧ n % b.val = 0 ∧ b.val < n/b.val ∧
      n/b.val < b.val^2 ∧ (n/b.val ≤ b.val+9 ∨ b.val ∣ n/b.val)
    ∀ q : Fin 101, ∀ p : Fin q.val, 2 ≤ p.val →
    ((q.val < 2*p.val ∧ q.val ≤ p.val+9) ∨ (p.val ∣ q.val ∧ q.val < p.val^2)) →
    ∀ j : Fin 9,
    let r := p.val*q.val
    let d := j.val+1
    let t := (Nat.sqrt (4*q.val*r^2+d^2)-d)/2
    r < t → t+d < q.val*r → t*(t+d) = q.val*r^2 →
    (q.val < 2*p.val → gap p.val q.val) → gap t (t+d) → False := by
  decide +kernel

lemma forced_lower {p q r t d : ℕ} (hp : 2 ≤ p) (pq : p < q) (er : r = p*q)
    (rt : r < t) (ap : a p = q) (ft : st (t-2) t = 0) (atd : a t = t+d)
    (hd : 1 ≤ d) (hd' : d ≤ 9) (cap : t+d < q*r)
    (sq : (2*t+d)^2 = 4*q*r^2 + d^2) (eq : t*(t+d) = q*r^2) : 100 < q := by
  by_contra! hq
  have test := forced_initial
  have cond : (q < 2*p ∧ q ≤ p+9) ∨ (p ∣ q ∧ q < p^2) := by
    by_cases f : st (p-2) p = 0
    · rw [← ap]
      exact Or.inl ⟨short_free hp f, shift_nine hp f⟩
    obtain ⟨u,_,up,_,e⟩ := forced_value hp f
    rw [ap] at e
    exact Or.inr ⟨⟨u, by rw [e, mul_comm]⟩, by nlinarith⟩
  have root : (Nat.sqrt (4*q*r^2+d^2)-d)/2 = t := by
    rw [← sq, pow_two, Nat.sqrt_eq]
    omega
  specialize test ⟨q, by omega⟩ ⟨p, pq⟩ hp cond ⟨d-1, by omega⟩
  dsimp only at test
  rw [show d-1+1 = d by omega, ← er, root] at test
  apply test rt cap eq _ (skipped (by nlinarith only [hp,pq,er,rt]) ft atd)
  intro small
  apply skipped hp _ ap
  by_contra f
  obtain ⟨u,hu,_,_,e⟩ := forced_value hp f
  rw [ap] at e
  nlinarith

/- If one whole q divides one endpoint of the free pair, after
cancellation the small error term forces a very limited set of shifts. -/
set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma whole_test :
    ∀ i j : Fin 9,
    let c := i.val+1
    let d := j.val+1
    ∀ s : Fin 82, (17 ≤ s.val → d*s.val = c^2) →
    ∀ k : Fin 7,
    let q := (s.val^2+k.val)-(2*c+3)
    100 < q+c →
    ((q+c)^2 = q*s.val^2+d*s.val ∨ (q+c)^2+d*s.val = q*s.val^2) →
    (∀ e : Fin 9, 1 ≤ e.val → q+e.val < q+c →
      let n := q+e.val
      ∃ b : Fin (Nat.sqrt n+1), 2 ≤ b.val ∧ n % b.val = 0 ∧ b.val < n/b.val ∧
      n/b.val < b.val^2 ∧ (n/b.val ≤ b.val+9 ∨ b.val ∣ n/b.val)) → False := by
  decide +kernel


lemma free_whole {q r t d : ℕ} (hq : 2 ≤ q) (qr : q < r) (big : 100 < r)
    (aq : a q = r) (fq : st (q-2) q = 0) (hd : 1 ≤ d) (hd9 : d ≤ 9)
    (prod : t*(t+d) = q*r^2) (whole : q ∣ t ∨ q ∣ t+d) : False := by
  have close := shift_nine hq fq
  rw [aq] at close
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le qr.le
  rw [hc] at big prod aq qr close
  have c1 : 1 ≤ c := by omega
  have c9 : c ≤ 9 := by omega
  have q92 : 92 ≤ q := by omega
  obtain ⟨s,rel⟩ : ∃ s : ℕ,
      (q+c)^2 = q*s^2+d*s ∨ (q+c)^2+d*s = q*s^2 := by
    rcases whole with ⟨s,hs⟩ | ⟨s,hs⟩
    · refine ⟨s,Or.inl ?_⟩
      apply Nat.eq_of_mul_eq_mul_left (show 0 < q by omega)
      rw [← prod,hs]
      ring
    · refine ⟨s,Or.inr ?_⟩
      apply Nat.eq_of_mul_eq_mul_left (show 0 < q by omega)
      rw [mul_add, ← prod, hs]
      linear_combination q*s*hs
  have cc : c^2 ≤ 81 := by nlinarith
  have ds : d*s ≤ 9*s := by nlinarith
  have lo : q*s^2 ≤ (q+c)^2+d*s := by omega
  have hi : (q+c)^2 ≤ q*s^2+d*s := by omega
  have exact_error (he : c^2+d*s < q) : s^2 = q+2*c ∧ d*s = c^2 := by
    have e : s^2 = q+2*c := by
      rcases lt_trichotomy (s^2) (q+2*c) with h|h|h
      · have := Nat.mul_le_mul_left q (show s^2+1 ≤ q+2*c by omega)
        nlinarith only [this,hi,he]
      · exact h
      · have := Nat.mul_le_mul_left q (show q+2*c+1 ≤ s^2 by omega)
        nlinarith only [this,lo,he]
    refine ⟨e,?_⟩
    rw [e] at rel
    rcases rel with rel | rel <;> nlinarith
  have large (hs : 17 ≤ s) : s^2 = q+2*c ∧ d*s = c^2 := by
    apply exact_error
    by_contra! h
    have a : s^2 ≤ q+2*c+1+s := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < q by omega)
      nlinarith only [lo,ds,cc,q92, Nat.mul_le_mul_right s q92]
    nlinarith only [a,h,cc,ds,c9,hs]
  have bounds : s ≤ 81 ∧ s^2 ≤ q+2*c+3 ∧ q+2*c ≤ s^2+3 := by
    by_cases hs : 17 ≤ s
    · obtain ⟨e,f⟩ := large hs
      have := Nat.mul_le_mul_right s hd
      omega
    · have ds' : d*s ≤ 144 := by omega
      refine ⟨by omega, ?_, ?_⟩
      · apply Nat.le_of_mul_le_mul_left _ (show 0 < q by omega)
        nlinarith only [lo,ds',cc,q92]
      · apply Nat.le_of_mul_le_mul_left _ (show 0 < q by omega)
        nlinarith only [hi,ds',q92,sq_nonneg c]
  have check := whole_test ⟨c-1,by omega⟩ ⟨d-1,by omega⟩
  dsimp only at check
  rw [show c-1+1=c by omega,show d-1+1=d by omega] at check
  specialize check ⟨s,by omega⟩ (fun hs => (large hs).2) ⟨q+2*c+3-s^2,by omega⟩
  dsimp only at check
  rw [show s^2+(q+2*c+3-s^2)-(2*c+3)=q by omega] at check
  exact check big rel (skipped hq fq aq)

/-- Cancel the two ratios t/r and (t+d)/r separately. Their product is
integral, so each remaining denominator divides the opposite numerator. -/
lemma factors {q r t d : ℕ} (hr : 0 < r) (ht : 0 < t)
    (prod : t*(t+d) = q*r^2) :
    ∃ l w z A B : ℕ, 0 < l ∧ 0 < w ∧ 0 < z ∧ 0 < A ∧ 0 < B ∧
      w.Coprime z ∧ A.Coprime z ∧ B.Coprime w ∧
      q = A*B ∧ r = l*w*z ∧ t = l*w^2*A ∧ t+d = l*z^2*B ∧ l ∣ d := by
  let g := t.gcd r
  let h := (t+d).gcd r
  let u := t/g
  let v := (t+d)/h
  let z := r/g
  let w := r/h
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hr
  have hh : 0 < h := Nat.gcd_pos_of_pos_right _ hr
  have hz : 0 < z := Nat.div_gcd_pos_of_pos_right _ hr
  have hw : 0 < w := Nat.div_gcd_pos_of_pos_right _ hr
  have hu : 0 < u := Nat.div_gcd_pos_of_pos_left _ ht
  have hv : 0 < v := Nat.div_gcd_pos_of_pos_left _ (by omega)
  have uz : u.Coprime z := Nat.coprime_div_gcd_div_gcd hg
  have vw : v.Coprime w := Nat.coprime_div_gcd_div_gcd hh
  have gz : g*z = r := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hwr : h*w = r := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have gu : g*u = t := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hvd : h*v = t+d := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have cross : u*v = q*z*w := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hg hh)
    calc
      g*h*(u*v) = (g*u)*(h*v) := by ring
      _ = q*r^2 := by rw [gu, hvd, prod]
      _ = q*(g*z)*(h*w) := by rw [gz,hwr]; ring
      _ = g*h*(q*z*w) := by ring
  have wu : w ∣ u :=
    vw.symm.dvd_of_dvd_mul_right (by rw [cross]; exact dvd_mul_left _ _)
  have zv : z ∣ v :=
    uz.symm.dvd_of_dvd_mul_left (by rw [cross, mul_assoc]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  have wz : w.Coprime z := uz.of_dvd_left wu
  have wg : w ∣ g := wz.dvd_of_dvd_mul_right (by rw [gz, ← hwr]; exact dvd_mul_left _ _)
  obtain ⟨l,gl⟩ := wg
  obtain ⟨A,ua⟩ := wu
  obtain ⟨B,vb⟩ := zv
  have hl : 0 < l := Nat.pos_of_ne_zero (by intro e; simp [e] at gl; omega)
  have ha : 0 < A := Nat.pos_of_ne_zero (by intro e; simp [e] at ua; omega)
  have hb : 0 < B := Nat.pos_of_ne_zero (by intro e; simp [e] at vb; omega)
  have he : h = l*z := by
    apply Nat.mul_right_cancel hw
    rw [hwr, ← gz, gl]
    ring
  have qe : q = A*B := by
    apply Nat.mul_right_cancel hw
    apply Nat.mul_right_cancel hz
    rw [mul_right_comm q, ← cross, ua, vb]
    ring
  have te : t = l*w^2*A := by rw [← gu, gl, ua]; ring
  have de : t+d = l*z^2*B := by rw [← hvd, he, vb]; ring
  refine ⟨l,w,z,A,B,hl,hw,hz,ha,hb,wz,uz.of_dvd_left ⟨w, by rw [ua,mul_comm]⟩,
    vw.of_dvd_left ⟨z, by rw [vb,mul_comm]⟩,qe,?_,te,de,?_⟩
  · rw [← gz,gl]; ring
  · exact (Nat.dvd_add_right (show l ∣ t by rw [te,mul_assoc]; exact dvd_mul_right _ _)).mp
      (by rw [de, mul_assoc]; exact dvd_mul_right _ _)


lemma nonsquare {q r t d : ℕ} (hr : 100 < r) (hq : 2 ≤ q)
    (hd : 1 ≤ d) (hd9 : d ≤ 9) (sq : (2*t+d)^2 = 4*q*r^2+d^2) :
    ∀ x : ℕ, q ≠ x^2 := by
  intro x e
  rw [e] at sq
  have pos : 1 ≤ x := by nlinarith
  have high : 100 < x*r := by nlinarith
  have gt : 2*x*r < 2*t+d := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    nlinarith only [this, sq, show 0 < d^2 by positivity]
  have := Nat.pow_le_pow_left (show 2*x*r+1 ≤ 2*t+d by omega) 2
  nlinarith only [this, sq, high, show d^2 ≤ 81 by nlinarith]

lemma size_bound {q r t d : ℕ} (hq : 92 ≤ q) (hr : 100 < r) (qr : q < r)
    (hd : d ≤ 9) (eq : t*(t+d) = q*r^2) : 9*q < t := by
  have h : 10*q < t+d := by
    by_contra! h
    have h1 := Nat.mul_le_mul (show t ≤ 10*q by omega) h
    have h2 := Nat.mul_lt_mul_of_pos_left (show 100*q < r^2 by nlinarith)
      (show 0 < q by omega)
    nlinarith only [h1,h2,eq]
  omega

/-- Even after multiplying either endpoint by the common factor l,
a forced pair remains below q cubed. -/
lemma cube_bound {q r t d l : ℕ} (hq : 100 < q) (qr : q < r) (rt : r < t)
    (small : r < q^2) (hl : l ≤ 9) (hd : d ≤ 9)
    (eq : t*(t+d) = q*r^2) : l*(t+d) < q^3 := by
  have h : l*(t+d) < 10*t := by
    have := Nat.mul_le_mul_right (t+d) hl
    omega
  refine h.trans ?_
  have a : t^2 ≤ q^5 := calc
    t^2 ≤ t*(t+d) := by nlinarith
    _ = q*r^2 := eq
    _ ≤ q*(q^2)^2 := Nat.mul_le_mul_left q (Nat.pow_le_pow_left small.le _)
    _ = q^5 := by ring
  have b := Nat.mul_lt_mul_of_pos_right hq (show 0 < q^5 by positivity)
  by_contra! e
  have := Nat.pow_le_pow_left e 2
  nlinarith only [this,a,b]

lemma forced_factors {q r t d l w z A B : ℕ}
    (hl : 0 < l) (hw : 0 < w) (hz : 0 < z)
    (az : A.Coprime z) (bw : B.Coprime w)
    (qe : q = A*B) (re : r = l*w*z) (te : t = l*w^2*A) (de : t+d = l*z^2*B)
    (dvd : q ∣ r) (bound : l*(t+d) < q^3) : A ≠ 1 ∧ B ≠ 1 := by
  constructor
  · intro h
    have qb : q = B := by simpa [h] using qe
    have u : q ∣ l*z := by
      apply (show q.Coprime w by rwa [qb]).dvd_of_dvd_mul_right
      rw [mul_right_comm, ← re]
      exact dvd
    have s := Nat.le_of_dvd (Nat.mul_pos hl hz) u
    apply bound.not_ge
    calc
      q^3 = q^2*q := by ring
      _ ≤ (l*z)^2*q := Nat.mul_le_mul_right q (Nat.pow_le_pow_left s 2)
      _ = l*(t+d) := by rw [de,qb]; ring
  · intro h
    have qa : q = A := by simpa [h] using qe
    have u : q ∣ l*w := by
      apply (show q.Coprime z by rwa [qa]).dvd_of_dvd_mul_right
      rwa [← re]
    have s := Nat.le_of_dvd (Nat.mul_pos hl hw) u
    apply bound.not_ge
    calc
      q^3 = q^2*q := by ring
      _ ≤ (l*w)^2*q := Nat.mul_le_mul_right q (Nat.pow_le_pow_left s 2)
      _ = l*t := by rw [te,qa]; ring
      _ ≤ l*(t+d) := Nat.mul_le_mul_left l (by omega)

/- What remains is a pair of coupled quadratic representations. Both
coordinates in each factorization are nontrivial. In the forced branch
the factors of q divide the corresponding sides of the second split. -/
def H1 : Prop :=
  ∀ q r t d l w z A B : ℕ, 92 ≤ q → 100 < r → q < r → r < t →
    st (q-2) q = 0 → r ≤ q+9 → a q = r → a r = q*r →
    st (t-2) t = 0 → a t = t+d → 1 ≤ d → d ≤ 9 → t+d < q*r →
    (∀ x : ℕ, q ≠ x^2) →
    1 ≤ l → l ∣ d → 2 ≤ w → 2 ≤ z → 2 ≤ A → 2 ≤ B →
    w.Coprime z → A.Coprime z → B.Coprime w →
    q = A*B → r = l*w*z → t = l*w^2*A → t+d ≠ l*z^2*B

def H2 : Prop :=
  ∀ p q r t d l w z A B : ℕ, 2 ≤ p → p < q → 100 < q → q < r → r < t →
    a p = q → r = p*q → a q = r → a r = q*r →
    st (t-2) t = 0 → a t = t+d → 1 ≤ d → d ≤ 9 → t+d < q*r →
    (∀ x : ℕ, q ≠ x^2) →
    1 ≤ l → l ∣ d → 2 ≤ w → 2 ≤ z → 2 ≤ A → 2 ≤ B →
    w.Coprime z → A.Coprime z → B.Coprime w →
    A ∣ l*w → B ∣ l*z →
    q = A*B → r = l*w*z → t = l*w^2*A → t+d ≠ l*z^2*B

theorem main : H1 → H2 → OMA.R_oeis_a381464_c2_R1.H1 := by
  intro freeCase forcedCase q r t d hq qr rt aq ar shift ft atd hd hd9 cap sq
  have prod : t*(t+d) = q*r^2 := by nlinarith only [sq]
  have big := lower hq qr rt aq ft atd hd hd9 cap sq prod
  have ns := nonsquare big hq hd hd9 sq
  have fl (nf : st (q-2) q ≠ 0) : 100 < q := by
    obtain ⟨p,hp,pq,ap,e⟩ := forced_value hq nf
    rw [aq] at e
    exact forced_lower hp pq e rt ap ft atd hd hd9 cap sq prod
  have h92 : 92 ≤ q := by
    by_cases f : st (q-2) q = 0
    · have := shift f
      omega
    · have := fl f
      omega
  obtain ⟨l,w,z,A,B,hl,hw,hz,ha,hb,wz,az,bw,qe,re,te,de,ld⟩ :=
    factors (by omega : 0 < r) (by omega : 0 < t) prod
  have l9 := (Nat.le_of_dvd hd ld).trans hd9
  have bound := size_bound h92 big qr hd9 prod
  have w2 : 2 ≤ w := by
    by_contra! h
    have le : A ≤ q := Nat.le_of_dvd (by omega) ⟨B,qe⟩
    rw [show w=1 by omega, one_pow,mul_one] at te
    have := Nat.mul_le_mul l9 le
    omega
  have z2 : 2 ≤ z := by
    by_contra! h
    have le : B ≤ q := Nat.le_of_dvd (by omega) ⟨A, by rw [qe,mul_comm]⟩
    rw [show z=1 by omega, one_pow,mul_one] at de
    have := Nat.mul_le_mul l9 le
    omega
  by_cases fq : st (q-2) q = 0
  · have no := free_whole hq qr big aq fq hd hd9 prod
    have a2 : 2 ≤ A := by
      by_contra! h
      have qb : q = B := by simpa [show A=1 by omega] using qe
      apply no
      exact Or.inr (by rw [de,qb]; exact dvd_mul_left _ _)
    have b2 : 2 ≤ B := by
      by_contra! h
      have qa : q = A := by simpa [show B=1 by omega] using qe
      apply no
      exact Or.inl (by rw [te,qa]; exact dvd_mul_left _ _)
    exact freeCase q r t d l w z A B h92 big qr rt fq (shift fq) aq ar ft atd hd hd9 cap
      ns hl ld w2 z2 a2 b2 wz az bw qe re te de
  obtain ⟨p,hp,pq,ap,pr⟩ := forced_value hq fq
  rw [aq] at pr
  have dvd : q ∣ r := by rw [pr]; exact dvd_mul_left _ _
  have upper := cube_bound (fl fq) qr rt (by nlinarith only [pr,pq,hq]) l9 hd9 prod
  have ne := forced_factors hl hw hz az bw qe re te de dvd upper
  have da : A ∣ l*w := az.dvd_of_dvd_mul_right (by
    rw [← re]; exact dvd_trans ⟨B,qe⟩ dvd)
  have db : B ∣ l*z := bw.dvd_of_dvd_mul_right (by
    rw [mul_right_comm, ← re]; exact dvd_trans ⟨A,by rw [qe,mul_comm]⟩ dvd)
  exact forcedCase p q r t d l w z A B hp pq (fl fq) qr rt ap pr aq ar ft atd hd hd9 cap
    ns hl ld w2 z2 (by omega) (by omega) wz az bw da db qe re te de

end OMA.R_oeis_a381464_c2_R1_H1_R1
