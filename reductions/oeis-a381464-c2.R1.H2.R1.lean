import OMAReductions.R_oeis_a381464_c2_R1

-- Reduction oeis-a381464-c2.R1.H2.R1 of step oeis-a381464-c2.R1.H2
-- Credit: @PythonProgrammer77

namespace OMA.R_oeis_a381464_c2_R1_H2_R1

open OMA.S_oeis_a381464_c2 OMA.R_oeis_a381464_c2_R1

lemma earlier {v q r t : ℕ} (hv : 2 ≤ v) (vq : v < q) (qr : q < r) (rt : r < t)
    (av : a v = t) (aq : a q = r) :
    ∃ u, 2 ≤ u ∧ u < v ∧ a u = v ∧ t = u*v := by
  have nf : st (v-2) v ≠ 0 := by
    intro f
    have small := short_free hv f
    rw [av] at small
    by_cases fq : st (q-2) q = 0
    · have h := seed_spacing hv vq f fq
      rw [av] at h
      omega
    obtain ⟨p,hp,_,_,e⟩ := forced_value (by omega : 2 ≤ q) fq
    rw [aq] at e
    nlinarith
  obtain ⟨u,hu,uv,au,e⟩ := forced_value hv nf
  exact ⟨u,hu,uv,au,av.symm.trans e⟩

/-- When both are forced, the crossing moves back one step in both
histories. The two exponents are updated by (m,n) ↦ (m+n,m). -/
lemma descend_power {p u x y m n : ℕ} (hp : 0 < p)
    (xy : x.Coprime y) (cross : p*y^(m+n) = u*x^(m+n)) :
    ∃ e, 0 < e ∧ p = e*x^(m+n) ∧ u = e*y^(m+n) := by
  have xp : x^(m+n) ∣ p :=
    (xy.pow (m+n) (m+n)).dvd_of_dvd_mul_right (by rw [cross]; exact dvd_mul_left _ _)
  obtain ⟨e,pe⟩ := xp
  have he : 0 < e := Nat.pos_of_ne_zero (by intro h; simp [h] at pe; omega)
  refine ⟨e,he,pe.trans (mul_comm _ _),?_⟩
  have hx : 0 < x^(m+n) := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at pe; omega)
  apply Nat.mul_right_cancel hx
  rw [← cross,pe]; ring

/-- Descend until the larger input is a free choice. The smaller input is
always forced, and the primitive pair x,y has not changed. -/
lemma descend {x y : ℕ} (cop : x.Coprime y) {q v r t d i m n : ℕ}
    (hv : 2 ≤ v) (vq : v < q) (qr : q < r) (rt : r < t) (av : a v = t) (aq : a q = r)
    (hd : 0 < d) (ve : v = d*x^m) (qe : q = d*y^m)
    (rel : r*y^n = t*x^n) (hm : m = Nat.fib (i+3)) (hn : n = Nat.fib (i+2)) :
    ∃ j M N D U V Q C : ℕ,
      M = Nat.fib (j+3) ∧ N = Nat.fib (j+2) ∧ 0 < D ∧ 2 ≤ U ∧ U < V ∧ V < Q ∧
      V = D*x^M ∧ Q = D*y^M ∧ st (Q-2) Q = 0 ∧ a Q = Q+C ∧ 1 ≤ C ∧ C ≤ 9 ∧
      a U = V ∧ a V = U*V ∧ (Q+C)*y^N = U*D*x^(M+N) := by
  induction q using Nat.strong_induction_on generalizing v r t d i m n with
  | h q ih =>
    obtain ⟨u,hu,uv,au,tu⟩ := earlier hv vq qr rt av aq
    by_cases fq : st (q-2) q = 0
    · obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le qr.le
      have small := shift_nine (by omega : 2 ≤ q) fq
      rw [aq] at small
      refine ⟨i,m,n,d,u,v,q,c,hm,hn,hd,hu,uv,vq,ve,qe,fq,aq.trans hc,
        by omega, by omega,au,av.trans tu,?_⟩
      rw [← hc,rel,tu,ve,pow_add]
      ring
    obtain ⟨p,hp,pq,ap,e⟩ := forced_value (by omega : 2 ≤ q) fq
    rw [aq] at e
    have pu : p < u := by
      by_contra! h
      have := Nat.mul_le_mul h vq.le
      omega
    have cross : p*y^(m+n) = u*x^(m+n) := by
      apply Nat.eq_of_mul_eq_mul_left hd
      calc
        d*(p*y^(m+n)) = (p*(d*y^m))*y^n := by rw [pow_add]; ring
        _ = (u*(d*x^m))*x^n := by rw [← qe, ← e, rel,tu,ve]
        _ = d*(u*x^(m+n)) := by rw [pow_add]; ring
    obtain ⟨f,hf,pe,ue⟩ := descend_power (by omega : 0 < p) cop cross
    have rel' : v*y^m = q*x^m := by rw [ve,qe]; ring
    have step : m+n = Nat.fib (i+1+3) := by
      rw [show i+1+3 = i+2+2 by omega, Nat.fib_add_two,← hn,← hm,add_comm]
    exact ih u (by omega) hp pu uv vq ap au hf pe ue rel' step hm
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

lemma limits {i m n : ℕ} (hm : m = Nat.fib (i+3)) (hn : n = Nat.fib (i+2)) :
    (m = 2 ∧ n = 1) ∨ (m = 3 ∧ n = 2) ∨ (5 ≤ m ∧ 3 ≤ n) := by
  rcases i with _|(_|i)
  · left; subst m n; decide
  · right; left; subst m n; decide
  right; right
  rw [hm,hn]
  exact ⟨le_trans (by decide : 5 ≤ Nat.fib 5) (Nat.fib_mono (by omega)),
    le_trans (by decide : 3 ≤ Nat.fib 4) (Nat.fib_mono (by omega))⟩

set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
lemma divide_test :
    ∀ d : Fin 37, 2 ≤ d.val → ∀ z : Fin 9,
    let c := z.val+1
    ∀ b : Bool,
    let a := if b then 4 else 8
    let h := if b then 2 else 4
    let q := d.val*a
    d.val ∣ c*h → (q+c)*h < d.val*d.val →
    (∀ j : Fin 9, 1 ≤ j.val → q+j.val < q+c →
      let w := q+j.val
      ∃ f : Fin (Nat.sqrt w+1), 2 ≤ f.val ∧ w % f.val = 0 ∧ f.val < w/f.val ∧
      w/f.val < f.val^2 ∧ (w/f.val ≤ f.val+9 ∨ f.val ∣ w/f.val)) → False := by
  decide +kernel

lemma size_and_div {u v q c d x y m n : ℕ} (hy : 0 < y)
    (hc : 1 ≤ c) (uv : u < v) (ve : v = d*x^m) (qe : q = d*y^m)
    (eq : (q+c)*y^n = u*d*x^(m+n)) :
    d ∣ c*y^n ∧ d ≤ c*y^n ∧ y^m < c*x^(2*m+n) := by
  have dv : d ∣ c*y^n := by
    apply (Nat.dvd_add_right (show d ∣ q*y^n from dvd_mul_of_dvd_left ⟨y^m,qe⟩ _)).mp
    rw [← add_mul,eq]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have le := Nat.le_of_dvd (show 0 < c*y^n by positivity) dv
  refine ⟨dv,le,?_⟩
  have h : y^m*y^n < u*x^(m+n) := by
    apply Nat.lt_of_mul_lt_mul_left (a := d)
    calc
      d*(y^m*y^n) = q*y^n := by rw [qe,mul_assoc]
      _ < (q+c)*y^n := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = d*(u*x^(m+n)) := by rw [eq]; ring
  apply Nat.lt_of_mul_lt_mul_right (a := y^n)
  calc
    y^m*y^n < u*x^(m+n) := h
    _ ≤ v*x^(m+n) := Nat.mul_le_mul_right _ uv.le
    _ = d*x^(2*m+n) := by rw [ve, mul_assoc d,← pow_add,show m+(m+n) = 2*m+n by omega]
    _ ≤ (c*y^n)*x^(2*m+n) := Nat.mul_le_mul_right _ le
    _ = c*x^(2*m+n)*y^n := by ring

lemma nonunit {i m n d u v q c y : ℕ}
    (hm : m = Nat.fib (i+3)) (hn : n = Nat.fib (i+2))
    (hy : 2 ≤ y) (hu : 2 ≤ u) (uv : u < v) (vq : v < q)
    (vd : v = d) (qe : q = d*y^m) (fq : st (q-2) q = 0) (aq : a q = q+c)
    (hc : 1 ≤ c) (hc9 : c ≤ 9) (dv : d ∣ c*y^n) (le : d ≤ c*y^n)
    (lt : y^m < c) (eq : (q+c)*y^n = u*d) : False := by
  have y2 : y = 2 := by
    have lm : 2 ≤ m := by have := limits hm hn; omega
    have := Nat.pow_le_pow_right (by omega : 0 < y) lm
    nlinarith
  have first : (m = 2 ∧ n = 1) ∨ (m = 3 ∧ n = 2) := by
    rcases limits hm hn with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    have a := Nat.pow_le_pow_right (by omega : 0 < y) h.1
    rw [y2] at a lt
    norm_num at a
    omega
  have l : d ≤ 36 := by
    rw [y2] at le
    rcases first with ⟨_,h⟩|⟨_,h⟩ <;> rw [h] at le <;> norm_num at le <;> omega
  have hit := divide_test ⟨d,by omega⟩ (by change 2 ≤ d; omega) ⟨c-1,by omega⟩
  dsimp only at hit
  rw [show c-1+1=c by omega] at hit
  have bound : (q+c)*y^n < d*d := by
    rw [eq]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have prev := skipped (by omega : 2 ≤ q) fq aq
  clear hm hn
  subst q y
  rcases first with ⟨a,b⟩ | ⟨a,b⟩
  · subst m n; exact hit true dv bound prev
  · subst m n; exact hit false dv bound prev

/- The first two depths admit a bounded check for small x. The two
histories are used solely via necessary conditions on their gaps. -/
set_option synthInstance.maxSize 32000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
lemma small_check :
    let gap := fun (i h : ℕ) => ∀ j : Fin 9, 1 ≤ j.val → i+j.val < h →
      let n := i+j.val
      ∃ b : Fin (Nat.sqrt n+1), 2 ≤ b.val ∧ n % b.val = 0 ∧ b.val < n/b.val ∧
      n/b.val < b.val^2 ∧ (n/b.val ≤ b.val+9 ∨ b.val ∣ n/b.val)
    ∀ l : Fin 3,
    let x := if l.val = 1 then 3 else 2
    let m := if l.val = 2 then 3 else 2
    let n := if l.val = 2 then 2 else 1
    ∀ b : Fin 47, x < b.val → x.gcd b.val = 1 → ∀ j : Fin 9,
    let y := b.val
    let c := j.val+1
    y^m < c*x^(2*m+n) →
    ∀ e : Fin (c*y^n+1),
    let d := e.val
    0 < d → (c*y^n)%d = 0 →
    let q := d*y^m
    let v := d*x^m
    (q+c)%(x^(m+n)) = 0 →
    let u := (q+c)*y^n/(d*x^(m+n))
    2 ≤ u → u < v → ((v < 2*u ∧ v ≤ u+9) ∨ (u ∣ v ∧ v < u^2)) →
    gap q (q+c) → False := by
  decide +kernel

lemma short_pair {x y m n q u c d v : ℕ}
    (hx : 2 ≤ x) (xy : x < y) (cop : x.Coprime y)
    (hd : 0 < d) (hu : 2 ≤ u) (uv : u < v) (vq : v < q)
    (ve : v = d*x^m) (qe : q = d*y^m) (fq : st (q-2) q = 0) (aq : a q = q+c)
    (hc : 1 ≤ c) (hc9 : c ≤ 9) (au : a u = v)
    (eq : (q+c)*y^n = u*d*x^(m+n))
    (dv : d ∣ c*y^n) (le : d ≤ c*y^n) (lt : y^m < c*x^(2*m+n))
    (cases : (m = 2 ∧ n = 1 ∧ x ≤ 3) ∨ (m = 3 ∧ n = 2 ∧ x = 2)) : False := by
  have pick : ∃ l : Fin 3,
      (if l.val = 1 then 3 else 2) = x ∧
      (if l.val = 2 then 3 else 2) = m ∧
      (if l.val = 2 then 2 else 1) = n ∧ y < 47 := by
    rcases cases with ⟨a,b,h⟩|⟨a,b,h⟩
    · rw [a,b] at lt
      have test : y^2 < 9*3^5 :=
        lt.trans_le (Nat.mul_le_mul hc9 (Nat.pow_le_pow_left h 5))
      have small : y < 47 := by nlinarith
      rcases (show x = 2 ∨ x = 3 by omega) with h2|h3
      · exact ⟨0,h2.symm,a.symm,b.symm,small⟩
      · exact ⟨1,h3.symm,a.symm,b.symm,small⟩
    · refine ⟨2,h.symm,a.symm,b.symm,?_⟩
      rw [a,b,h] at lt
      by_contra! h47
      have := Nat.pow_le_pow_left h47 3
      norm_num at lt this
      omega
  obtain ⟨l,sx,sm,sn,ly⟩ := pick
  have div : x^(m+n) ∣ q+c :=
    (cop.pow (m+n) n).dvd_of_dvd_mul_right (by rw [eq]; exact dvd_mul_left _ _)
  have du : (q+c)*y^n/(d*x^(m+n)) = u := by
    rw [eq,mul_assoc u, Nat.mul_div_cancel _ (show 0 < d*x^(m+n) by positivity)]
  have cond : (v < 2*u ∧ v ≤ u+9) ∨ (u ∣ v ∧ v < u^2) := by
    by_cases f : st (u-2) u = 0
    · rw [← au]
      exact Or.inl ⟨short_free hu f, shift_nine hu f⟩
    obtain ⟨p,_,pu,_,e⟩ := forced_value hu f
    rw [au] at e
    exact Or.inr ⟨⟨p, by rw [e,mul_comm]⟩,by nlinarith⟩
  have test := small_check l
  dsimp only at test
  rw [sx,sm,sn] at test
  specialize test ⟨y,ly⟩ xy cop ⟨c-1,by omega⟩
  dsimp only at test
  rw [show c-1+1 = c by omega] at test
  specialize test lt ⟨d,by omega⟩ hd (Nat.mod_eq_zero_of_dvd dv)
  dsimp only at test
  rw [← qe,← ve,du] at test
  exact test (Nat.mod_eq_zero_of_dvd div) hu uv cond (skipped (by omega) fq aq)

/- For fixed i and x the choices of y, c, d below range over a finite
set. The equation then determines u. The dichotomy is whether u itself
came from a free choice or had an earlier predecessor. -/
def H1 : Prop :=
  ∀ i m n x y d u v q c : ℕ,
    m = Nat.fib (i+3) → n = Nat.fib (i+2) →
    2 ≤ x → (m = 2 → 4 ≤ x) → (m = 3 → 3 ≤ x) →
    x < y → x.Coprime y → 1 ≤ c → c ≤ 9 →
    y^m < c*x^(2*m+n) → 0 < d → d ∣ c*y^n →
    v = d*x^m → q = d*y^m → 2 ≤ u → u < v → v < q →
    x^(m+n) ∣ q+c → y^n ∣ u*d → (q+c)*y^n = u*d*x^(m+n) →
    st (q-2) q = 0 → a q = q+c → a v = u*v →
    st (u-2) u = 0 → v ≤ u+9 → u.gcd d ≤ 9 → a u ≠ v

def H2 : Prop :=
  ∀ i m n x y d u v q c p : ℕ,
    m = Nat.fib (i+3) → n = Nat.fib (i+2) →
    2 ≤ x → (m = 2 → 4 ≤ x) → (m = 3 → 3 ≤ x) →
    x < y → x.Coprime y → 1 ≤ c → c ≤ 9 →
    y^m < c*x^(2*m+n) → 0 < d → d ∣ c*y^n →
    v = d*x^m → q = d*y^m → 2 ≤ u → u < v → v < q →
    x^(m+n) ∣ q+c → y^n ∣ u*d → (q+c)*y^n = u*d*x^(m+n) →
    st (q-2) q = 0 → a q = q+c → a v = u*v →
    2 ≤ p → p < u → a p = u → v = p*u → y^n ∣ d^2 → a u ≠ v

lemma terminal (f : H1) (g : H2) {x y i m n d u v q c : ℕ}
    (hx : 0 < x) (xy : x < y) (cop : x.Coprime y)
    (hm : m = Nat.fib (i+3)) (hn : n = Nat.fib (i+2))
    (hd : 0 < d) (hu : 2 ≤ u) (uv : u < v) (vq : v < q)
    (ve : v = d*x^m) (qe : q = d*y^m) (fq : st (q-2) q = 0) (aq : a q = q+c)
    (hc : 1 ≤ c) (hc9 : c ≤ 9) (au : a u = v) (av : a v = u*v)
    (eq : (q+c)*y^n = u*d*x^(m+n)) : False := by
  obtain ⟨dv,le,lt⟩ := size_and_div (by omega : 0 < y) hc uv ve qe eq
  have x2 : 2 ≤ x := by
    by_contra! h
    have one : x = 1 := by omega
    rw [one,one_pow,mul_one] at ve lt eq
    exact nonunit hm hn (by omega) hu uv vq ve qe fq aq hc hc9 dv le lt eq
  have notSmall := short_pair x2 xy cop hd hu uv vq ve qe fq aq hc hc9 au eq dv le lt
  have sizes := limits hm hn
  have s : m = 2 → 4 ≤ x := by
    intro h; by_contra! k; exact notSmall (Or.inl ⟨h,by omega,by omega⟩)
  have s' : m = 3 → 3 ≤ x := by
    intro h; by_contra! k; exact notSmall (Or.inr ⟨h,by omega,by omega⟩)
  have left : x^(m+n) ∣ q+c :=
    (cop.pow (m+n) n).dvd_of_dvd_mul_right (by rw [eq]; exact dvd_mul_left _ _)
  have right : y^n ∣ u*d :=
    (cop.symm.pow n (m+n)).dvd_of_dvd_mul_right (by rw [← eq]; exact dvd_mul_left _ _)
  by_cases fu : st (u-2) u = 0
  · have small := shift_nine hu fu
    rw [au] at small
    have gd : u.gcd d ≤ 9 := by
      have a : u.gcd d ∣ v := dvd_trans (Nat.gcd_dvd_right _ _) ⟨x^m,ve⟩
      have b := Nat.dvd_sub a (Nat.gcd_dvd_left u d)
      exact (Nat.le_of_dvd (by omega : 0 < v-u) b).trans (by omega)
    exact f i m n x y d u v q c hm hn x2 s s' xy cop hc hc9 lt hd dv ve qe hu uv vq
      left right eq fq aq av fu small gd au
  obtain ⟨p,hp,pu,ap,e⟩ := forced_value hu fu
  rw [au] at e
  have sq : y^n ∣ d^2 := by
    apply (cop.symm.pow n m).dvd_of_dvd_mul_right
    rw [show d^2*x^m = p*(u*d) by rw [← mul_assoc p,← e,ve];ring]
    exact dvd_mul_of_dvd_right right p
  exact g i m n x y d u v q c p hm hn x2 s s' xy cop hc hc9 lt hd dv ve qe hu uv vq
    left right eq fq aq av hp pu ap e sq au

theorem main : H1 → H2 → OMA.R_oeis_a381464_c2_R1.H2 := by
  intro f g v q r t d hv vq qr rt aq _ av _ _ _ _ hd qe ve
  let x := r/r.gcd t
  let y := t/r.gcd t
  have hx : 0 < x := Nat.div_gcd_pos_of_pos_left _ (by omega)
  have cop : x.Coprime y :=
    Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (by omega))
  have xy : x < y := by
    by_contra! h
    have a := Nat.mul_le_mul_left d (Nat.pow_le_pow_left h 2)
    change v = d*x^2 at ve
    change q = d*y^2 at qe
    omega
  have re : x*r.gcd t = r := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have te : y*r.gcd t = t := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have rel : r*y^1 = t*x^1 := by
    calc
      r*y^1 = (x*r.gcd t)*y := by rw [re,pow_one]
      _ = (y*r.gcd t)*x := by ring
      _ = t*x^1 := by rw [te,pow_one]
  obtain ⟨j,M,N,D,U,V,Q,C,hm,hn,hD,hU,uv,VQ,Ve,Qe,FQ,AQ,hc,h9,AU,AV,eq⟩ :=
    descend (i := 0) cop hv vq qr rt av aq hd ve qe rel (by decide) (by decide)
  exact terminal f g hx xy cop hm hn hD hU uv VQ Ve Qe FQ AQ hc h9 AU AV eq

end OMA.R_oeis_a381464_c2_R1_H2_R1
