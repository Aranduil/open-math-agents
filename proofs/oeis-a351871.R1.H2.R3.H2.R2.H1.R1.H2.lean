import OMAReductions.R_oeis_a351871_R1_H2_R3_H2_R2_H1_R1

/-!
# Finite sampling of a mixed arithmetic return

For one phase write the state as a column X(T) = (aT+r,bT+s). The
integral contraction (-b,a)X(T) = as-br bounds the content at every
prime simultaneously. This is the one-column integral-map estimate
from arithmetic tensor geometry (Simultaneous adelic comparison and
arithmetic tensor geometry, matrix case), proved directly below.

When D = |as-br| is positive, the content is periodic modulo D.
The height bound supplies two samples in each residue class. Clearing
that class's common denominator turns the next-step identity into an
affine identity. The proportional case uses a single pair of samples.
Thus the finite data give a genuine infinite return, to which the
parity obstruction applies.
-/

namespace FiniteRay351871

open OMA.S_oeis_a351871 OMA.R_oeis_a351871_R1_H2_R3
open OMA.R_oeis_a351871_R1_H2_R3_H2_R2

/-- The content of the column divides its contraction against (-b,a). -/
lemma content_dvd (a b r s T : ℕ) :
    (a*T+r).gcd (b*T+s) ∣ (a*s-b*r)+(b*r-a*s) := by
  let g := (a*T+r).gcd (b*T+s)
  have L : g ∣ a*(b*T+s) := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  have R : g ∣ b*(a*T+r) := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
  rw [show a*(b*T+s) = a*b*T + a*s by ring] at L
  rw [show b*(a*T+r) = a*b*T + b*r by ring] at R
  have p := Nat.dvd_sub L R
  have q := Nat.dvd_sub R L
  rw [Nat.add_sub_add_left] at p q
  exact Nat.dvd_add p q

lemma content_shift {a b r s T z : ℕ}
    (hz : (a*s-b*r)+(b*r-a*s) ∣ z) :
    (a*(T+z)+r).gcd (b*(T+z)+s) = (a*T+r).gcd (b*T+s) := by
  have v := (content_dvd a b r s T).trans hz
  have w := (content_dvd a b r s (T+z)).trans hz
  rw [show a*(T+z)+r=a*T+r+a*z by ring, show b*(T+z)+s=b*T+s+b*z by ring] at w ⊢
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd
      ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_right w a)).mpr (Nat.gcd_dvd_left _ _))
      ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_right w b)).mpr (Nat.gcd_dvd_right _ _))
  · exact Nat.dvd_gcd
      (Nat.dvd_add (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_right v a))
      (Nat.dvd_add (Nat.gcd_dvd_right _ _) (dvd_mul_of_dvd_right v b))

lemma two_samples {a b r s x z : ℕ} (hz : 0 < z)
    (h : a*x+r = b*x+s) (h' : a*(x+z)+r = b*(x+z)+s) (y : ℕ) :
    a*y+r = b*y+s := by
  rw [Nat.mul_add, Nat.mul_add] at h'
  have e := Nat.eq_of_mul_eq_mul_right hz (show a*z=b*z by omega)
  subst b
  have : r = s := by omega
  rw [this]

def update (x y : ℕ) := x.gcd y + (x+y)/(x.gcd y)

lemma clear_content {a b r s T g c q : ℕ}
    (hg : (a*T+r).gcd (b*T+s) = g) (pg : 0 < g) :
    update (a*T+r) (b*T+s) = c*T+q ↔
    (a+b)*T+(g^2+r+s) = (g*c)*T+g*q := by
  have hd : g ∣ (a*T+r)+(b*T+s) := by
    rw [← hg]
    exact Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  unfold update
  rw [hg, ← Nat.mul_right_inj pg.ne', Nat.mul_add g g, Nat.mul_div_cancel' hd,
    show g*g+(a*T+r+(b*T+s)) = (a+b)*T+(g^2+r+s) by ring, Nat.mul_add g (c*T), ← Nat.mul_assoc]

/-- Two samples for each possible residue of the arithmetic parameter
suffice, independently of how many distinct contents occur. -/
lemma interpolate {a b r s c q t d H : ℕ}
    (ha : 0 < a) (cp : a.Coprime b) (ht : 0 < t) (hd : 0 < d)
    (size : a+b+r+s ≤ H)
    (samples : ∀ k ≤ 2*H^2, update (a*(t+k*d)+r) (b*(t+k*d)+s) = c*(t+k*d)+q)
    (k : ℕ) : update (a*(t+k*d)+r) (b*(t+k*d)+s) = c*(t+k*d)+q := by
  by_cases eq : a*s=b*r
  · obtain ⟨u,rfl,rfl⟩ := ray_zero ha cp eq
    have line (x : ℕ) (px : 0 < x) :
        update (a*x+a*u) (b*x+b*u) = 1*x+(u+a+b) :=
      congrArg Prod.snd (proportional_step cp (Nat.add_pos_left (Nat.mul_pos ha px) _) 0)
    have h1 : 1 ≤ 2*H^2 := by
      have : 0 < H := by omega
      exact Nat.succ_le_of_lt (by positivity)
    have first := samples 0 (Nat.zero_le _)
    have second := samples 1 h1
    rw [zero_mul,add_zero,line _ ht] at first
    rw [one_mul,line _ (by omega)] at second
    rw [line _ (by omega)]
    exact two_samples hd first second _
  let D := (a*s-b*r)+(b*r-a*s)
  have pos : 0 < D := by unfold D; omega
  have small : D ≤ H^2 := by
    have u := Nat.mul_le_mul (show a ≤ H by omega) (show s ≤ H by omega)
    have v := Nat.mul_le_mul (show b ≤ H by omega) (show r ≤ H by omega)
    unfold D
    rw [sq]
    omega
  let j := k%D
  have hj : j < D := Nat.mod_lt _ pos
  let x := t+j*d
  let g := (a*x+r).gcd (b*x+s)
  have px : 0 < x := Nat.add_pos_left ht _
  have pg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.add_pos_left (Nat.mul_pos ha px) _)
  have shift (n : ℕ) : (a*(x+D*n)+r).gcd (b*(x+D*n)+s) = g :=
    content_shift (dvd_mul_right _ _)
  have h₀ := (clear_content (T:=x) (g:=g) rfl pg (a:=a) (b:=b) (r:=r) (s:=s)
    (c:=c) (q:=q)).mp (samples j (by omega))
  have h₁ := samples (j+D) (by omega)
  rw [show t+(j+D)*d=x+D*d by unfold x; ring] at h₁
  have h₂ := (clear_content (shift d) pg (c:=c) (q:=q)).mp h₁
  have split : t+k*d = x+D*(k/D*d) := by
    unfold x j
    rw [← Nat.mul_assoc, Nat.add_assoc t, ← Nat.add_mul, Nat.mod_add_div]
  rw [split]
  exact (clear_content (shift _) pg).mpr (two_samples (Nat.mul_pos pos hd) h₀ h₂ _)


lemma extend_line {a b r s t d H : ℕ} (pd : 0 < d) (pH : 0 < H)
    (E : ∀ k ≤ 2*H^2, a*(t+k*d)+r = b*(t+k*d)+s) (k : ℕ) :
    a*(t+k*d)+r = b*(t+k*d)+s := by
  have f := E 0 (by omega)
  have g := E 1 (Nat.succ_le_of_lt (by positivity))
  rw [zero_mul,add_zero] at f
  rw [one_mul] at g
  exact two_samples pd f g _

/-- Induct on the length, with an arbitrary affine pair at the final
phase. Its coefficients need no bound. -/
lemma extend_path {A B t d P H : ℕ} (ht : 0 < t) (hd : 0 < d) (pH : 0 < H)
    (aff : ∀ i < P, ∃ a b r s : ℕ, 0 < a ∧ a.Coprime b ∧ a+b+r+s ≤ H ∧
      ∀ k ≤ 2*H^2, st (A*(t+k*d)) (B*(t+k*d)) i = (a*(t+k*d)+r,b*(t+k*d)+s))
    {i : ℕ} (hi : i ≤ P) {u v w z : ℕ}
    (val : ∀ k ≤ 2*H^2, st (A*(t+k*d)) (B*(t+k*d)) i = (u*(t+k*d)+w,v*(t+k*d)+z))
    (k : ℕ) : st (A*(t+k*d)) (B*(t+k*d)) i = (u*(t+k*d)+w,v*(t+k*d)+z) := by
  induction i generalizing u v w z with
  | zero =>
    apply Prod.ext
    · exact extend_line (a:=A) (r:=0) (b:=u) (s:=w) (t:=t) hd pH
        (fun j hj => congrArg Prod.fst (val j hj)) k
    · exact extend_line (a:=B) (r:=0) (b:=v) (s:=z) (t:=t) hd pH
        (fun j hj => congrArg Prod.snd (val j hj)) k
  | succ i ih =>
    obtain ⟨a,b,r,s,pa,cp,bd,E⟩ := aff i hi
    have step (j : ℕ) (hj : j ≤ 2*H^2) :
        (b*(t+j*d)+s,update (a*(t+j*d)+r) (b*(t+j*d)+s)) =
        (u*(t+j*d)+w,v*(t+j*d)+z) := by
      have V := val j hj
      rw [st,E j hj] at V
      exact V
    have first := extend_line (a:=b) (r:=s) (b:=u) (s:=w) (t:=t) hd pH
      (fun j hj => congrArg Prod.fst (step j hj)) k
    have second := interpolate (r:=r) (s:=s) (c:=v) (q:=z) pa cp ht hd bd
      (fun j hj => congrArg Prod.snd (step j hj)) k
    rw [st,ih (Nat.le_of_succ_le hi) E]
    exact Prod.ext first second

lemma infinite_return {A B t d P : ℕ} (ha : 0 < A) (ht : 0 < t) (hd : 0 < d)
    (ret : ∀ k ≤ 2*(2^P*(A+B))^2, st (A*(t+k*d)) (B*(t+k*d)) P =
      (A*(t+(k+1)*d),B*(t+(k+1)*d)))
    (aff : ∀ i < P, ∃ a b r s : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧
      a+b+r+s ≤ 2^i*(A+B) ∧ ∀ k ≤ 2*(2^P*(A+B))^2,
      let T := t+k*d
      st (A*T) (B*T) i = (a*T+r,b*T+s))
    (k : ℕ) : st (A*(t+k*d)) (B*(t+k*d)) P =
      (A*(t+(k+1)*d),B*(t+(k+1)*d)) := by
  let H := 2^P*(A+B)
  have pH : 0 < H := by unfold H; positivity
  have shift (n : ℕ) : (A*(t+(n+1)*d),B*(t+(n+1)*d)) =
      (A*(t+n*d)+A*d,B*(t+n*d)+B*d) := by
    apply Prod.ext <;> dsimp <;> ring
  rw [shift]
  refine extend_path ht hd pH ?_ (le_refl P) (fun j hj => (ret j hj).trans (shift j)) k
  intro i hi
  obtain ⟨a,b,r,s,pa,_,cp,bd,Z⟩ := aff i hi
  exact ⟨a,b,r,s,pa,cp,bd.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hi.le)),Z⟩

/- The following local parity lemmas are adapted from @MonMothma1ABY,
   reductions/oeis-a351871.R1.H2.R3.H2.R1.lean (Apache-2.0), including
   the short (1,2) return observed by @survexman. That sibling module is
   outside the parent import chain. We use just the obstruction for
   mixed directions, after deriving all returns from finite samples. -/

lemma one_impossible (a b g : ℕ) (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (hd : g ∣ b + 1) (odd : g % 2 = 1) (eq : g ^ 2 = b * (a + b)) : False := by
  have cop : Nat.Coprime b g :=
    Nat.Coprime.of_dvd_right hd (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right b))
  have db : b ∣ g ^ 2 := ⟨a + b, eq⟩
  have b1 := (cop.pow_right 2).eq_one_of_dvd db
  have bound := Nat.le_of_dvd (by omega : 0 < b + 1) hd
  have g1 : g = 1 := by omega
  subst b g
  omega

lemma two_only (a b g h c : ℕ) (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (hh : 0 < h) (hc : 0 < c) (ec : g * c = b + 1) (hd : g ∣ a + b)
    (eq : g ^ 2 = b * (a + b) + g * c * h ^ 2) :
    a = 1 ∧ g = b + 1 ∧ c = 1 ∧ h = 1 := by
  have low := Nat.le_of_dvd (by omega : 0 < a + b) hd
  have high : g ≤ b + 1 := ec ▸ Nat.le_mul_of_pos_right g hc
  have h1 : 1 ≤ h ^ 2 := Nat.one_le_pow 2 h hh
  have gs : (b + 1) * g ≤ g * g := by
    rw [← sq, eq, ec]
    nlinarith [Nat.mul_le_mul_left b low, Nat.mul_le_mul_left (b + 1) h1]
  have geq := le_antisymm high (Nat.le_of_mul_le_mul_right gs hg)
  have c1 : c = 1 := Nat.eq_of_mul_eq_mul_left hg (by simpa only [mul_one] using ec.trans geq.symm)
  rw [ec, geq] at eq
  have a1 : a = 1 := by
    by_contra! ne
    nlinarith [Nat.mul_le_mul_left (b + 1) h1, Nat.mul_le_mul_left b (show 2 ≤ a by omega)]
  subst a
  have hs : h ^ 2 = 1 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos b) (by nlinarith)
  exact ⟨rfl, geq, c1, by nlinarith⟩

lemma odd_gcd_step {x y : ℕ} (h : (x + y) % 2 = 1) :
    x.gcd y % 2 = 1 ∧ (x.gcd y + (x + y) / (x.gcd y)) % 2 = 0 := by
  have hd : x.gcd y ∣ x + y :=
    dvd_add (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y)
  have hm : (x.gcd y * ((x + y) / (x.gcd y))) % 2 = 1 := by
    rw [Nat.mul_div_cancel' hd, h]
  rw [Nat.mul_mod] at hm
  have hg : x.gcd y % 2 = 1 := by
    by_contra bad
    rw [show x.gcd y % 2 = 0 by omega, zero_mul] at hm
    contradiction
  rw [hg, one_mul, Nat.mod_mod] at hm
  omega

lemma odd_slope_step {a b g c : ℕ} (hg : g % 2 = 1) (hc : g * c = a + b) :
    c % 2 = (a + b) % 2 := by
  rw [← hc, Nat.mul_mod, hg, one_mul, Nat.mod_mod]

section

variable (R : ℕ → ℕ → ℕ → ℕ → Prop)
    (hR : ∀ a b x y, R a b x y →
      0 < a ∧ 0 < b ∧ a.Coprime b ∧ 0 < x ∧ 0 < y ∧
      (let g := x.gcd y
       let z := g+(x+y)/g
       (a*y=b*x → R b 1 y z) ∧
       (a*y≠b*x → ∃ c : ℕ, 0 < c ∧ g*c=a+b ∧ R b c y z)))

include hR

lemma even_even {a b x y : ℕ} (h : R a b x y) (hx : x % 2 = 0) (hy : y % 2 = 0)
    (ne : a * y ≠ b * x) : a % 2 = 1 ∧ b % 2 = 1 := by
  obtain ⟨_, _, cop, _, _, _, step⟩ := hR a b x y h
  obtain ⟨c, _, hc, _⟩ := step ne
  have hg : 2 ∣ x.gcd y := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hx) (Nat.dvd_of_mod_eq_zero hy)
  have hab : 2 ∣ a + b := hg.trans ⟨c, hc.symm⟩
  by_contra bad
  have ha : 2 ∣ a := by omega
  have hb : 2 ∣ b := by omega
  have dv := Nat.dvd_gcd ha hb
  rw [cop.gcd_eq_one] at dv
  omega


lemma ray_next {a b t : ℕ} (h : R a b (a*t) (b*t)) :
    R b 1 (b*t) (t+a+b) := by
  obtain ⟨_,_,cp,px,_,go,_⟩ := hR _ _ _ _ h
  have ht := Nat.pos_of_mul_pos_left px
  have hn := go (by ring)
  rw [Nat.gcd_mul_right,cp.gcd_eq_one,Nat.one_mul,← Nat.add_mul,
    Nat.mul_div_cancel _ ht,← Nat.add_assoc] at hn
  exact hn

/-- From a ray with opposite slope parities the first possible new ray
is (1,2), reached after two nonproportional transitions. -/
lemma forced {a b t : ℕ} (h : R a b (a*t) (b*t)) (mix : (a+b)%2=1) :
    a=1 ∧ (b+1) ∣ t ∧ R 1 2 (t+b+2) (2*(t+b+2)) := by
  obtain ⟨pa,pb,_,_,_,_⟩ := hR _ _ _ _ h
  let x := b*t
  let y := t+a+b
  let g := x.gcd y
  let z := g+(x+y)/g
  have h1 : R b 1 x y := ray_next R hR h
  have ne : b*y≠1*x := by
    dsimp [x,y]
    rw [one_mul]
    exact ne_of_gt (Nat.mul_lt_mul_of_pos_left (by omega) pb)
  obtain ⟨_,_,_,px,py,_,start⟩ := hR _ _ _ _ h1
  obtain ⟨c,pc,ec,h2⟩ := start ne
  change g*c=b+1 at ec
  change R 1 c y z at h2
  have dg : g ∣ b+1 := ⟨c,ec.symm⟩
  have pg : 0 < g := Nat.gcd_pos_of_pos_left _ px
  have dt : g ∣ t := by
    have cp : Nat.Coprime b g :=
      Nat.Coprime.of_dvd_right dg (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right b))
    exact cp.symm.dvd_of_dvd_mul_left (Nat.gcd_dvd_left x y)
  have ds : g ∣ a+b := by
    apply (Nat.dvd_add_iff_right dt).mpr
    rw [← Nat.add_assoc]
    exact Nat.gcd_dvd_right x y
  have xyodd : (x+y)%2=1 := by
    have e : x%2=b%2*(t%2)%2 := Nat.mul_mod _ _ _
    by_cases et : t%2=0
    · rw [et,Nat.mul_zero] at e
      dsimp only [y]
      omega
    have ey : y%2=0 := by dsimp [y]; omega
    rw [show t%2=1 by omega,Nat.mul_one,Nat.mod_mod] at e
    by_contra bad
    have := (even_even R hR h1 (by omega) ey ne).1
    omega
  obtain ⟨og,ez⟩ := odd_gcd_step xyodd
  change g%2=1 at og
  change z%2=0 at ez
  have gz : g*z=g^2+x+y := by
    have dvd : g ∣ x+y := Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    dsimp only [z]
    rw [Nat.mul_add,Nat.mul_div_cancel' dvd,sq,Nat.add_assoc]
  have rel : g*z+b*(a+b)=g^2+g*c*y := by
    rw [gz,ec]
    dsimp [x,y]
    ring
  have ne2 : 1*z≠c*y := by
    intro p
    rw [one_mul] at p
    apply one_impossible a b g pa pb pg dg og
    rw [p,← Nat.mul_assoc] at rel
    omega
  have oy : y%2=1 := by
    by_contra bad
    have i := (even_even R hR h2 (by omega) ez ne2).2
    have j := odd_slope_step og ec
    have ex : x%2=1 := by omega
    rw [show x%2=b%2*(t%2)%2 from Nat.mul_mod _ _ _,show b%2=0 by omega,zero_mul] at ex
    contradiction
  let q := y.gcd z
  let w := q+(y+z)/q
  have pq : 0 < q := Nat.gcd_pos_of_pos_left _ py
  obtain ⟨oq,ew⟩ := odd_gcd_step (x:=y) (y:=z) (by omega)
  obtain ⟨_,_,_,_,_,_,go⟩ := hR _ _ _ _ h2
  obtain ⟨d,_,ed,h3⟩ := go ne2
  change R c d z w at h3
  change q*d=1+c at ed
  have eq : c*w=d*z := by
    by_contra bad
    obtain ⟨i,j⟩ := even_even R hR h3 ez ew bad
    have := odd_slope_step oq ed
    omega
  have qw : q*w=q^2+y+z := by
    have dvd : q ∣ y+z := Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    dsimp only [w]
    rw [Nat.mul_add,Nat.mul_div_cancel' dvd,sq,Nat.add_assoc (q*q) y z]
  have zw : z=c*q^2+c*y := by
    have p : c*(q*w)=q*d*z := by rw [mul_left_comm,eq,mul_assoc]
    rw [qw,ed] at p
    nlinarith only [p]
  have E : g^2=b*(a+b)+g*c*q^2 := by
    rw [zw] at rel
    nlinarith only [rel]
  obtain ⟨rfl,ge,rfl,qe⟩ := two_only a b g q c pa pb pg pq pc ec ds E
  have de : d=2 := by rw [qe,one_mul] at ed; exact ed
  have ze : z=t+b+2 := by rw [qe] at zw; dsimp only [y] at zw; omega
  rw [one_mul,de] at eq
  rw [de,eq,ze] at h3
  exact ⟨rfl,ge ▸ dt,h3⟩


/-- Apply the obstruction twice more at slope (1,2). The two necessary
multiples of three differ by four. -/
lemma exclude_mixed {a b t : ℕ} (h : R a b (a*t) (b*t)) (mixed : ¬(Odd a ∧ Odd b)) :
    False := by
  obtain ⟨_,_,cp,_⟩ := hR _ _ _ _ h
  have sum : (a+b)%2=1 := by
    by_contra bad
    by_cases ha : a%2=1
    · exact mixed ⟨Nat.odd_iff.mpr ha,Nat.odd_iff.mpr (by omega)⟩
    have div : 2 ∣ a.gcd b := Nat.dvd_gcd (by omega) (by omega)
    rw [cp.gcd_eq_one] at div
    omega
  obtain ⟨_,_,next⟩ := forced R hR h sum
  have again (x : ℕ) (hx : R 1 2 x (2*x)) :
      3 ∣ x ∧ R 1 2 (x+2+2) (2*(x+2+2)) :=
    (forced R hR (a:=1) (b:=2) (t:=x) (by simpa using hx) (by decide)).2
  obtain ⟨dv,after⟩ := again _ next
  have := (again _ after).1
  omega

end

end FiniteRay351871

open FiniteRay351871

theorem OMA.solution : OMA.R_oeis_a351871_R1_H2_R3_H2_R2_H1_R1.H2 := by
  intro A B t d P ha hb cp ht td _dp pp mixed _bound M ret aff
  have hd := lt_of_lt_of_le ht td
  have allReturns := infinite_return ha ht hd ret aff
  obtain ⟨R,start,rules⟩ :=
    OMA.R_oeis_a351871_R1_H2_R3_H2_R2.orbit ha hb cp ht hd (by omega) allReturns
  exact exclude_mixed R rules (a:=A) (b:=B) (t:=t) (by simpa using start 0) mixed

