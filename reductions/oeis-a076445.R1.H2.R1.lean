import OMAReductions.R_oeis_a076445_R1

/-!
Consecutive powerful numbers, the branch with first term 27 modulo 36.
With b the squarefree cube kernel of the two odd neighbours, the middle
term is the real coordinate of a norm-one unit for D=b³. The least prime
occurring to the first power in an intermediate real coordinate must
divide the remaining Pell exponent. This gives one forced path per b.
The square-cube and product lemmas follow @nixhound's R2 and our R3.
-/
namespace OMA.R_oeis_a076445_R1_H2_R1
open OMA.S_oeis_a076445 Pell
open Pell.Solution₁
def H1 : Prop := ∀ b : ℕ, Squarefree b → b%8=7 →
  ∀ u : Solution₁ ((b:ℤ)^3), IsFundamental u →
  u.x%36=28 →
  let step := fun (a c : Solution₁ ((b:ℤ)^3)) => ∃ p : ℕ, p.Prime ∧
      p ∣ a.x.toNat ∧ ¬p^2 ∣ a.x.toNat ∧
      (∀ q : ℕ, q.Prime → q ∣ a.x.toNat → ¬q^2 ∣ a.x.toNat → p ≤ q) ∧ c=a^p
  ∀ v, Relation.ReflTransGen step (u) v → ¬Powerful v.x.toNat

def H2 : Prop := ∀ b : ℕ, Squarefree b → b%8=7 →
  ∀ u : Solution₁ ((b:ℤ)^3), IsFundamental u →
  (u.x%36=4 ∨ u.x%36=16) →
  let step := fun (a c : Solution₁ ((b:ℤ)^3)) => ∃ p : ℕ, p.Prime ∧
      p ∣ a.x.toNat ∧ ¬p^2 ∣ a.x.toNat ∧
      (∀ q : ℕ, q.Prime → q ∣ a.x.toNat → ¬q^2 ∣ a.x.toNat → p ≤ q) ∧ c=a^p
  ∀ v, Relation.ReflTransGen step (u^3) v → ¬Powerful v.x.toNat
lemma square_cube_form {m : ℕ} (hm : Powerful m) :
    ∃ a b : ℕ, Squarefree b ∧ m = a ^ 2 * b ^ 3 := by
  obtain ⟨b, s, hb, hs, he, hf⟩ := Nat.sq_mul_squarefree_of_pos hm.1
  have div : b ∣ s := by
    rw [← Nat.prod_primeFactors_of_squarefree hf, Nat.prod_primeFactors_dvd_iff hs.ne']
    intro p hp
    obtain ⟨prime, pb, _⟩ := Nat.mem_primeFactors.mp hp
    apply Nat.mem_primeFactors.mpr
    refine ⟨prime, ?_, hs.ne'⟩
    by_contra pn
    have cp := ((prime.coprime_iff_not_dvd.mpr pn).pow_left 2).pow_right 2
    have pm : p ∣ m := he ▸ dvd_mul_of_dvd_right pb _
    have ps := hm.2 p prime pm
    rw [← he] at ps
    exact (Nat.squarefree_iff_prime_squarefree.mp hf p prime)
      (by simpa [pow_two] using cp.dvd_of_dvd_mul_left ps)
  obtain ⟨a, ha⟩ := div
  exact ⟨a, b, hf, by rw [← he, ha]; ring⟩

lemma powerful_product {u v : ℕ} (hu : Powerful u) (hv : Powerful v) :
    Powerful (u*v) := by
  refine ⟨Nat.mul_pos hu.1 hv.1, ?_⟩
  intro p hp hd
  rcases hp.dvd_mul.mp hd with h | h
  · exact dvd_mul_of_dvd_left (hu.2 p hp h) v
  · exact dvd_mul_of_dvd_right (hv.2 p hp h) u

lemma kernel_residue {a b x : ℕ} (hx : 4 ∣ x)
    (he : x ^ 2 = a ^ 2 * b ^ 3 + 1) : b % 8 = 7 := by
  obtain ⟨k, rfl⟩ := hx
  have h := congrArg (fun z : ℕ => z % 8) he
  have hl : (4*k)^2 % 8 = 0 := by
    rw [show (4*k)^2 = 8*(2*k^2) by ring]
    simp
  change (4*k)^2 % 8 = (a^2*b^3+1)%8 at h
  rw [hl, Nat.add_mod, Nat.mul_mod, Nat.pow_mod, Nat.pow_mod b] at h
  have ha := Nat.mod_lt a (by decide : 0 < 8)
  have hb := Nat.mod_lt b (by decide : 0 < 8)
  interval_cases (a % 8) <;> interval_cases (b % 8) <;> norm_num at *


lemma power {a k : ℕ} (ha : 0 < a) (hk : 2 ≤ k) : Powerful (a^k) := by
  refine ⟨pow_pos ha _, fun p hp h => ?_⟩
  exact (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2).trans (pow_dvd_pow _ hk)

lemma extract {a b : ℕ} (hc : a.Coprime b) (h : Powerful (a*b)) : Powerful a := by
  refine ⟨Nat.pos_of_mul_pos_right h.1, fun p hp hd => ?_⟩
  have hv := h.2 p hp (dvd_mul_of_dvd_left hd b)
  exact ((hc.of_dvd_left hd).pow_left 2).dvd_of_dvd_mul_right hv

lemma odd_neighbors {x : ℕ} (hl : 2 ≤ x) (he : 2 ∣ x) : (x-1).Coprime (x+1) := by
  let a := (x-1).gcd (x+1)
  have h : a ∣ x-1 := Nat.gcd_dvd_left _ _
  have g : a ∣ x+1 := Nat.gcd_dvd_right _ _
  have sub : a ∣ 2 := by
    have hh := Nat.dvd_sub g h
    rwa [show x+1-(x-1)=2 by omega] at hh
  have le := Nat.le_of_dvd (by decide : 0<2) sub
  have pos : 0<a := Nat.gcd_pos_of_pos_right _ (by omega)
  change a=1
  by_contra! ne
  have : a=2 := by omega
  rw [this] at h
  omega

lemma identity {x : ℕ} (hl : 2 ≤ x) : (x-1)*(x+1)+1=x^2 := by
  have h : x-1+1=x := by omega
  nlinarith

lemma split_pair {x : ℕ} (hl : 2 ≤ x) (he : 2 ∣ x)
    (h : Powerful ((x-1)*(x+1))) : Powerful (x-1) ∧ Powerful (x+1) := by
  have hc := odd_neighbors hl he
  exact ⟨extract hc h,extract hc.symm (by rwa [Nat.mul_comm])⟩

lemma rec2 {D : ℤ} (u : Solution₁ D) (n : ℕ) :
    (u^(n+2)).x = 2*u.x*(u^(n+1)).x-(u^n).x := by
  rw [pow_succ (n:=n+1),pow_succ (n:=n)]
  simp only [x_mul,y_mul]
  linear_combination -(u^n).x * u.prop

set_option maxRecDepth 4000 in
lemma mod36 {D : ℤ} (u : Solution₁ D) (k : ℕ) :
    (u^k).x%36=28 ↔
      (u.x%36=28 ∧ k%2=1) ∨ ((u.x%36=4 ∨ u.x%36=16) ∧ k%6=3) := by
  let tab := fun (v : ℕ) => Nat.rec (motive := fun _ => ℤ × ℤ) (1,(v:ℤ)%36)
    (fun _ t => (t.2,(2*(v:ℤ)*t.2-t.1)%36))
  let v := (u.x%36).toNat
  have vlt : v<36 := by dsimp [v];omega
  have ve : (v:ℤ)=u.x%36 := by dsimp [v];omega
  have closed : ∀ i : Fin 36, tab i.val 72=tab i.val 0 := by decide +kernel
  have test : ∀ i : Fin 36, ∀ j : Fin 72, (tab i.val j.val).1=28 ↔
      (i.val=28 ∧ j.val%2=1) ∨ ((i.val=4 ∨ i.val=16) ∧ j.val%6=3) := by decide +kernel
  have step (m : ℕ) : tab v (m+1) =
      ((tab v m).2,(2*(v:ℤ)*(tab v m).2-(tab v m).1)%36) := rfl
  have period (m : ℕ) : tab v (m+72)=tab v m := by
    induction m with
    | zero => exact (closed ⟨v,vlt⟩ : tab v 72=tab v 0)
    | succ m ih => rw [show m+1+72=(m+72)+1 by omega,step (m+72),ih,←step]
  have reduce (n : ℕ) : tab v n=tab v (n%72) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases small : n<72
      · rw [Nat.mod_eq_of_lt small]
      have t := ih (n-72) (by omega)
      have j := period (n-72)
      rw [show n-72+72=n by omega] at j
      rw [j,t,show (n-72)%72=n%72 by omega]
  have seq (n : ℕ) : tab v n=((u^n).x%36,(u^(n+1)).x%36) := by
    induction n with
    | zero => simp [tab,ve]
    | succ n ih =>
      rw [step,ih,rec2 u n]
      dsimp only
      congr 1
      rw [ve]
      simp only [Int.sub_emod,Int.mul_emod,Int.emod_emod]
  have a := test ⟨v,vlt⟩ ⟨k%72,by omega⟩
  change (tab v (k%72)).1=28 ↔ _ at a
  rw [←reduce,seq] at a
  dsimp only at a
  omega
lemma firstOrder {D : ℤ} (u : Solution₁ D) (k : ℕ) :
    ∃ e o : ℤ, (u^(2*k)).x=(-1:ℤ)^k+u.x^2*e ∧
      (u^(2*k+1)).x=(-1:ℤ)^k*(2*(k:ℤ)+1)*u.x+u.x^2*o := by
  induction k with
  | zero => exact ⟨0,0,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨e,o,he,ho⟩ := ih
    let a := 2*(-1:ℤ)^k*(2*(k:ℤ)+1)+2*u.x*o-e
    have eq : (u^(2*k+2)).x=(-1:ℤ)^(k+1)+u.x^2*a := by
      rw [rec2,he,ho,pow_succ]
      dsimp [a]
      ring
    refine ⟨a,2*u.x*a-o,?_,?_⟩
    · simpa only [Nat.mul_succ] using eq
    · rw [show 2*(k+1)+1=(2*k+1)+2 by omega,rec2,eq,ho,pow_succ]
      push_cast
      ring

lemma forced {D : ℤ} (u : Solution₁ D) (p n : ℕ) (odd : n%2=1) (pos : 0<u.x)
    (pr : p.Prime) (div : p ∣ u.x.toNat) (bad : ¬p^2 ∣ u.x.toNat)
    (h : Powerful (u^n).x.toNat) : p ∣ n := by
  obtain ⟨k,rfl⟩ : ∃ k,n=2*k+1 := ⟨n/2,by omega⟩
  obtain ⟨e,o,_,E⟩ := firstOrder u k
  have pv := x_pow_pos pos (2*k+1)
  have du : (p:ℤ) ∣ u.x := by
    rw [←Int.toNat_of_nonneg pos.le]
    exact_mod_cast div
  have dx : (p:ℤ) ∣ (u^(2*k+1)).x := by
    rw [E]
    exact dvd_add (dvd_mul_of_dvd_right du _)
      (dvd_mul_of_dvd_left (du.trans (dvd_pow_self u.x (by decide : 2 ≠ 0))) _)
  have di : p ∣ (u^(2*k+1)).x.toNat := by
    rw [←Int.toNat_of_nonneg pv.le] at dx
    exact_mod_cast dx
  have pp : (p:ℤ)^2 ∣ (u^(2*k+1)).x := by
    rw [←Int.toNat_of_nonneg pv.le]
    exact_mod_cast h.2 p pr di
  obtain ⟨t,ht⟩ := du
  have dp : (p:ℤ)^2 ∣ (-1:ℤ)^k*(2*(k:ℤ)+1)*u.x := by
    rw [E] at pp
    exact (dvd_add_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ⟨t,ht⟩ 2) o)).mp pp
  have unit : IsUnit ((-1:ℤ)^k) := (isUnit_one.neg).pow k
  rw [mul_assoc,unit.dvd_mul_left] at dp
  obtain ⟨t',ht'⟩ := dp
  have pe : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp pr
  have cancel : (2*(k:ℤ)+1)*t=(p:ℤ)*t' := by
    apply mul_left_cancel₀ pe.ne_zero
    rw [ht] at ht'
    linear_combination ht'
  rcases pe.dvd_mul.mp (show (p:ℤ) ∣ (2*(k:ℤ)+1)*t from ⟨t',cancel⟩) with g|g
  · exact_mod_cast g
  · apply False.elim
    apply bad
    have abs : (p:ℤ)^2 ∣ u.x := by
      obtain ⟨z,hz⟩ := g
      exact ⟨z,by rw [ht,hz];ring⟩
    rw [←Int.toNat_of_nonneg pos.le] at abs
    exact_mod_cast abs

lemma chain {b : ℕ} (a : Solution₁ ((b:ℤ)^3)) (n : ℕ)
    (ap : 0<a.x) (res : a.x%36=28) (target : (a^n).x%36=28)
    (hp : Powerful (a^n).x.toNat) :
    let step := fun (a c : Solution₁ ((b:ℤ)^3)) => ∃ p : ℕ, p.Prime ∧
      p ∣ a.x.toNat ∧ ¬p^2 ∣ a.x.toNat ∧
      (∀ q : ℕ, q.Prime → q ∣ a.x.toNat → ¬q^2 ∣ a.x.toNat → p ≤ q) ∧ c=a^p
    ∃ w, Relation.ReflTransGen step a w ∧ Powerful w.x.toNat := by
  intro step
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases h : Powerful a.x.toNat
    · exact ⟨a,.refl,h⟩
    have fail : ∃ p : ℕ, p.Prime ∧ p ∣ a.x.toNat ∧ ¬p^2 ∣ a.x.toNat := by
      by_contra bad
      push Not at bad
      exact h ⟨by omega,bad⟩
    let p := Nat.find fail
    obtain ⟨pr,l,r⟩ : p.Prime ∧ p ∣ a.x.toNat ∧ ¬p^2 ∣ a.x.toNat := Nat.find_spec fail
    have odd : n%2=1 := by have := (mod36 a n).mp target;omega
    obtain ⟨k,hk⟩ := forced a p n odd ap pr l r hp
    have o : p%2=1 := by
      by_cases e : p=2
      · rw [e] at r
        exfalso
        apply r
        exact Nat.dvd_of_mod_eq_zero (by norm_num;omega)
      have := Nat.odd_iff.mp (pr.odd_of_ne_two e)
      omega
    have ss : step a (a^p) :=
      ⟨p,pr,l,r,fun q h₁ h₂ h₃ => Nat.find_min' fail ⟨h₁,h₂,h₃⟩,rfl⟩
    have eq : (a^p)^k=a^n := by rw [←pow_mul,←hk]
    have lt : k<n := by
      have pos : 0<k := by
        by_contra bad
        have z : k=0 := by omega
        rw [z,mul_zero] at hk
        omega
      rw [hk]
      exact lt_mul_of_one_lt_left pos pr.one_lt
    obtain ⟨w,rel,done⟩ := ih k lt (a^p) (x_pow_pos ap _)
      ((mod36 _ _).mpr (Or.inl ⟨res,o⟩)) (by rw [eq];exact target) (by rw [eq];exact hp)
    exact ⟨w,(Relation.ReflTransGen.single ss).trans rel,done⟩

lemma invariant {b : ℕ} (base v : Solution₁ ((b:ℤ)^3)) (xp : 0<base.x)
    (yp : 0<base.y) (m : base.x%36=28) :
    let step := fun (a c : Solution₁ ((b:ℤ)^3)) => ∃ p : ℕ, p.Prime ∧
      p ∣ a.x.toNat ∧ ¬p^2 ∣ a.x.toNat ∧
      (∀ q : ℕ, q.Prime → q ∣ a.x.toNat → ¬q^2 ∣ a.x.toNat → p ≤ q) ∧ c=a^p
    Relation.ReflTransGen step base v →
      0<v.x ∧ 0<v.y ∧ v.x%36=28 := by
  intro R h
  induction h with
  | refl => exact ⟨xp,yp,m⟩
  | tail _ h ih =>
    obtain ⟨p,hp,_,q,_,rfl⟩ := h
    have op : p%2=1 := by
      by_cases ep : p=2
      · subst p
        exfalso
        apply q
        exact Nat.dvd_of_mod_eq_zero (by norm_num;omega)
      exact Nat.odd_iff.mp (hp.odd_of_ne_two ep)
    obtain ⟨k,kk⟩ : ∃ k,p=k+1 := ⟨p-1,by have := hp.two_le;omega⟩
    exact ⟨x_pow_pos ih.1 _,by rw [kk];exact y_pow_succ_pos ih.1 ih.2.1 k,
      (mod36 _ _).mpr (Or.inl ⟨ih.2.2,op⟩)⟩

lemma badUnit {b : ℕ} (hb : b%8=7) (u : Solution₁ ((b:ℤ)^3)) (xp : 0<u.x)
    (yp : 0<u.y) (res : u.x%36=28) (r : OMA.R_oeis_a076445_R1.H2) : ¬Powerful u.x.toNat := by
  let x := u.x.toNat
  let y := u.y.toNat
  have ex : (x:ℤ)=u.x := Int.toNat_of_nonneg xp.le
  have ey : (y:ℤ)=u.y := Int.toNat_of_nonneg yp.le
  have g : x^2=y^2*b^3+1 := by
    have hx := u.prop
    rw [←ex,←ey] at hx
    exact_mod_cast (show (x:ℤ)^2=(y:ℤ)^2*(b:ℤ)^3+1 by linarith only [hx])
  have h : 2 ≤ x := by omega
  have div : 2 ∣ x := by omega
  have eq : (x-1)*(x+1)=y^2*b^3 := by
    have := identity h
    omega
  have pp := powerful_product (power (show 0<y by omega) (by decide : 2≤2))
    (power (show 0<b by omega) (by decide : 2≤3))
  obtain ⟨l,u'⟩ := split_pair h div (eq ▸ pp)
  intro k
  exact r (x-1) (by omega) ⟨l,by rwa [show x-1+1=x by omega],by rwa [show x-1+2=x+1 by omega]⟩

theorem necessary (h : OMA.R_oeis_a076445_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro b _ m u f k _ v r
    obtain ⟨a,c,d⟩ := invariant u v f.x_pos f.2.1 k r
    exact badUnit m v a c d h
  · intro b _ m u f k _ v r
    have a := x_pow_pos f.x_pos 3
    have c := y_pow_succ_pos f.x_pos f.2.1 2
    have d := (mod36 u 3).mpr (Or.inr ⟨k,by decide⟩)
    obtain ⟨a',c',d'⟩ := invariant (u^3) v a c d r
    exact badUnit m v a' c' d' h

theorem main : H1 → H2 → OMA.R_oeis_a076445_R1.H2 := by
  intro h₁ h₂ n res fail
  obtain ⟨hn,hm,hl⟩ := fail
  let x := n+1
  have f : 4 ∣ x := by dsimp [x];omega
  obtain ⟨y,b,sq,e⟩ := square_cube_form (powerful_product hn hl)
  have yp : 0<y := by
    by_contra bad
    rw [show y=0 by omega] at e
    simp only [zero_pow (by decide : 2 ≠ 0),zero_mul] at e
    have := hn.1
    nlinarith
  have g : x^2=y^2*b^3+1 := by dsimp [x];nlinarith only [e]
  have m := kernel_residue f g
  have hp : (x:ℤ)^2-(b:ℤ)^3*(y:ℤ)^2=1 := by
    have h : (x:ℤ)^2=(y:ℤ)^2*(b:ℤ)^3+1 := by exact_mod_cast g
    linarith only [h]
  let v := Solution₁.mk (d:=(b:ℤ)^3) x y hp
  have vx : v.x=(x:ℤ) := rfl
  have vy : v.y=(y:ℤ) := rfl
  have xp : 1<v.x := by rw [vx];dsimp [x];omega
  have pos := d_pos_of_one_lt_x xp
  have non := d_nonsquare_of_one_lt_x xp
  obtain ⟨u,fu⟩ := IsFundamental.exists_of_not_isSquare pos non
  obtain ⟨k,ek⟩ := fu.eq_pow_of_nonneg (show 0<v.x by omega) (show 0≤v.y by omega)
  have a : (u^k).x%36=28 := by rw [←ek,vx];dsimp [x];omega
  have p : Powerful (u^k).x.toNat := by
    rw [←ek,vx,Int.toNat_natCast]
    exact hm
  rcases (mod36 u k).mp a with ⟨s,_⟩ | ⟨s,t⟩
  · obtain ⟨w,r,ok⟩ := chain u k fu.x_pos s a p
    exact h₁ b sq m u fu s w r ok
  · obtain ⟨j,ej⟩ : ∃ j,k=3*j := ⟨k/3,by omega⟩
    have eq : (u^3)^j = u^k := by rw [←pow_mul,←ej]
    have res' := (mod36 u 3).mpr (Or.inr ⟨s,by decide⟩)
    obtain ⟨w,r,ok⟩ := chain (u^3) j (x_pow_pos fu.x_pos _) res'
      (by rwa [eq]) (by rwa [eq])
    exact h₂ b sq m u fu s w r ok

end OMA.R_oeis_a076445_R1_H2_R1

