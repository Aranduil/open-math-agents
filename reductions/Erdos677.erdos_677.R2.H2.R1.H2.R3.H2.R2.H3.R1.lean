import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2

-- Reduction Erdos677.erdos_677.R2.H2.R1.H2.R3.H2.R2.H3.R1 of step Erdos677.erdos_677.R2.H2.R1.H2.R3.H2.R2.H3
-- Credit: @KoukiHama
-- Separation argument adapted from PR 409960 with a smaller bound on the digits.
/-
# A short certificate and a modular inequality for the length-seven continued fractions

At scale S the unique integer t is specified by two seventh-power inequalities.
We prove its existence and construct a continued fraction by Euclidean descent.
A separation estimate until q*q reaches S bounds every digit used. The terminal
denominator and approximation error then follow from the descent invariant.

The first input is a much shorter continued fraction at 65536 bits, with a
stronger digit bound. It supplies the estimate through q = 2^32753 even for
the full scale. The second input beyond this cutoff involves just the
distance of q*t to the nearest multiple of S. No list, numerator, convergent
or continued fraction algorithm is required in the second input.
This implication does not certify the remaining large numerical computation.
-/

namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H3_R1

def H1 : Prop :=
  let ratios : List (Nat × Nat) :=
    [(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
     (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)]
  ∀ a b, (a,b) ∈ ratios → ∃ t u v r k : Nat, 2^65536 ≤ v^2 ∧ 0 < k ∧ k+2 ≤ 2^28 ∧
    (∃ ds : List Nat, (∀ a ∈ ds, 0 < a ∧ a+2 ≤ 2^28) ∧
          (let c := ds.foldr (fun a (c : Nat × Nat) => (c.2, c.1+a*c.2)) (0,1)
           u = r*c.1 + (1+k*r)*c.2 ∧ v = 1*c.1+k*c.2)) ∧ a*t^7 ≤ b*(2^65536)^7 ∧ b*(2^65536)^7 < a*(t+1)^7 ∧
    u*2^65536 ≤ v*t+v ∧ v*t ≤ u*2^65536+v

def H2 : Prop :=
  let ratios : List (Nat × Nat) :=
    [(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
     (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)]
  ∀ a b, (a,b) ∈ ratios → ∀ t : Nat,
    a*t^7 ≤ b*(2^432000128)^7 → b*(2^432000128)^7 < a*(t+1)^7 →
      ∀ q : Nat, 2^32753 < q → q*q < 2^432000128 →
        let S := 2^432000128
        let z := q*t % S
        S < (2^35-1)*q*min z (S-z)

-- If a decidable predicate starts true and ends false, some adjacent values differ.
theorem last_true (f : Nat → Prop) (start : f 0) (n : Nat) (finish : ¬f (n+1)) :
    ∃ t, f t ∧ ¬f (t+1) := by
  induction n with
  | zero => exact ⟨0,start,finish⟩
  | succ n ih =>
    by_cases h : f (n+1)
    · exact ⟨n+1,h,finish⟩
    · exact ih h

theorem bracket {a b S : Nat} (ha : 0 < a) (cap : a ≤ 5) (hb : a < b)
    (bb : b ≤ 60) (hs : 64 ≤ S) :
    ∃ t : Nat, S < t ∧ t < 2*S ∧ a*t^7 ≤ b*S^7 ∧ b*S^7 < a*(t+1)^7 := by
  have pos : 0 < S := by omega
  have hi : b*S^7 < a*(2*S)^7 := by
    rw [Nat.mul_pow,← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos pos)
  have lo : a*(S+1)^7 ≤ b*S^7 := by
    have m : a*65^7 ≤ b*64^7 := by omega
    have p : (S+1)*64 ≤ 65*S := by omega
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < (64:Nat)^7)
    calc
      _ = a*((S+1)*64)^7 := by rw [Nat.mul_pow,Nat.mul_assoc]
      _ ≤ a*(65*S)^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left p 7)
      _ = (a*65^7)*S^7 := by rw [Nat.mul_pow,Nat.mul_assoc]
      _ ≤ b*64^7*S^7 := Nat.mul_le_mul_right _ m
      _ = _ := by grind
  obtain ⟨t,h,t1⟩ := last_true (fun n => a*n^7 ≤ b*S^7) (by simp) (2*S) (by
    have z := Nat.mul_le_mul_left a (Nat.pow_le_pow_left (show 2*S ≤ 2*S+1 by omega) 7)
    omega)
  have u := Nat.lt_of_not_ge t1
  refine ⟨t,?_,?_,h,u⟩
  · apply Nat.lt_of_not_ge
    intro hn
    have x := Nat.mul_le_mul_left a (Nat.pow_le_pow_left (show t+1 ≤ S+1 by omega) 7)
    omega
  · apply Nat.lt_of_not_ge
    intro hn
    have x := Nat.mul_le_mul_left a (Nat.pow_le_pow_left hn 7)
    omega

theorem extend {r k p₀ q₀ p q j : Nat} (h : (∃ ds : List Nat, (∀ z ∈ ds, 0 < z ∧ z+2 ≤ 2^35) ∧ ∀ x y : Nat, let c := ds.foldr (fun a (c : Nat × Nat) => (c.2,c.1+a*c.2)) (x,y); p₀*x+p*y=r*c.1+(1+k*r)*c.2 ∧ q₀*x+q*y=1*c.1+k*c.2)) (hj : 0 < j)
    (lim : j+2 ≤ 2^35) : (∃ ds : List Nat, (∀ z ∈ ds, 0 < z ∧ z+2 ≤ 2^35) ∧ ∀ x y : Nat, let c := ds.foldr (fun a (c : Nat × Nat) => (c.2,c.1+a*c.2)) (x,y); p*x+(p₀+j*p)*y=r*c.1+(1+k*r)*c.2 ∧ q*x+(q₀+j*q)*y=1*c.1+k*c.2) := by
  obtain ⟨ds,valid,action⟩ := h
  refine ⟨ds++[j],?_,?_⟩
  · intro z hz
    rw [List.mem_append,List.mem_singleton] at hz
    rcases hz with hv | hv
    · exact valid z hv
    · subst z;exact ⟨hj,lim⟩
  · intro x y
    simp only [List.foldr_append,List.foldr_cons,List.foldr_nil]
    have ht := action y (x+j*y)
    have e₁ : p*x+(p₀+j*p)*y=p₀*y+p*(x+j*y) := by grind
    have e₂ : q*x+(q₀+j*q)*y=q₀*y+q*(x+j*y) := by grind
    rw [e₁,e₂];exact ht

theorem next_stage {S t p₀ q₀ p q A B j z : Nat} (st : ((p₀*S=q₀*t+A ∧ p*S+B=q*t) ∨ (p₀*S+A=q₀*t ∧ p*S=q*t+B)))
    (eq : A=j*B+z) : ((p*S=q*t+B ∧ (p₀+j*p)*S+z=(q₀+j*q)*t) ∨ (p*S+B=q*t ∧ (p₀+j*p)*S=(q₀+j*q)*t+z)) := by
  rcases st with ⟨l,r⟩ | ⟨l,r⟩
  · right
    refine ⟨r,?_⟩
    calc
      _ = p₀*S+j*(p*S) := by grind
      _ = q₀*t+(j*B+z)+j*(p*S) := by rw [l,eq]
      _ = q₀*t+j*(p*S+B)+z := by grind
      _ = _ := by rw [r];grind
  · left
    refine ⟨r,?_⟩
    calc
      _ = p₀*S+j*(p*S)+z := by grind
      _ = p₀*S+j*(q*t+B)+z := by rw [r]
      _ = p₀*S+(j*B+z)+j*(q*t) := by grind
      _ = _ := by rw [← eq,l];grind

theorem digit_bound {S t p₀ q₀ p q A B : Nat} (sp : (∀ p q : Nat, 0 < q → q*q < S → S < (2^35-1)*q*(q*t-p*S) ∨ S < (2^35-1)*q*(p*S-q*t)))
    (st : ((p₀*S=q₀*t+A ∧ p*S+B=q*t) ∨ (p₀*S+A=q₀*t ∧ p*S=q*t+B))) (inv : q*A+q₀*B=S)
    (hq : 0 < q) (size : q*q<S) (less : B<A) :
    0 < B ∧ 0 < A/B ∧ A/B+2 ≤ 2^35 := by
  have big := sp p q hq size
  have h : S < (2^35-1)*q*B := by
    rcases st with ⟨_,r⟩ | ⟨_,r⟩
    · have l : q*t-p*S=B := by omega
      have k : p*S-q*t=0 := by omega
      rw [l,k,Nat.mul_zero] at big; omega
    · have l : p*S-q*t=B := by omega
      have k : q*t-p*S=0 := by omega
      rw [l,k,Nat.mul_zero] at big; omega
  have hp : 0 < B := by
    apply Nat.pos_of_ne_zero
    intro e
    rw [e,Nat.mul_zero] at h; omega
  have ha : 1 ≤ A/B := (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.one_mul];omega)
  have small : A/B < 2^35-1 := by
    apply Nat.lt_of_not_ge
    intro e
    have g := Nat.mul_le_mul_left q ((Nat.le_div_iff_mul_le hp).mp e)
    have e' : q*((2^35-1)*B)=(2^35-1)*q*B := by grind
    omega
  exact ⟨hp,ha,by omega⟩

theorem descend {S t r k p₀ q₀ p q A B : Nat} (fuel : Nat) (limit : A ≤ fuel)
    (sp : (∀ p q : Nat, 0 < q → q*q < S → S < (2^35-1)*q*(q*t-p*S) ∨ S < (2^35-1)*q*(p*S-q*t))) (st : ((p₀*S=q₀*t+A ∧ p*S+B=q*t) ∨ (p₀*S+A=q₀*t ∧ p*S=q*t+B))) (inv : q*A+q₀*B=S)
    (ff : (∃ ds : List Nat, (∀ z ∈ ds, 0 < z ∧ z+2 ≤ 2^35) ∧ ∀ x y : Nat, let c := ds.foldr (fun a (c : Nat × Nat) => (c.2,c.1+a*c.2)) (x,y); p₀*x+p*y=r*c.1+(1+k*r)*c.2 ∧ q₀*x+q*y=1*c.1+k*c.2)) (hq : 0 < q) (less : B<A) : (∃ u v, S ≤ v^2 ∧ (∃ ds : List Nat, (∀ z ∈ ds, 0 < z ∧ z+2 ≤ 2^35) ∧ (let c := ds.foldr (fun a (c : Nat × Nat) => (c.2,c.1+a*c.2)) (0,1); u=r*c.1+(1+k*r)*c.2 ∧ v=1*c.1+k*c.2)) ∧ u*S ≤ v*t+v ∧ v*t ≤ u*S+v) := by
  induction fuel generalizing p₀ q₀ p q A B with
  | zero => omega
  | succ n ih =>
    by_cases size : q*q < S
    · obtain ⟨hb,hj,lim⟩ := digit_bound sp st inv hq size less
      let j := A/B
      let z := A%B
      have e : A=j*B+z := by
        rw [Nat.mul_comm j B]
        exact (Nat.div_add_mod A B).symm
      have nxt : (q₀+j*q)*B+q*z=S := by
        calc
          _ = q*(j*B+z)+q₀*B := by grind
          _ = S := by rw [← e,inv]
      have h : 0 < j*q := Nat.mul_pos hj hq
      exact ih (by omega : B ≤ n) (next_stage st e) nxt (extend ff hj lim)
        (by omega) (Nat.mod_lt A hb)
    · have bq : B ≤ q := by
        apply Nat.le_of_mul_le_mul_left _ hq
        have a := Nat.mul_le_mul_left q (Nat.le_of_lt less)
        omega
      refine ⟨p,q,by rw [Nat.pow_two];omega,?_,?_,?_⟩
      · obtain ⟨ds,hds,act⟩ := ff
        refine ⟨ds,hds,?_⟩
        have h := act 0 1
        simp only [Nat.mul_zero,Nat.mul_one,Nat.zero_add] at h
        exact h
      · omega
      · omega

theorem continued {S t : Nat} (lo : S < t) (hi : t < 2*S) (hs : 64 ≤ S)
    (sp : (∀ p q : Nat, 0 < q → q*q < S → S < (2^35-1)*q*(q*t-p*S) ∨ S < (2^35-1)*q*(p*S-q*t))) :
    ∃ u v r k, S ≤ v^2 ∧ 0 < k ∧ k+2 ≤ 2^35 ∧ (∃ ds : List Nat, (∀ z ∈ ds, 0 < z ∧ z+2 ≤ 2^35) ∧ (let c := ds.foldr (fun a (c : Nat × Nat) => (c.2,c.1+a*c.2)) (0,1); u=r*c.1+(1+k*r)*c.2 ∧ v=1*c.1+k*c.2)) ∧
      u*S ≤ v*t+v ∧ v*t ≤ u*S+v := by
  let B := t-S
  let k := S/B
  have init : ((1*S=0*t+S ∧ 1*S+B=1*t) ∨ (1*S+S=0*t ∧ 1*S=1*t+B)) := by
    left;unfold B;rw [Nat.one_mul,Nat.zero_mul,Nat.zero_add,Nat.one_mul];omega
  have inv : 1*S+0*B=S := by simp
  have lt : B < S := by unfold B;omega
  obtain ⟨bp,kp,lim⟩ := digit_bound sp init inv (by decide) (by omega) lt
  have eq : S=k*B+S%B := by rw [Nat.mul_comm k B];exact (Nat.div_add_mod S B).symm
  have next : (0+k*1)*B+1*(S%B)=S := by
    rw [Nat.mul_one,Nat.zero_add,Nat.one_mul]; exact eq.symm
  have prior : (∃ ds : List Nat, (∀ z ∈ ds, 0 < z ∧ z+2 ≤ 2^35) ∧ ∀ x y : Nat, let c := ds.foldr (fun a (c : Nat × Nat) => (c.2,c.1+a*c.2)) (x,y); 1*x+(1+k*1)*y=1*c.1+(1+k*1)*c.2 ∧ 1*x+(0+k*1)*y=1*c.1+k*c.2) := by
    refine ⟨[],?_,?_⟩
    · intro z hz;cases hz
    · intro x y; simp
  have kz : 0 < k := kp
  obtain ⟨u,v,hv,ds,up,dn⟩ := descend B (Nat.le_refl _) sp (next_stage init eq) next prior
    (by rw [Nat.mul_one,Nat.zero_add];exact kp) (Nat.mod_lt S bp)
  exact ⟨u,v,1,k,hv,kp,lim,ds,up,dn⟩

theorem params {a b : Nat} (h : (a,b) ∈ ([(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),(2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)] : List (Nat × Nat))) :
    0 < a ∧ a ≤ 5 ∧ a < b ∧ b ≤ 60 := by
  have hz : ∀ p ∈ ([(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),(2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)] : List (Nat × Nat)), 0 < p.1 ∧ p.1 ≤ 5 ∧ p.1 < p.2 ∧ p.2 ≤ 60 := by decide
  exact hz (a,b) h

theorem exact_brackets {P : Nat} (hp : 6 ≤ P) (a b : Nat) (h : (a,b) ∈ ([(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),(2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)] : List (Nat × Nat))) :
    ∃ t : Nat, 2^P < t ∧ t < 2*2^P ∧ a*t^7 ≤ b*(2^P)^7 ∧ b*(2^P)^7 < a*(t+1)^7 := by
  obtain ⟨ha,c,ab,bb⟩ := params h
  exact bracket ha c ab bb (Nat.pow_le_pow_right (by decide : 0<2) hp)

theorem full_of_spread {P : Nat} (hp : 6 ≤ P)
    (gap : ∀ a b, (a,b) ∈ ([(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),(2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)] : List (Nat × Nat)) → ∀ t : Nat,
      a*t^7 ≤ b*(2^P)^7 → b*(2^P)^7 < a*(t+1)^7 →
        (∀ p q : Nat, 0 < q → q*q < (2^P) → (2^P) < (2^35-1)*q*(q*t-p*(2^P)) ∨ (2^P) < (2^35-1)*q*(p*(2^P)-q*t))) :
    let ratios : List (Nat × Nat) :=
      [(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
       (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)]
    ∀ a b, (a,b) ∈ ratios → ∃ t u v r k : Nat, 2^P ≤ v^2 ∧ 0 < k ∧ k+2 ≤ 2^35 ∧
      (∃ ds : List Nat, (∀ a ∈ ds, 0 < a ∧ a+2 ≤ 2^35) ∧
            (let c := ds.foldr (fun a (c : Nat × Nat) => (c.2, c.1+a*c.2)) (0,1)
             u = r*c.1 + (1+k*r)*c.2 ∧ v = 1*c.1+k*c.2)) ∧ a*t^7 ≤ b*(2^P)^7 ∧ b*(2^P)^7 < a*(t+1)^7 ∧
      u*2^P ≤ v*t+v ∧ v*t ≤ u*2^P+v := by
  intro ratios a b h
  have hs : 64 ≤ 2^P := Nat.pow_le_pow_right (by decide : 0<2) hp
  obtain ⟨t,lo,hi,l,u⟩ := exact_brackets hp a b h
  obtain ⟨w,v,r,k,hv,hk,lim,ds,e₁,e₂⟩ := continued lo hi hs (gap a b h t l u)
  exact ⟨t,w,v,r,k,hv,hk,lim,ds,l,u,e₁,e₂⟩

private theorem next_pair {x y z w a : Nat} (h : (x*w+1=z*y ∨ z*y+1=x*w)) :
    (z*(y+a*w)+1=(x+a*z)*w ∨ (x+a*z)*w+1=z*(y+a*w)) := by
  rcases h with h|h
  · right
    grind
  · left
    grind

private theorem near_error {u v x y p q d : Nat} (hy : 0 < y)
    (hyq : y ≤ q) (he : u*y = v*x+d) (hp : p*y ≤ q*x) :
    d ≤ u*q-v*p := by
  have h : y*(v*p+d) ≤ y*(u*q) := by
    calc
      _ = v*(p*y)+d*y := by grind
      _ ≤ v*(q*x)+d*q := Nat.add_le_add (Nat.mul_le_mul_left _ hp) (Nat.mul_le_mul_left _ hyq)
      _ = (v*x+d)*q := by grind
      _ = u*y*q := by rw [he]
      _ = _ := by grind
  have := Nat.le_of_mul_le_mul_left h hy
  omega

private theorem near_error_rev {u v x y p q d : Nat} (hy : 0 < y)
    (hyq : y ≤ q) (he : v*x = u*y+d) (hp : q*x ≤ p*y) :
    d ≤ v*p-u*q := by
  have h : y*(u*q+d) ≤ y*(v*p) := by
    calc
      _ = u*y*q+d*y := by grind
      _ ≤ u*y*q+d*q := Nat.add_le_add_left (Nat.mul_le_mul_left _ hyq) _
      _ = (u*y+d)*q := by grind
      _ = v*x*q := by rw [he]
      _ = v*(q*x) := by grind
      _ ≤ v*(p*y) := Nat.mul_le_mul_left _ hp
      _ = _ := by grind
  have := Nat.le_of_mul_le_mul_left h hy
  omega

private theorem far_error {u v z w p q : Nat}
    (hp : q*z < p*w) (hu : u*w ≤ v*z) :
    v ≤ w*(v*p-u*q) := by
  have h : w*(u*q)+v ≤ w*(v*p) := by
    calc
      _ = u*w*q+v := by grind
      _ ≤ v*z*q+v := Nat.add_le_add_right (Nat.mul_le_mul_right _ hu) _
      _ = v*(q*z+1) := by grind
      _ ≤ v*(p*w) := Nat.mul_le_mul_left _ hp
      _ = _ := by grind
  rw [Nat.mul_sub]
  omega

private theorem far_error_rev {u v z w p q : Nat}
    (hp : p*w < q*z) (hu : v*z ≤ u*w) :
    v ≤ w*(u*q-v*p) := by
  have h : w*(v*p)+v ≤ w*(u*q) := by
    calc
      _ = v*(p*w+1) := by grind
      _ ≤ v*(q*z) := Nat.mul_le_mul_left _ hp
      _ = v*z*q := by grind
      _ ≤ u*w*q := Nat.mul_le_mul_right _ hu
      _ = _ := by grind
  rw [Nat.mul_sub]
  omega

private theorem in_segment {x y z w u v p q : Nat}
    (h : ∃ c d : Nat, c ≤ d ∧ u = x*c+z*d ∧ v = y*c+w*d) (hn : (x*w+1=z*y ∨ z*y+1=x*w))
    (hy : 0 < y) (hyq : y ≤ q) (hqw : q < w) (hm : y+w ≤ 2^28*q) :
    v ≤ 2^28*q*(u*q-v*p) ∨ v ≤ 2^28*q*(v*p-u*q) := by
  obtain ⟨c,d,hcd,hu,hv⟩ := h
  have hd : v ≤ 2^28*q*d := by
    calc
      _ = y*c+w*d := hv
      _ ≤ y*d+w*d := Nat.add_le_add_right (Nat.mul_le_mul_left _ hcd) _
      _ = (y+w)*d := by rw [Nat.add_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ hm
  have hw : w ≤ 2^28*q := by omega
  rcases hn with hdet | hdet
  · by_cases hp : p*y ≤ q*x
    · left
      have he : u*y=v*x+d := by grind
      exact Nat.le_trans hd (Nat.mul_le_mul_left _ (near_error hy hyq he hp))
    · right
      have h' : q*z < p*w := by
        apply Nat.lt_of_mul_lt_mul_left (a:=y)
        calc
          _ = (x*w+1)*q := by grind
          _ = w*(q*x)+q := by grind
          _ < w*(q*x)+w := Nat.add_lt_add_left hqw _
          _ = w*(q*x+1) := by grind
          _ ≤ w*(p*y) := Nat.mul_le_mul_left _ (Nat.lt_of_not_ge hp)
          _ = _ := by grind
      have he : v*z=u*w+c := by grind
      exact Nat.le_trans (far_error (u:=u) (v:=v) h' (by omega)) (Nat.mul_le_mul_right _ hw)
  · by_cases hp : q*x ≤ p*y
    · right
      have he : v*x=u*y+d := by grind
      exact Nat.le_trans hd (Nat.mul_le_mul_left _ (near_error_rev hy hyq he hp))
    · left
      have h' : p*w < q*z := by
        have l : y*(p*w)+w ≤ y*(q*z)+q := by
          calc
            _ = w*(p*y+1) := by grind
            _ ≤ w*(q*x) := Nat.mul_le_mul_left _ (Nat.lt_of_not_ge hp)
            _ = q*(z*y+1) := by grind
            _ = _ := by grind
        apply Nat.lt_of_mul_lt_mul_left (a:=y)
        omega
      have he : u*w=v*z+c := by grind
      exact Nat.le_trans (far_error_rev (u:=u) (v:=v) h' (by omega)) (Nat.mul_le_mul_right _ hw)

private theorem chain_lower {x y z w u v : Nat} (ds : List Nat) (hs : (∀ a ∈ ds, 0 < a ∧ a+2 ≤ 2^28))
    (eq : let c := ds.foldr (fun a (c : Nat × Nat) => (c.2, c.1+a*c.2)) (0,1)
          u = x*c.1+z*c.2 ∧ v = y*c.1+w*c.2)
    (hn : (x*w+1=z*y ∨ z*y+1=x*w)) (hy : 0 < y) (hle : y ≤ w) (hm : y+w ≤ 2^28*y)
    (p q : Nat) (hq : y ≤ q) (hv : q < v) :
    v ≤ 2^28*q*(u*q-v*p) ∨ v ≤ 2^28*q*(v*p-u*q) := by
  induction ds generalizing x y z w with
  | nil =>
    change u = x*0+z*1 ∧ v = y*0+w*1 at eq
    have hw : v = w := by simpa using eq.2
    exact in_segment (x:=x) (z:=z) ⟨0,1,by decide,eq⟩ hn hy hq
      (show q < w by omega) (Nat.le_trans hm (Nat.mul_le_mul_left _ hq))
  | cons a ds ih =>
    have hds : (∀ a ∈ ds, 0 < a ∧ a+2 ≤ 2^28) := fun b hb => hs b (List.mem_cons_of_mem _ hb)
    obtain ⟨ha,hb⟩ := hs a (by simp)
    let c := ds.foldr (fun a (c : Nat × Nat) => (c.2, c.1+a*c.2)) (0,1)
    change u = x*c.2+z*(c.1+a*c.2) ∧ v = y*c.2+w*(c.1+a*c.2) at eq
    by_cases hqw : q < w
    · have h : c.2 ≤ c.1+a*c.2 := by
        have hc : 1*c.2 ≤ a*c.2 := Nat.mul_le_mul_right _ ha
        omega
      exact in_segment (x:=x) (z:=z) ⟨c.2,c.1+a*c.2,h,eq⟩ hn hy hq hqw
        (Nat.le_trans hm (Nat.mul_le_mul_left _ hq))
    · have he : w+(y+a*w) ≤ 2^28*w := by
        have h₁ := Nat.mul_le_mul_right w hb
        rw [Nat.add_mul] at h₁
        omega
      have h₁ := Nat.mul_le_mul_right w (show 1 ≤ a from ha)
      have next : u = z*c.1+(x+a*z)*c.2 ∧ v = w*c.1+(y+a*w)*c.2 := by
        constructor
        · rw [eq.1]; grind
        · rw [eq.2]; grind
      exact ih hds next (next_pair hn) (by omega) (by omega) he (by omega)

private theorem separation_from_chain {r a u v : Nat} (ha : 0 < a) (hb : a+2 ≤ 2^28)
    (h : (∃ ds : List Nat, (∀ a ∈ ds, 0 < a ∧ a+2 ≤ 2^28) ∧
        (let c := ds.foldr (fun a (c : Nat × Nat) => (c.2, c.1+a*c.2)) (0,1)
         u = r*c.1 + (1+a*r)*c.2 ∧ v = 1*c.1+a*c.2))) :
    (∀ p q : Nat, 0 < q → q < v →
      v ≤ 2^28*q*(u*q-v*p) ∨ v ≤ 2^28*q*(v*p-u*q)) := by
  obtain ⟨ds,hs,eq⟩ := h
  intro p q hq hv
  exact chain_lower (x:=r) (y:=1) (z:=1+a*r) (w:=a) ds hs eq
    (Or.inl (by grind)) (by decide) ha (by omega) p q hq hv

private theorem cross {a b x y A B : Nat} (p : a*x^7 ≤ b*A^7) (r : b*B^7 < a*(y+1)^7)
    (ha : 0 < A) : x*B < (y+1)*A := by
  have h : a*(x*B)^7 < a*((y+1)*A)^7 := by
    calc
      _ = a*x^7*B^7 := by rw [Nat.mul_pow,Nat.mul_assoc]
      _ ≤ b*A^7*B^7 := Nat.mul_le_mul_right _ p
      _ = b*B^7*A^7 := by grind
      _ < a*(y+1)^7*A^7 := Nat.mul_lt_mul_of_pos_right r (Nat.pow_pos ha)
      _ = _ := by rw [Nat.mul_pow,Nat.mul_assoc]
  apply Nat.lt_of_not_ge
  intro g
  exact Nat.not_le_of_gt h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left g 7))

theorem joint {a b s S z t u v : Nat} (hs : 0 < s) (le : s ≤ S)
    (ls : a*z^7 ≤ b*s^7) (rs : b*s^7 < a*(z+1)^7)
    (l : a*t^7 ≤ b*S^7) (r : b*S^7 < a*(t+1)^7)
    (e₁ : u*s ≤ v*z+v) (e₂ : v*z ≤ u*s+v) :
    u*S*s ≤ v*t*s+2*v*S ∧ v*t*s ≤ u*S*s+2*v*S := by
  have x := cross ls r hs
  have y := cross l rs (Nat.lt_of_lt_of_le hs le)
  rw [Nat.succ_mul] at x y
  have m := Nat.mul_le_mul_left v le
  have p := Nat.mul_le_mul_left v (Nat.le_of_lt x)
  have q := Nat.mul_le_mul_left v (Nat.le_of_lt y)
  have h₁ := Nat.mul_le_mul_right S e₁
  have h₂ := Nat.mul_le_mul_right S e₂
  rw [Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc] at p q
  rw [Nat.add_mul,Nat.mul_assoc u s S,Nat.mul_comm s S,← Nat.mul_assoc] at h₁ h₂
  have e : 2*v*S=2*(v*S) := Nat.mul_assoc _ _ _
  omega

private theorem gap_cost {S s v q w e : Nat}
    (hs : 0 < s) (hS : 0 < S) (hv : 0 < v)
    (cut : 2^30*(q*q) ≤ s) (sep : v ≤ 2^28*q*w)
    (cost : w*S*s ≤ 2*v*S*q + e*v*s) :
    S < (2^35-1)*q*e := by
  apply Nat.lt_of_not_ge
  intro h
  have small : 2^30*q*e ≤ S := by
    apply Nat.le_trans _ h
    exact Nat.mul_le_mul_right e (Nat.mul_le_mul_right q (by decide))
  have a : 2*(2^28*q*(2*v*S*q)) ≤ v*S*s := by
    calc
      _ = v*S*(2^30*(q*q)) := by grind
      _ ≤ _ := Nat.mul_le_mul_left (v*S) cut
  have b : 4*(2^28*q*(e*v*s)) ≤ v*S*s := by
    calc
      _ = v*(2^30*q*e)*s := by grind
      _ ≤ _ := Nat.mul_le_mul_right s (Nat.mul_le_mul_left v small)
  have c : v*S*s ≤ 2^28*q*(2*v*S*q)+2^28*q*(e*v*s) := by
    calc
      _ ≤ (2^28*q*w)*S*s := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ sep)
      _ = 2^28*q*(w*S*s) := by grind
      _ ≤ 2^28*q*(2*v*S*q+e*v*s) := Nat.mul_le_mul_left _ cost
      _ = _ := by rw [Nat.mul_add]
  have pos := Nat.mul_pos (Nat.mul_pos hv hS) hs
  omega

private theorem enough {S s v q u p t : Nat} (hs : 0 < s) (hS : 0 < S) (hv : 0 < v)
    (cut : 2^30*(q*q) ≤ s)
    (sep : v ≤ 2^28*q*(u*q-v*p) ∨ v ≤ 2^28*q*(v*p-u*q))
    (one : u*S*s ≤ v*t*s+2*v*S) (two : v*t*s ≤ u*S*s+2*v*S) :
    S < (2^35-1)*q*(q*t-p*S) ∨ S < (2^35-1)*q*(p*S-q*t) := by
  have e₁ : u*S*s*q=u*q*S*s := by grind
  have e₂ : v*t*s*q=q*t*v*s := by grind
  have e₃ : v*p*S*s=p*S*v*s := by grind
  rcases sep with leftSide | rightSide
  · left
    apply gap_cost hs hS hv cut leftSide
    have h := Nat.mul_le_mul_right q one
    rw [Nat.add_mul,e₁,e₂] at h
    have diff := Nat.mul_le_mul_right s (Nat.mul_le_mul_right v
        (by omega : q*t ≤ p*S+(q*t-p*S)))
    rw [Nat.add_mul,Nat.add_mul] at diff
    rw [Nat.sub_mul,Nat.sub_mul]
    omega
  · right
    apply gap_cost hs hS hv cut rightSide
    have h := Nat.mul_le_mul_right q two
    rw [Nat.add_mul,e₁,e₂] at h
    have diff := Nat.mul_le_mul_right s (Nat.mul_le_mul_right v
        (by omega : p*S ≤ q*t+(p*S-q*t)))
    rw [Nat.add_mul,Nat.add_mul] at diff
    rw [Nat.sub_mul,Nat.sub_mul]
    omega

theorem prefix_spread (short : H1) {P a b t : Nat}
    (big : 65536 ≤ P) (h : (a,b) ∈ ([(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),(2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)] : List (Nat × Nat)))
    (lo : a*t^7 ≤ b*(2^P)^7) (hi : b*(2^P)^7 < a*(t+1)^7)
    (p q : Nat) (hp : 0 < q) (cut : q ≤ 2^32753) :
    2^P < (2^35-1)*q*(q*t-p*2^P) ∨ 2^P < (2^35-1)*q*(p*2^P-q*t) := by
  have hs : 0 < (2:Nat)^65536 := Nat.pow_pos (by decide)
  have hS : 0 < (2:Nat)^P := Nat.pow_pos (by decide)
  have le : (2:Nat)^65536 ≤ 2^P := Nat.pow_le_pow_right (by decide) big
  have bound : 2^30*(q*q) ≤ 2^65536 := by
    calc
      _ ≤ 2^30*(2^32753*2^32753) := Nat.mul_le_mul_left _ (Nat.mul_le_mul cut cut)
      _ = (2:Nat)^(30+(32753+32753)) := by rw [Nat.pow_add,Nat.pow_add]
      _ = _ := rfl
  obtain ⟨z,u,v,r,k,hv,hk,hm,ds,ll,rr,e,f⟩ := short a b h
  have qv : q < v := by
    have pq := Nat.mul_pos hp hp
    apply Nat.lt_of_not_ge
    intro vq
    have hq := Nat.mul_le_mul vq vq
    rw [Nat.pow_two] at hv
    omega
  have sep := separation_from_chain hk hm ds p q hp qv
  have hh := joint hs le ll rr lo hi e f
  exact enough hs hS (Nat.lt_trans hp qv) bound sep hh.1 hh.2

/- Comparing with the multiple of S immediately below qt and the
   next one above it suffices, regardless of the numerator. -/
theorem residue_bound {S t q : Nat}
    (gap : S < (2^35-1)*q*min (q*t % S) (S-q*t % S)) (p : Nat) :
    S < (2^35-1)*q*(q*t-p*S) ∨ S < (2^35-1)*q*(p*S-q*t) := by
  have e := Nat.div_add_mod (q*t) S
  rw [Nat.mul_comm S] at e
  by_cases le : p ≤ q*t/S
  · left
    have l := Nat.mul_le_mul_right S le
    exact Nat.lt_of_lt_of_le gap (Nat.mul_le_mul_left _
      (Nat.le_trans (Nat.min_le_left _ _) (by omega)))
  · right
    have gt := Nat.lt_of_not_ge le
    have g := Nat.mul_le_mul_right S (Nat.succ_le_of_lt gt)
    rw [Nat.succ_mul] at g
    exact Nat.lt_of_lt_of_le gap (Nat.mul_le_mul_left _
      (Nat.le_trans (Nat.min_le_right _ _) (by omega)))


-- Build the witnesses with the precision still abstract. This keeps the
-- kernel from computing a numeral with more than three billion bits.
theorem at_precision {P : Nat} (big : 65536 ≤ P) (short : H1)
    (large :
      let ratios : List (Nat × Nat) :=
        [(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
         (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)]
      ∀ a b, (a,b) ∈ ratios → ∀ t : Nat,
        a*t^7 ≤ b*(2^P)^7 → b*(2^P)^7 < a*(t+1)^7 →
          ∀ q : Nat, 2^32753 < q → q*q < 2^P →
            let S := 2^P
            let z := q*t % S
            S < (2^35-1)*q*min z (S-z)) :
    let ratios : List (Nat × Nat) :=
      [(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
       (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)]
    ∀ a b, (a,b) ∈ ratios → ∃ t u v r k : Nat, 2^P ≤ v^2 ∧ 0 < k ∧ k+2 ≤ 2^35 ∧
      (∃ ds : List Nat, (∀ a ∈ ds, 0 < a ∧ a+2 ≤ 2^35) ∧
            (let c := ds.foldr (fun a (c : Nat × Nat) => (c.2, c.1+a*c.2)) (0,1)
             u = r*c.1 + (1+k*r)*c.2 ∧ v = 1*c.1+k*c.2)) ∧ a*t^7 ≤ b*(2^P)^7 ∧ b*(2^P)^7 < a*(t+1)^7 ∧
      u*2^P ≤ v*t+v ∧ v*t ≤ u*2^P+v := by
  apply full_of_spread (P:=P) (Nat.le_trans (by decide : 6 ≤ 65536) big)
  intro a b h t lo hi p q pos bound
  by_cases test : q ≤ 2^32753
  · exact prefix_spread short big h lo hi p q pos test
  · exact residue_bound (large a b h t lo hi q (Nat.lt_of_not_ge test) bound) p

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2.H3 := by
  exact at_precision (P:=432000128) (by decide)

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H3_R1
