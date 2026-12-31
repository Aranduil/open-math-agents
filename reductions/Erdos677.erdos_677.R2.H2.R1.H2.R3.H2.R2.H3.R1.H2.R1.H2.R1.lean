import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H3_R1_H2_R1

-- Reduction Erdos677.erdos_677.R2.H2.R1.H2.R3.H2.R2.H3.R1.H2.R1.H2.R1 of step Erdos677.erdos_677.R2.H2.R1.H2.R3.H2.R2.H3.R1.H2.R1.H2
-- Credit: @KoukiHama

/-
# A finite continued fraction test for the middle seventh power inequality

H1 isolates the scale-independent rounding estimate for the seventh power.
The first-order coefficient 7 matters here. An estimate using only the last
term of the difference of powers would lose too much.

H2 asks for one finite record per ratio. The list acts by a product of
unimodular matrices. Its digits need only satisfy the bounds below. Neither
maximality of a continued fraction prefix nor a primality test is required.
With scale S = 2^432000128, the rational u/v must be within 1/(2^40 S)
of t/S. The separation proof transfers the digit bound 28400000000 to
28500000000 before applying H1. The denominator limit is inclusive.

At full precision the earlier integer computations gave maximum digit plus
two 28301910092 over all twenty-two ratios. This file proves the implication.
The full-precision computation is external and H2 remains an explicit goal.
The endpoint step of PR 417422 is separate.
-/
namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ S a b t p q : Nat, 0 < a → 0 < b → 0 < S →
    a*t^7 ≤ b*S^7 → b*S^7 < a*(t+1)^7 →
    0 < q → 2^40*(q*q) ≤ S →
    (S < 28500000000*q*(q*t-p*S) ∨ S < 28500000000*q*(p*S-q*t)) →
    a*p^6 < 2^32*q*((a*p^7-b*q^7)+(b*q^7-a*p^7))

def H2 : Prop :=
  let ratios : List (Nat × Nat) :=
      [(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
       (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)]
  ∀ a b, (a,b) ∈ ratios → ∃ t u v r k : Nat,
    a*t^7 ≤ b*(2^432000128)^7 ∧ b*(2^432000128)^7 < a*(t+1)^7 ∧
    2^432000128 ≤ v^2 ∧ 0 < k ∧ k+2 ≤ 28400000000 ∧
    (∃ ds : List Nat, (∀ c ∈ ds, 0 < c ∧ c+2 ≤ 28400000000) ∧
      (let z := ds.foldr (fun c (z : Nat × Nat) => (z.2, z.1+c*z.2)) (0,1)
       u = r*z.1 + (1+k*r)*z.2 ∧ v = 1*z.1+k*z.2)) ∧
    u*2^432000128*2^40 ≤ v*t*2^40+v ∧ v*t*2^40 ≤ u*2^432000128*2^40+v

-- Full-size numerical record contract. Conditional on certified CF and error inputs.
-- Separation lemma adapted from KoukiHama, PR 409960.
theorem next_pair {x y z w a : Nat} (h : (x*w+1=z*y ∨ z*y+1=x*w)) :
    (z*(y+a*w)+1=(x+a*z)*w ∨ (x+a*z)*w+1=z*(y+a*w)) := by
  rcases h with h|h
  · right
    grind
  · left
    grind

theorem near_error {u v x y p q d : Nat} (hy : 0 < y)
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

theorem near_error_rev {u v x y p q d : Nat} (hy : 0 < y)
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

theorem far_error {u v z w p q : Nat}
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

theorem far_error_rev {u v z w p q : Nat}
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

theorem in_segment {x y z w u v p q : Nat}
    (h : ∃ c d : Nat, c ≤ d ∧ u = x*c+z*d ∧ v = y*c+w*d) (hn : (x*w+1=z*y ∨ z*y+1=x*w))
    (hy : 0 < y) (hyq : y ≤ q) (hqw : q < w) (hm : y+w ≤ 28400000000*q) :
    v ≤ 28400000000*q*(u*q-v*p) ∨ v ≤ 28400000000*q*(v*p-u*q) := by
  obtain ⟨c,d,hcd,hu,hv⟩ := h
  have hd : v ≤ 28400000000*q*d := by
    calc
      _ = y*c+w*d := hv
      _ ≤ y*d+w*d := Nat.add_le_add_right (Nat.mul_le_mul_left _ hcd) _
      _ = (y+w)*d := by rw [Nat.add_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ hm
  have hw : w ≤ 28400000000*q := by omega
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

theorem chain_lower {x y z w u v : Nat} (ds : List Nat) (hs : (∀ a ∈ ds, 0 < a ∧ a+2 ≤ 28400000000))
    (eq : let c := ds.foldr (fun a (c : Nat × Nat) => (c.2, c.1+a*c.2)) (0,1)
          u = x*c.1+z*c.2 ∧ v = y*c.1+w*c.2)
    (hn : (x*w+1=z*y ∨ z*y+1=x*w)) (hy : 0 < y) (hle : y ≤ w) (hm : y+w ≤ 28400000000*y)
    (p q : Nat) (hq : y ≤ q) (hv : q < v) :
    v ≤ 28400000000*q*(u*q-v*p) ∨ v ≤ 28400000000*q*(v*p-u*q) := by
  induction ds generalizing x y z w with
  | nil =>
    change u = x*0+z*1 ∧ v = y*0+w*1 at eq
    have hw : v = w := by simpa using eq.2
    exact in_segment (x:=x) (z:=z) ⟨0,1,by decide,eq⟩ hn hy hq
      (show q < w by omega) (Nat.le_trans hm (Nat.mul_le_mul_left _ hq))
  | cons a ds ih =>
    have hds : (∀ a ∈ ds, 0 < a ∧ a+2 ≤ 28400000000) := fun b hb => hs b (List.mem_cons_of_mem _ hb)
    obtain ⟨ha,hb⟩ := hs a (by simp)
    let c := ds.foldr (fun a (c : Nat × Nat) => (c.2, c.1+a*c.2)) (0,1)
    change u = x*c.2+z*(c.1+a*c.2) ∧ v = y*c.2+w*(c.1+a*c.2) at eq
    by_cases hqw : q < w
    · have h : c.2 ≤ c.1+a*c.2 := by
        have hc : 1*c.2 ≤ a*c.2 := Nat.mul_le_mul_right _ ha
        omega
      exact in_segment (x:=x) (z:=z) ⟨c.2,c.1+a*c.2,h,eq⟩ hn hy hq hqw
        (Nat.le_trans hm (Nat.mul_le_mul_left _ hq))
    · have he : w+(y+a*w) ≤ 28400000000*w := by
        have h₁ := Nat.mul_le_mul_right w hb
        rw [Nat.add_mul] at h₁
        omega
      have h₁ := Nat.mul_le_mul_right w (show 1 ≤ a from ha)
      have next : u = z*c.1+(x+a*z)*c.2 ∧ v = w*c.1+(y+a*w)*c.2 := by
        constructor
        · rw [eq.1]; grind
        · rw [eq.2]; grind
      exact ih hds next (next_pair hn) (by omega) (by omega) he (by omega)

theorem separation_from_chain {r a u v : Nat} (ha : 0 < a) (hb : a+2 ≤ 28400000000)
    (h : (∃ ds : List Nat, (∀ a ∈ ds, 0 < a ∧ a+2 ≤ 28400000000) ∧
        (let c := ds.foldr (fun a (c : Nat × Nat) => (c.2, c.1+a*c.2)) (0,1)
         u = r*c.1 + (1+a*r)*c.2 ∧ v = 1*c.1+a*c.2))) :
    (∀ p q : Nat, 0 < q → q < v →
      v ≤ 28400000000*q*(u*q-v*p) ∨ v ≤ 28400000000*q*(v*p-u*q)) := by
  obtain ⟨ds,hs,eq⟩ := h
  intro p q hq hv
  exact chain_lower (x:=r) (y:=1) (z:=1+a*r) (w:=a) ds hs eq
    (Or.inl (by grind)) (by decide) ha (by omega) p q hq hv


theorem gap_cost {S v q w e : Nat} (hS : 0 < S) (hv : 0 < v)
    (cut : 64*(q*q) ≤ S) (sep : v ≤ 28400000000*q*w)
    (cost : w*S*2^40 ≤ v*q + e*v*2^40) :
    S < 28500000000*q*e := by
  apply Nat.lt_of_not_ge
  intro h
  have a : 64*(28400000000*q*(v*q)) ≤ 28400000000*(v*S) := by
    calc
      _ = 28400000000*(v*(64*(q*q))) := by grind
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left v cut)
  have b : 28500000000*(28400000000*q*(e*v*2^40)) ≤
           (28400000000*2^40)*(v*S) := by
    calc
      _ = (28400000000*2^40)*(v*(28500000000*q*e)) := by grind
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left v h)
  have c : 2^40*(v*S) ≤ 28400000000*q*(v*q)+28400000000*q*(e*v*2^40) := by
    calc
      _ = v*S*2^40 := by grind
      _ ≤ (28400000000*q*w)*S*2^40 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ sep)
      _ = 28400000000*q*(w*S*2^40) := by grind
      _ ≤ 28400000000*q*(v*q+e*v*2^40) := Nat.mul_le_mul_left _ cost
      _ = _ := by rw [Nat.mul_add]
  have pos := Nat.mul_pos hv hS
  omega

theorem enough {S v q u p t : Nat} (hS : 0 < S) (hv : 0 < v)
    (cut : 64*(q*q) ≤ S)
    (sep : v ≤ 28400000000*q*(u*q-v*p) ∨ v ≤ 28400000000*q*(v*p-u*q))
    (one : u*S*2^40 ≤ v*t*2^40+v) (two : v*t*2^40 ≤ u*S*2^40+v) :
    S < 28500000000*q*(q*t-p*S) ∨ S < 28500000000*q*(p*S-q*t) := by
  have e₁ : u*S*2^40*q=u*q*S*2^40 := by grind
  have e₂ : v*t*2^40*q=q*t*v*2^40 := by grind
  have e₃ : v*p*S*2^40=p*S*v*2^40 := by grind
  rcases sep with leftSide | rightSide
  · left
    apply gap_cost hS hv cut leftSide
    have h := Nat.mul_le_mul_right q one
    rw [Nat.add_mul,e₁,e₂] at h
    have diff := Nat.mul_le_mul_right (2^40) (Nat.mul_le_mul_right v
        (by omega : q*t ≤ p*S+(q*t-p*S)))
    rw [Nat.add_mul,Nat.add_mul] at diff
    rw [Nat.sub_mul,Nat.sub_mul]
    omega
  · right
    apply gap_cost hS hv cut rightSide
    have h := Nat.mul_le_mul_right q two
    rw [Nat.add_mul,e₁,e₂] at h
    have diff := Nat.mul_le_mul_right (2^40) (Nat.mul_le_mul_right v
        (by omega : p*S ≤ q*t+(p*S-q*t)))
    rw [Nat.add_mul,Nat.add_mul] at diff
    rw [Nat.sub_mul,Nat.sub_mul]
    omega

set_option maxHeartbeats 1000000 in
theorem powers (analytic : H1) {S t u v r k a b : Nat} (hS : 0 < S)
    (ha : 0 < a) (hb : 0 < b)
    (lo : a*t^7 ≤ b*S^7) (hi : b*S^7 < a*(t+1)^7)
    (hv : S ≤ v^2) (hk : 0 < k) (hbk : k+2 ≤ 28400000000)
    (cf : (∃ ds : List Nat, (∀ a ∈ ds, 0 < a ∧ a+2 ≤ 28400000000) ∧
        (let c := ds.foldr (fun a (c : Nat × Nat) => (c.2, c.1+a*c.2)) (0,1)
         u = r*c.1 + (1+k*r)*c.2 ∧ v = 1*c.1+k*c.2)))
    (one : u*S*2^40 ≤ v*t*2^40+v) (two : v*t*2^40 ≤ u*S*2^40+v)
    (p q : Nat) (pp : 0 < q) (cut : 2^40*(q*q) ≤ S) :
    a*p^6 < 2^32*q*((a*p^7-b*q^7)+(b*q^7-a*p^7)) := by
  have qv : q < v := by
    apply Nat.lt_of_not_ge
    intro vq
    have hq := Nat.mul_le_mul vq vq
    rw [Nat.pow_two] at hv
    omega
  exact analytic S a b t p q ha hb hS lo hi pp cut
    (enough hS (Nat.lt_trans pp qv) (by omega)
      (separation_from_chain hk hbk cf p q pp qv) one two)

theorem params {a b : Nat} (h : (a,b) ∈ ([(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),(2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)] : List (Nat × Nat))) :
    0 < a ∧ a ≤ 5 ∧ a < b ∧ b ≤ 60 := by
  have hz : ∀ p ∈ ([(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),(2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)] : List (Nat × Nat)), 0 < p.1 ∧ p.1 ≤ 5 ∧ p.1 < p.2 ∧ p.2 ≤ 60 := by decide
  exact hz (a,b) h


theorem transfer {P I : Nat} (eq : 40+(I+I)=P) (analytic : H1)
    (r :
      let ratios : List (Nat × Nat) :=
          [(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
           (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)]
      ∀ a b, (a,b) ∈ ratios → ∃ t u v r k : Nat,
        a*t^7 ≤ b*(2^P)^7 ∧ b*(2^P)^7 < a*(t+1)^7 ∧
        2^P ≤ v^2 ∧ 0 < k ∧ k+2 ≤ 28400000000 ∧
        (∃ ds : List Nat, (∀ c ∈ ds, 0 < c ∧ c+2 ≤ 28400000000) ∧
          (let z := ds.foldr (fun c (z : Nat × Nat) => (z.2, z.1+c*z.2)) (0,1)
           u = r*z.1 + (1+k*r)*z.2 ∧ v = 1*z.1+k*z.2)) ∧
        u*2^P*2^40 ≤ v*t*2^40+v ∧ v*t*2^40 ≤ u*2^P*2^40+v ) :
  ∀ a b, (a,b) ∈ ([(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
       (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)] : List (Nat × Nat)) → ∀ p q : Nat, 2^524273 < q → q ≤ 2^I →
    a*p^6 < 2^32*q*((a*p^7-b*q^7)+(b*q^7-a*p^7)) := by
  intro a b h p q low upper
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) low
  obtain ⟨ha,_,ab,_⟩ := params h
  obtain ⟨t,u,v,i,k,lo,hi,hv,hk,hbk,cf,l,w⟩ := r a b h
  have short : 2^40*(q*q) ≤ 2^P := by
    calc
      _ ≤ 2^40*(2^I*2^I) := Nat.mul_le_mul_left _ (Nat.mul_le_mul upper upper)
      _ = _ := by rw [←Nat.pow_add,←Nat.pow_add,eq]
  exact powers analytic (Nat.pow_pos (by decide : 0 < 2)) ha
    (Nat.lt_trans ha ab) lo hi hv hk hbk cf l w p q pos short

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H3_R1_H2_R1.H2 := by
  intro h gap
  exact transfer (P:=432000128) (I:=216000044) rfl h gap

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H3_R1_H2_R1_H2_R1
