import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H3_R1

-- Reduction Erdos677.erdos_677.R2.H2.R1.H2.R3.H2.R2.H3.R1.H2.R1 of step Erdos677.erdos_677.R2.H2.R1.H2.R3.H2.R2.H3.R1.H2
-- Credit: @KoukiHama
/-
# A scale-free seventh-power gap and a determinant test

For the smaller denominators we transfer a longer continued fraction
prefix via the separation argument of PR 415183. In the middle interval
the only input is a homogeneous integer inequality. It contains neither a
truncated seventh root nor a dyadic residue. The proof bounds both sides
of the error by a Lipschitz estimate and absorbs the rounding term q^2/S.

In the final factor of 2^20, one reduced fraction per ratio suffices.
An integral determinant against this fraction supplies the entire bound,
even when rounding is too large for the middle argument. The three
hypotheses here are separate numerical obligations. This file proves
the implication and makes no claim to close the infinite range.
-/

namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H3_R1_H2_R1

def H1 : Prop :=
  let ratios : List (Nat × Nat) :=
    [(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
     (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)]
  ∀ a b, (a,b) ∈ ratios → ∃ t u v r k : Nat, 2^1048576 ≤ v^2 ∧ 0 < k ∧ k+2 ≤ 2^28 ∧
    (∃ ds : List Nat, (∀ a ∈ ds, 0 < a ∧ a+2 ≤ 2^28) ∧
          (let c := ds.foldr (fun a (c : Nat × Nat) => (c.2, c.1+a*c.2)) (0,1)
           u = r*c.1 + (1+k*r)*c.2 ∧ v = 1*c.1+k*c.2)) ∧ a*t^7 ≤ b*(2^1048576)^7 ∧ b*(2^1048576)^7 < a*(t+1)^7 ∧
    u*2^1048576 ≤ v*t+v ∧ v*t ≤ u*2^1048576+v

def H2 : Prop :=
  let ratios : List (Nat × Nat) :=
    [(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
     (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)]
  ∀ a b, (a,b) ∈ ratios → ∀ p q : Nat, 2^524273 < q → q ≤ 2^216000044 →
    a*p^6 < 2^32*q*((a*p^7-b*q^7)+(b*q^7-a*p^7))

def H3 : Prop :=
  let ratios : List (Nat × Nat) :=
    [(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
     (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)]
  ∀ a b, (a,b) ∈ ratios → ∀ t : Nat,
    a*t^7 ≤ b*(2^432000128)^7 → b*(2^432000128)^7 < a*(t+1)^7 →
      ∃ u v : Nat, 2^216000064 < v ∧ v ≤ 4096*2^216000064 ∧ Nat.gcd u v = 1 ∧
        2*(u*2^432000128) ≤ 2*(v*t)+2^216000064 ∧
        2*(v*t) ≤ 2*(u*2^432000128)+2^216000064

theorem next_pair {x y z w a : Nat} (h : (x*w+1=z*y ∨ z*y+1=x*w)) :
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
    (big : 1048576 ≤ P) (h : (a,b) ∈ ([(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),(2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)] : List (Nat × Nat)))
    (lo : a*t^7 ≤ b*(2^P)^7) (hi : b*(2^P)^7 < a*(t+1)^7)
    (p q : Nat) (hp : 0 < q) (cut : q ≤ 2^524273) :
    2^P < (2^35-1)*q*(q*t-p*2^P) ∨ 2^P < (2^35-1)*q*(p*2^P-q*t) := by
  have hs : 0 < (2:Nat)^1048576 := Nat.pow_pos (by decide)
  have hS : 0 < (2:Nat)^P := Nat.pow_pos (by decide)
  have le : (2:Nat)^1048576 ≤ 2^P := Nat.pow_le_pow_right (by decide) big
  have bound : 2^30*(q*q) ≤ 2^1048576 := by
    calc
      _ ≤ 2^30*(2^524273*2^524273) := Nat.mul_le_mul_left _ (Nat.mul_le_mul cut cut)
      _ = (2:Nat)^(30+(524273+524273)) := by rw [Nat.pow_add,Nat.pow_add]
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
  have hh := OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H3_R1.joint hs le ll rr lo hi e f
  exact enough hs hS (Nat.lt_trans hp qv) bound sep hh.1 hh.2

set_option maxHeartbeats 2000000 in
theorem lip (n x y M d : Nat) (xm : x ≤ M) (ym : y ≤ M) (close : x ≤ y+d) :
    x^(n+1) ≤ y^(n+1)+(n+1)*M^n*d := by
  induction n with
  | zero => simpa only [Nat.zero_add,Nat.pow_one,Nat.pow_zero,Nat.one_mul] using close
  | succ n ih =>
    rw [Nat.pow_succ x (n+1),Nat.pow_succ y (n+1)]
    refine Nat.le_trans (Nat.mul_le_mul_right x ih) ?_
    rw [Nat.add_mul]
    have h := Nat.mul_le_mul_left (y^(n+1)) close
    rw [Nat.mul_add] at h
    have u := Nat.mul_le_mul_right d (Nat.pow_le_pow_left ym (n+1))
    have v := Nat.mul_le_mul_left ((n+1)*M^n*d) xm
    rw [Nat.succ_mul (n+1),Nat.add_mul ((n+1)*M^(n+1)) (M^(n+1)) d]
    have w : (n+1)*M^n*d*M=(n+1)*M^(n+1)*d := by rw [Nat.pow_succ];ac_rfl
    rw [w] at v
    omega

set_option maxHeartbeats 2400000 in
theorem clear_scale {S a p q d M D : Nat} (hs : 0 < S)
    (near : 15*(2^32*(q*d)) ≤ 2*S) (rel : 128*M ≤ 129*(p*S))
    (dlt : D*S^7 ≤ a*(7*M^6*d)) : 2^32*q*D ≤ a*p^6 := by
  have coef : (7*129^6)*(2^32*(q*d)) ≤ 128^6*S := by omega
  have scale := Nat.mul_pos (Nat.pow_pos hs (n:=7))
    (Nat.pow_pos (by decide : 0 < 128) (n:=6))
  apply Nat.le_of_mul_le_mul_right _ scale
  calc
    _ = (2^32*q)*(D*S^7)*128^6 := by ring
    _ ≤ (2^32*q)*(a*(7*M^6*d))*128^6 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ dlt)
    _ = (a*7)*(128*M)^6*(2^32*(q*d)) := by ring
    _ ≤ (a*7)*(129*(p*S))^6*(2^32*(q*d)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rel 6))
    _ = (a*p^6*S^6)*((7*129^6)*(2^32*(q*d))) := by ring
    _ ≤ (a*p^6*S^6)*(128^6*S) := Nat.mul_le_mul_left _ coef
    _ = _ := by rw [show S^7=S^6*S from Nat.pow_succ S 6];ac_rfl

set_option maxHeartbeats 2200000 in
theorem middle {S a b t p q : Nat} (hs : 0 < S) (st : S ≤ t)
    (lo : a*t^7 ≤ b*S^7) (hi : b*S^7 < a*(t+1)^7)
    (pos : 0 < q) (short : 2^40*(q*q) ≤ S)
    (sep : a*p^6 < 2^32*q*((a*p^7-b*q^7)+(b*q^7-a*p^7))) :
    S < (2^35-1)*q*(q*t-p*S) ∨ S < (2^35-1)*q*(p*S-q*t) := by
  let z := (q*t-p*S)+(p*S-q*t)
  by_cases bd : S < (2^35-1)*q*z
  · rcases Nat.le_total (q*t) (p*S) with h|h
    · right;unfold z at bd;rw [Nat.sub_eq_zero_of_le h,Nat.zero_add] at bd;exact bd
    · left;unfold z at bd;rw [Nat.sub_eq_zero_of_le h,Nat.add_zero] at bd;exact bd
  have bad := Nat.le_of_not_gt bd
  rw [Nat.mul_assoc] at bad
  let d := z+q
  have near : 15*(2^32*(q*d)) ≤ 2*S := by
    unfold d
    rw [Nat.mul_add q]
    omega
  have dd : 128*d ≤ S := by
    have ge : d ≤ q*d := Nat.le_mul_of_pos_left d pos
    omega
  have ps : S ≤ p*S := by
    by_cases eq : p=0
    · have u : S ≤ q*t := Nat.le_trans st (Nat.le_mul_of_pos_left _ pos)
      unfold d z at dd
      rw [eq,Nat.zero_mul] at dd
      omega
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero eq)
  let M := p*S+d
  have rel : 128*M ≤ 129*(p*S) := by unfold M;omega
  apply False.elim
  apply Nat.not_le_of_gt sep
  apply clear_scale hs near rel
  have xm : q*t ≤ M := by unfold M d z;omega
  have ym : p*S ≤ M := Nat.le_add_right _ _
  have um : q*(t+1) ≤ M := by rw [Nat.mul_succ];unfold M d z;omega
  have xclose : p*S ≤ q*t+d := by unfold d z;omega
  have x := Nat.mul_le_mul_left a (lip 6 (p*S) (q*t) M d ym xm xclose)
  have y := Nat.mul_le_mul_left a (lip 6 (q*(t+1)) (p*S) M d um ym um)
  rw [Nat.mul_add a] at x y
  have l : a*(q*t)^7 ≤ b*q^7*S^7 := by
    rw [Nat.mul_pow]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl : a*(q^7*t^7)=q^7*(a*t^7)))
      (Nat.le_trans (Nat.mul_le_mul_left _ lo) (Nat.le_of_eq (by ac_rfl)))
  have r : b*q^7*S^7 ≤ a*(q*(t+1))^7 := by
    rw [Nat.mul_pow]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl : b*q^7*S^7=q^7*(b*S^7)))
      (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt hi)) (Nat.le_of_eq (by ac_rfl)))
  rw [Nat.add_mul,Nat.sub_mul,Nat.sub_mul,show a*p^7*S^7=a*(p*S)^7 by rw [Nat.mul_pow,Nat.mul_assoc]]
  change a*(p*S)^7 ≤ a*(q*t)^7+a*(7*M^6*d) at x
  change a*(q*(t+1))^7 ≤ a*(p*S)^7+a*(7*M^6*d) at y
  omega

/-- A single small vector, with denominator just beyond the endpoint,
    is sufficient for the interval of interest. -/
theorem exclude {v u S t q p Q : Nat}
    (QS : Q*Q=S) (pos : 0 < Q)
    (big : Q < v) (small : v ≤ 4096*Q)
    (cop : Nat.gcd u v = 1)
    (err₁ : 2*(u*S) ≤ 2*(v*t)+Q)
    (err₂ : 2*(v*t) ≤ 2*(u*S)+Q)
    (lo : Q ≤ 1048576*q) (hi : q < Q) :
    S < (2^35-1)*q*(q*t-p*S) ∨ S < (2^35-1)*q*(p*S-q*t) := by
  have qpos : 0 < q := by omega
  have hS : 0 < S := QS ▸ Nat.mul_pos pos pos
  have ne : u*q ≠ v*p := by
    intro h
    have dv : v ∣ u*q := ⟨p,h⟩
    have d : v ∣ q := Nat.Coprime.dvd_of_dvd_mul_left ((Nat.gcd_comm v u).trans cop) dv
    have z := Nat.le_of_dvd qpos d
    omega
  let z := (q*t-p*S)+(p*S-q*t)
  suffices bd : S < (2^35-1)*q*z by
    rcases Nat.le_total (q*t) (p*S) with h|h
    · right;unfold z at bd;rw [Nat.sub_eq_zero_of_le h,Nat.zero_add] at bd;exact bd
    · left;unfold z at bd;rw [Nat.sub_eq_zero_of_le h,Nat.add_zero] at bd;exact bd
  have aq : Q*q ≤ S := by rw [←QS];exact Nat.mul_le_mul_left Q (Nat.le_of_lt hi)
  have bz : S ≤ 2*v*z := by
    have eq₁ : q*(2*(u*S))=2*((u*q)*S) := by grind
    have eq₂ : q*(2*(v*t))=2*v*(q*t) := by grind
    have eq₃ : (2*v)*(p*S)=2*((v*p)*S) := by grind
    have z₁ : q*t ≤ p*S+z := by unfold z;omega
    have z₂ : p*S ≤ q*t+z := by unfold z;omega
    rcases Nat.lt_or_gt_of_ne ne with h|h
    · have w := Nat.mul_le_mul_right S (show u*q+1 ≤ v*p from h)
      rw [Nat.succ_mul] at w
      have d := Nat.mul_le_mul_left q err₂
      rw [Nat.mul_add,eq₁,eq₂,Nat.mul_comm q Q] at d
      have r := Nat.mul_le_mul_left (2*v) z₂
      rw [Nat.mul_add, eq₃] at r
      omega
    · have w := Nat.mul_le_mul_right S (show v*p+1 ≤ u*q from h)
      rw [Nat.succ_mul] at w
      have d := Nat.mul_le_mul_left q err₁
      rw [Nat.mul_add,eq₁,eq₂,Nat.mul_comm q Q] at d
      have r := Nat.mul_le_mul_left (2*v) z₁
      rw [Nat.mul_add, eq₃] at r
      omega
  have zp : 0 < z := by
    apply Nat.pos_of_ne_zero;intro zero;rw [zero,Nat.mul_zero] at bz;omega
  have goal : 2*v < (2^35-1)*q := by omega
  exact Nat.lt_of_le_of_lt bz (Nat.mul_lt_mul_of_pos_right goal zp)

theorem remainder {S c q t : Nat} (hs : 0 < S)
    (all : ∀ p, S < c*q*(q*t-p*S) ∨ S < c*q*(p*S-q*t)) :
    S < c*q*min (q*t%S) (S-q*t%S) := by
  let p := q*t/S
  have pm : p*S+q*t%S=q*t := Nat.div_add_mod' _ _
  have ls := Nat.mod_lt (q*t) hs
  have l : S < c*q*(q*t%S) := by
    rcases all p with a|b
    · rwa [show q*t-p*S=q*t%S by omega] at a
    · rw [Nat.sub_eq_zero_of_le (by omega),Nat.mul_zero] at b;omega
  have r : S < c*q*(S-q*t%S) := by
    have m := all (p+1)
    rw [Nat.succ_mul] at m
    rcases m with a|b
    · rw [Nat.sub_eq_zero_of_le (by omega),Nat.mul_zero] at a;omega
    · rwa [show p*S+S-q*t=S-q*t%S by omega] at b
  rcases Nat.le_total (q*t%S) (S-q*t%S) with h|h
  · rwa [Nat.min_eq_left h]
  · rwa [Nat.min_eq_right h]

set_option maxHeartbeats 2600000 in
theorem join_windows {P J I : Nat} (big : 1048576 ≤ P)
    (jj : J+J=P) (ij : I+20=J) (early : H1)
    (central :
      let ratios : List (Nat × Nat) :=
        [(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
         (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)]
      ∀ a b, (a,b) ∈ ratios → ∀ p q : Nat, 2^524273 < q → q ≤ 2^I →
        a*p^6 < 2^32*q*((a*p^7-b*q^7)+(b*q^7-a*p^7)))
    (last :
      let ratios : List (Nat × Nat) :=
        [(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
         (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)]
      ∀ a b, (a,b) ∈ ratios → ∀ t : Nat,
        a*t^7 ≤ b*(2^P)^7 → b*(2^P)^7 < a*(t+1)^7 →
          ∃ u v : Nat, 2^J < v ∧ v ≤ 4096*2^J ∧ Nat.gcd u v = 1 ∧
            2*(u*2^P) ≤ 2*(v*t)+2^J ∧
            2*(v*t) ≤ 2*(u*2^P)+2^J) :
    let ratios : List (Nat × Nat) :=
      [(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
       (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)]
    ∀ a b, (a,b) ∈ ratios → ∀ t : Nat,
      a*t^7 ≤ b*(2^P)^7 → b*(2^P)^7 < a*(t+1)^7 →
        ∀ q : Nat, 2^32753 < q → q*q < 2^P →
          let S := 2^P
          let z := q*t % S
          S < (2^35-1)*q*min z (S-z) := by
  have hs : 0 < (2:Nat)^P := Nat.pow_pos (by decide)
  have hQ : 0 < (2:Nat)^J := Nat.pow_pos (by decide)
  have qq : (2:Nat)^J*2^J=2^P := by rw [← Nat.pow_add,jj]
  have cut : (2:Nat)^J=1048576*2^I := by rw [← ij,Nat.add_comm,Nat.pow_add]
  intro ratios a b h t lo hi q hq small
  have pos : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) hq
  apply remainder hs
  intro p
  by_cases first : q ≤ 2^524273
  · exact prefix_spread early big h lo hi p q pos first
  by_cases second : q ≤ 2^I
  · have scaled : 1048576*q ≤ 2^J := by
      rw [cut];exact Nat.mul_le_mul_left _ second
    have short : 2^40*(q*q) ≤ 2^P := by
      rw [← qq,show (2:Nat)^40=1048576*1048576 by decide,
        Nat.mul_mul_mul_comm]
      exact Nat.mul_le_mul scaled scaled
    have st : 2^P ≤ t := by
      apply Nat.le_of_not_gt
      intro under
      have ab := (OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H3_R1.params h).2.2.1
      exact Nat.not_le_of_gt hi (Nat.mul_le_mul (Nat.le_of_lt ab)
        (Nat.pow_le_pow_left (Nat.succ_le_of_lt under) _))
    exact middle hs st lo hi pos short (central a b h p q (Nat.lt_of_not_ge first) second)
  · have low : 2^J ≤ 1048576*q := by
      rw [cut]
      exact Nat.mul_le_mul_left _ (Nat.le_of_lt (Nat.lt_of_not_ge second))
    have lt : q < 2^J := by
      apply Nat.lt_of_not_ge
      intro ge
      exact Nat.not_le_of_gt small (qq ▸ Nat.mul_le_mul ge ge)
    obtain ⟨u,v,hv,upper,cop,r,s⟩ := last a b h t lo hi
    exact exclude qq hQ hv upper cop r s low lt

theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H3_R1.H2 := by
  exact join_windows (P:=432000128) (J:=216000064) (I:=216000044)
    (by decide) rfl rfl

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H3_R1_H2_R1
