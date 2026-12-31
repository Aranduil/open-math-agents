import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R3
import Mathlib

-- Reduction Erdos677.erdos_677.R2.H2.R1.H2.R3.H2.R2 of step Erdos677.erdos_677.R2.H2.R1.H2.R3.H2
-- Credit: @KoukiHama

/-!
# Length seven via 22 centre ratios, a height bound and finite continued fractions

Write X = n + 4 and Y = m + 4. The transfer to 22 pairs is proved below.
H1 asks for small-centre exclusion. H2 asks for two auxiliary-polynomial
product witnesses. H3 asks for bounded finite continued fractions with
integer comparisons at precision 432000128. The first three give an
inclusive bound on n, without an upper bound on m. H4 is the open tail.

The computations motivating H1 and H3 are external to this proof.
See https://wiki.lefttosolve.com/api/lemmas/24473b734d774677df0d
and LTS Wiki strategy 5ef6186ab25dd0998305 for the computational argument.
For prior centre and auxiliary-polynomial methods see Wang, equations
(45)-(47), (54)-(55), and Julsgaard, section 10:
https://github.com/Ethan-prog-netizen/erdos-677-partial-results-2026-12/blob/d99f88b116363d7368f333fd7855248c8886ad88/ep677/Erdos_677_Partial_Results.tex
https://aixiv.online/pdf/2612.03214
-/

namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2

open Finset

-- Credit: @aptimass for the interval identity.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/af620f069572d6b558430390b9fd5fd93a7d2f9c/reductions/Erdos677.erdos_677.R3.lean#L31-L38 (via LTS Wiki)
private theorem interval_succ (n k : ℕ) :
    lcmInterval n (k + 1) = Nat.lcm (n + k + 1) (lcmInterval n k) := by
  have h : Ioc n (n + (k + 1)) = insert (n + k + 1) (Ioc n (n + k)) := by
    ext i
    simp only [mem_Ioc, mem_insert]
    omega
  simp only [lcmInterval, h, lcm_insert, id_eq]
  rfl

private theorem gd {x y z : Nat} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    Nat.gcd x (Nat.lcm y z) = Nat.lcm (Nat.gcd x y) (Nat.gcd x z) := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_of_mul_dvd_mul_right (Nat.lcm_pos hx (Nat.lcm_pos hy hz))
    rw [Nat.gcd_mul_lcm, ← Nat.lcm_mul_left]
    apply Nat.lcm_dvd
    · rw [← Nat.gcd_mul_lcm x y]
      exact Nat.mul_dvd_mul (Nat.dvd_lcm_left _ _)
        (Nat.lcm_dvd_lcm_of_dvd_right x (Nat.dvd_lcm_left _ _))
    · rw [← Nat.gcd_mul_lcm x z]
      exact Nat.mul_dvd_mul (Nat.dvd_lcm_right _ _)
        (Nat.lcm_dvd_lcm_of_dvd_right x (Nat.dvd_lcm_right _ _))
  · exact Nat.lcm_dvd (Nat.gcd_dvd_gcd_of_dvd_right x (Nat.dvd_lcm_left _ _))
      (Nat.gcd_dvd_gcd_of_dvd_right x (Nat.dvd_lcm_right _ _))

/- The excess of the product over the lcm depends only on the start modulo 60.
The finite table and its list of possible ratios are checked by the kernel. -/
set_option maxHeartbeats 4200000 in
private theorem transfer {n m : Nat} (gap : n+7 ≤ m)
    (same : lcmInterval m 7 = lcmInterval n 7) :
    ∃ a b : Nat, (a,b) ∈ ([(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
   (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)] : List (Nat × Nat)) ∧
      0 < a ∧ b ≤ 60 ∧
      a * (fun x : Nat => x * (x^2-1) * (x^2-4) * (x^2-9)) (m+4) = b * (fun x : Nat => x * (x^2-1) * (x^2-4) * (x^2-9)) (n+4) := by
  let interval (u j : Nat) : Nat := Nat.rec (motive:=fun _ => Nat) 1 (fun i z => Nat.lcm z (u+i+1)) j
  let prod7 (u j : Nat) : Nat := Nat.rec (motive:=fun _ => Nat) 1 (fun i z => z*(u+i+1)) j
  let excess (u j : Nat) : Nat :=
    Nat.rec (motive:=fun _ => Nat) 1 (fun i z => z * Nat.gcd (u+i+1) (interval 0 i)) j
  have interval_step (r j : Nat) : interval r (j+1) = Nat.lcm (interval r j) (r+j+1) := rfl
  have prod_step (r j : Nat) : prod7 r (j+1) = prod7 r j * (r+j+1) := rfl
  have excess_step (r j : Nat) : excess r (j+1) = excess r j * Nat.gcd (r+j+1) (interval 0 j) := rfl
  have align (r j : Nat) : lcmInterval r j = interval r j := by
    induction j with
    | zero => change lcmInterval r 0 = 1; simp [lcmInterval]
    | succ j ih => rw [interval_succ, ih, interval_step, Nat.lcm_comm]
  have heq : interval m 7 = interval n 7 := (align m 7).symm.trans (same.trans (align n 7))
  have posI (n k : Nat) : 0 < interval n k := by
    induction k with
    | zero => exact Nat.zero_lt_one
    | succ k ih => exact Nat.lcm_pos ih (Nat.succ_pos _)

  have mirror (n t k : Nat) :
      Nat.gcd (n+t+k+1) (interval n k) = Nat.gcd (n+t+k+1) (interval t k) := by
    have head (u j : Nat) : interval u (j+1) = Nat.lcm (interval (u+1) j) (u+1) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [interval_step u (j+1), ih, interval_step (u+1) j, show u+(j+1)+1 = u+1+j+1 by omega,
          Nat.lcm_assoc, Nat.lcm_comm (u+1), ← Nat.lcm_assoc]
    induction k generalizing n t with
    | zero => rfl
    | succ k ih =>
      rw [interval_step, head t k, gd (by omega) (posI _ _) (by omega),
        gd (by omega) (posI _ _) (by omega)]
      have h := ih n (t+1)
      rw [show n+(t+1)+k+1 = n+t+(k+1)+1 by omega] at h
      rw [h, ← Nat.gcd_self_sub_right (m:=n+t+(k+1)+1) (n:=n+k+1) (by omega),
        show n+t+(k+1)+1-(n+k+1) = t+1 by omega]

  have product_excess (n k : Nat) : prod7 n k = excess n k * interval n k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have h : Nat.gcd (n+k+1) (interval n k) = Nat.gcd (n+k+1) (interval 0 k) := mirror n 0 k
      rw [prod_step, ih, excess_step, interval_step, ← h,
        Nat.lcm_comm (interval n k), Nat.mul_assoc (excess n k) (Nat.gcd _ _),
        Nat.gcd_mul_lcm]
      ac_rfl

  have per60 (n k : Nat) (hk : k ≤ 7) : excess n k = excess (n%60) k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hd : ∀ j : Fin 7, interval 0 j.val ∣ 60 := by decide
      have h : interval 0 k ∣ 60 := hd ⟨k,by omega⟩
      have e : Nat.gcd (n+k+1) (interval 0 k) = Nat.gcd (n%60+k+1) (interval 0 k) := by
        rw [Nat.gcd_comm, Nat.gcd_comm (n%60+k+1), Nat.gcd_rec (interval 0 k) (n+k+1),
          Nat.gcd_rec (interval 0 k) (n%60+k+1), Nat.add_assoc n, Nat.add_assoc (n%60),
          Nat.add_mod n, Nat.add_mod (n%60), Nat.mod_mod_of_dvd n h]
      rw [excess_step,excess_step, ih (by omega),e]

  have prod_eq (n : Nat) : ((fun x : Nat => x * (x^2-1) * (x^2-4) * (x^2-9)) (n+4)) = prod7 n 7 := by
    have h1 : (n+4)^2-1 = (n+3)*(n+5) := by
      have : (n+4)^2 = (n+3)*(n+5)+1 := by grind
      omega
    have h2 : (n+4)^2-4 = (n+2)*(n+6) := by
      have : (n+4)^2 = (n+2)*(n+6)+4 := by grind
      omega
    have h3 : (n+4)^2-9 = (n+1)*(n+7) := by
      have : (n+4)^2 = (n+1)*(n+7)+9 := by grind
      omega
    dsimp only
    rw [h1,h2,h3]
    change _ = 1*(n+1)*(n+2)*(n+3)*(n+4)*(n+5)*(n+6)*(n+7)
    rw [Nat.one_mul]
    ac_rfl

  let ratios : List (Nat × Nat) := [(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
   (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)]
  let vals : List Nat := [12,24,36,48,60,72,120,144,180,240,360,720]
  have tbl : ∀ i : Fin 60, excess i.val 7 ∈ vals := by decide +kernel
  have all (k : Nat) : excess k 7 ∈ vals := by
    rw [per60 k 7 (by decide)]
    exact tbl ⟨k%60,Nat.mod_lt k (by decide)⟩
  have rel : ∀ u ∈ vals, ∀ v ∈ vals, u < v →
      (ratios.any (fun ab => decide (0 < ab.1 ∧ ab.2 ≤ 60 ∧ ab.1*v = ab.2*u))) = true := by
    decide +kernel
  have lt : prod7 n 7 < prod7 m 7 := by
    have aux (k : Nat) : prod7 n (k+1) < prod7 m (k+1) := by
      induction k with
      | zero =>
        change 1*(n+1) < 1*(m+1)
        omega
      | succ k ih =>
        change prod7 n (k+1) * (n+(k+1)+1) < prod7 m (k+1) * (m+(k+1)+1)
        exact Nat.mul_lt_mul_of_lt_of_lt ih (by omega)
    exact aux 6
  rw [product_excess, product_excess, heq] at lt
  have hs := rel _ (all n) _ (all m) (Nat.lt_of_mul_lt_mul_right lt)
  obtain ⟨⟨a,b⟩,hr,hh⟩ := List.any_eq_true.mp hs
  have hh' : 0 < a ∧ b ≤ 60 ∧ a * excess m 7 = b * excess n 7 := of_decide_eq_true hh
  refine ⟨a,b,hr,hh'.1,hh'.2.1,?_⟩
  rw [prod_eq,prod_eq,product_excess,product_excess,heq,← Nat.mul_assoc,hh'.2.2,Nat.mul_assoc]

/- A bounded finite simple continued fraction, with no dependence on omitted digits. -/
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
    (hy : 0 < y) (hyq : y ≤ q) (hqw : q < w) (hm : y+w ≤ 2^35*q) :
    v ≤ 2^35*q*(u*q-v*p) ∨ v ≤ 2^35*q*(v*p-u*q) := by
  obtain ⟨c,d,hcd,hu,hv⟩ := h
  have hd : v ≤ 2^35*q*d := by
    calc
      _ = y*c+w*d := hv
      _ ≤ y*d+w*d := Nat.add_le_add_right (Nat.mul_le_mul_left _ hcd) _
      _ = (y+w)*d := by rw [Nat.add_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ hm
  have hw : w ≤ 2^35*q := by omega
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

private theorem chain_lower {x y z w u v : Nat} (ds : List Nat) (hs : (∀ a ∈ ds, 0 < a ∧ a+2 ≤ 2^35))
    (eq : let c := ds.foldr (fun a (c : Nat × Nat) => (c.2, c.1+a*c.2)) (0,1)
          u = x*c.1+z*c.2 ∧ v = y*c.1+w*c.2)
    (hn : (x*w+1=z*y ∨ z*y+1=x*w)) (hy : 0 < y) (hle : y ≤ w) (hm : y+w ≤ 2^35*y)
    (p q : Nat) (hq : y ≤ q) (hv : q < v) :
    v ≤ 2^35*q*(u*q-v*p) ∨ v ≤ 2^35*q*(v*p-u*q) := by
  induction ds generalizing x y z w with
  | nil =>
    change u = x*0+z*1 ∧ v = y*0+w*1 at eq
    have hw : v = w := by simpa using eq.2
    exact in_segment (x:=x) (z:=z) ⟨0,1,by decide,eq⟩ hn hy hq
      (show q < w by omega) (Nat.le_trans hm (Nat.mul_le_mul_left _ hq))
  | cons a ds ih =>
    have hds : (∀ a ∈ ds, 0 < a ∧ a+2 ≤ 2^35) := fun b hb => hs b (List.mem_cons_of_mem _ hb)
    obtain ⟨ha,hb⟩ := hs a (by simp)
    let c := ds.foldr (fun a (c : Nat × Nat) => (c.2, c.1+a*c.2)) (0,1)
    change u = x*c.2+z*(c.1+a*c.2) ∧ v = y*c.2+w*(c.1+a*c.2) at eq
    by_cases hqw : q < w
    · have h : c.2 ≤ c.1+a*c.2 := by
        have hc : 1*c.2 ≤ a*c.2 := Nat.mul_le_mul_right _ ha
        omega
      exact in_segment (x:=x) (z:=z) ⟨c.2,c.1+a*c.2,h,eq⟩ hn hy hq hqw
        (Nat.le_trans hm (Nat.mul_le_mul_left _ hq))
    · have he : w+(y+a*w) ≤ 2^35*w := by
        have h₁ := Nat.mul_le_mul_right w hb
        rw [Nat.add_mul] at h₁
        omega
      have h₁ := Nat.mul_le_mul_right w (show 1 ≤ a from ha)
      have next : u = z*c.1+(x+a*z)*c.2 ∧ v = w*c.1+(y+a*w)*c.2 := by
        constructor
        · rw [eq.1]; grind
        · rw [eq.2]; grind
      exact ih hds next (next_pair hn) (by omega) (by omega) he (by omega)

private theorem separation_from_chain {r a u v : Nat} (ha : 0 < a) (hb : a+2 ≤ 2^35)
    (h : (∃ ds : List Nat, (∀ a ∈ ds, 0 < a ∧ a+2 ≤ 2^35) ∧
        (let c := ds.foldr (fun a (c : Nat × Nat) => (c.2, c.1+a*c.2)) (0,1)
         u = r*c.1 + (1+a*r)*c.2 ∧ v = 1*c.1+a*c.2))) :
    (∀ p q : Nat, 0 < q → q < v →
      v ≤ 2^35*q*(u*q-v*p) ∨ v ≤ 2^35*q*(v*p-u*q)) := by
  obtain ⟨ds,hs,eq⟩ := h
  intro p q hq hv
  exact chain_lower (x:=r) (y:=1) (z:=1+a*r) (w:=a) ds hs eq
    (Or.inl (by grind)) (by decide) ha (by omega) p q hq hv

private theorem factor_lt {x y d : Nat} (hx : d ≤ x^2) (hxy : x < y)
    (hd : 0 < d) : y^2*(x^2-d) < x^2*(y^2-d) := by
  have h := Nat.pow_lt_pow_left hxy (show (2:Nat) ≠ 0 by decide)
  have k := Nat.mul_lt_mul_of_pos_right h hd
  have t := Nat.mul_le_mul_left (y^2) hx
  rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm (y^2) (x^2)]
  rw [Nat.mul_comm (y^2) (x^2)] at t
  omega

private theorem mul3 {a b c d e f : Nat} (h₁ : a < b) (h₂ : c < d)
    (h₃ : e < f) : a * c * e < b * d * f :=
  Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h₁ h₂) h₃

theorem normalized {x y : Nat} (hx : 4 ≤ x) (hxy : x < y) :
    y^7*(x * (x^2-1) * (x^2-4) * (x^2-9)) < x^7*(y * (y^2-1) * (y^2-4) * (y^2-9)) := by
  have h16 : 16 ≤ x^2 := Nat.pow_le_pow_left hx 2
  have h := mul3 (factor_lt (d := 1) (by omega : 1 ≤ x^2) hxy (by decide))
    (factor_lt (d := 4) (by omega : 4 ≤ x^2) hxy (by decide))
    (factor_lt (d := 9) (by omega : 9 ≤ x^2) hxy (by decide))
  have ht := Nat.mul_lt_mul_of_pos_left h (show 0 < x*y from Nat.mul_pos (by omega) (by omega))
  calc
    _ = x*y*(y^2*(x^2-1)*(y^2*(x^2-4))*(y^2*(x^2-9))) := by grind
    _ < x*y*(x^2*(y^2-1)*(x^2*(y^2-4))*(x^2*(y^2-9))) := ht
    _ = _ := by grind

theorem block_loss {x : Nat} (hx : 4 ≤ x) :
    (x * (x^2-1) * (x^2-4) * (x^2-9)) ≤ x^7 ∧ x^7 ≤ (x * (x^2-1) * (x^2-4) * (x^2-9)) + 14*x^5 := by
  have h16 : 16 ≤ x^2 := Nat.pow_le_pow_left hx 2
  have e1 := Nat.sub_add_cancel (show 1 ≤ x^2 by omega)
  have e4 := Nat.sub_add_cancel (show 4 ≤ x^2 by omega)
  have e9 := Nat.sub_add_cancel (show 9 ≤ x^2 by omega)
  have h36 : 36*x ≤ 49*x^3 := by
    have hh := Nat.mul_le_mul_right x (show 36 ≤ 49*x^2 by omega)
    grind
  have h49 : 49*x^3 ≤ 14*x^5 := by
    have hh := Nat.mul_le_mul_right (x^3) (show 49 ≤ 14*x^2 by omega)
    grind
  have id : (x * (x^2-1) * (x^2-4) * (x^2-9)) + 14*x^5 + 36*x = x^7 + 49*x^3 := by
    grind
  omega

theorem ratio_power {a b x y : Nat} (hx : 4 ≤ x) (hxy : x < y) (ha : 0 < a)
    (hb : b ≤ 60) (prod : a * (y * (y^2-1) * (y^2-4) * (y^2-9)) = b * (x * (x^2-1) * (x^2-4) * (x^2-9))) :
    a*y^7 < b*x^7 ∧ b*x^7 ≤ a*y^7 + 840*x^5 := by
  constructor
  · have h := Nat.mul_lt_mul_of_pos_left (normalized hx hxy) ha
    apply Nat.lt_of_mul_lt_mul_right (a := (x * (x^2-1) * (x^2-4) * (x^2-9)))
    calc
      _ = a*(y^7*(x * (x^2-1) * (x^2-4) * (x^2-9))) := by grind
      _ < a*(x^7*(y * (y^2-1) * (y^2-4) * (y^2-9))) := h
      _ = x^7*(a*(y * (y^2-1) * (y^2-4) * (y^2-9))) := by grind
      _ = x^7*(b*(x * (x^2-1) * (x^2-4) * (x^2-9))) := by rw [prod]
      _ = _ := by grind
  · have hx' := Nat.mul_le_mul_left b (block_loss hx).2
    rw [Nat.mul_add, ← prod] at hx'
    have hy' := Nat.mul_le_mul_left a (block_loss (show 4 ≤ y by omega)).1
    have hb' := Nat.mul_le_mul_right (14*x^5) hb
    have e : 60*(14*x^5)=840*x^5 := by grind
    omega

private theorem seventh_drop {u v d : Nat} (h : u^7 ≤ v^7 + d) :
    v^6 * (u-v) ≤ d := by
  by_cases hle : u ≤ v
  · rw [Nat.sub_eq_zero_of_le hle, Nat.mul_zero]
    exact Nat.zero_le _
  have haux := Nat.mul_le_mul_right u (Nat.pow_le_pow_left (Nat.le_of_not_ge hle) 6)
  have e : v^6*v = v^7 := by grind
  have f : u^6*u = u^7 := by grind
  rw [Nat.mul_sub]
  omega

theorem root_strip {a b t S X Y : Nat}
    (ha : 0 < a) (hs : 0 < S) (hx : 0 < X) (hxy : X < Y)
    (hr : a*Y^7 < b*X^7 ∧ b*X^7 ≤ a*Y^7 + 840*X^5)
    (hl : a*t^7 ≤ b*S^7) (hu : b*S^7 < a*(t+1)^7) :
    S*Y < t*X + X ∧ X*(t*X - S*Y) ≤ 840*S := by
  constructor
  · have h₁ : a*(S*Y)^7 < a*((t+1)*X)^7 := by
      calc
        _ = (a*Y^7)*S^7 := by rw [Nat.mul_pow]; grind
        _ < (b*X^7)*S^7 := Nat.mul_lt_mul_of_pos_right hr.1 (Nat.pow_pos hs)
        _ = b*S^7*X^7 := by grind
        _ < a*(t+1)^7*X^7 := Nat.mul_lt_mul_of_pos_right hu (Nat.pow_pos hx)
        _ = _ := by rw [Nat.mul_pow]; grind
    have h₂ : S*Y < (t+1)*X := by
      apply Nat.lt_of_not_ge
      intro h
      exact Nat.not_le_of_gt h₁ (Nat.mul_le_mul_left a (Nat.pow_le_pow_left h 7))
    rw [Nat.add_mul, Nat.one_mul] at h₂
    exact h₂
  · have h₁ : (t*X)^7 ≤ (S*Y)^7 + 840*X^5*S^7 := by
      apply Nat.le_of_mul_le_mul_left _ ha
      calc
        _ = a*t^7*X^7 := by rw [Nat.mul_pow];grind
        _ ≤ b*S^7*X^7 := Nat.mul_le_mul_right (X^7) hl
        _ = b*X^7*S^7 := by grind
        _ ≤ (a*Y^7 + 840*X^5)*S^7 := Nat.mul_le_mul_right (S^7) hr.2
        _ = a*(S*Y)^7 + 1*(840*X^5*S^7) := by rw [Nat.mul_pow];grind
        _ ≤ a*(S*Y)^7 + a*(840*X^5*S^7) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ ha) _
        _ = _ := by rw [Nat.mul_add]
    have h₂ := Nat.pow_le_pow_left (Nat.mul_le_mul_left S (Nat.le_of_lt hxy)) 6
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.pow_pos (n:=6) hs) (Nat.pow_pos (n:=5) hx))
    calc
      _ = (S*X)^6*(t*X-S*Y) := by rw [Nat.mul_pow];grind
      _ ≤ (S*Y)^6*(t*X-S*Y) := Nat.mul_le_mul_right _ h₂
      _ ≤ 840*X^5*S^7 := seventh_drop h₁
      _ = _ := by grind

private theorem reduced_strip {S t g q p : Nat} (hg : 0 < g)
    (strip : S*(g*p) < t*(g*q) + g*q ∧ g*q*(t*(g*q)-S*(g*p)) ≤ 840*S) :
    S*p ≤ t*q+q ∧ g^2*(q*(t*q-S*p)) ≤ 840*S := by
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hg
    calc
      _ = S*(g*p) := by grind
      _ ≤ t*(g*q) + g*q := Nat.le_of_lt strip.1
      _ = _ := by grind
  · calc
      _ = (g*q)*(g*(t*q-S*p)) := by grind
      _ = (g*q)*(t*(g*q)-S*(g*p)) := by
        rw [Nat.mul_sub, Nat.mul_left_comm g t q, Nat.mul_left_comm g S p]
      _ ≤ _ := strip.2

private theorem tiny {S d q g : Nat} (hg : 2^40 < g) (hq : 2^40*q^2 < S)
    (h : g^2*(q*d) ≤ 840*S) :
    2^35*q*(d+2*q) < S := by
  have k := Nat.mul_le_mul_right (q*d) (Nat.pow_le_pow_left (Nat.le_of_lt hg) 2)
  have k' : 1208925819614629174706176*(q*d) ≤ 840*S := Nat.le_trans k h
  have e : 2^35*q*(d+2*q) = 34359738368*(q*d)+68719476736*q^2 := by grind
  omega

private theorem close_both {S t u v p q : Nat}
    (hl : u*S ≤ v*t+v) (hr : v*t ≤ u*S+v) (hp : S*p ≤ t*q+q) :
    S*(u*q-v*p) ≤ v*((t*q-S*p)+2*q) ∧
    S*(v*p-u*q) ≤ v*((t*q-S*p)+2*q) := by
  have h₁ := Nat.mul_le_mul_right q hl
  have h₂ := Nat.mul_le_mul_right q hr
  have h₃ := Nat.mul_le_mul_left v hp
  have h₄ := Nat.mul_le_mul_left v (show t*q ≤ S*p+(t*q-S*p) by omega)
  have h₅ := Nat.zero_le (v*(t*q-S*p))
  have e₁ : (v*t+v)*q = v*t*q+v*q := by grind
  have e₂ : (u*S+v)*q = u*S*q+v*q := by grind
  have e₃ : v*(t*q+q)=v*t*q+v*q := by grind
  have e₄ : v*(S*p+(t*q-S*p)) = v*(S*p) + v*(t*q-S*p) := by rw [Nat.mul_add]
  have e₅ : v*(t*q)=v*t*q := by grind
  have e₆ : S*(u*q)=u*S*q := by grind
  have e₇ : S*(v*p)=v*(S*p) := by grind
  have e₈ : v*((t*q-S*p)+2*q) = v*(t*q-S*p) + 2*(v*q) := by grind
  rw [Nat.mul_sub, Nat.mul_sub]
  omega

private theorem contradiction_step {q v S d e : Nat} (hv : 0 < v)
    (h : 2^35*q*d < S) (he : S*e ≤ v*d) : 2^35*q*e < v := by
  apply Nat.lt_of_mul_lt_mul_left (a := S)
  calc
    _ = 2^35*q*(S*e) := by grind
    _ ≤ 2^35*q*(v*d) := Nat.mul_le_mul_left _ he
    _ = v*(2^35*q*d) := by grind
    _ < v*S := Nat.mul_lt_mul_of_pos_left h hv
    _ = _ := Nat.mul_comm _ _

/-- Once the arithmetic data and the denominator bounds are supplied,
    the length-seven product equation is impossible at these centers. -/
theorem exclude {a b t S u v g p q : Nat} (ha : 0 < a) (hb : b ≤ 60)
    (hx : 4 ≤ g*q) (hxy : g*q < g*p)
    (hg : 2^40 < g) (hq : 2^40*q^2 < S)
    (hv : S ≤ v^2) (sep : (∀ p q : Nat, 0 < q → q < v →
      v ≤ 2^35*q*(u*q-v*p) ∨ v ≤ 2^35*q*(v*p-u*q)))
    (lo : a*t^7 ≤ b*S^7) (hi : b*S^7 < a*(t+1)^7)
    (h₁ : u*S ≤ v*t+v) (h₂ : v*t ≤ u*S+v) :
    a*((g*p) * ((g*p)^2-1) * ((g*p)^2-4) * ((g*p)^2-9)) ≠ b*((g*q) * ((g*q)^2-1) * ((g*q)^2-4) * ((g*q)^2-9)) := by
  intro prod
  have hs : 0 < S := Nat.lt_of_le_of_lt (Nat.zero_le _) hq
  have hqp : 0 < q := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he,Nat.mul_zero] at hx
    omega
  have hqv : q < v := by
    apply Nat.lt_of_not_ge
    intro h
    have h' := Nat.pow_le_pow_left h 2
    omega
  have hvp := Nat.lt_trans hqp hqv
  have pr := ratio_power hx hxy ha hb prod
  have st := root_strip ha hs (show 0 < g*q by omega) hxy pr lo hi
  have red := reduced_strip (show 0 < g by omega) st
  have small := tiny hg hq red.2
  have clos := close_both h₁ h₂ red.1
  rcases sep p q hqp hqv with h | h
  · exact Nat.not_le_of_gt (contradiction_step hvp small clos.1) h
  · exact Nat.not_le_of_gt (contradiction_step hvp small clos.2) h

theorem band_bounds {N s h L U P g q : Nat}
    (band : (s ≤ N ∧ 40*N+h < L*s ∧ 40*N+(h+U*(N-s))*2 < P*N))
    (hl : 2^L ≤ g*q) (hu : g*q < 2^U)
    (grid : q^N ≤ 2^h*(g*q)^(N-s)) :
    2^40 < g ∧ 2^40*q^2 < 2^P := by
  have hx : 0 < g*q := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hl
  constructor
  · have h₁ : (g*q)^s ≤ g^N*2^h := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=N-s) hx)
      calc
        _ = (g*q)^N := by rw [← Nat.pow_add, Nat.sub_add_cancel band.1]
        _ = g^N*q^N := Nat.mul_pow _ _ _
        _ ≤ g^N*(2^h*(g*q)^(N-s)) := Nat.mul_le_mul_left _ grid
        _ = _ := by ac_rfl
    apply Nat.lt_of_not_ge
    intro hg
    have contra : (2:Nat)^(L*s) ≤ 2^(40*N+h) := by
      calc
        _ = ((2:Nat)^L)^s := Nat.pow_mul _ _ _
        _ ≤ (g*q)^s := Nat.pow_le_pow_left hl s
        _ ≤ g^N*2^h := h₁
        _ ≤ (2^40)^N*2^h := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hg N)
        _ = _ := by rw [← Nat.pow_mul, ← Nat.pow_add]
    exact Nat.not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) band.2.1) contra
  · have hm : q^N ≤ 2^(h+U*(N-s)) := by
      rw [Nat.pow_add, Nat.pow_mul]
      exact Nat.le_trans grid (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt hu) _))
    have hlt : (2^40*q^2)^N < (2^P)^N := by
      calc
        _ = (2^40)^N*(q^N)^2 := by
          rw [Nat.mul_pow, ← Nat.pow_mul q 2 N, Nat.mul_comm 2 N, Nat.pow_mul q N 2]
        _ ≤ (2^40)^N*(2^(h+U*(N-s)))^2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm 2)
        _ = 2^(40*N+(h+U*(N-s))*2) := by rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
        _ < 2^(P*N) := Nat.pow_lt_pow_right (by decide) band.2.2
        _ = _ := Nat.pow_mul _ _ _
    apply Nat.lt_of_not_ge
    exact fun k => Nat.not_le_of_gt hlt (Nat.pow_le_pow_left k N)

theorem low_band : (1 ≤ 40 ∧ 40*40+638 < 4800*1 ∧ 40*40+(638+220000000*(40-1))*2 < 432000128*40) :=
  ⟨by decide, by decide, by decide⟩

theorem high_band : (1153 ≤ 8100 ∧ 40*8100+30002429 < 220000000*1153 ∧ 40*8100+(30002429+(251840000+1)*(8100-1153))*2 < 432000128*8100) :=
  ⟨by decide, by decide, by decide⟩

theorem exclude_in_band {N s h L U P a b t u v g p q r k : Nat}
    (band : (s ≤ N ∧ 40*N+h < L*s ∧ 40*N+(h+U*(N-s))*2 < P*N)) (hl : 2^L ≤ g*q) (hu : g*q < 2^U)
    (grid : q^N ≤ 2^h*(g*q)^(N-s))
    (ha : 0 < a) (hb : b ≤ 60) (hx : 4 ≤ g*q) (hxy : g*q < g*p)
    (hv : 2^P ≤ v^2) (hk : 0 < k) (hbk : k+2 ≤ 2^35)
    (cf : (∃ ds : List Nat, (∀ a ∈ ds, 0 < a ∧ a+2 ≤ 2^35) ∧
        (let c := ds.foldr (fun a (c : Nat × Nat) => (c.2, c.1+a*c.2)) (0,1)
         u = r*c.1 + (1+k*r)*c.2 ∧ v = 1*c.1+k*c.2)))
    (lo : a*t^7 ≤ b*(2^P)^7) (hi : b*(2^P)^7 < a*(t+1)^7)
    (h₁ : u*2^P ≤ v*t+v) (h₂ : v*t ≤ u*2^P+v) :
    a*((g*p) * ((g*p)^2-1) * ((g*p)^2-4) * ((g*p)^2-9)) ≠ b*((g*q) * ((g*q)^2-1) * ((g*q)^2-4) * ((g*q)^2-9)) := by
  have bounds := band_bounds band hl hu grid
  exact exclude ha hb hx hxy bounds.1 bounds.2 hv (separation_from_chain hk hbk cf) lo hi h₁ h₂

theorem shift_endpoint {n E : Nat} (he : 3 ≤ E) (h : n ≤ 2^E) :
    n+4 < 2^(E+1) := by
  have h₀ : 8 ≤ 2^E := Nat.pow_le_pow_right (by decide : 0 < 2) he
  rw [Nat.pow_succ]
  omega

theorem from_product {N s c H g q p : Nat} (hH : c+(N-s) = H) (hg : 0 < g) (hq : Nat.gcd q p = 1)
    (lt : g*p < 2*(g*q)) (h : ∃ R U : Nat, 0 < R ∧ R ≤ 2^c * (g*p)^(N-s) ∧ (g*p)^N * R = (g*q)^N * U) :
    q^N ≤ 2^H*(g*q)^(N-s) := by
  rw [← hH]
  obtain ⟨R,U,hr,hrb,he⟩ := h
  rw [Nat.mul_pow,Nat.mul_pow g q, Nat.mul_assoc, Nat.mul_assoc (g^N) (q^N)] at he
  have he' := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hg) he
  have hdiv : q^N ∣ p^N*R := ⟨U,he'⟩
  have h₁ := Nat.gcd_eq_left hdiv
  rw [Nat.gcd_mul_right_right_of_gcd_eq_one (Nat.pow_gcd_pow_of_gcd_eq_one hq)] at h₁
  calc
    q^N ≤ R := Nat.le_of_dvd hr (Nat.gcd_eq_left_iff_dvd.mp h₁)
    _ ≤ 2^c * (g*p)^(N-s) := hrb
    _ ≤ 2^c * (2*(g*q))^(N-s) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt lt) _)
    _ = _ := by rw [Nat.mul_pow, ← Nat.mul_assoc, ← Nat.pow_add]

private theorem combine {P L B E m n : Nat}
    (lower : (1 ≤ 40 ∧ 40*40+638 < L*1 ∧ 40*40+(638+B*(40-1))*2 < P*40))
    (upper : (1153 ≤ 8100 ∧ 40*8100+30002429 < B*1153 ∧ 40*8100+(30002429+(E+1)*(8100-1153))*2 < P*8100))
    (sm :
      let ratios : List (Nat × Nat) :=
        [(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
         (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)]
      let F := (fun x : Nat => x * (x^2-1) * (x^2-4) * (x^2-9))
      ∀ a b, (a,b) ∈ ratios → ∀ X Y, 4 ≤ X → X+7 ≤ Y → Y < 2*X → X < 2^L → a*F Y ≠ b*F X)
    (pd :
      let ratios : List (Nat × Nat) :=
        [(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
         (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)]
      let F := (fun x : Nat => x * (x^2-1) * (x^2-4) * (x^2-9))
      ∀ a b, (a,b) ∈ ratios → ∀ X Y, 4 ≤ X → X+7 ≤ Y → Y < 2*X → 2^L ≤ X → X < 2^(E+1) → a*F Y = b*F X →
        (X < 2^B → ∃ R U : Nat, 0 < R ∧ R ≤ 2^599 * Y^(40-1) ∧ Y^40 * R = X^40 * U) ∧
        (2^B ≤ X → ∃ R U : Nat, 0 < R ∧ R ≤ 2^29995482 * Y^(8100-1153) ∧ Y^8100 * R = X^8100 * U))
    (cfinput :
      let ratios : List (Nat × Nat) :=
        [(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
         (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)]
      ∀ a b, (a,b) ∈ ratios → ∃ t u v r k : Nat, 2^P ≤ v^2 ∧ 0 < k ∧ k+2 ≤ 2^35 ∧
        (∃ ds : List Nat, (∀ a ∈ ds, 0 < a ∧ a+2 ≤ 2^35) ∧
              (let c := ds.foldr (fun a (c : Nat × Nat) => (c.2, c.1+a*c.2)) (0,1)
               u = r*c.1 + (1+k*r)*c.2 ∧ v = 1*c.1+k*c.2)) ∧ a*t^7 ≤ b*(2^P)^7 ∧ b*(2^P)^7 < a*(t+1)^7 ∧
        u*2^P ≤ v*t+v ∧ v*t ≤ u*2^P+v)
    (he : 3 ≤ E) (limit : n ≤ 2^E) (gap : n+7 ≤ m) : lcmInterval m 7 ≠ lcmInterval n 7 := by
  intro same
  obtain ⟨a,b,hab,ha,hb,eq⟩ := transfer gap same
  obtain ⟨t,u,v,r,k,hv,hk,hbk,cf,lo,hi,h₁,h₂⟩ := cfinput a b hab
  have small := sm a b hab
  have poly := pd a b hab
  have hx : 4 ≤ n+4 := by omega
  have hxy : n+4 < m+4 := by omega
  have hd : n+4+7 ≤ m+4 := by omega
  have lt : m+4 < 2*(n+4) := by
    apply Nat.lt_of_not_ge
    intro h
    have hr := (ratio_power hx hxy ha hb eq).1
    have h₃ := Nat.pow_le_pow_left h 7
    rw [Nat.mul_pow] at h₃
    have h₄ := Nat.mul_le_mul_right ((n+4)^7) hb
    have h₅ := Nat.mul_le_mul_right ((m+4)^7) ha
    rw [Nat.one_mul] at h₅
    omega
  by_cases hL : 2^L ≤ n+4
  · have hT := shift_endpoint he limit
    have hw := poly _ _ hx hd lt hL hT eq
    let g := Nat.gcd (n+4) (m+4)
    let q := (n+4)/g
    let p := (m+4)/g
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
    have hq : Nat.gcd q p = 1 := Nat.gcd_div_gcd_div_gcd_of_pos_left (by omega)
    have ex : g*q = n+4 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have ey : g*p = m+4 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    rw [← ex, ← ey] at hxy lt eq hw
    rw [← ex] at hx hL hT
    by_cases hB : 2^B ≤ g*q
    · have row := from_product (H:=30002429) (c:=29995482) (N:=8100) (s:=1153) (by decide) hg hq lt (hw.2 hB)
      exact exclude_in_band upper hB hT row
        ha hb hx hxy hv hk hbk cf lo hi h₁ h₂ eq
    · have hB' := Nat.lt_of_not_ge hB
      have row := from_product (H:=638) (c:=599) (N:=40) (s:=1) (by decide) hg hq lt (hw.1 hB')
      exact exclude_in_band lower hL hB' row
        ha hb hx hxy hv hk hbk cf lo hi h₁ h₂ eq
  · exact small _ _ hx hd lt (Nat.lt_of_not_ge hL) eq

def H1 : Prop :=
  let ratios : List (Nat × Nat) :=
    [(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
     (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)]
  let F := (fun x : Nat => x * (x^2-1) * (x^2-4) * (x^2-9))
  ∀ a b, (a,b) ∈ ratios → ∀ X Y, 4 ≤ X → X+7 ≤ Y → Y < 2*X → X < 2^4800 → a*F Y ≠ b*F X

def H2 : Prop :=
  let ratios : List (Nat × Nat) :=
    [(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
     (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)]
  let F := (fun x : Nat => x * (x^2-1) * (x^2-4) * (x^2-9))
  ∀ a b, (a,b) ∈ ratios → ∀ X Y, 4 ≤ X → X+7 ≤ Y → Y < 2*X → 2^4800 ≤ X → X < 2^(251840000+1) → a*F Y = b*F X →
    (X < 2^220000000 → ∃ R U : Nat, 0 < R ∧ R ≤ 2^599 * Y^(40-1) ∧ Y^40 * R = X^40 * U) ∧
    (2^220000000 ≤ X → ∃ R U : Nat, 0 < R ∧ R ≤ 2^29995482 * Y^(8100-1153) ∧ Y^8100 * R = X^8100 * U)

def H3 : Prop :=
  let ratios : List (Nat × Nat) :=
    [(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
     (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)]
  ∀ a b, (a,b) ∈ ratios → ∃ t u v r k : Nat, 2^432000128 ≤ v^2 ∧ 0 < k ∧ k+2 ≤ 2^35 ∧
    (∃ ds : List Nat, (∀ a ∈ ds, 0 < a ∧ a+2 ≤ 2^35) ∧
          (let c := ds.foldr (fun a (c : Nat × Nat) => (c.2, c.1+a*c.2)) (0,1)
           u = r*c.1 + (1+k*r)*c.2 ∧ v = 1*c.1+k*c.2)) ∧ a*t^7 ≤ b*(2^432000128)^7 ∧ b*(2^432000128)^7 < a*(t+1)^7 ∧
    u*2^432000128 ≤ v*t+v ∧ v*t ≤ u*2^432000128+v

def H4 : Prop :=
  ∀ m n : Nat, 2^251840000 < n → n+7 ≤ m → lcmInterval m 7 ≠ lcmInterval n 7

/-- Only the first three inputs are needed in the finite range. -/
theorem length_seven_through (sm : H1) (pd : H2) (cfinput : H3)
    {n m : Nat} (limit : n ≤ 2^251840000) (gap : n+7 ≤ m) :
    lcmInterval m 7 ≠ lcmInterval n 7 :=
  combine (P:=432000128) (L:=4800) (B:=220000000) (E:=251840000)
    low_band high_band sm pd cfinput (by decide) limit gap

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3.H2 := by
  intro sm pd cf rest m n gap
  rcases le_or_gt n (2^251840000) with low | high
  · exact length_seven_through sm pd cf low gap
  · exact rest m n high gap

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2
