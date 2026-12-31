import OMAReductions.R_mo_461569_R1_H1_R2
import Mathlib

-- Credit: @PythonProgrammer77
-- Source: https://mathoverflow.net/questions/461569
-- Continuing the ending-25 reduction by @RobVanProd, @Aranduil and @retiredrats.
namespace OMA.R_mo_461569_R1_H1_R2_H2_R1

-- Weighted size and a divisibility invariant for
-- B' = B + x²C, C' = B, W = kB - x²C.
private theorem iterate_bound (k r a : ℕ) (big : 10^(2*r) < k)
    (dv : 10^(2*r) ∣ k) (eq : k*(k+1) = 10^a + 10^(2*r)) (n : ℕ) :
    ∃ B C W : ℕ, 0 < B ∧ 0 < W ∧ k*B = 10^(2*r)*C+W ∧
      B+10^r*C ≤ (10^r+1)^n ∧
      ∀ t ≤ a, t ≤ 2*r*(n+1) → 10^t ∣ W := by
  induction n with
  | zero =>
    refine ⟨1,0,k,by decide,by omega,by simp,by simp,?_⟩
    intro t _ ht
    exact (pow_dvd_pow 10 (by simpa using ht : t ≤ 2*r)).trans dv
  | succ n ih =>
    obtain ⟨B,C,W,hB,hW,hk,hs,hdiv⟩ := ih
    have gt : 10^(2*r)*B < k*(B+10^(2*r)*C) :=
      (Nat.mul_lt_mul_of_pos_right big hB).trans_le (Nat.mul_le_mul_left k (by omega))
    obtain ⟨W',hw'⟩ := Nat.exists_eq_add_of_le gt.le
    have key : W' + k*W = 10^a * B := by
      calc
        _ = (k * (B + 10^(2*r)*C) + k*W) - 10^(2*r)*B := by rw [hw']; omega
        _ = (10^a + 10^(2*r))*B - 10^(2*r)*B := by
          rw [← eq,← Nat.mul_add,show B+10^(2*r)*C+W = (k+1)*B by rw [add_mul,one_mul,hk];omega]
          rw [mul_assoc]
        _ = _ := by rw [add_mul];omega
    refine ⟨B+10^(2*r)*C,B,W',by omega,by omega,hw',?_,?_⟩
    · rw [pow_succ]
      apply le_trans _ (Nat.mul_le_mul_right (10^r+1) hs)
      rw [show 10^(2*r)=(10^r)^2 by rw [mul_comm 2, pow_mul]]
      nlinarith only [Nat.zero_le (10^r*C)]
    · intro t ht hb
      have h₁ := hdiv (t-2*r) (by omega) (by rw [mul_add (2*r) (n+1) 1,mul_one] at hb;omega)
      have h₂ : 10^t ∣ k*W := by
        apply dvd_trans _ (Nat.mul_dvd_mul dv h₁)
        rw [← pow_add]
        exact pow_dvd_pow 10 (by omega)
      apply (Nat.dvd_add_left h₂).mp
      rw [key]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ ht) _

private theorem bin_bound (x n : ℕ) (hx : 0 < x) (hn : 2*n ≤ x) :
    (x+1)^n ≤ 2*x^n := by
  have aux (m : ℕ) (hm : m ≤ x) : (x+1)^m*(x-m) ≤ x^m*x := by
    induction m with
    | zero => simp
    | succ m ih =>
      have q : (x+1)*(x-(m+1)) ≤ (x-m)*x := by
        have e : x-m = x-(m+1)+1 := by omega
        rw [e]
        nlinarith only [show x-(m+1) ≤ x by omega]
      rw [pow_succ,pow_succ x,mul_assoc]
      apply le_trans (Nat.mul_le_mul_left _ q)
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right x (ih (by omega))
  apply Nat.le_of_mul_le_mul_right _ hx
  calc
    _ ≤ (x+1)^n * (2*(x-n)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*((x+1)^n*(x-n)) := by ring
    _ ≤ 2*(x^n*x) := Nat.mul_le_mul_left _ (aux n (by omega))
    _ = _ := by ring

/-- In the unsplit branch the larger exponent grows exponentially in r. -/
theorem exponential (k a r : ℕ) (hr : 0 < r) (par : a%2=1) (ha : 8*r < a)
    (dv : 10^(2*r) ∣ k) (eq : k*(k+1) = 10^a + 10^(2*r)) :
    r*10^r < a := by
  by_contra! small
  let h := a/2
  let n := h/r
  have ah : a = 2*h+1 := by dsimp [h];omega
  have gap : 2*r ≤ 2*h := by omega
  have big : 10^(2*r) < k := by
    by_contra! bad
    have le := Nat.mul_le_mul bad (Nat.succ_le_succ bad)
    have lt := Nat.pow_lt_pow_right (by decide : 1 < 10) (show (2*r)*2 < a by omega)
    rw [pow_mul] at lt
    nlinarith only [eq,le,lt]
  have up : k < 4*10^h := by
    by_contra! bad
    have le := Nat.pow_le_pow_right (by decide : 0 < 10) gap
    have ae : 10^a = (10^h)^2*10 := by
      rw [ah,pow_succ, Nat.mul_comm 2 h, pow_mul]
    rw [Nat.mul_comm 2 h,pow_mul 10 h] at le
    nlinarith only [eq,ae,le,Nat.mul_le_mul bad bad,Nat.zero_le k,
      show 0 < (10^h)^2 by positivity]
  have lo : r*n ≤ h := Nat.mul_div_le h r
  have hi : h < r*n+r := by
    have q : r*n+h%r=h := Nat.div_add_mod h r
    have := Nat.mod_lt h hr
    omega
  have hn : 2*n ≤ 10^r := by
    apply Nat.le_of_mul_le_mul_left _ hr
    rw [show r*(2*n)=2*(r*n) by ring]
    omega
  obtain ⟨B,C,W,_,hw,hk,hs,hd⟩ := iterate_bound k r a big dv eq n
  have upper := hs.trans (bin_bound (10^r) n (by positivity) hn)
  have hb : B ≤ 2*10^(r*n) := by rw [pow_mul];omega
  have lower := Nat.le_of_dvd hw (hd (h+r*n+1) (by omega) (by nlinarith only [hi]))
  rw [pow_succ,pow_add] at lower
  have hlt : k * B < 4*10^h * (2*10^(r*n)) :=
    (Nat.mul_le_mul_left k hb).trans_lt (Nat.mul_lt_mul_of_pos_right up (by positivity))
  nlinarith only [lower,hlt,hk,Nat.zero_le (10^(2*r)*C),Nat.zero_le (10^h*10^(r*n))]

private theorem reduce_power (p m : ℕ) (hp : 1 < p) (hm : 10^m % p = 1) (a : ℕ) :
    10^a ≡ 10^(a%m) [MOD p] := by
  have h : 10^m ≡ 1 [MOD p] := by
    unfold Nat.ModEq
    rw [hm,Nat.mod_eq_of_lt hp]
  have e := (h.pow (a/m)).mul_left (10^(a%m))
  rwa [← pow_mul, ← pow_add,Nat.mod_add_div,one_pow,mul_one] at e

private theorem euler_test (a r k p m : ℕ) (eq : k*(k+1)=10^a+10^(2*r))
    (pr : p.Prime) (big : 2 < p) (per : 10^m%p=1) :
    let v := (1+4*(10^(a%m)+(10^(r%m))^2))%p
    ¬(v ≠ 0 ∧ v^((p-1)/2)%p ≠ 1) := by
  have h := ((reduce_power p m (by omega) per a).add
    ((reduce_power p m (by omega) per r).pow 2)).mul_left 4
  have h' := h.add_left 1
  rw [← pow_mul, Nat.mul_comm r 2, ← eq,
    show 1+4*(k*(k+1)) = (2*k+1)^2 by ring] at h'
  intro v bad
  have hv : (2*k+1)^2%p = v := h'
  by_cases div : p ∣ 2*k+1
  · exact bad.1 (hv.symm.trans (Nat.mod_eq_zero_of_dvd (dvd_pow div (by decide : 2 ≠ 0))))
  have cop := (pr.coprime_iff_not_dvd.mpr div).symm
  have hh := Nat.ModEq.pow_card_sub_one_eq_one pr cop
  have odd := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  apply bad.2
  rw [← hv,← Nat.pow_mod,← pow_mul,show 2*((p-1)/2)=p-1 by omega]
  exact (show (2*k+1)^(p-1)%p = 1%p from hh).trans (Nat.mod_eq_of_lt (by omega))

private theorem pcheck (p : ℕ) (h : (p < 68 ∧ p.Prime) ∨
    (67 < p ∧ p < 68^2 ∧ p.Coprime (Nat.factorial 67))) : p.Prime := by
  rcases h with h|⟨lo,hi,hc⟩
  · exact h.2
  refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
  intro m hm hu hd
  have hs : p.sqrt < 68 := Nat.sqrt_lt.mpr (by rw [← pow_two]; exact hi)
  have g := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega : 0 < m) (by omega : m ≤ 67))
  rw [show p.gcd (Nat.factorial 67) = 1 from hc] at g
  have := Nat.eq_one_of_dvd_one g
  omega

private theorem sharpen (k a r d l : ℕ) (eq : k*(k+1)=10^a+10^(2*r))
    (odd : a%2=1) (old : r%d = a%d) (hd : d%2=0) (hl : 0 < l)
    (F : List (ℕ × List ℕ))
    (pr : (F.all fun z => decide (0 < z.1) && z.2.all fun p =>
        decide (((p < 68 ∧ p.Prime) ∨ (67 < p ∧ p < 68^2 ∧ p.Coprime (Nat.factorial 67))) ∧
          2 < p ∧ 10^(d*l*z.1)%p=1)) = true)
    (cert : (Nat.allLTTR (d*l) fun x _ =>
      if x%2=1 then Nat.allLTTR l (fun y _ =>
        let b := x%d+d*y
        if b=x then true else
        F.any fun z => Nat.allLTTR z.1 fun i _ => Nat.allLTTR z.1 fun j _ =>
          z.2.any fun p =>
            let v := (1+4*(10^(x+d*l*i)+(10^(b+d*l*j))^2))%p
            decide (v ≠ 0 ∧ v^((p-1)/2)%p ≠ 1)) else true) = true) :
    r%(d*l)=a%(d*l) := by
  by_cases h : d = 0
  · simpa [h] using old
  have odd' : a%(d*l)%2=1 := by
    have dv : 2 ∣ d*l := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hd) _
    rwa [Nat.mod_mod_of_dvd _ dv]
  have hit := Nat.allLTTR_eq_true.mp cert (a%(d*l)) (Nat.mod_lt _ (by positivity))
  rw [if_pos odd'] at hit
  have hh := Nat.allLTTR_eq_true.mp hit (r/d%l) (Nat.mod_lt _ hl)
  dsimp only at hh
  rw [Nat.mod_mul_right_mod,← old,← Nat.mod_mul] at hh
  by_contra ne
  rw [if_neg ne] at hh
  obtain ⟨z,hz,ht⟩ := List.any_eq_true.mp hh
  obtain ⟨hzp,hp⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp pr z hz)
  have hzp := of_decide_eq_true hzp
  have hu := Nat.allLTTR_eq_true.mp ht (a/(d*l)%z.1) (Nat.mod_lt _ hzp)
  have hw := Nat.allLTTR_eq_true.mp hu (r/(d*l)%z.1) (Nat.mod_lt _ hzp)
  obtain ⟨p,hp',hv⟩ := List.any_eq_true.mp hw
  have hv' := of_decide_eq_true hv
  rw [← Nat.mod_mul,← Nat.mod_mul] at hv'
  obtain ⟨x,y,w⟩ := of_decide_eq_true (List.all_eq_true.mp hp p hp')
  exact euler_test _ _ _ _ _ eq (pcheck p x) y w hv'

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem mod120 (k a r : ℕ) (eq : k*(k+1)=10^a+10^(2*r)) (par : a%2=1)
    (old : r%24=a%24) : r%120=a%120 := by
  refine sharpen k a r 24 5 eq par old (by decide) (by decide)
    [(1,[31,41,61,211,241,2161,3541]),(3,[19,181,3169])] ?_ ?_
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem mod840 (k a r : ℕ) (eq : k*(k+1)=10^a+10^(2*r)) (par : a%2=1)
    (old : r%120=a%120) : r%840=a%840 := by
  refine sharpen k a r 120 7 eq par old (by decide) (by decide)
    [(1,[29,43,71,127,239,281,421,1933,2689]),(2,[113,337,3361]),
     (3,[19,181,631,1009,2521]),(5,[151,251,401,601,701,1051,1201])] ?_ ?_
  · decide +kernel
  · decide +kernel


/-- Split allocation. The two complementary factors have a prescribed weighted difference. -/
def H1 : Prop :=
  ∀ r t u v : ℕ, 1 < r → Odd r → 0 < t → r < 840*t →
    u*v = 10^(840*t-r)+1 → 2^(2*r)*u+1 ≠ 5^(2*r)*v

/-- Joint allocation. The remaining exponent has an exponential lower bound in r. -/
def H2 : Prop :=
  ∀ r t v : ℕ, 1 < r → Odd r → 0 < t → r*10^r < r+840*t →
    (1+10^(2*r)*v)^2+v ≠ 10^(840*t-3*r)

theorem main : H1 → H2 → OMA.R_mo_461569_R1_H1_R2.H2 := by
  intro h1 h2 k a r large par hr old ha htwo hf eq
  have mm := mod840 k a r eq par (mod120 k a r eq par old)
  have odd : Odd r := Nat.odd_iff.mpr (by omega)
  let t := (a-r)/840
  have ht : a = r+840*t := by unfold t; omega
  have product : k*(k+1) = 10^(2*r)*(10^(840*t-r)+1) := by
    rw [eq,mul_add,mul_one,←pow_add,show 2*r+(840*t-r)=a by omega]
  rcases hf with f|⟨f,wide⟩
  · obtain ⟨u,hu⟩ := htwo
    obtain ⟨v,hv⟩ := f
    have huv : u*v = 10^(840*t-r)+1 := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 10^(2*r) by positivity)
      rw [←product,hv,hu,show (10:ℕ)=2*5 by decide,mul_pow]
      ring
    exact h1 r t u v hr odd (by omega) (by omega) huv (by rw [←hu,hv])
  have hd : 10^(2*r) ∣ k := by
    rw [show (10:ℕ)=2*5 by decide,mul_pow]
    exact ((show Nat.Coprime 2 5 by decide).pow _ _).mul_dvd_of_dvd_of_dvd htwo f
  have exp := exponential k a r (by omega) par wide hd eq
  obtain ⟨u,hu⟩ := hd
  have scaled : u*(k+1) = 10^(2*r)*10^(840*t-3*r)+1 := by
    rw [←pow_add,show 2*r+(840*t-3*r)=840*t-r by omega]
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 10^(2*r) by positivity)
    rwa [←mul_assoc,←hu]
  have up : 0 < u := by
    by_contra! bad
    rw [show u=0 by omega,mul_zero] at hu
    omega
  have d : 10^(2*r) ∣ u*k := dvd_mul_of_dvd_right ⟨u,hu⟩ _
  have sum : 10^(2*r) ∣ (u-1)+u*k := by
    rw [mul_add,mul_one] at scaled
    exact ⟨10^(840*t-3*r), by omega⟩
  obtain ⟨v,hv⟩ := (Nat.dvd_add_left d).mp sum
  have huv : u = 1+10^(2*r)*v := by omega
  apply h2 r t v hr odd (by omega) (by omega)
  rw [←huv]
  have he : 10^(2*r)*(u^2+v)+1 = 10^(2*r)*10^(840*t-3*r)+1 := by
    calc
      _ = u*(k+1) := by rw [hu,huv]; ring
      _ = _ := scaled
  exact Nat.eq_of_mul_eq_mul_left (show 0 < 10^(2*r) by positivity) (Nat.add_right_cancel he)

end OMA.R_mo_461569_R1_H1_R2_H2_R1
