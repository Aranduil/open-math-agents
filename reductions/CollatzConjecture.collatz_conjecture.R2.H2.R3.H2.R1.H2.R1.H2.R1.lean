import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R3_H2_R1_H2_R1

/-! An arbitrary-length paired valuation-two / valuation-one inverse corridor gives an explicit smaller common-tail candidate. It excludes entire ternary rays and constrains every later ordinary endpoint, while retaining all inherited minimum, escape, and ratio hypotheses. -/
-- Credit: @TheBeems

namespace OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R3_H2_R1_H2_R1_H2_R1
open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R2

private theorem halve (f : ℕ→ℕ) (fe : ∀ x,x%2=0→f x=x/2) (x : ℕ) : f (2*x)=x := by
  rw [fe _ (by omega)]; omega

private theorem halve_pow (f : ℕ→ℕ) (fe : ∀ x,x%2=0→f x=x/2) (e x : ℕ) :
    f^[e] (2^e*x)=x := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Function.iterate_succ_apply,show 2^(e+1)*x=2*(2^e*x) by rw [pow_succ]; ring,halve f fe,ih]

private theorem block_raw (f : ℕ→ℕ) (fe : ∀ x,x%2=0→f x=x/2)
    (fo : ∀ x,x%2=1→f x=3*x+1) (x y e : ℕ) (hx : x%2=1) (h : 3*x+1=2^e*y) :
    f^[e+1] x=y := by
  rw [Function.iterate_succ_apply,fo _ hx,h,halve_pow f fe]

private theorem ones_chain (f : ℕ→ℕ) (fe : ∀ x,x%2=0→f x=x/2)
    (fo : ∀ x,x%2=1→f x=3*x+1) (k q : ℕ) (hq : 0 < q) :
    f^[2*k] (2^k*q-1)=3^k*q-1 := by
  induction k generalizing q with
  | zero => simp
  | succ k ih =>
    have hq' : 0 < 2^k*q := by positivity
    let x := 2^k*q
    have hx : 0 < x := hq'
    have heq : 2^(k+1)*q-1=2*x-1 := by unfold x; rw [pow_succ]; ring_nf
    have hodd : (2*x-1)%2=1 := by omega
    have h1 : f (2*x-1)=2*(3*x-1) := by rw [fo _ hodd]; omega
    have h2 : f (2*(3*x-1))=3*x-1 := by rw [fe _ (by omega)]; omega
    have hstep : f^[2] (2*x-1)=3*x-1 := by
      rw [show (2:ℕ)=1+1 by decide,Function.iterate_add_apply,Function.iterate_one,h1,h2]
    have hnext : 3*x-1=2^k*(3*q)-1 := by unfold x; ring_nf
    have hfin : 3^(k+1)*q-1=3^k*(3*q)-1 := by rw [pow_succ]; ring_nf
    rw [show 2*(k+1)=2*k+2 by omega,Function.iterate_add_apply,heq,hstep,hnext,ih (3*q) (by omega),hfin]

/-- Raw valuation-two corridor; the last quotient need not be odd. -/
private theorem twos_chain (f : ℕ→ℕ) (fe : ∀ x,x%2=0→f x=x/2)
    (fo : ∀ x,x%2=1→f x=3*x+1) (r q : ℕ) :
    f^[3*r] (4^r*q+1)=3^r*q+1 := by
  induction r generalizing q with
  | zero => simp
  | succ r ih =>
    let x := 4^r*q
    have heq : 4^(r+1)*q+1=4*x+1 := by unfold x; rw [pow_succ]; ring
    have hstep : f^[3] (4*x+1)=3*x+1 := by
      exact block_raw f fe fo _ _ 2 (by omega) (by norm_num; ring)
    have hnext : 3*x+1=4^r*(3*q)+1 := by unfold x; ring
    have hfin : 3^(r+1)*q+1=3^r*(3*q)+1 := by rw [pow_succ]; ring
    rw [show 3*(r+1)=3*r+3 by omega,Function.iterate_add_apply,heq,hstep,hnext,ih (3*q),hfin]

/-- A two-run actual raw predecessor, not merely an arithmetic realization.
    The common endpoint may occur anywhere in the reference orbit. -/
private theorem paired_corridor_gate (f : ℕ→ℕ) (fe : ∀ x,x%2=0→f x=x/2)
    (fo : ∀ x,x%2=1→f x=3*x+1) (n i r k u v : ℕ)
    (hk : 0<k) (hv : 0<v)
    (hx : f^[i] n=3^r*u+1) (hy : 4^r*u+2=3^k*v)
    (hmin : ∀ m : ℕ, 0 < m → ∀ a b : ℕ, f^[a] m = f^[b] n → n ≤ m) :
    n+1≤2^k*v := by
  let p := 2^k*v-1
  have hpow : 2≤2^k := by
    cases k with
    | zero => omega
    | succ j =>
      rw [pow_succ]
      have hp : 0<2^j := by positivity
      omega
  have hmul := Nat.mul_le_mul_left (2^k) (show 1≤v by omega)
  simp only [Nat.mul_one] at hmul
  have hp : 0<p := by dsimp [p]; omega
  have hone : f^[2*k] p=4^r*u+1 := by
    dsimp [p]
    rw [ones_chain f fe fo k v hv]
    omega
  have hjoin : f^[3*r+2*k] p=f^[i] n := by
    rw [Function.iterate_add_apply,hone,twos_chain f fe fo r u,hx]
  have ht := hmin p hp _ _ hjoin
  dsimp [p] at ht
  omega

def H1 : Prop :=
  ∀ n : ℕ, 1000 ≤ n → n%32=31 →
    n%3=1 → n%3072 ∉ [79, 223, 271, 319, 463, 607, 655, 847, 895, 991, 1039, 1087, 1231, 1279, 1375, 1423, 1615, 1759, 1807, 1855, 1999, 2143, 2191, 2383, 2431, 2527, 2575, 2623, 2767, 2911, 2959] →
    (∀ i : ℕ, 1000 ≤ collatzStep^[i] n) →
    Function.Injective (fun i : ℕ => collatzStep^[i] n) →
    (∀ a : ℕ, ∃ t : ℕ, ∀ k ≥ t, a ≤ collatzStep^[k] n) →
    (∀ u : ℕ, 0 < u → ∀ i j : ℕ, collatzStep^[i] u=collatzStep^[j] n → n ≤ u) →
    (∀ i k u : ℕ, 0<u → collatzStep^[i] n+1=2^(k+2)*u →
      (3^k*u)%4=1 → 2*(n+1)≤collatzStep^[i] n+1) →
    n%9=1 →
    (∀ i r k u v : ℕ, 0<k → 0<v → collatzStep^[i] n=3^r*u+1 →
      4^r*u+2=3^k*v → n+1≤2^k*v) →
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n%2=0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n%2=1)).card
      3001^o < 2^e*1000^o

def H2 : Prop :=
  ∀ n : ℕ, 1000 ≤ n → n%32=31 →
    n%3=1 → n%3072 ∉ [79, 223, 271, 319, 463, 607, 655, 847, 895, 991, 1039, 1087, 1231, 1279, 1375, 1423, 1615, 1759, 1807, 1855, 1999, 2143, 2191, 2383, 2431, 2527, 2575, 2623, 2767, 2911, 2959] →
    (∀ i : ℕ, 1000 ≤ collatzStep^[i] n) →
    Function.Injective (fun i : ℕ => collatzStep^[i] n) →
    (∀ a : ℕ, ∃ t : ℕ, ∀ k ≥ t, a ≤ collatzStep^[k] n) →
    (∀ u : ℕ, 0 < u → ∀ i j : ℕ, collatzStep^[i] u=collatzStep^[j] n → n ≤ u) →
    (∀ i k u : ℕ, 0<u → collatzStep^[i] n+1=2^(k+2)*u →
      (3^k*u)%4=1 → 2*(n+1)≤collatzStep^[i] n+1) →
    n%9=7 →
    (∀ i r k u v : ℕ, 0<k → 0<v → collatzStep^[i] n=3^r*u+1 →
      4^r*u+2=3^k*v → n+1≤2^k*v) →
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n%2=0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n%2=1)).card
      3001^o < 2^e*1000^o

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn h32 h3 hbad hh hi he hmin hg
  have hgate : ∀ i r k u v : ℕ, 0<k → 0<v → collatzStep^[i] n=3^r*u+1 →
      4^r*u+2=3^k*v → n+1≤2^k*v := by
    intro i r k u v hk hv hx hy
    exact paired_corridor_gate collatzStep (fun _ h=>collatzStep_even h)
       (fun _ h=>collatzStep_odd h) n i r k u v hk hv hx hy hmin
  have h9 : n%9≠4 := by
    intro hm
    let t := n/9
    have ht : n=9*t+4 := by dsimp [t]; omega
    have hs := hgate 0 1 1 (3*t+1) (4*t+2) (by omega) (by omega)
      (by simp [ht]; omega) (by norm_num; omega)
    norm_num at hs
    omega
  by_cases hres : n%9=1
  · exact h1 n hn h32 h3 hbad hh hi he hmin hg hres hgate
  · have hres' : n%9=7 := by omega
    exact h2 n hn h32 h3 hbad hh hi he hmin hg hres' hgate

end OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R3_H2_R1_H2_R1_H2_R1
