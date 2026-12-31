import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R3_H2_R1_H2_R1

/-! Negative-cycle shadow replay eliminates complete residue classes for
 least common-tail seeds. The −17 cycle supplies a uniform constraint
 at arbitrary later states, for every number of repeated 18-step blocks.
 In the second component an exact 18-step ordinary trace also removes
 a separate residue class. Neither component assumes full convergence. -/
-- Credit: @TheBeems

namespace OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R3_H2_R1_H2_R1_H1_R1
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

private theorem shadow17_one (f : ℕ→ℕ) (fe : ∀ x,x%2=0→f x=x/2)
    (fo : ∀ x,x%2=1→f x=3*x+1) (u : ℕ) (hu : 0<u) :
    f^[18] (4096*u-17)=(4374*u-17) := by
  have h0 : f^[2] (4096*u-17)=(6144*u-25) := by
    exact block_raw f fe fo _ _ 1 (by omega) (by norm_num; omega)
  have h1 : f^[2] (6144*u-25)=(9216*u-37) := by
    exact block_raw f fe fo _ _ 1 (by omega) (by norm_num; omega)
  have h2 : f^[2] (9216*u-37)=(13824*u-55) := by
    exact block_raw f fe fo _ _ 1 (by omega) (by norm_num; omega)
  have h3 : f^[3] (13824*u-55)=(10368*u-41) := by
    exact block_raw f fe fo _ _ 2 (by omega) (by norm_num; omega)
  have h4 : f^[2] (10368*u-41)=(15552*u-61) := by
    exact block_raw f fe fo _ _ 1 (by omega) (by norm_num; omega)
  have h5 : f^[2] (15552*u-61)=(23328*u-91) := by
    exact block_raw f fe fo _ _ 1 (by omega) (by norm_num; omega)
  have h6 : f^[5] (23328*u-91)=(4374*u-17) := by
    exact block_raw f fe fo _ _ 4 (by omega) (by norm_num; omega)
  rw [show (18:ℕ)=16+2 by decide,Function.iterate_add_apply,h0]
  rw [show (16:ℕ)=14+2 by decide,Function.iterate_add_apply,h1]
  rw [show (14:ℕ)=12+2 by decide,Function.iterate_add_apply,h2]
  rw [show (12:ℕ)=9+3 by decide,Function.iterate_add_apply,h3]
  rw [show (9:ℕ)=7+2 by decide,Function.iterate_add_apply,h4]
  rw [show (7:ℕ)=5+2 by decide,Function.iterate_add_apply,h5]
  exact h6

private theorem coalesce205 (f : ℕ→ℕ) (fe : ∀ x,x%2=0→f x=x/2)
    (fo : ∀ x,x%2=1→f x=3*x+1) (u : ℕ) :
    f^[18] (2048*u+191)=(2187*u+205) := by
  have h0 : f^[2] (2048*u+191)=(3072*u+287) := by
    exact block_raw f fe fo _ _ 1 (by omega) (by norm_num; omega)
  have h1 : f^[2] (3072*u+287)=(4608*u+431) := by
    exact block_raw f fe fo _ _ 1 (by omega) (by norm_num; omega)
  have h2 : f^[2] (4608*u+431)=(6912*u+647) := by
    exact block_raw f fe fo _ _ 1 (by omega) (by norm_num; omega)
  have h3 : f^[2] (6912*u+647)=(10368*u+971) := by
    exact block_raw f fe fo _ _ 1 (by omega) (by norm_num; omega)
  have h4 : f^[2] (10368*u+971)=(15552*u+1457) := by
    exact block_raw f fe fo _ _ 1 (by omega) (by norm_num; omega)
  have h5 : f^[3] (15552*u+1457)=(11664*u+1093) := by
    exact block_raw f fe fo _ _ 2 (by omega) (by norm_num; omega)
  have h6 : f^[5] (11664*u+1093)=(2187*u+205) := by
    exact block_raw f fe fo _ _ 4 (by omega) (by norm_num; omega)
  rw [show (18:ℕ)=16+2 by decide,Function.iterate_add_apply,h0]
  rw [show (16:ℕ)=14+2 by decide,Function.iterate_add_apply,h1]
  rw [show (14:ℕ)=12+2 by decide,Function.iterate_add_apply,h2]
  rw [show (12:ℕ)=10+2 by decide,Function.iterate_add_apply,h3]
  rw [show (10:ℕ)=8+2 by decide,Function.iterate_add_apply,h4]
  rw [show (8:ℕ)=5+3 by decide,Function.iterate_add_apply,h5]
  exact h6

private theorem coalesce4 (f : ℕ→ℕ) (fe : ∀ x,x%2=0→f x=x/2)
    (fo : ∀ x,x%2=1→f x=3*x+1) (u : ℕ) :
    f^[5] (8*u+3)=(9*u+4) := by
  have h0 : f^[2] (8*u+3)=(12*u+5) := by
    exact block_raw f fe fo _ _ 1 (by omega) (by norm_num; omega)
  have h1 : f^[3] (12*u+5)=(9*u+4) := by
    exact block_raw f fe fo _ _ 2 (by omega) (by norm_num; omega)
  rw [show (5:ℕ)=3+2 by decide,Function.iterate_add_apply,h0]
  exact h1


private theorem shadow17_repeat (f : ℕ→ℕ) (fe : ∀ x,x%2=0→f x=x/2)
    (fo : ∀ x,x%2=1→f x=3*x+1) (r u : ℕ) (hu : 0<u) :
    f^[18*r] (2*2048^r*u-17)=2*2187^r*u-17 := by
  induction r generalizing u with
  | zero => simp
  | succ r ih =>
    have hu' : 0 < 2048^r*u := by positivity
    have h : 2*2048^(r+1)*u=4096*(2048^r*u) := by rw [pow_succ];ring
    have h' : 4374*(2048^r*u)=2*2048^r*(2187*u) := by ring
    have h'' : 2*2187^r*(2187*u)=2*2187^(r+1)*u := by rw [pow_succ];ring
    rw [show 18*(r+1)=18*r+18 by omega,Function.iterate_add_apply,
      h,shadow17_one f fe fo _ hu',h',ih _ (by omega),h'']

private theorem shadow17_gate (f : ℕ→ℕ) (fe : ∀ x,x%2=0→f x=x/2)
    (fo : ∀ x,x%2=1→f x=3*x+1) (n i r u : ℕ)
    (hr : 0<r) (hu : 0<u) (hx : f^[i] n+17=2*2187^r*u)
    (hmin : ∀ m : ℕ, 0 < m → ∀ a b : ℕ, f^[a] m = f^[b] n → n ≤ m) :
    2187^r*(n+17)≤2048^r*(f^[i] n+17) := by
  have hp' : 2048≤(2048:ℕ)^r := by
    simpa using Nat.pow_le_pow_right (show 0<(2048:ℕ) by decide) hr
  have hU : 2048≤2048^r*u := by
    exact hp'.trans (by simpa using Nat.mul_le_mul_left (2048^r) (show 1≤u by omega))
  have hpos : 0<2*2048^r*u-17 := by rw [Nat.mul_assoc]; omega
  have hreplay := shadow17_repeat f fe fo r u hu
  have hout : 2*2187^r*u-17=f^[i] n := by omega
  rw [hout] at hreplay
  have hm := hmin _ hpos _ _ hreplay
  have hM : n+17≤2*2048^r*u := by omega
  calc
    _ ≤ 2187^r*(2*2048^r*u) := Nat.mul_le_mul_left _ hM
    _ = _ := by rw [hx];ring


def H1 : Prop :=
  ∀ n : ℕ, 1000 ≤ n →
    (n%32=7 ∨ n%32=15 ∨ n%32=27) →
    n%3=1 → n%3072 ∉ [79, 223, 271, 319, 463, 607, 655, 847, 895, 991, 1039, 1087, 1231, 1279, 1375, 1423, 1615, 1759, 1807, 1855, 1999, 2143, 2191, 2383, 2431, 2527, 2575, 2623, 2767, 2911, 2959] →
    (∀ i : ℕ, 1000 ≤ collatzStep^[i] n) →
    Function.Injective (fun i : ℕ => collatzStep^[i] n) →
    (∀ a : ℕ, ∃ t : ℕ, ∀ k ≥ t, a ≤ collatzStep^[k] n) →
    (∀ u : ℕ, 0 < u → ∀ i j : ℕ, collatzStep^[i] u=collatzStep^[j] n → n ≤ u) →
    (∀ i k u : ℕ, 0<u → collatzStep^[i] n+1=2^(k+2)*u →
      (3^k*u)%4=1 → 2*(n+1)≤collatzStep^[i] n+1) →
    n%9=1 → n%2187≠2170 →
    (∀ i r u : ℕ, 0<r → 0<u → collatzStep^[i] n+17=2*2187^r*u →
      2187^r*(n+17)≤2048^r*(collatzStep^[i] n+17)) →
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n%2=0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n%2=1)).card
      3001^o < 2^e*1000^o

def H2 : Prop :=
  ∀ n : ℕ, 1000 ≤ n →
    (n%32=7 ∨ n%32=15 ∨ n%32=27) →
    n%3=1 → n%3072 ∉ [79, 223, 271, 319, 463, 607, 655, 847, 895, 991, 1039, 1087, 1231, 1279, 1375, 1423, 1615, 1759, 1807, 1855, 1999, 2143, 2191, 2383, 2431, 2527, 2575, 2623, 2767, 2911, 2959] →
    (∀ i : ℕ, 1000 ≤ collatzStep^[i] n) →
    Function.Injective (fun i : ℕ => collatzStep^[i] n) →
    (∀ a : ℕ, ∃ t : ℕ, ∀ k ≥ t, a ≤ collatzStep^[k] n) →
    (∀ u : ℕ, 0 < u → ∀ i j : ℕ, collatzStep^[i] u=collatzStep^[j] n → n ≤ u) →
    (∀ i k u : ℕ, 0<u → collatzStep^[i] n+1=2^(k+2)*u →
      (3^k*u)%4=1 → 2*(n+1)≤collatzStep^[i] n+1) →
    n%9=7 → n%2187≠205 →
    (∀ i r u : ℕ, 0<r → 0<u → collatzStep^[i] n+17=2*2187^r*u →
      2187^r*(n+17)≤2048^r*(collatzStep^[i] n+17)) →
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n%2=0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n%2=1)).card
      3001^o < 2^e*1000^o


theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R3_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hn hn32 hn3 hbad hh hi he hmin hg
  let f := collatzStep
  have fe : ∀ x, x%2=0→f x=x/2 := fun _ x => collatzStep_even x
  have fo : ∀ x, x%2=1→f x=3*x+1 := fun _ x => collatzStep_odd x
  have hshadow : ∀ i r u : ℕ, 0<r → 0<u → collatzStep^[i] n+17=2*2187^r*u →
      2187^r*(n+17)≤2048^r*(collatzStep^[i] n+17) := by
    intro i r u hr hu hx
    exact shadow17_gate f fe fo n i r u hr hu hx hmin
  have h4 : n%9≠4 := by
    intro hx
    let u := n/9
    have hn' : n=9*u+4 := by dsimp [u];omega
    have h := coalesce4 f fe fo u
    rw [←hn'] at h
    have hle := hmin (8*u+3) (by omega) 5 0 (by simpa [f] using h)
    omega
  by_cases h9 : n%9=1
  · have h17 : n%2187≠2170 := by
      intro hres
      have hOdd : n%2=1 := by rcases hn32 with h|h|h <;> omega
      let d := (n+17)/2187
      have hd : n+17=2187*d := by dsimp [d];omega
      have hd2 : d%2=0 := by omega
      let u := d/2
      have hu : 0<u := by dsimp [u];omega
      have hv : n+17=2*2187^1*u := by norm_num;dsimp [u];omega
      have h := hshadow 0 1 u (by decide) hu (by simpa using hv)
      have hh' : 2187*(n+17)≤2048*(n+17) := by
        simpa only [Function.iterate_zero,id_eq,pow_one] using h
      omega
    exact h1 n hn hn32 hn3 hbad hh hi he hmin hg h9 h17 hshadow
  · have h7 : n%9=7 := by omega
    have h205 : n%2187≠205 := by
      intro hres
      let u := n/2187
      have hn' : n=2187*u+205 := by dsimp [u];omega
      have h := coalesce205 f fe fo u
      rw [←hn'] at h
      have hle := hmin (2048*u+191) (by omega) 18 0 (by simpa [f] using h)
      omega
    exact h2 n hn hn32 hn3 hbad hh hi he hmin hg h7 h205 hshadow
end OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R3_H2_R1_H2_R1_H1_R1

