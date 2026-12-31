import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R3_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic
/-! The actual nonintegral-center macro f^[15](512u+423)=729u+604
admits arbitrary positive repeated inverse lifts via the affine quantity
217x+881. This removes a complete ternary class not covered by the
two-run inverse corridor, and constrains every later actual endpoint. -/
-- Credit: @TheBeems
namespace OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1
open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R2
open Function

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

theorem affine_block_one (f : ℕ→ℕ) (fe : ∀ x,x%2=0→f x=x/2)
    (fo : ∀ x,x%2=1→f x=3*x+1) (u : ℕ) :
    f^[15] (512*u+423)=729*u+604 := by
  have h0 : f^[2] (512*u+423)=768*u+635 := by
    exact block_raw f fe fo _ _ 1 (by omega) (by norm_num; omega)
  have h1 : f^[2] (768*u+635)=1152*u+953 := by
    exact block_raw f fe fo _ _ 1 (by omega) (by norm_num; omega)
  have h2 : f^[3] (1152*u+953)=864*u+715 := by
    exact block_raw f fe fo _ _ 2 (by omega) (by norm_num; omega)
  have h3 : f^[2] (864*u+715)=1296*u+1073 := by
    exact block_raw f fe fo _ _ 1 (by omega) (by norm_num; omega)
  have h4 : f^[3] (1296*u+1073)=972*u+805 := by
    exact block_raw f fe fo _ _ 2 (by omega) (by norm_num; omega)
  have h5 : f^[3] (972*u+805)=729*u+604 := by
    exact block_raw f fe fo _ _ 2 (by omega) (by norm_num; omega)
  rw [show (15:ℕ)=13+2 by decide,Function.iterate_add_apply,h0]
  rw [show (13:ℕ)=11+2 by decide,Function.iterate_add_apply,h1]
  rw [show (11:ℕ)=8+3 by decide,Function.iterate_add_apply,h2]
  rw [show (8:ℕ)=6+2 by decide,Function.iterate_add_apply,h3]
  rw [show (6:ℕ)=3+3 by decide,Function.iterate_add_apply,h4]
  exact h5

theorem affine_block_lift (f : ℕ→ℕ) (fe : ∀ x,x%2=0→f x=x/2)
    (fo : ∀ x,x%2=1→f x=3*x+1) (x u : ℕ)
    (h : 217*x+881=512*u) :
    217*f^[15] x+881=729*u := by
  have hv : x%512=423 := by
    have hmod : 217*x+881 ≡ 0 [MOD 512] := by rw [h]; simp [Nat.ModEq]
    have hm := hmod.mul_left 361
    have he : 361*(217*x+881)=512*(153*x+621)+(x+89) := by ring
    rw [he] at hm
    have hr : (x+89)%512=0 := by simpa [Nat.ModEq] using hm
    omega
  have hx : x=512*(x/512)+423 := by
    have hh := Nat.mod_add_div x 512
    rw [hv] at hh
    omega
  have hu : u=217*(x/512)+181 := by omega
  conv_lhs => rw [hx]
  rw [affine_block_one f fe fo,hu]
  ring

theorem affine_block_repeat (f : ℕ→ℕ) (fe : ∀ x,x%2=0→f x=x/2)
    (fo : ∀ x,x%2=1→f x=3*x+1) (r x u : ℕ)
    (h : 217*x+881=512^r*u) :
    217*f^[15*r] x+881=729^r*u := by
  induction r generalizing x u with
  | zero => simpa using h
  | succ r ih =>
    have hh : 217*x+881=512*(512^r*u) := by rw [h,pow_succ]; ring
    have hz := affine_block_lift f fe fo x (512^r*u) hh
    have hz' : 217*f^[15] x+881=512^r*(729*u) := by rw [hz]; ring
    rw [show 15*(r+1)=15*r+15 by omega,Function.iterate_add_apply,ih _ _ hz',pow_succ]
    ring

theorem arbitrary_inverse_gate (f : ℕ→ℕ) (fe : ∀ x,x%2=0→f x=x/2)
    (fo : ∀ x,x%2=1→f x=3*x+1) (n i r u : ℕ)
    (hy : 217*f^[i] n+881=729^r*u) (hpos : 881<512^r*u)
    (hmin : ∀ m : ℕ, 0 < m → ∀ a b : ℕ, f^[a] m = f^[b] n → n ≤ m) :
    729^r*(217*n+881)≤512^r*(217*f^[i] n+881) := by
  have hmod : (512:ℕ)^r*u ≡ 729^r*u [MOD 217] :=
    ((show 512 ≡ 729 [MOD 217] by decide).pow r).mul_right u
  rw [←hy] at hmod
  have hm : 881 ≡ 512^r*u [MOD 217] := by
    exact (show 217*f^[i] n+881 ≡ 881 [MOD 217] by simp [Nat.ModEq]).symm.trans hmod.symm
  have hd : 217∣512^r*u-881 := (Nat.modEq_iff_dvd' hpos.le).mp hm
  let x := (512^r*u-881)/217
  have hdiv := Nat.div_mul_cancel hd
  have hx : 217*x+881=512^r*u := by
    dsimp [x]
    omega
  have hxpos : 0<x := by omega
  have hrep := affine_block_repeat f fe fo r x u hx
  have heq : f^[15*r] x=f^[i] n := by omega
  have hle := hmin x hxpos _ _ heq
  have hscale : 217*n+881≤217*x+881 := by omega
  calc
    _ ≤ 729^r*(217*x+881) := Nat.mul_le_mul_left _ hscale
    _ = _ := by rw [hx,hy]; ring

theorem exclude_residue (f : ℕ→ℕ) (fe : ∀ x,x%2=0→f x=x/2)
    (fo : ∀ x,x%2=1→f x=3*x+1) (n : ℕ)
    (hmin : ∀ m : ℕ, 0 < m → ∀ a b : ℕ, f^[a] m = f^[b] n → n ≤ m) :
    n%729≠604 := by
  intro hres
  let u := n/729
  have hn : n=729*u+604 := by dsimp [u];omega
  have h := affine_block_one f fe fo u
  rw [←hn] at h
  have hle := hmin _ (by omega : 0<512*u+423) 15 0 (by simpa using h)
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
    n%729≠604 →
    (∀ i r u : ℕ, 0<r → 217*collatzStep^[i] n+881=729^r*u →
      881<512^r*u → 729^r*(217*n+881)≤512^r*(217*collatzStep^[i] n+881)) →
    n%27=1 →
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
    n%9=1 →
    (∀ i r k u v : ℕ, 0<k → 0<v → collatzStep^[i] n=3^r*u+1 →
      4^r*u+2=3^k*v → n+1≤2^k*v) →
    n%729≠604 →
    (∀ i r u : ℕ, 0<r → 217*collatzStep^[i] n+881=729^r*u →
      881<512^r*u → 729^r*(217*n+881)≤512^r*(217*collatzStep^[i] n+881)) →
    n%27=10 →
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n%2=0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n%2=1)).card
      3001^o < 2^e*1000^o

def H3 : Prop :=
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
    n%729≠604 →
    (∀ i r u : ℕ, 0<r → 217*collatzStep^[i] n+881=729^r*u →
      881<512^r*u → 729^r*(217*n+881)≤512^r*(217*collatzStep^[i] n+881)) →
    n%27=19 →
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n%2=0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n%2=1)).card
      3001^o < 2^e*1000^o

theorem main : H1 → H2 → H3 → OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 n hn h32 hmod3 hbad hh hi he hmin hg h9 hpaired
  have hex : n%729≠604 := exclude_residue collatzStep
    (fun _ h=>collatzStep_even h) (fun _ h=>collatzStep_odd h) n hmin
  have hnew : ∀ i r u : ℕ, 0<r → 217*collatzStep^[i] n+881=729^r*u →
      881<512^r*u → 729^r*(217*n+881)≤512^r*(217*collatzStep^[i] n+881) := by
    intro i r u hr hy hp
    exact arbitrary_inverse_gate collatzStep (fun _ h=>collatzStep_even h)
      (fun _ h=>collatzStep_odd h) n i r u hy hp hmin
  by_cases hres : n%27=1
  · exact h1 n hn h32 hmod3 hbad hh hi he hmin hg h9 hpaired hex hnew hres
  · by_cases hres' : n%27=10
    · exact h2 n hn h32 hmod3 hbad hh hi he hmin hg h9 hpaired hex hnew hres'
    · have h19 : n%27=19 := by omega
      exact h3 n hn h32 hmod3 hbad hh hi he hmin hg h9 hpaired hex hnew h19

end OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1
