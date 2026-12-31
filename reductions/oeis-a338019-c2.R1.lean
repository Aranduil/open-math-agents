import OMAStatements.S_oeis_a338019_c2
import Mathlib

namespace OMA.R_oeis_a338019_c2_R1

open OMA.S_oeis_a338019_c2

def H1 : Prop := ∀ n : ℕ, ¬ 4 ∣ n → Representable n

def H2 : Prop := ∀ m : ℕ, Odd m → Representable (4*m)

def H3 : Prop := ∀ m : ℕ, Odd m → m ∉ ({1,3,5,61} : Finset ℕ) →
  ∃ x y z w t : ℕ, 2*m = x^2+y^2+z^2+w^2 ∧ 0 < t ∧ 3*x+10*y+36*z = 2*t^2

-- Modulo eight the four squares must all have even bases.
lemma halves (x y z w : ℕ) (h : 8 ∣ x^2+y^2+z^2+w^2) :
    2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z ∧ 2 ∣ w := by
  have aux : ∀ a b c d : Fin 8, (a.val^2+b.val^2+c.val^2+d.val^2)%8 = 0 →
      a.val%2=0 ∧ b.val%2=0 ∧ c.val%2=0 ∧ d.val%2=0 := by decide +kernel
  have hh := Nat.mod_eq_zero_of_dvd h
  have h' : ((x%8)^2+(y%8)^2+(z%8)^2+(w%8)^2)%8=0 := by
    simpa only [Nat.add_mod, Nat.pow_mod, Nat.mod_mod] using hh
  have a := aux ⟨x%8, by omega⟩ ⟨y%8, by omega⟩ ⟨z%8, by omega⟩ ⟨w%8, by omega⟩ h'
  simp only at a
  omega

-- All four excluded odd parts at the first possible scale.
lemma base_check (m x y z w t : ℕ) (hm : m ∈ ({1,3,5,61} : Finset ℕ))
    (hs : 2*m = x^2+y^2+z^2+w^2) (ht : 0 < t)
    (he : 3*x+10*y+36*z = 2*t^2) : False := by
  have small : ∀ a b c d : Fin 12,
      (a.val^2+b.val^2+c.val^2+d.val^2) ∈ ({2,6,10,122} : Finset ℕ) →
      ∀ e : Fin 17, 0 < e.val → 3*a.val+10*b.val+36*c.val ≠ 2*e.val^2 := by decide +kernel
  simp at hm
  have h : m ≤ 61 := by omega
  have hx : x < 12 := by nlinarith
  have hy : y < 12 := by nlinarith
  have hz : z < 12 := by nlinarith
  have hw : w < 12 := by nlinarith
  have hb : t < 17 := by nlinarith
  have hu : (x^2+y^2+z^2+w^2) ∈ ({2,6,10,122} : Finset ℕ) := by
    rw [← hs]
    simp
    omega
  exact small ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ ⟨w,hw⟩ hu ⟨t,hb⟩ ht he

lemma scaled (m : ℕ) : Representable (8*m) ↔
    ∃ x y z w t : ℕ, 2*m = x^2+y^2+z^2+w^2 ∧ 0 < t ∧ 3*x+10*y+36*z = 2*t^2 := by
  constructor
  · rintro ⟨x,y,z,w,hs,hp,t,he⟩
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩,⟨d,rfl⟩⟩ := halves x y z w (by rw [← hs]; exact dvd_mul_right _ _)
    have ht : 2 ∣ t*t := by omega
    obtain ⟨u,rfl⟩ := (Nat.prime_two.dvd_mul.mp ht).elim id id
    exact ⟨a,b,c,d,u,by nlinarith,by nlinarith,by nlinarith⟩
  · rintro ⟨a,b,c,d,t,hs,ht,he⟩
    exact ⟨2*a,2*b,2*c,2*d,by nlinarith,by nlinarith,2*t,by nlinarith⟩

lemma lift16 (n : ℕ) (h : Representable n) : Representable (16*n) := by
  obtain ⟨x,y,z,w,hs,hp,t,he⟩ := h
  exact ⟨4*x,4*y,4*z,4*w,by nlinarith,by omega,2*t,by nlinarith⟩

lemma descend16 (n : ℕ) (hn : 2 ∣ n) (h : Representable (16*n)) : Representable n := by
  rw [show 16*n = 8*(2*n) by ring, scaled] at h
  obtain ⟨x,y,z,w,t,hs,ht,he⟩ := h
  obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩,⟨d,rfl⟩⟩ := halves x y z w (by omega)
  exact ⟨a,b,c,d,by nlinarith,by nlinarith,t,by nlinarith⟩

lemma step16 (k m : ℕ) : 2^(4*(k+1)+3)*m = 16*(2^(4*k+3)*m) := by
  rw [show 4*(k+1)+3 = 4*k+3+4 by omega, pow_add]
  ring

lemma excluded (k m : ℕ) (hm : m ∈ ({1,3,5,61} : Finset ℕ)) :
    ¬ Representable (2^(4*k+3)*m) := by
  induction k with
  | zero =>
    intro h
    obtain ⟨x,y,z,w,t,hs,ht,he⟩ := (scaled m).mp h
    exact base_check m x y z w t hm hs ht he
  | succ k ih =>
    rw [step16]
    exact fun h => ih (descend16 _ (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) h)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a338019_c2.main := by
  intro h1 h2 h3
  have simple : ∀ n : ℕ, ¬ 8 ∣ n → Representable n := by
    intro n hn
    by_cases h4 : 4 ∣ n
    · obtain ⟨m,rfl⟩ := h4
      exact h2 m (by rw [Nat.odd_iff]; omega)
    exact h1 n h4
  refine ⟨simple, ?_⟩
  intro n hn
  constructor
  · intro h
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have he : 8 ∣ n := by by_contra he; exact h (simple n he)
      obtain ⟨m,rfl⟩ := he
      by_cases hm : 2 ∣ m
      · obtain ⟨u,rfl⟩ := hm
        have hu : ¬ Representable u := by
          intro hr
          apply h
          rw [show 8*(2*u)=16*u by ring]
          exact lift16 u hr
        obtain ⟨k,v,hv,hk⟩ := ih u (by omega) (by omega) hu
        exact ⟨k+1,v,hv,by rw [step16, ← hk]; ring⟩
      · refine ⟨0,m,?_,rfl⟩
        by_contra hh
        exact h ((scaled m).mpr (h3 m (by rw [Nat.odd_iff]; omega) hh))
  · rintro ⟨k,m,hm,rfl⟩
    exact excluded k m hm

end OMA.R_oeis_a338019_c2_R1
