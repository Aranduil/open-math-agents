import OMAReductions.R_oeis_a349992_R1

/-!
# A349992: square times a single prime, or a pure square
Source: https://oeis.org/A349992
Credit: @retiredrats
The odd indecomposable norm condition comes from @k-karthik-pai's R1.

Remove inert primes in pairs. The remaining part splits completely,
and if composite gives a product of two norms with positive coordinates.
Conversely two such factors require two split primes with multiplicity.
H4 seeks a different shift only at the resulting exceptional factorizations.
-/

namespace OMA.R_oeis_a349992_R1_H2_R1
open OMA.S_oeis_a349992
open OMA.R_oeis_a349992_R1

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p%3=1 → ∃ a b : ℕ, 0<a ∧ 0<b ∧ p=a^2+3*b^2

def H2 : Prop :=
  ∀ p a b : ℕ, p.Prime → p ≠ 2 → p%3=2 → p ∣ a^2+3*b^2 → p ∣ a ∧ p ∣ b

def H3 : Prop :=
  ∀ n : ℕ, 1000000 < n → n < 4194304 →
    ∃ x y z w X Y Z W : ℕ, P n x y z w ∧ P n X Y Z W ∧ x < X ∧ X ≤ 27

def H4 : Prop :=
  ∀ n x w d p : ℕ, 4194304 ≤ n → w ≤ 1 → 0 < d → Odd d →
    (∀ q : ℕ, q.Prime → q ∣ d → q%3 = 2) →
    (p = 1 ∨ (p.Prime ∧ p%3 = 1)) →
    3*x^4+2*4^w+d^2*p = 3*n →
    ∃ X W D t : ℕ, W ≤ 1 ∧ (X,W) ≠ (x,w) ∧ 0 < D ∧ 0 < t ∧
      (∀ q : ℕ, q.Prime → q ∣ t → q%3 = 1) ∧ 3*X^4+2*4^W+D^2*t = 3*n

theorem negThree {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    legendreSym p (-3) = legendreSym 3 p := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have e := legendreSym.quadratic_reciprocity' hp (by decide : 3 ≠ 2)
  rw [show (3:ℕ)/2=1 by decide, mul_one, Nat.cast_ofNat] at e
  rw [show (-3:ℤ) = -1*3 by norm_num, legendreSym.mul, legendreSym.at_neg_one hp,
    ZMod.χ₄_eq_neg_one_pow ((Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hp)]
  exact e.symm

theorem splitProduct (h₁ : H1) (m : ℕ) (hm : 1 < m)
    (hs : ∀ q : ℕ, q.Prime → q ∣ m → q%3=1) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ m=a^2+3*b^2 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain ⟨p,hp,u,rfl⟩ := Nat.exists_prime_and_dvd hm.ne'
    have hp' := hs p hp (dvd_mul_right _ _)
    obtain ⟨a,b,ha,hb,e⟩ := h₁ p hp hp'
    by_cases h : u = 1
    · exact ⟨a,b,ha,hb,by rw [h,mul_one,e]⟩
    have hu : 0 < u := Nat.pos_of_ne_zero (fun h => by simp [h] at hm)
    have small : u < p*u := by nlinarith [hp.two_le]
    obtain ⟨c,d,hc,hd,f⟩ := ih u small (by omega) (fun q hq hq' =>
      hs q hq (dvd_mul_of_dvd_right hq' p))
    have nz : (a:ℤ)*c-3*b*d ≠ 0 := by
      intro he
      have ee : a*c = 3*b*d := by exact_mod_cast sub_eq_zero.mp he
      have dv : 3 ∣ a*c := ⟨b*d,by rw [ee,mul_assoc]⟩
      have th := Nat.prime_three
      rcases th.dvd_mul.mp dv with h|h
      · have : 3 ∣ p := by rw [e]; exact dvd_add (dvd_pow h (by decide)) (dvd_mul_right _ _)
        have := Nat.mod_eq_zero_of_dvd this
        omega
      · have dv' : 3 ∣ u := by rw [f]; exact dvd_add (dvd_pow h (by decide)) (dvd_mul_right _ _)
        have := hs 3 th (dvd_mul_of_dvd_right dv' _)
        omega
    refine ⟨((a:ℤ)*c-3*b*d).natAbs,a*d+b*c,Int.natAbs_pos.mpr nz,by positivity,?_⟩
    rw [e,f]
    zify
    rw [sq_abs]
    ring

theorem strip (h₂ : H2) {m a b : ℕ} (ho : ¬ 2 ∣ m) (ht : ¬ 3 ∣ m)
    (he : m = a^2+3*b^2) :
    ∃ d t : ℕ, 0 < d ∧ 0 < t ∧ m=d^2*t ∧
      (∀ q : ℕ, q.Prime → q ∣ d → q%3=2) ∧ (∀ q : ℕ, q.Prime → q ∣ t → q%3=1) ∧
      (0 < b → 1 < t) := by
  induction m using Nat.strong_induction_on generalizing a b with
  | h m ih =>
    have hm : 0 < m := by omega
    by_cases h : ∀ q : ℕ, q.Prime → q ∣ m → q%3=1
    · refine ⟨1,m,by decide,hm,by simp,fun q hq hq1 => (hq.not_dvd_one hq1).elim,h,?_⟩
      intro hb
      nlinarith
    push Not at h
    obtain ⟨p,hp,dv,ne⟩ := h
    have hp2 : p ≠ 2 := fun eq => ho (eq ▸ dv)
    have hp3 : p%3 ≠ 0 := fun eq => ht (dvd_trans (Nat.dvd_of_mod_eq_zero eq) dv)
    have mod3 : p%3 = 2 := by omega
    obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := h₂ p a b hp hp2 mod3 (he ▸ dv)
    let k := u^2+3*v^2
    have ek : m=p^2*k := by rw [he];unfold k;ring
    have hk : 0 < k := Nat.pos_of_ne_zero (fun h => by rw [ek,h,mul_zero] at hm;omega)
    have dk : k ∣ m := by rw [ek]; exact dvd_mul_left _ _
    have lt : k < m := by
      rw [ek]
      exact lt_mul_of_one_lt_left hk (by nlinarith [hp.two_le])
    obtain ⟨d,t,hd,ht',e,f,g,j⟩ := ih k lt (fun h => ho (dvd_trans h dk))
      (fun h => ht (dvd_trans h dk)) (show k = u^2+3*v^2 from rfl)
    refine ⟨p*d,t,mul_pos hp.pos hd,ht',by rw [ek,e];ring,?_,g,?_⟩
    · intro q hq hv
      rcases hq.dvd_mul.mp hv with h|h
      · rwa [← (hp.dvd_iff_eq hq.ne_one).mp h]
      · exact f q hq h
    · intro h
      exact j (Nat.pos_of_ne_zero (fun e => by simp [e] at h))

theorem splitDivisor (h₂ : H2) {m a b : ℕ} (ho : ¬ 2 ∣ m) (ht : ¬ 3 ∣ m)
    (he : m = a^2+3*b^2) (hb : 0 < b) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p%3=1 := by
  obtain ⟨d,t,_,_,e,_,f,g⟩ := strip h₂ ho ht he
  obtain ⟨p,hp,h⟩ := Nat.exists_prime_and_dvd (g hb).ne'
  exact ⟨p,hp,by rw [e];exact dvd_mul_of_dvd_right h _,f p hp h⟩

/-- An exact arithmetic test for the exceptional branch of the upstream reduction. -/
theorem exceptional (h₁ : H1) (h₂ : H2) {m a b : ℕ} (ho : ¬ 2 ∣ m) (ht : ¬ 3 ∣ m)
    (he : m = a^2+3*b^2) :
    (¬ ∃ r s u v : ℕ, 0 < r ∧ 0 < s ∧ 0 < u ∧ 0 < v ∧
      m = (r^2+3*s^2)*(u^2+3*v^2)) ↔
    ∃ d p : ℕ, 0 < d ∧ (∀ q : ℕ, q.Prime → q ∣ d → q%3=2) ∧
      (p=1 ∨ (p.Prime ∧ p%3=1)) ∧ m=d^2*p := by
  constructor
  · intro hx
    obtain ⟨d,t,hd,ht',e,f,g,_⟩ := strip h₂ ho ht he
    refine ⟨d,t,hd,f,?_,e⟩
    by_cases ht1 : t=1
    · exact Or.inl ht1
    have prime : t.Prime := by
      by_contra h
      obtain ⟨k,⟨l,ek⟩,hk,hkt⟩ := (Nat.not_prime_iff_exists_dvd_lt (by omega : 2 ≤ t)).mp h
      have hl : 1 < l := by
        by_contra! hu
        interval_cases l <;> simp_all only [mul_zero,mul_one] <;> omega
      obtain ⟨r,s,hr,hs,er⟩ := splitProduct h₁ k hk
        (fun q hq hv => g q hq (dvd_trans hv ⟨l,ek⟩))
      obtain ⟨u,v,hu,hv,eu⟩ := splitProduct h₁ l hl
        (fun q hq hv => g q hq (by rw [ek];exact dvd_mul_of_dvd_right hv _))
      apply hx
      exact ⟨d*r,d*s,u,v,by positivity,by positivity,hu,hv,by rw [e,ek,er,eu];ring⟩
    exact Or.inr ⟨prime, g t prime (dvd_refl _)⟩
  · rintro ⟨d,p,_,f,g,e⟩ ⟨r,s,u,v,_,hs,_,hv,h⟩
    have left : r^2+3*s^2 ∣ m := ⟨_,h⟩
    have right : u^2+3*v^2 ∣ m := by rw [h];exact dvd_mul_left _ _
    obtain ⟨q,hq,hqd,hq3⟩ := splitDivisor h₂ (fun a => ho (a.trans left))
      (fun a => ht (a.trans left)) rfl hs
    obtain ⟨l,hl,hld,hl3⟩ := splitDivisor h₂ (fun a => ho (a.trans right))
      (fun a => ht (a.trans right)) rfl hv
    have cop (z : ℕ) (hz : z.Prime) (hz3 : z%3=1) : z.Coprime d :=
      hz.coprime_iff_not_dvd.mpr (fun h => by have := f z hz h;omega)
    have dvd : q*l ∣ p := by
      apply (((cop q hq hq3).mul_left (cop l hl hl3)).pow_right 2).dvd_of_dvd_mul_left
      rw [← e,h]
      exact mul_dvd_mul hqd hld
    have ldiv := (dvd_mul_left l q).trans dvd
    rcases g with g|⟨g,_⟩
    · exact hl.not_dvd_one (g ▸ ldiv)
    · have heq := (g.dvd_iff_eq hl.ne_one).mp ldiv
      have := Nat.le_of_dvd g.pos dvd
      nlinarith [hq.two_le,hl.pos]

theorem construct (h₁ : H1) {m d t : ℕ} (ht : 0<t) (he : m=d^2*t)
    (g : ∀ q : ℕ, q.Prime → q ∣ t → q%3=1) : ∃ a b : ℕ, m=a^2+3*b^2 := by
  by_cases h : t=1
  · exact ⟨d,0,by simp [he,h]⟩
  obtain ⟨a,b,_,_,e⟩ := splitProduct h₁ t (by omega) g
  exact ⟨d*a,d*b,by rw [he,e];ring⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a349992_R1.H2 := by
  intro h₁ h₂ h₃ h₄ n x y z w hn hP parity no
  by_cases small : n < 4194304
  · obtain ⟨a,b,c,d,e,f,g,i,h,j,k,_⟩ := h₃ n hn small
    by_cases he : a=x
    · exact ⟨e,f,g,i,j,fun h => by have := Prod.mk.inj h;omega⟩
    · exact ⟨a,b,c,d,h,fun h => he (Prod.mk.inj h).1⟩
  obtain ⟨hw,eq⟩ := (cleared _ _ _ _ _).mp hP
  have sq (v : ℕ) : v^2%2 = v%2 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt v (by decide : 0<2)
    interval_cases v%2 <;> decide
  have ho : ¬2 ∣ 3*y^2+z^2 := by
    have := sq y
    have := sq z
    omega
  have ht : ¬3 ∣ 3*y^2+z^2 := by
    interval_cases w <;> norm_num at eq <;> omega
  obtain ⟨d,p,hd,f,g,e⟩ := (exceptional h₁ h₂ ho ht
    (show 3*y^2+z^2 = z^2+3*y^2 by omega)).mp no
  have odd : Odd d := by
    rw [Nat.odd_iff]
    by_contra h
    have dv : 2 ∣ d := by omega
    apply ho
    rw [e]
    exact dvd_mul_of_dvd_left (dvd_pow dv (by decide)) _
  obtain ⟨X,W,D,t,hW,ne,_,ht',spl,E⟩ := h₄ n x w d p (by omega) hw hd odd f g (by omega)
  obtain ⟨Z,Y,rep⟩ := construct h₁ ht' (show D^2*t=D^2*t from rfl) spl
  exact ⟨X,Y,Z,W,(cleared _ _ _ _ _).mpr ⟨hW,by omega⟩,ne⟩

end OMA.R_oeis_a349992_R1_H2_R1
