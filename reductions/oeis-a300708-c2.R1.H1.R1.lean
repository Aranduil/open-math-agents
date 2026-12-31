import OMAReductions.R_oeis_a300708_c2_R1
import Mathlib

-- Reduction of oeis-a300708-c2.R1.H1
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A300708

/-!
# A300708 outside the family with y square

Use the subfamily x = t²+u², y = t². Separate the cases where this
subfamily gives zero, one, or at least two representations. Only the
first two require further work. A unique representation also excludes
any replacement of the nonsquare coordinate by a free coordinate that
preserves the square difference. We work only on 16-free inputs using
the descent described in the notes by @thejaytang and @koganei.

The analytic estimate in the accompanying write-up is external to Lean.
All three remaining hypotheses are open.
-/
namespace OMA.R_oeis_a300708_c2_R1_H1_R1

open OMA.S_oeis_a300708_c2

lemma family (n t u z w : ℕ) (e : n = (t^2+u^2)^2+(t^2)^2+z^2+w^2) (h : z ≤ w) :
    Represents n (t^2+u^2,t^2,z,w) ∧ IsSquare (t^2) := by
  have s : IsSquare (t^2) := ⟨t,sq _⟩
  refine ⟨⟨h,e,Or.inr s,?_⟩,s⟩
  refine ⟨(u:ℤ),?_⟩
  push_cast
  ring

lemma parametrize {n x y z w : ℕ} (h : Represents n (x,y,z,w)) (hy : IsSquare y) :
    ∃ t u : ℕ, x=t^2+u^2 ∧ y=t^2 ∧ z ≤ w ∧
      n=(t^2+u^2)^2+(t^2)^2+z^2+w^2 := by
  obtain ⟨l,e,_,b,hb⟩ := h
  obtain ⟨t,ht⟩ := hy
  have hu : (b.natAbs:ℤ)^2 = b*b := by rw [Int.natCast_natAbs, sq_abs,sq]
  have hv : x=t^2+b.natAbs^2 := by
    have : (x:ℤ) = (t:ℤ)^2 + (b.natAbs:ℤ)^2 := by
      rw [hu]
      rw [ht] at hb
      push_cast at hb
      linarith
    exact_mod_cast this
  have ht' : y=t^2 := by rw [ht,sq]
  exact ⟨t,b.natAbs,hv,ht',l,by rw [← hv,← ht']; exact e⟩

lemma sorted {n a b c d : ℕ} (e : n=a^2+b^2+c^2+d^2) (h : IsSquare a ∨ IsSquare b)
    (s : IsSquare ((a:ℤ)-b)) :
    Represents n (a,b,min c d,max c d) := by
  refine ⟨min_le_max,e.trans ?_,h,s⟩
  rcases le_total c d with h|h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h]
    ring

lemma isolated {n x y z w : ℕ} (r : Represents n (x,y,z,w))
    (un : ∃! v, Represents n v) (b : ℕ) (hb : b=z ∨ b=w) :
    (IsSquare y → IsSquare ((b:ℤ)-y) → b=x) ∧
    (IsSquare x → IsSquare ((x:ℤ)-b) → b=y) := by
  obtain ⟨v,_,hv⟩ := un
  have same (u) (h : Represents n u) : u=(x,y,z,w) := (hv u h).trans (hv _ r).symm
  obtain ⟨_,eq,_,_⟩ := r
  obtain ⟨c,e⟩ : ∃ c : ℕ, n = x^2+y^2+b^2+c^2 := by
    rcases hb with rfl|rfl
    · exact ⟨w,eq⟩
    · exact ⟨z,by rw [eq]; ring⟩
  constructor
  · intro hy h
    have t := sorted (show n=b^2+y^2+x^2+c^2 by rw [e]; ring) (Or.inr hy) h
    exact congrArg Prod.fst (same _ t)
  · intro hx h
    have t := sorted (show n=x^2+b^2+y^2+c^2 by rw [e]; ring) (Or.inl hx) h
    exact congrArg (fun u : ℕ × ℕ × ℕ × ℕ => u.2.1) (same _ t)

lemma scale {n : ℕ} {v : ℕ × ℕ × ℕ × ℕ} (h : Represents n v) :
    Represents (16*n) (4*v.1,4*v.2.1,4*v.2.2.1,4*v.2.2.2) := by
  rcases v with ⟨x,y,z,w⟩
  obtain ⟨l,e,s,b,hb⟩ := h
  simp only [Represents]
  refine ⟨by omega, by rw [e]; ring, ?_, 2*b, ?_⟩
  · rcases s with ⟨u,rfl⟩|⟨u,rfl⟩
    · exact Or.inl ⟨2*u, by ring⟩
    · exact Or.inr ⟨2*u, by ring⟩
  · push_cast
    linarith

lemma sqClass (m : ℕ) :
    (m^2%16=0 ∧ m%4=0) ∨ (m^2%16=4 ∧ m%4=2) ∨ m^2%16=1 ∨ m^2%16=9 := by
  rw [Nat.pow_mod, ← Nat.mod_mod_of_dvd m (show 4 ∣ 16 by decide)]
  have h : m%16 < 16 := Nat.mod_lt _ (by decide)
  generalize m%16=t at *
  interval_cases t <;> decide

lemma notTwo {m : ℕ} (h : IsSquare m) : m%4 ≠ 2 := by
  obtain ⟨k,rfl⟩ := h
  rw [← sq,Nat.pow_mod]
  have hb : k%4 < 4 := Nat.mod_lt _ (by decide)
  generalize k%4=t at *
  interval_cases t <;> decide

lemma multFour {x y z w n : ℕ} (e : 16*n = x^2+y^2+z^2+w^2)
    (s : IsSquare x ∨ IsSquare y) :
    4 ∣ x ∧ 4 ∣ y ∧ 4 ∣ z ∧ 4 ∣ w := by
  have c : x%4 ≠ 2 ∨ y%4 ≠ 2 := s.imp notTwo notTwo
  have h : (x^2%16 + y^2%16 + z^2%16 + w^2%16)%16=0 := by
    omega
  have a := sqClass x
  have b := sqClass y
  have d := sqClass z
  have f := sqClass w
  clear e s
  omega

lemma unscaleNat {x : ℕ} (h : IsSquare (4*x)) : IsSquare x := by
  obtain ⟨t,e⟩ := h
  have even : 2 ∣ t := Nat.prime_two.dvd_of_dvd_pow
    (show 2 ∣ t^2 by rw [sq, ← e]; omega)
  obtain ⟨v,rfl⟩ := even
  exact ⟨v,by nlinarith⟩

lemma unscaleInt {x : ℤ} (h : IsSquare (4*x)) : IsSquare x := by
  obtain ⟨t,e⟩ := h
  have even : (2:ℤ) ∣ t := Int.prime_two.dvd_of_dvd_pow
    (show (2:ℤ) ∣ t^2 by rw [sq, ← e]; omega)
  obtain ⟨v,rfl⟩ := even
  exact ⟨v,by nlinarith⟩

/-- A bijection even before counting or assuming uniqueness. -/
theorem scaling (n : ℕ) :
    Set.BijOn (fun v : ℕ × ℕ × ℕ × ℕ => (4*v.1,4*v.2.1,4*v.2.2.1,4*v.2.2.2))
      {v | Represents n v} {v | Represents (16*n) v} := by
  refine ⟨fun _ h => scale h,?_,?_⟩
  · rintro ⟨a,b,c,d⟩ _ ⟨x,y,z,w⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  · rintro ⟨x,y,z,w⟩ h
    obtain ⟨l,e,s,hb⟩ := (show Represents (16*n) (x,y,z,w) from h)
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩,⟨d,rfl⟩⟩ := multFour e s
    refine ⟨(a,b,c,d),?_,rfl⟩
    change Represents n (a,b,c,d)
    refine ⟨by omega,by nlinarith,s.imp unscaleNat unscaleNat,unscaleInt ?_⟩
    push_cast at hb
    rwa [mul_sub]

/-- If the family with square y misses n, find a representation with square x. -/
def H1 : Prop :=
  ∀ n : ℕ, ¬ 16 ∣ n →
    (¬ ∃ v : ℕ × ℕ × ℕ × ℕ, Represents n v ∧ IsSquare v.2.1) →
    ∃ x y z w : ℕ, Represents n (x,y,z,w) ∧ IsSquare x ∧ ¬ IsSquare y

/-- For a singleton outside the family, test only those with no free
coordinate that can replace y. -/
def H2 : Prop :=
  ∀ n : ℕ, ¬ 16 ∣ n →
    (¬ ∃ v : ℕ × ℕ × ℕ × ℕ, Represents n v ∧ IsSquare v.2.1) →
    (∃! v : ℕ × ℕ × ℕ × ℕ, Represents n v ∧ ¬ IsSquare v.2.1) →
    ∀ x y z w : ℕ, Represents n (x,y,z,w) → IsSquare x → ¬ IsSquare y →
    (∀ b : ℕ, b=z ∨ b=w → IsSquare ((x:ℤ)-b) → b=y) → Listed n

/-- A singleton within the family can still admit a representation
outside it. Only consider a singleton where neither free coordinate
can replace x by a different value. -/
def H3 : Prop :=
  ∀ n : ℕ, ¬ 16 ∣ n →
    (∃! v : ℕ × ℕ × ℕ × ℕ, Represents n v ∧ IsSquare v.2.1) →
    ∀ t u z w : ℕ, z ≤ w → n=(t^2+u^2)^2+(t^2)^2+z^2+w^2 →
    (∀ b : ℕ, b=z ∨ b=w → IsSquare ((b:ℤ)-(t^2:ℕ)) → b=t^2+u^2) →
    Listed n ∨ ∃ v : ℕ × ℕ × ℕ × ℕ, Represents n v ∧ ¬ IsSquare v.2.1

lemma primitive (h1 : H1) (h2 : H2) (h3 : H3) (n : ℕ) (hn : ¬ 16 ∣ n) :
    (∃ v, Represents n v) ∧ ((∃! v, Represents n v) → Listed n) := by
  by_cases ha : ∃ v : ℕ × ℕ × ℕ × ℕ, Represents n v ∧ IsSquare v.2.1
  · obtain ⟨⟨x,y,z,w⟩,r,s⟩ := ha
    refine ⟨⟨_,r⟩,fun un => ?_⟩
    have same (v) (h : Represents n v) : v=(x,y,z,w) := un.unique h r
    have sing : ∃! v : ℕ × ℕ × ℕ × ℕ, Represents n v ∧ IsSquare v.2.1 :=
      ⟨_,⟨r,s⟩,fun v h => same v h.1⟩
    obtain ⟨t,u,rfl,rfl,l,e⟩ := parametrize r s
    rcases h3 n hn sing t u z w l e (fun b hb => (isolated r un b hb).1 s) with h|⟨v,h,ns⟩
    · exact h
    · exact (ns (by rw [same v h]; exact s)).elim
  · obtain ⟨x,y,z,w,r,s,neg⟩ := h1 n hn ha
    refine ⟨⟨_,r⟩,fun un => ?_⟩
    exact h2 n hn ha ⟨_,⟨r,neg⟩,fun _ h => un.unique h.1 r⟩ x y z w r s neg
      (fun b hb => (isolated r un b hb).2 s)

theorem allInputs (h1 : H1) (h2 : H2) (h3 : H3) (n : ℕ) :
    (∃ v, Represents n v) ∧ ((∃! v, Represents n v) → Listed n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n=0
    · subst n
      exact ⟨⟨_,(family 0 0 0 0 0 rfl le_rfl).1⟩,fun _ => ⟨0,0,by decide,rfl⟩⟩
    by_cases d : 16 ∣ n
    · obtain ⟨m,rfl⟩ := d
      obtain ⟨⟨v,hv⟩,cls⟩ := ih m (by omega)
      refine ⟨⟨_,scale hv⟩,fun un => ?_⟩
      have one : ∃! v, Represents m v := by
        refine ⟨v,hv,fun u hu => ?_⟩
        exact (scaling m).injOn hu hv (un.unique (scale hu) (scale hv))
      obtain ⟨k,b,hb,h⟩ := cls one
      exact ⟨k+1,b,hb,by rw [h,pow_succ]; ring⟩
    exact primitive h1 h2 h3 n d

theorem main : H1 → H2 → H3 → OMA.R_oeis_a300708_c2_R1.H1 := by
  intro h1 h2 h3 n _
  exact allInputs h1 h2 h3 n

end OMA.R_oeis_a300708_c2_R1_H1_R1
