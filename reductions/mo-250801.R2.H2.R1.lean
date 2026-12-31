import OMAReductions.R_mo_250801_R2

-- Credit: @sunidhiashtekar. Uses the primitive-triple reduction of @RGerhardt-Pressmind.
namespace OMA.R_mo_250801_R2_H2_R1

/-- It suffices to solve primitive triples from which no three factors can be
removed simultaneously. The factors may each fail to be norms. Only their
pairwise products need to be norms. Pure ternary solutions are discharged
directly, including the cases covered by the parent's short-vector theorem. -/
def H1 : Prop :=
  let Nform := fun k x y : ℤ => x^2 + k*y^2
  let Rep := fun (k : ℤ) (n : ℕ) => ∃ x y : ℤ, Nform k x y = (n : ℤ)
  let Solution := fun (k : ℤ) (a b c : ℕ) =>
    ∃ x y u v s t : ℤ, (a : ℤ)*Nform k x y + b*Nform k u v + c*Nform k s t = (a : ℤ)*b*c
  ∀ k ∈ ({4,5,6,7,8,10} : Finset ℤ), ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    Squarefree a → Squarefree b → Squarefree c →
    (∀ d : ℕ, 1 < d → d ∣ a → ¬ Rep k d) → (∀ d : ℕ, 1 < d → d ∣ b → ¬ Rep k d) → (∀ d : ℕ, 1 < d → d ∣ c → ¬ Rep k d) →
    a.Coprime b → b.Coprime c → c.Coprime a →
    ¬ Rep k (a*b) → ¬ Rep k (b*c) → ¬ Rep k (c*a) →
    (¬ ∃ x y z : ℤ, (a : ℤ)*x^2 + b*y^2 + c*z^2 = (a : ℤ)*b*c) →
    (∀ d e f : ℕ, d ∣ a → e ∣ b → f ∣ c →
      Rep k (d*e) → Rep k (e*f) → Rep k (f*d) → d*e*f ≤ 1) →
    Solution k a b c

/-- Multiplication by three pairwise norms lifts any integral witness,
even when none of the individual coefficient factors is a norm. -/
def H2 : Prop :=
  let Nform := fun k x y : ℤ => x^2 + k*y^2
  let Rep := fun (k : ℤ) (n : ℕ) => ∃ x y : ℤ, Nform k x y = (n : ℤ)
  let Solution := fun (k : ℤ) (a b c : ℕ) =>
    ∃ x y u v s t : ℤ, (a : ℤ)*Nform k x y + b*Nform k u v + c*Nform k s t = (a : ℤ)*b*c
  ∀ (k : ℤ) (d e f a b c : ℕ),
    Rep k (d*e) → Rep k (e*f) → Rep k (f*d) →
    Solution k a b c → Solution k (d*a) (e*b) (f*c)

theorem primitive_descent (h : H1) (lift : H2) (k : ℤ) (hk : k ∈ ({4,5,6,7,8,10} : Finset ℤ))
    (size : ℕ) :
  let Nform := fun k x y : ℤ => x^2 + k*y^2
  let Rep := fun (k : ℤ) (n : ℕ) => ∃ x y : ℤ, Nform k x y = (n : ℤ)
  let Solution := fun (k : ℤ) (a b c : ℕ) =>
    ∃ x y u v s t : ℤ, (a : ℤ)*Nform k x y + b*Nform k u v + c*Nform k s t = (a : ℤ)*b*c
  ∀ a b c : ℕ, a*b*c = size → 0 < a → 0 < b → 0 < c →
    Squarefree a → Squarefree b → Squarefree c →
    (∀ d : ℕ, 1 < d → d ∣ a → ¬ Rep k d) → (∀ d : ℕ, 1 < d → d ∣ b → ¬ Rep k d) → (∀ d : ℕ, 1 < d → d ∣ c → ¬ Rep k d) →
    a.Coprime b → b.Coprime c → c.Coprime a → Solution k a b c := by
  intro Nform Rep Solution
  induction size using Nat.strong_induction_on with
  | h size ih =>
    intro a b c hsize ha hb hc sa sb sc pa pb pc ab bc ca
    by_cases hab : Rep k (a*b)
    · obtain ⟨x,y,hx⟩ := hab
      exact ⟨0,0,0,0,x,y,by rw [hx]; push_cast; dsimp [Nform]; ring⟩
    by_cases hbc : Rep k (b*c)
    · obtain ⟨x,y,hx⟩ := hbc
      exact ⟨x,y,0,0,0,0,by rw [hx]; push_cast; dsimp [Nform]; ring⟩
    by_cases hca : Rep k (c*a)
    · obtain ⟨x,y,hx⟩ := hca
      exact ⟨0,0,x,y,0,0,by rw [hx]; push_cast; dsimp [Nform]; ring⟩
    by_cases axial : ∃ x y z : ℤ, (a : ℤ)*x^2+b*y^2+c*z^2=(a : ℤ)*b*c
    · obtain ⟨x,y,z,hx⟩ := axial
      exact ⟨x,0,y,0,z,0,by simpa [Nform] using hx⟩
    by_cases reduced : ∀ d e f : ℕ, d ∣ a → e ∣ b → f ∣ c →
        Rep k (d*e) → Rep k (e*f) → Rep k (f*d) → d*e*f ≤ 1
    · exact h k hk a b c ha hb hc sa sb sc pa pb pc ab bc ca hab hbc hca axial reduced
    push Not at reduced
    obtain ⟨d,e,f,⟨u,rfl⟩,⟨v,rfl⟩,⟨w,rfl⟩,de,ef,fd,large⟩ := reduced
    have hu : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at ha)
    have hv : 0 < v := Nat.pos_of_ne_zero (by rintro rfl; simp at hb)
    have hw : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; simp at hc)
    have du : u ∣ d*u := dvd_mul_left u d
    have dv : v ∣ e*v := dvd_mul_left v e
    have dw : w ∣ f*w := dvd_mul_left w f
    have less : u*v*w < size := by
      rw [← hsize, show d*u*(e*v)*(f*w) = d*e*f*(u*v*w) by ring]
      simpa using Nat.mul_lt_mul_of_pos_right large (Nat.mul_pos (Nat.mul_pos hu hv) hw)
    apply lift k d e f u v w de ef fd
    exact ih _ less u v w rfl hu hv hw (sa.squarefree_of_dvd du)
      (sb.squarefree_of_dvd dv) (sc.squarefree_of_dvd dw)
      (fun j hj hd => pa j hj (hd.trans du)) (fun j hj hd => pb j hj (hd.trans dv))
      (fun j hj hd => pc j hj (hd.trans dw)) (ab.of_dvd du dv)
      (bc.of_dvd dv dw) (ca.of_dvd dw du)

theorem main : H1 → H2 → OMA.R_mo_250801_R2.H2 := by
  intro h lift k hk a b c ha hb hc sa sb sc pa pb pc ab bc ca _ _
  exact primitive_descent h lift k hk _ a b c rfl ha hb hc sa sb sc pa pb pc ab bc ca

end OMA.R_mo_250801_R2_H2_R1
