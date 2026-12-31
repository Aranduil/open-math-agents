import OMAStatements.S_oeis_a352636

-- Reduction oeis-a352636.R2
-- Credit: @Gonhog-Creator, with Codex
-- Source: Zhi-Wei Sun, https://oeis.org/A352636
-- Statement by @ceejcake. The finset bridge and finite checks are
-- adapted from @micmor624, PR 379023. The signed descent below is separate.

namespace OMA.R_oeis_a352636_R2
open OMA.S_oeis_a352636

-- Remove the sign restriction on the mixed term of the binary form.
-- A positive-cross witness w,x also gives a negative-cross witness
-- u = w + y*z*x, v = x. The reverse conversion is the issue.
def H1 : Prop :=
  ∀ n : Nat, 46 < n → ∃ y z r u v : Nat,
    n = r + y^4 + 2*z^4 ∧ u^2 + 3*v^2 = r + (y*z)*u*v

-- Only the reduced obstruction remains. No signed representation
-- with 3 dividing the shift product is allowed in this step.
def H2 : Prop :=
  ∀ n : Nat, 46 < n →
    (∀ y z r u v : Nat, n = r + y^4 + 2*z^4 →
      u^2 + 3*v^2 = r + (y*z)*u*v → ¬ 3 ∣ y*z) →
    ∀ y z r u v : Nat, n = r + y^4 + 2*z^4 → 0 < r →
      u^2 + 3*v^2 = r + (y*z)*u*v →
      0 < u → 2*u ≤ (y*z)*v → (y*z)*u < 6*v → ¬ 3 ∣ (y*z)*u →
      ∃ w x c d : Nat, w^2 + 3*x^2 + c^4 + 2*d^4 + w*x*c*d = n

-- If the two root reflections are integral, either one variable
-- disappears from the negative cross term, or the height decreases.
theorem reflect (r m u v : Nat) (hr : 0 < r)
    (eq : u^2 + 3*v^2 = r + m*u*v) :
    (∃ w x : Nat, w^2 + 3*x^2 + m*w*x = r) ∨
    (∃ p q : Nat, p^2 + 3*q^2 = r + m*p*q ∧ p+q < u+v) ∨
    (0 < u ∧ 2*u ≤ m*v ∧ m*u < 6*v ∧ ¬ 3 ∣ m*u) := by
  by_cases h : m*v ≤ u
  · obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le h
    left
    exact ⟨w,v,by grind⟩
  by_cases h' : m*v < 2*u
  · right; left
    obtain ⟨p,hp⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (Nat.lt_of_not_ge h))
    exact ⟨p,v,by grind,by omega⟩
  by_cases hu : u = 0
  · subst u
    exact Or.inl ⟨0,v,by grind⟩
  have hv : m*u < 6*v := by
    have h1 := Nat.mul_le_mul_right u (Nat.le_of_not_gt h')
    by_cases hc : 6*v ≤ m*u
    · have h4 := Nat.mul_le_mul_right v hc
      grind
    omega
  by_cases hd : 3 ∣ m*u
  · obtain ⟨b,hb⟩ := hd
    by_cases hle : b ≤ v
    · obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le hle
      exact Or.inl ⟨u,x,by grind⟩
    obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le (show v ≤ b by omega)
    exact Or.inr (Or.inl ⟨u,q,by grind,by omega⟩)
  exact Or.inr (Or.inr ⟨by omega,by omega,hv,hd⟩)

-- Each unsuccessful integral reflection decreases u+v.
theorem descend (r m : Nat) (hr : 0 < r) (u v : Nat)
    (eq : u^2 + 3*v^2 = r + m*u*v) :
    (∃ w x : Nat, w^2 + 3*x^2 + m*w*x = r) ∨
    (∃ p q : Nat, p^2 + 3*q^2 = r + m*p*q ∧
      0 < p ∧ 2*p ≤ m*q ∧ m*p < 6*q ∧ ¬ 3 ∣ m*p) := by
  rcases reflect r m u v hr eq with h | ⟨p,q,e,lt⟩ | h
  · exact Or.inl h
  · exact descend r m hr p q e
  · exact Or.inr ⟨u,v,eq,h⟩
termination_by u+v

theorem cover (h1 : H1) (h2 : H2) (n : Nat) (hn : 46 < n) :
    ∃ w x c d : Nat, w^2 + 3*x^2 + c^4 + 2*d^4 + w*x*c*d = n := by
  have convert (y z r u v : Nat) (he : n = r + y^4 + 2*z^4)
      (eq : u^2 + 3*v^2 = r + (y*z)*u*v)
      (handle : ∀ p q : Nat, p^2 + 3*q^2 = r + (y*z)*p*q →
        0 < p → 2*p ≤ (y*z)*q → (y*z)*p < 6*q → ¬ 3 ∣ (y*z)*p →
        ∃ w x c d : Nat, w^2 + 3*x^2 + c^4 + 2*d^4 + w*x*c*d = n) :
      ∃ w x c d : Nat, w^2 + 3*x^2 + c^4 + 2*d^4 + w*x*c*d = n := by
    by_cases hr : 0 < r
    · rcases descend r (y*z) hr u v eq with ⟨w,x,hw⟩ | ⟨p,q,hp,hpos,hsmall,hbound,hbad⟩
      · exact ⟨w,x,y,z,by grind⟩
      · exact handle p q hp hpos hsmall hbound hbad
    exact ⟨0,0,y,z,by grind⟩
  by_cases h : ∃ y z r u v : Nat, n = r + y^4 + 2*z^4 ∧
      u^2 + 3*v^2 = r + (y*z)*u*v ∧ 3 ∣ y*z
  · obtain ⟨y,z,r,u,v,he,eq,hd⟩ := h
    apply convert y z r u v he eq
    intro p q _ _ _ _ hbad
    exact False.elim (hbad (Nat.dvd_mul_right_of_dvd hd p))
  have noShift : ∀ y z r u v : Nat, n = r + y^4 + 2*z^4 →
      u^2 + 3*v^2 = r + (y*z)*u*v → ¬ 3 ∣ y*z :=
    fun y z r u v he eq hd => h ⟨y,z,r,u,v,he,eq,hd⟩
  obtain ⟨y,z,r,u,v,he,eq⟩ := h1 n hn
  by_cases hr : 0 < r
  · apply convert y z r u v he eq
    intro p q
    exact h2 n hn noShift y z r p q he hr
  exact ⟨0,0,y,z,by grind⟩

lemma represented (n w x y z : ℕ)
    (e : w ^ 2 + 3 * x ^ 2 + y ^ 4 + 2 * z ^ 4 + w * x * y * z = n) :
    0 < a n := by
  have hw : w ≤ n.sqrt := Nat.le_sqrt'.mpr (by omega)
  have hx : x ≤ (n / 3).sqrt := Nat.le_sqrt'.mpr (by omega)
  have hy : y ≤ n.sqrt.sqrt := by
    rw [Nat.le_sqrt', Nat.le_sqrt', ← pow_mul]
    norm_num
    omega
  have hz : z ≤ (n / 2).sqrt.sqrt := by
    rw [Nat.le_sqrt', Nat.le_sqrt', ← pow_mul]
    norm_num
    omega
  rw [a, Finset.card_pos]
  refine ⟨(w,x,y,z), Finset.mem_filter.mpr ⟨?_,e⟩⟩
  simp only [Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]
  exact ⟨hw,hx,hy,hz⟩


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma exceptional : a 46 = 0 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma prefix_ok : ∀ i : Fin 46, 0 < a i.val := by decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a352636.main := by
  intro h1 h2 n
  constructor
  · intro hpos he
    subst n
    rw [exceptional] at hpos
    omega
  · intro hne
    by_cases h : n < 46
    · exact prefix_ok ⟨n,h⟩
    obtain ⟨w,x,c,d,he⟩ := cover h1 h2 n (by omega)
    exact represented n w x c d he

end OMA.R_oeis_a352636_R2
