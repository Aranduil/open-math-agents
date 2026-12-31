import OMAReductions.R_mo_330240_R1_H2_R2_H1_R1

-- Credit: @mikkolaaks0
-- Source: https://mathoverflow.net/questions/330240

/-!
Use the false branch of @artnoage's array to remove every odd coordinate.
Doubling the recurrence leaves a fourth-order recurrence on the remaining
entries. Only the top five diagonals of its coefficient triangle are needed.
Their period 16 restricts the first nonzero coordinate and its neighbours.
The reduced questions have no tree of words or cross-array conditions.
-/

namespace OMA.R_mo_330240_R1_H2_R2_H1_R1_H2_R1

private lemma doubled (u : ℕ → ℕ → ZMod 2)
    (step : ∀ n i, u (n+4) i = u n (i+4) + u (n+1) (i+2) + u (n+2) (i+1))
    (n i : ℕ) :
    u (n+8) i = u n (i+8) + u (n+2) (i+4) + u (n+4) (i+2) := by
  have cancel : ∀ a b c d e f : ZMod 2,
      (a+b+c) + (b+d+e) + (c+e+f) = a+d+f := by decide
  rw [step (n+4) i, step n (i+4), step (n+1) (i+2), step (n+2) (i+1)]
  exact cancel _ _ _ _ _ _

-- A zero prefix of length m lets us truncate after the fifth diagonal
-- throughout the triangle n+i ≤ m+5.
set_option maxHeartbeats 2400000 in
private lemma first_bit (u : ℕ → ℕ → ZMod 2)
    (edge : ∀ n, u n 0 = 0)
    (start : ∀ i, u 0 i = 0 ∧ u 1 i = 0 ∧ u 3 i = u 2 (i+1))
    (step : ∀ n i, u (n+4) i = u n (i+4) + u (n+1) (i+2) + u (n+2) (i+1))
    (odd : ∀ i, i%2 = 1 → u 2 i = 0)
    (m : ℕ) (before : ∀ i < 2*m, u 2 i = 0) (nz : u 2 (2*m) ≠ 0) :
    u 2 (2*m+2) = 0 ∧ u 2 (2*m+6) = 0 ∧
      ((2*m)%16 = 10 ∨ ((2*m)%16 = 14 ∧
        u 2 (2*m+4) = (if (2*m)%32 = 14 then u 2 (2*m) else 0))) := by
  let X (i : ℕ) := u 2 (2*i)
  let R (n i : ℕ) := u (2*n) (2*i)
  have eqR (n i : ℕ) : R (n+4) i = R n (i+4) + R (n+1) (i+2) + R (n+2) (i+1) := by
    simpa [R, Nat.mul_add] using doubled u step (2*n) (2*i)
  have four (i : ℕ) : u 4 i = u 2 (i+1) := by
    rw [step 0, (start _).1, (start _).2.1, zero_add, zero_add]
  have six (i : ℕ) : R 3 i = X (i+2) + X (i+1) := by
    change u 6 (2*i) = _
    rw [step 2, (start _).2.2, odd (2*i+2+1) (by omega), add_zero, four]
    simp [X, Nat.mul_add, Nat.add_assoc]
  let band (s : ℕ) (a b c d e : ZMod 2) :=
    match s with
    | 0 => a
    | 1 => 0
    | 2 => a+b
    | 3 => b
    | 4 => a+b+c
    | 5 => b
    | 6 => a+d
    | 7 => d
    | 8 => a+e
    | 9 => 0
    | 10 => a+b+d+e
    | 11 => b+d
    | 12 => a+b+c
    | 13 => b
    | 14 => a
    | _ => 0
  have period : ∀ s : Fin 16, ∀ a b c d e : ZMod 2,
      band ((s.val+4)%16) a b c d e =
        band s.val a b c d e + band ((s.val+1)%16) b c d e 0 +
          band ((s.val+2)%16) b c d e 0 := by
    unfold band
    decide +kernel
  have roll (n : ℕ) (a b c d e : ZMod 2) :
      band ((n+4+15)%16) a b c d e = band ((n+15)%16) a b c d e +
        band ((n+1+15)%16) b c d e 0 + band ((n+2+15)%16) b c d e 0 := by
    have h := period ⟨(n+15)%16, by omega⟩ a b c d e
    change band (((n+15)%16+4)%16) a b c d e = _ at h
    rw [show (n+4+15)%16 = ((n+15)%16+4)%16 by omega,
        show (n+1+15)%16 = ((n+15)%16+1)%16 by omega,
        show (n+2+15)%16 = ((n+15)%16+2)%16 by omega]
    exact h
  have top (n i : ℕ) (cap : n+i ≤ m+5) :
      R n i = band ((n+15)%16) (X (n+i-1)) (X (n+i-2))
        (X (n+i-3)) (X (n+i-4)) (X (n+i-5)) := by
    induction n using Nat.strong_induction_on generalizing i with
    | h n ih =>
      by_cases small : n < 4
      · interval_cases n
        · exact (start _).1
        · change X i = X (1+i-1)
          rw [show 1+i-1 = i by omega]
        · exact (four (2*i)).trans (odd (2*i+1) (by omega))
        · change R 3 i = X (3+i-1)+X (3+i-2)
          rw [six, show 3+i-1 = i+2 by omega, show 3+i-2 = i+1 by omega]
      obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ n by omega)
      have tail : X (l+i+3-5) = 0 := by
        have pos : 0 < m := by
          by_contra! h
          exact nz (by rw [show 2*m=0 by omega, edge])
        exact before _ (by omega)
      rw [eqR, ih l (by omega) (i+4) (by omega),
        ih (l+1) (by omega) (i+2) (by omega), ih (l+2) (by omega) (i+1) (by omega),
        show l+(i+4)=l+4+i by omega, show l+1+(i+2)=l+i+3 by omega,
        show l+2+(i+1)=l+i+3 by omega, tail]
      rw [show l+i+3-1=l+4+i-2 by omega, show l+i+3-2=l+4+i-3 by omega,
        show l+i+3-3=l+4+i-4 by omega, show l+i+3-4=l+4+i-5 by omega]
      exact (roll l _ _ _ _ _).symm
  have pos : 0 < m := by
    by_contra! h
    exact nz (by rw [show 2*m=0 by omega, edge])
  have init (j : ℕ) (hj : j < m) : X j = 0 := before _ (by omega)
  have atEdge (j : ℕ) (hj : j ≤ 4) :
      band ((m+j)%16) (X (m+j)) (X (m+j-1)) (X (m+j-2))
        (X (m+j-3)) (X (m+j-4)) = 0 := by
    have h := (top (m+j+1) 0 (by omega)).symm.trans (edge _)
    rw [show (m+j+1+15)%16=(m+j)%16 by omega, Nat.add_zero,
      show m+j+1-1=m+j by omega, show m+j+1-2=m+j-1 by omega,
      show m+j+1-3=m+j-2 by omega, show m+j+1-4=m+j-3 by omega,
      show m+j+1-5=m+j-4 by omega] at h
    exact h
  have p0 := atEdge 0 (by decide)
  rw [Nat.add_zero,
    init (m-1) (by omega),
    init (m-2) (by omega),
    init (m-3) (by omega),
    init (m-4) (by omega)] at p0
  have p1 := atEdge 1 (by decide)
  rw [show m+1-1=m by omega,
    show m+1-2=m-1 by omega,
    init (m-1) (by omega),
    show m+1-3=m-2 by omega,
    init (m-2) (by omega),
    show m+1-4=m-3 by omega,
    init (m-3) (by omega)] at p1
  have p2 := atEdge 2 (by decide)
  rw [show m+2-1=m+1 by omega,
    show m+2-2=m by omega,
    show m+2-3=m-1 by omega,
    init (m-1) (by omega),
    show m+2-4=m-2 by omega,
    init (m-2) (by omega)] at p2
  have p3 := atEdge 3 (by decide)
  rw [show m+3-1=m+2 by omega,
    show m+3-2=m+1 by omega,
    show m+3-3=m by omega,
    show m+3-4=m-1 by omega,
    init (m-1) (by omega)] at p3
  have p4 := atEdge 4 (by decide)
  rw [show m+4-1=m+3 by omega,
    show m+4-2=m+2 by omega,
    show m+4-3=m+1 by omega,
    show m+4-4=m by omega] at p4
  have check : ∀ s : Fin 16, ∀ a b c d e : ZMod 2, a ≠ 0 →
      band s.val a 0 0 0 0 = 0 →
      band ((s.val+1)%16) b a 0 0 0 = 0 →
      band ((s.val+2)%16) c b a 0 0 = 0 →
      band ((s.val+3)%16) d c b a 0 = 0 →
      band ((s.val+4)%16) e d c b a = 0 →
      b = 0 ∧ d = 0 ∧ (s.val = 5 ∨ s.val = 13 ∨
        (s.val = 7 ∧ c = a) ∨ (s.val = 15 ∧ c = 0)) := by
    unfold band
    decide +kernel
  have test := check ⟨m%16, by omega⟩ (X m) (X (m+1)) (X (m+2)) (X (m+3)) (X (m+4)) nz
  dsimp only at test
  rw [show (m%16+1)%16=(m+1)%16 by omega,
    show (m%16+2)%16=(m+2)%16 by omega, show (m%16+3)%16=(m+3)%16 by omega,
    show (m%16+4)%16=(m+4)%16 by omega] at test
  have res := test p0 p1 p2 p3 p4
  rw [show 2*m+2=2*(m+1) by omega, show 2*m+4=2*(m+2) by omega,
    show 2*m+6=2*(m+3) by omega]
  refine ⟨res.1,res.2.1,?_⟩
  rcases res.2.2 with h|h|⟨h,e⟩|⟨h,e⟩
  · left; omega
  · left; omega
  · exact Or.inr ⟨by omega,by rw [if_pos (by omega : (2*m)%32=14)]; exact e⟩
  · exact Or.inr ⟨by omega,by rw [if_neg (by omega : (2*m)%32≠14)]; exact e⟩

def H1 : Prop :=
  ∀ u : ℕ → ℕ → ZMod 2,
    (∀ n, u n 0 = 0) →
    (∀ i, u 0 i = 0 ∧ u 1 i = 0 ∧ u 3 i = u 2 (i+1)) →
    (∀ n i, u (n+4) i = u n (i+4) + u (n+1) (i+2) + u (n+2) (i+1)) →
    (∀ i, i%2 = 1 → u 2 i = 0) →
    ∀ d, d%16 = 10 → (∀ i < d, u 2 i = 0) →
      u 2 (d+2) = 0 → u 2 (d+6) = 0 → u 2 d = 0

def H2 : Prop :=
  ∀ u : ℕ → ℕ → ZMod 2,
    (∀ n, u n 0 = 0) →
    (∀ i, u 0 i = 0 ∧ u 1 i = 0 ∧ u 3 i = u 2 (i+1)) →
    (∀ n i, u (n+4) i = u n (i+4) + u (n+1) (i+2) + u (n+2) (i+1)) →
    (∀ i, i%2 = 1 → u 2 i = 0) →
    ∀ d, d%16 = 14 → (∀ i < d, u 2 i = 0) →
      u 2 (d+2) = 0 → u 2 (d+6) = 0 →
      u 2 (d+4) = (if d%32 = 14 then u 2 d else 0) → u 2 d = 0

theorem main : H1 → H2 → OMA.R_mo_330240_R1_H2_R2_H1_R1.H2 := by
  intro ten fourteen u edge start step _ side _ j
  have even_zero (w : List Bool) (odd : ∀ i, i%2 = 1 → u w 2 i = 0) :
      ∀ i, u w 2 i = 0 := by
    intro i
    by_contra hi
    have ex : ∃ d, u w 2 d ≠ 0 := ⟨i,hi⟩
    let d := Nat.find ex
    have nz : u w 2 d ≠ 0 := Nat.find_spec ex
    have prior : ∀ l < d, u w 2 l = 0 := by
      intro l hl
      by_contra h
      exact (Nat.find_min ex hl) h
    have ev : 2*(d/2) = d := by
      by_contra h
      exact nz (odd d (by omega))
    have info := first_bit (u w) (edge w) (start w) (step w) odd (d/2)
      (by rw [ev]; exact prior) (by rw [ev]; exact nz)
    rw [ev] at info
    obtain ⟨a,b,c|⟨c,e⟩⟩ := info
    · exact nz (ten (u w) (edge w) (start w) (step w) odd d c prior a b)
    · exact nz (fourteen (u w) (edge w) (start w) (step w) odd d c prior a b e)
  apply even_zero []
  intro i hi
  have h := even_zero [false] (fun k hk => by
    rw [side, if_neg (by omega : k%2 ≠ 0)]) (i-1)
  rw [side, if_pos (by omega : (i-1)%2=0), Nat.sub_add_cancel (by omega : 1 ≤ i)] at h
  exact h

end OMA.R_mo_330240_R1_H2_R2_H1_R1_H2_R1



