import OMAReductions.R_mo_330240_R1_H2_R2

-- Credit: @artnoage
-- Source: https://mathoverflow.net/questions/330240
-- Use the two span-preserving operators proved by @a458312 in the parent.
-- Their adjoints constrain a binary array attached to a separating functional.
namespace OMA.R_mo_330240_R1_H2_R2_H1_R1

open Polynomial OMA.S_mo_330240 OMA.R_mo_330240_R1_H2_R2

private lemma shift_pow (d : ℕ) :
    X * (contract 2 ((X : (ZMod 2)[X])^d))^2 = if d%2 = 0 then X^(d+1) else 0 := by
  split
  · rename_i h
    have e : (X : (ZMod 2)[X])^d = (X^(d/2))^2 := by
      rw [← pow_mul,show d/2*2=d by omega]
    have sq (p : (ZMod 2)[X]) : contract 2 (p^2) = p := by
      rw [← ZMod.expand_card, contract_expand 2 (by decide : 2 ≠ 0)]
    rw [e,sq,← e,← pow_succ']
  · rename_i h
    have z : contract 2 ((X : (ZMod 2)[X])^d) = 0 := by
      ext k
      rw [coeff_contract (by decide : 2 ≠ 0),coeff_X_pow,coeff_zero,if_neg (by omega)]
    simp [z]

-- A single nonzero bit forces another in the next dyadic interval.
def H1 : Prop :=
  ∀ u : ℕ → ℕ → ZMod 2,
    (∀ n, u n 0 = 0) →
    (∀ i, u 0 i = 0 ∧ u 1 i = 0 ∧ u 3 i = u 2 (i+1)) →
    (∀ n i, u (n+4) i = u n (i+4) + u (n+1) (i+2) + u (n+2) (i+1)) →
    ∀ d, u 2 d ≠ 0 → ∃ k, d < k ∧ k ≤ 2*d ∧ u 2 k ≠ 0

-- No polynomials or spans occur in this simultaneous binary recurrence.
def H2 : Prop :=
  ∀ u : List Bool → ℕ → ℕ → ZMod 2,
    (∀ w n, u w n 0 = 0) →
    (∀ w i, u w 0 i = 0 ∧ u w 1 i = 0 ∧ u w 3 i = u w 2 (i+1)) →
    (∀ w n i, u w (n+4) i = u w n (i+4) + u w (n+1) (i+2) + u w (n+2) (i+1)) →
    (∀ w d, u (true::w) 2 d = u w 2 (4*d+5)) →
    (∀ w d, u (false::w) 2 d = if d%2 = 0 then u w 2 (d+1) else 0) →
    (∀ w d, u w 2 d ≠ 0 → ∃ k, d < k ∧ k ≤ 2*d ∧ u w 2 k ≠ 0) →
    ∀ j, u [] 2 (16*j+12) = 0

theorem main : H1 → H2 → OMA.R_mo_330240_R1_H2_R2.H1 := by
  intro gap binary j
  by_contra hn
  obtain ⟨f,nz,kill⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  let T (b : Bool) (p : (ZMod 2)[X]) :=
    if b then X^5 * p^4 else X * (contract 2 p)^2
  let F (w : List Bool) (p : (ZMod 2)[X]) := f (w.foldl (fun q b ↦ T b q) p)
  have cons (b w p) : F (b::w) p = F w (T b p) := rfl
  have add (w : List Bool) (p q : (ZMod 2)[X]) : F w (p+q) = F w p + F w q := by
    induction w generalizing p q with
    | nil => exact map_add f p q
    | cons b w ih =>
      have e : T b (p+q) = T b p + T b q := by
        cases b
        · simp only [T,Bool.false_eq_true,if_false,contract_add (by decide : 2 ≠ 0),
            add_pow_char,mul_add]
        · simp only [T,if_true,show 4=2*2 by rfl,pow_mul,add_pow_char,mul_add]
      rw [cons,cons,cons,e,ih]
  have zero (w : List Bool) (p : (ZMod 2)[X])
      (hp : p ∈ Submodule.span (ZMod 2) (Set.range A)) : F w p = 0 := by
    induction w generalizing p with
    | nil =>
      have h : f p ∈ (Submodule.span (ZMod 2) (Set.range A)).map f := Submodule.mem_map_of_mem hp
      rw [kill,Submodule.mem_bot] at h
      exact h
    | cons b w ih =>
      rw [cons]
      apply ih
      cases b
      · exact even_shift p hp
      · exact five p hp
  let u := fun w n (i : ℕ) ↦ F w (X^i * A n)
  have edge (w n) : u w n 0 = 0 := by
    simp only [u,pow_zero,one_mul]
    exact zero w _ (gen n)
  have z (w) : F w 0 = 0 := zero w _ (Submodule.zero_mem _)
  have start (w i) : u w 0 i = 0 ∧ u w 1 i = 0 ∧ u w 3 i = u w 2 (i+1) := by
    simp only [u,A,mul_zero,mul_one,z,pow_succ,and_self]
  have step (w n i) :
      u w (n+4) i = u w n (i+4) + u w (n+1) (i+2) + u w (n+2) (i+1) := by
    have e : X^i * A (n+4) = X^(i+4) * A n + X^(i+2) * A (n+1) + X^(i+1) * A (n+2) := by
      rw [A]
      ring
    simp only [u,e,add]
  have up (w d) : u (true::w) 2 d = u w 2 (4*d+5) := by
    simp only [u,A,mul_one,cons,T,if_true,← pow_mul,← pow_add,show 5+d*4=4*d+5 by omega]
  have side (w d) : u (false::w) 2 d = if d%2 = 0 then u w 2 (d+1) else 0 := by
    simp only [u,A,mul_one,cons,T,Bool.false_eq_true,if_false,shift_pow]
    split <;> simp [z]
  have h := binary u edge start step up side
    (fun w ↦ gap (u w) (edge w) (start w) (step w)) j
  apply nz
  simpa only [u,A,mul_one,F,List.foldl_nil] using h

end OMA.R_mo_330240_R1_H2_R2_H1_R1
