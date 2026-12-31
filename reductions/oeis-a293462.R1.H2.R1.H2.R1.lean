import OMAReductions.R_oeis_a293462_R1_H2_R1

-- Reduction oeis-a293462.R1.H2.R1.H2.R1 of step oeis-a293462.R1.H2.R1.H2
-- Credit: @vika527

namespace OMA.R_oeis_a293462_R1_H2_R1_H2_R1

open Matrix Polynomial

private theorem splitPrime (N : ℕ) :
    ∃ p : ℕ, N < p ∧ p.Prime ∧ ∃ t : ZMod p, t ^ 2 - t - 1 = 0 := by
  let u := 3 * N.factorial
  have hu : 3 ≤ u := by unfold u; have := Nat.factorial_pos N; omega
  let d := u ^ 2 - u - 1
  have he : d + u + 1 = u ^ 2 := by
    have : u + 1 ≤ u ^ 2 := by nlinarith
    unfold d
    omega
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by nlinarith)
  have hz : (d : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff d p).mpr hd
  have ht := congrArg (fun a : ℕ => (a : ZMod p)) he
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, hz, zero_add] at ht
  refine ⟨p, ?_, hp, u, ?_⟩
  · by_contra! h
    have hpu : p ∣ u := dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos h) _
    have h0 := (ZMod.natCast_eq_zero_iff u p).mpr hpu
    have : Fact p.Prime := ⟨hp⟩
    simp [h0] at ht
  · rw [← ht]
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a293462.R2.H2.R1.H1.lean (via LTS Wiki)
-- Path argument adapted from @xmx-114514 with the shifts local to this lemma.
private theorem pathCriterion {F : Type} [Field F] {m : ℕ} (f : ℕ → F) (t : F)
    (M : Matrix (Fin (m+1)) (Fin (m+1)) F)
    (form : ∀ i j, M i j = (if i = j then t else 0) - f (i.val+1+j.val))
    (edge : ∀ x, M *ᵥ x = 0 → x 0 = 0 ∧ x (Fin.last m) = 0 ∧
      (∑ j : Fin (m+1), f j.val * x j) = 0 ∧ (∑ j : Fin (m+1), f (m+2+j.val) * x j) = 0) : M.det ≠ 0 := by
  let pushL (x : Fin (m+1) → F) (i : Fin (m+1)) : F :=
    if h : 0 < i.val then x ⟨i.val-1, by omega⟩ else 0

  let pushR (x : Fin (m+1) → F) (i : Fin (m+1)) : F :=
    if h : i.val < m then x ⟨i.val+1, by omega⟩ else 0

  let moment (f : ℕ → F) (x : Fin (m+1) → F) (k : ℕ) : F :=
    ∑ j, f (k+j.val) * x j

  have shift (x : Fin (m+1) → F)
      (l : x 0 = 0) (r : x (Fin.last m) = 0) (k : ℕ) :
      moment f (pushL x + pushR x) (k+1) =
        moment f x (k+2) + moment f x k := by
    simp only [moment, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun i => f (k+2+i.val) * x i)]
      simp [pushL, r, Nat.add_comm, Nat.add_left_comm]
      rfl
    · rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun i => f (k+i.val) * x i)]
      simp [pushR, l, Nat.add_comm, Nat.add_left_comm]
      rfl

  have eq (x : Fin (m+1) → F) : M *ᵥ x = 0 ↔ ∀ i, moment f x (i.val+1) = t * x i := by
    rw [funext_iff]
    simp only [mulVec, dotProduct, form, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Pi.zero_apply, sub_eq_zero, moment]
    exact forall_congr' fun _ => eq_comm
  have stable (x : Fin (m+1) → F) (h : M *ᵥ x = 0) : M *ᵥ (pushL x + pushR x) = 0 := by
    obtain ⟨l,r,a,b⟩ := edge x h
    change moment f x (m+2) = 0 at b
    have a0 : moment f x 0 = 0 := by simpa [moment] using a
    rw [eq] at h ⊢
    intro i
    rw [shift x l r, Pi.add_apply, mul_add, add_comm (t * pushL x i)]
    congr 1
    · unfold pushR
      split
      · exact h ⟨i.val+1, by omega⟩
      · rw [show i.val+2 = m+2 by omega, b, mul_zero]
    · unfold pushL
      split
      · rename_i hi
        have e := h ⟨i.val-1, by omega⟩
        rw [Fin.val_mk, Nat.sub_add_cancel hi] at e
        exact e
      · rw [show i.val = 0 by omega, a0, mul_zero]
  have vanish (k : ℕ) (hk : k < m+1) : ∀ x, M *ᵥ x = 0 → x ⟨k,hk⟩ = 0 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x hx
      cases k with
      | zero => exact (edge x hx).1
      | succ k =>
        have e := ih k (by omega) (by omega) _ (stable x hx)
        simp only [Pi.add_apply, pushR, pushL, dif_pos (show k < m by omega)] at e
        split at e
        · rw [ih (k-1) (by omega) (by omega) _ hx, zero_add] at e
          exact e
        · simpa using e
  intro hs
  obtain ⟨x,hx,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hs
  exact hx (funext fun i => vanish i.val i.isLt x h)

/- For each fixed size we may discard finitely many bad primes separately
for each pair of boundary conditions. A prime factor of u²-u-1 with u a
multiple of a factorial avoids both exceptional sets. The Hankel profile
is extended one place on each side using the same finite power test. -/
def H1 : Prop :=
  ∀ m : ℕ, 10 ≤ m + 1 → ∃ N : ℕ, ∀ p : ℕ, N < p → p.Prime →
    ∀ t : ZMod p, t ^ 2 - t - 1 = 0 →
    let f := fun s : ℕ => if ∃ a k : Fin (2 * (m + 1) + 1),
      2 ≤ k.val ∧ a.val ^ k.val = s + 1 then (1 : ZMod p) else 0
    let M : Matrix (Fin (m+1)) (Fin (m+1)) (ZMod p) :=
      Matrix.of fun i j => (if i = j then t else 0) - f (i.val + 1 + j.val)
    ∀ x, M *ᵥ x = 0 → x 0 = 0 ∧ x (Fin.last m) = 0

def H2 : Prop :=
  ∀ m : ℕ, 10 ≤ m + 1 → ∃ N : ℕ, ∀ p : ℕ, N < p → p.Prime →
    ∀ t : ZMod p, t ^ 2 - t - 1 = 0 →
    let f := fun s : ℕ => if ∃ a k : Fin (2 * (m + 1) + 1),
      2 ≤ k.val ∧ a.val ^ k.val = s + 1 then (1 : ZMod p) else 0
    let M : Matrix (Fin (m+1)) (Fin (m+1)) (ZMod p) :=
      Matrix.of fun i j => (if i = j then t else 0) - f (i.val + 1 + j.val)
    ∀ x, M *ᵥ x = 0 →
      (∑ j : Fin (m+1), f j.val * x j) = 0 ∧
      (∑ j : Fin (m+1), f (m+2+j.val) * x j) = 0

theorem main : H1 → H2 → OMA.R_oeis_a293462_R1_H2_R1.H2 := by
  intro ends moments n hn
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨L, hl⟩ := ends m hn
    obtain ⟨R, hr⟩ := moments m hn
    obtain ⟨p, h, hp, t, ht⟩ := splitPrime (max L R)
    have : Fact p.Prime := ⟨hp⟩
    refine ⟨p, hp, ?_⟩
    let f := fun s : ℕ => if ∃ a k : Fin (2 * (m + 1) + 1),
      2 ≤ k.val ∧ a.val ^ k.val = s + 1 then (1 : ZMod p) else 0
    let B : Matrix (Fin (m+1)) (Fin (m+1)) (ZMod p) :=
      Matrix.of fun i j => if ∃ a k : Fin (2 * (m + 1) + 1),
        2 ≤ k.val ∧ a.val ^ k.val = i.val + j.val + 2 then 1 else 0
    let M : Matrix (Fin (m+1)) (Fin (m+1)) (ZMod p) :=
      Matrix.of fun i j => (if i = j then t else 0) - f (i.val + 1 + j.val)
    have detM := pathCriterion f t M (fun _ _ => rfl) (fun x hx => by
      obtain ⟨l,r⟩ := hl p (by omega) hp t ht x hx
      exact ⟨l,r,hr p (by omega) hp t ht x hx⟩)
    have form : Matrix.scalar (Fin (m+1)) t - B = M := by
      ext i j
      simp only [B, M, f, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
        Matrix.of_apply, show i.val + 1 + j.val + 1 = i.val + j.val + 2 by omega]
    change B.charpoly %ₘ (X ^ 2 - X - 1) ≠ 0
    intro hz
    have mon : (X ^ 2 - X - 1 : (ZMod p)[X]).Monic := by
      rw [sub_sub]
      apply monic_X_pow_sub
      rw [← C_1, degree_X_add_C]
      decide
    obtain ⟨q,hq⟩ := (modByMonic_eq_zero_iff_dvd mon).mp hz
    have ev : B.charpoly.eval t = 0 := by
      rw [hq, eval_mul, eval_sub, eval_sub, eval_pow, eval_X, eval_one, ht, zero_mul]
    rw [Matrix.eval_charpoly, form] at ev
    exact detM ev

end OMA.R_oeis_a293462_R1_H2_R1_H2_R1
