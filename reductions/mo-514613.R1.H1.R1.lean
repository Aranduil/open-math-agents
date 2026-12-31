import OMAReductions.R_mo_514613_R1
import Mathlib

-- Credit: @kumagi
/-!
# Sun's prime-difference conjecture, symmetric sector
Source: https://mathoverflow.net/questions/514613 and OEIS A228638.
Following the reversal split by @Abomination81 in PR #133037.

Let μ(k) count k-step walks from zero on the integer line ending at signed
primes. Both parities are controlled by the *same* monic orthogonal
polynomials for μ. The first two leading Hankel determinants vanish,
so begin at degree three. Even orders use the Christoffel modification
by X+2. Related general identities: Basor & Ehrhardt (math/0008075)
and Krattenthaler (arXiv:2101.04225). All nonvanishing here is over ℚ, without positivity assumptions.
-/
namespace OMA.R_mo_514613_R1_H1_R1
open Matrix OMA.S_mo_514613

/-- The monic residual has nonzero pairing with the next monomial. -/
def H1 : Prop :=
  let μ (k : ℕ) : ℚ := 2 * ∑ i ∈ Finset.range (k+1),
    if (k - 2*i).Prime then (k.choose i : ℚ) else 0
  ∀ m : ℕ, 3 ≤ m → ∀ c : Fin m → ℚ,
    (∀ i : Fin m, ∑ j : Fin m, μ (i.val + j.val) * c j = μ (i.val + m)) →
    ∑ j : Fin m, μ (m + j.val) * c j ≠ μ (m + m)

/-- The same monic residual does not vanish at the left endpoint -2. -/
def H2 : Prop :=
  let μ (k : ℕ) : ℚ := 2 * ∑ i ∈ Finset.range (k+1),
    if (k - 2*i).Prime then (k.choose i : ℚ) else 0
  ∀ m : ℕ, 3 ≤ m → ∀ c : Fin m → ℚ,
    (∀ i : Fin m, ∑ j : Fin m, μ (i.val + j.val) * c j = μ (i.val + m)) →
    ∑ j : Fin m, (-2 : ℚ) ^ j.val * c j ≠ (-2 : ℚ) ^ m


/-- Count just the walks to positive primes. Reflection supplies the other half. -/
theorem moments (f : ℕ → ℤ → ℚ)
    (hf : ∀ z, f 0 z = if z.natAbs.Prime then 1 else 0)
    (hs : ∀ k z, f (k+1) z = f k (z-1) + f k (z+1)) (k : ℕ) :
    f k 0 = 2 * ∑ i ∈ Finset.range (k+1),
      if (k - 2*i).Prime then (k.choose i : ℚ) else 0 := by
  let T (n : ℕ) (z : ℤ) (i : ℕ) : ℚ :=
    if (z+n-2*i).toNat.Prime then n.choose i else 0
  let P (n : ℕ) (z : ℤ) := ∑ i ∈ Finset.range (n+1), T n z i
  have pascal (n : ℕ) (z : ℤ) : P (n+1) z = P n (z-1) + P n (z+1) := by
    have mid (i : ℕ) : T (n+1) z (i+1) = T n (z-1) i + T n (z+1) (i+1) := by
      unfold T
      rw [show z+↑(n+1:ℕ)-2*↑(i+1:ℕ) = z-1+n-2*i by omega,
        show z+1+n-2*↑(i+1:ℕ) = z-1+n-2*i by omega]
      split <;> simp [Nat.choose_succ_succ]
    have first : T (n+1) z 0 = T n (z+1) 0 := by
      unfold T
      rw [show z+↑(n+1:ℕ) = z+1+n by omega, Nat.choose_zero_right, Nat.choose_zero_right]
    have last : T n (z+1) (n+1) = 0 := by simp [T]
    have tail : (∑ i ∈ Finset.range (n+1), T n (z+1) (i+1)) + T n (z+1) 0 = P n (z+1) := by
      rw [← Finset.sum_range_succ', Finset.sum_range_succ, last, add_zero]
    unfold P
    rw [Finset.sum_range_succ', first]
    simp_rw [mid]
    rw [Finset.sum_add_distrib, add_assoc, tail]
  have walk (l : ℕ) (z : ℤ) : f l z = P l z + P l (-z) := by
    induction l generalizing z with
    | zero =>
      rw [hf]
      rcases le_total 0 z with h | h
      · simp [P, T, Nat.not_prime_zero, show (-z).toNat = 0 by omega, show z.toNat = z.natAbs by omega]
      · simp [P, T, Nat.not_prime_zero, show z.toNat = 0 by omega, show (-z).toNat = z.natAbs by omega]
    | succ l ih =>
      rw [hs, ih, ih, pascal, pascal, show -(z-1) = -z+1 by ring, show -(z+1) = -z-1 by ring]
      ring
  rw [walk, neg_zero, ← two_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold T
  rw [show ((0:ℤ)+k-2*i).toNat = k-2*i by omega]

/-- In particular, only the prime 2 contributes at even times. -/
theorem even_moment (l : ℕ) :
    (∑ i ∈ Finset.range (2*(l+1)+1),
      if (2*(l+1)-2*i).Prime then ((2*(l+1)).choose i : ℚ) else 0) =
      (2*(l+1)).choose l := by
  rw [Finset.sum_eq_single_of_mem l (Finset.mem_range.mpr (by omega))]
  · rw [show 2*(l+1)-2*l = 2 by omega, if_pos Nat.prime_two]
  · intro i _ ne
    refine if_neg fun h => ?_
    rcases h.eq_two_or_odd with e | e
    · omega
    · omega

theorem onto {m : ℕ} (B : Matrix (Fin m) (Fin m) ℚ)
    (h : ∀ x, B *ᵥ x = 0 → x = 0) : Function.Surjective B.mulVec := by
  apply mulVec_surjective_iff_isUnit.mpr
  apply mulVec_injective_iff_isUnit.mp
  intro x y hxy
  exact sub_eq_zero.mp (h _ (by rw [mulVec_sub, hxy, sub_self]))

theorem regular (f : ℕ → ℤ → ℚ)
    (hf : ∀ z, f 0 z = if z.natAbs.Prime then 1 else 0)
    (hs : ∀ k z, f (k+1) z = f k (z-1) + f k (z+1))
    (h : H1) (a : f 0 0 = 0) (b : f 1 0 = 0) (d : f 2 0 = 2)
    (m : ℕ) (hm : 3 ≤ m) (x : Fin m → ℚ)
    (hx : ∀ i : Fin m, ∑ j : Fin m, f (i.val + j.val) 0 * x j = 0) : x = 0 := by
  induction m, hm using Nat.le_induction with
  | base =>
    have e₀ := hx 0
    have e₁ := hx 1
    have e₂ := hx 2
    norm_num [Fin.sum_univ_succ, a, b, d] at e₀ e₁ e₂
    have p : x 2 = 0 := by linarith
    rw [p] at e₁ e₂
    have q : x 1 = 0 := by linarith
    rw [q] at e₂
    have r : x 0 = 0 := by linarith
    funext j
    fin_cases j <;> simp_all
  | succ m hm ih =>
    let y := fun j : Fin m => x j.castSucc
    have row (i : Fin (m+1)) :
        (∑ j : Fin m, f (i.val + j.val) 0 * y j) + f (i.val + m) 0 * x (Fin.last m) = 0 := by
      simpa [Fin.sum_univ_castSucc, y] using hx i
    by_cases e : x (Fin.last m) = 0
    · have hy := ih y (fun i => by simpa [e] using row i.castSucc)
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · exact e
      · exact congrFun hy i
    · let c := fun j : Fin m => -y j / x (Fin.last m)
      have eq (i : Fin (m+1)) : ∑ j : Fin m, f (i.val + j.val) 0 * c j = f (i.val + m) 0 := by
        simp only [c, ← mul_div_assoc, mul_neg, Finset.sum_neg_distrib, ← Finset.sum_div]
        exact (div_eq_iff e).mpr (by linarith [row i])
      have e' (i : Fin m) : ∑ j : Fin m, f (i.val + j.val) 0 * c j = f (i.val + m) 0 :=
        eq i.castSucc
      have em := eq (Fin.last m)
      simp only [moments f hf hs, Fin.val_last] at e' em
      exact (h m hm c e' em).elim

theorem modified (f : ℕ → ℤ → ℚ)
    (hf : ∀ z, f 0 z = if z.natAbs.Prime then 1 else 0)
    (hs : ∀ k z, f (k+1) z = f k (z-1) + f k (z+1))
    (h₁ : H1) (h₂ : H2) (a : f 0 0 = 0) (b : f 1 0 = 0) (d : f 2 0 = 2)
    (m : ℕ) (hm : 2 ≤ m) (x : Fin m → ℚ)
    (hx : ∀ i : Fin m, ∑ j : Fin m,
      (2 * f (i.val + j.val) 0 + f (i.val + j.val + 1) 0) * x j = 0) : x = 0 := by
  by_cases he : m = 2
  · subst m
    have e₀ := hx 0
    have e₁ := hx 1
    norm_num [Fin.sum_univ_succ, a, b, d] at e₀ e₁
    have p : x 1 = 0 := by linarith
    rw [p] at e₁
    have q : x 0 = 0 := by linarith
    funext j
    fin_cases j <;> simp_all
  have hm' : 3 ≤ m := by omega
  let B : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun i j => f (i.val + j.val) 0
  obtain ⟨c, hc⟩ := onto B (fun u hu =>
    regular f hf hs h₁ a b d m hm' u (fun i => congrFun hu i)) (fun i => f (i.val + m) 0)
  have coef (i : Fin m) : ∑ j : Fin m, f (i.val + j.val) 0 * c j = f (i.val + m) 0 :=
    congrFun hc i
  let y (k : ℕ) := ∑ j : Fin m, f (k + j.val) 0 * x j
  have recur (k : ℕ) (hk : k ≤ m) : y k = (-2 : ℚ)^k * y 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have z := hx ⟨k,hk⟩
      simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum] at z
      have r : y (k+1) = -2 * y k := by
        simp only [y, show ∀ j : ℕ, k+1+j = k+j+1 by intros; omega]
        linarith
      rw [r, ih (by omega), pow_succ]
      ring
  have relation : y m = ∑ i : Fin m, y i.val * c i := by
    simp only [y, Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (i j : Fin m) => f (i.val + j.val) 0 * x j * c i)]
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.add_comm m, ← coef j, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.add_comm i.val]
    ring
  have z : y 0 = 0 := by
    by_contra nz
    have coeff := coef
    simp only [moments f hf hs] at coeff
    apply h₂ m hm' c coeff
    apply mul_right_cancel₀ nz
    rw [← recur m le_rfl, relation, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [recur i.val i.isLt.le]; ring
  apply regular f hf hs h₁ a b d m hm' x
  intro i
  change y i.val = 0
  rw [recur i.val i.isLt.le, z, mul_zero]

theorem propagate (g : ℕ → ℤ → ℚ) (h : ∀ k z, g (k+1) z = g k (z-1) + g k (z+1))
    (r : ℕ) (h0 : ∀ z : ℤ, -(r:ℤ) ≤ z → z ≤ r → g 0 z = 0) (k : ℕ) (z : ℤ)
    (l : -(r:ℤ) + k ≤ z) (u : z + k ≤ r) : g k z = 0 := by
  induction k generalizing z with
  | zero => exact h0 z (by omega) (by omega)
  | succ k ih =>
    rw [h, ih (z-1) (by omega) (by omega), ih (z+1) (by omega) (by omega), add_zero]

theorem symmetric (f : ℕ → ℤ → ℚ)
    (hf : ∀ z, f 0 z = if z.natAbs.Prime then 1 else 0)
    (hs : ∀ k z, f (k+1) z = f k (z-1) + f k (z+1))
    (k : ℕ) (z : ℤ) : f k (-z) = f k z := by
  induction k generalizing z with
  | zero => simp [hf]
  | succ k ih =>
    rw [hs, hs, show -z-1 = -(z+1) by ring, show -z+1 = -(z-1) by ring, ih, ih, add_comm]

theorem reflect_pair (f : ℕ → ℤ → ℚ)
    (hf : ∀ z, f 0 z = if z.natAbs.Prime then 1 else 0)
    (hs : ∀ k z, f (k+1) z = f k (z-1) + f k (z+1))
    (k : ℕ) (z t : ℤ) :
    f k (-z-t) + f k (-z-t+t) = f k z + f k (z+t) := by
  rw [sub_add_cancel, show -z-t = -(z+t) by ring,
    symmetric f hf hs, symmetric f hf hs, add_comm]

/-- Interpolate any data on the half interval by the first r+1 walk rows.
The second use of propagation turns their kernel into a Hankel kernel. -/
theorem interpolate (f : ℕ → ℤ → ℚ)
    (hf : ∀ z, f 0 z = if z.natAbs.Prime then 1 else 0)
    (hs : ∀ k z, f (k+1) z = f k (z-1) + f k (z+1))
    (h₁ : H1) (h₂ : H2) (r t : ℕ) (ht : t ≤ 1) (hn : 4 ≤ 2*r+t+1)
    (v : Fin (r+1) → ℚ) :
    ∃ x : Fin (r+1) → ℚ, ∀ i : Fin (r+1),
      ∑ j : Fin (r+1), (f j.val i.val + f j.val (i.val + (t:ℤ))) * x j = v i := by
  let B : Matrix (Fin (r+1)) (Fin (r+1)) ℚ :=
    Matrix.of fun i j => f j.val i.val + f j.val (i.val + (t:ℤ))
  suffices ∀ x, B *ᵥ x = 0 → x = 0 by
    obtain ⟨x,hx⟩ := onto B this v
    exact ⟨x, fun i => congrFun hx i⟩
  intro x hx
  let g (k : ℕ) (z : ℤ) := ∑ j : Fin (r+1),
    (f (k+j.val) z + f (k+j.val) (z+t)) * x j
  have step (k : ℕ) (z : ℤ) : g (k+1) z = g k (z-1) + g k (z+1) := by
    unfold g
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [show k+1+i.val = k+i.val+1 by omega, hs, hs,
      show z-1+t = z+t-1 by ring, show z+1+t = z+t+1 by ring]
    ring
  have right (z : ℤ) (l : 0 ≤ z) (u : z ≤ r) : g 0 z = 0 := by
    have h := congrFun hx ⟨z.toNat, by omega⟩
    simpa only [Matrix.mulVec, dotProduct, B, Matrix.of_apply, Int.toNat_of_nonneg l,
      Pi.zero_apply, g, Nat.zero_add] using h
  have init (z : ℤ) (l : -(r:ℤ) ≤ z) (u : z ≤ r) : g 0 z = 0 := by
    by_cases e : 0 ≤ z
    · exact right z e u
    rw [← right (-z-t) (by omega) (by omega)]
    exact Finset.sum_congr rfl fun j _ => by rw [reflect_pair f hf hs]
  have row (i : Fin (r+1)) : g i.val 0 = 0 :=
    propagate g step r init i.val 0 (by omega) (by omega)
  have a : f 0 0 = 0 := by rw [hf]; decide
  have b : f 1 0 = 0 := by rw [hs, hf, hf]; norm_num
  have d : f 2 0 = 2 := by rw [hs, hs, hs, hf, hf, hf, hf]; norm_num
  unfold g at row
  interval_cases t
  · apply regular f hf hs h₁ a b d (r+1) (by omega) x
    intro i
    have z := row i
    simp only [Nat.cast_zero, add_zero, add_mul, Finset.sum_add_distrib] at z
    linarith
  · apply modified f hf hs h₁ h₂ a b d (r+1) (by omega) x
    intro i
    rw [← mul_zero (2:ℚ), ← row i]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hs, zero_sub, symmetric f hf hs, Nat.cast_one, zero_add]
    ring

/-- Full row vanishing gives the vanishing of walk rows at both central sites. -/
theorem paired {n : ℕ} (r t : ℕ) (hn : n = 2*r+t+1)
    (f : ℕ → ℤ → ℚ) (hf : ∀ z, f 0 z = if z.natAbs.Prime then 1 else 0)
    (hs : ∀ k z, f (k+1) z = f k (z-1) + f k (z+1))
    (w : Fin n → ℚ) (hw : A n *ᵥ w = 0) (k : ℕ) (hk : k ≤ r) :
    ∑ j : Fin n, (f k ((r:ℤ) - j.val) + f k ((r:ℤ) - j.val + t)) * w j = 0 := by
  let g (l : ℕ) (z : ℤ) :=
    ∑ j : Fin n, (f l ((r:ℤ)-j.val+z) + f l ((r:ℤ)-j.val+z+t)) * w j
  have step (l : ℕ) (z : ℤ) : g (l+1) z = g l (z-1) + g l (z+1) := by
    unfold g
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [hs, hs]
    ring_nf
  have init (z : ℤ) (lo : -(r:ℤ) ≤ z) (hi : z ≤ r) : g 0 z = 0 := by
    have row (a : ℤ) (l : 0 ≤ a) (u : a < n) :
        ∑ j : Fin n, f 0 (a - j.val) * w j = 0 := by
      have h := congrFun hw ⟨a.toNat, by omega⟩
      simpa only [hf, A, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Int.toNat_of_nonneg l, Pi.zero_apply] using h
    unfold g
    simp only [add_mul, Finset.sum_add_distrib]
    simp_rw [show ∀ j : Fin n, (r:ℤ)-j.val+z = r+z-j.val by intros; ring,
      show ∀ j : Fin n, (r:ℤ)+z-j.val+t = r+z+t-j.val by intros; ring]
    rw [row (r+z) (by omega) (by omega), row (r+z+t) (by omega) (by omega), add_zero]
  simpa only [g, add_zero] using propagate g step r init k 0 (by omega) (by omega)

theorem main : H1 → H2 → OMA.R_mo_514613_R1.H1 := by
  intro h₁ h₂ n hn v w hw
  have left (j : Fin n) (h : j ≤ j.rev) : w j = v ⟨j,h⟩ := by
    simp only [w, dif_pos h]
  have sym (j : Fin n) : w j.rev = w j := by
    by_cases h : j ≤ j.rev
    · rw [left j h]
      by_cases e : j.rev ≤ j
      · have eq := le_antisymm e h
        rw [eq, left j h]
      · simp [w, e]
    · have e : j.rev ≤ j.rev.rev := by simpa using (le_of_not_ge h)
      rw [left j.rev e]
      simp only [w, dif_neg h]
  have ker : A n *ᵥ w = 0 := by
    funext i
    change ∑ j : Fin n, A n i j * w j = 0
    by_cases e : i ≤ i.rev
    · exact hw ⟨i,e⟩
    · have le : i.rev ≤ i.rev.rev := by simpa using (le_of_not_ge e)
      rw [← Equiv.sum_comp Fin.revPerm (fun j : Fin n => A n i j * w j), ← hw ⟨i.rev, le⟩]
      apply Finset.sum_congr rfl
      intro j _
      rw [Fin.revPerm_apply, sym j]
      have dif : (i.val:ℤ) - j.rev.val = -((i.rev.val:ℤ) - j.val) := by
        simp only [Fin.val_rev]
        omega
      simp only [A, Matrix.of_apply, dif, Int.natAbs_neg]
  let f : ℕ → ℤ → ℚ := Nat.rec (motive := fun _ => ℤ → ℚ)
    (fun z => if z.natAbs.Prime then 1 else 0)
    (fun _ prev z => prev (z-1) + prev (z+1))
  have hf (z) : f 0 z = if z.natAbs.Prime then 1 else 0 := rfl
  have hs (k z) : f (k+1) z = f k (z-1) + f k (z+1) := rfl
  let r := (n-1)/2
  let t := (n-1)%2
  have size : n = 2*r+t+1 := by unfold r t; omega
  have ht : t ≤ 1 := by unfold t; omega
  let u := fun i : Fin (r+1) => w ⟨r-i.val, by omega⟩
  obtain ⟨x,hx⟩ := interpolate f hf hs h₁ h₂ r t ht (by omega) u
  let R (z : ℤ) := ∑ i : Fin (r+1), (f i.val z + f i.val (z+t)) * x i
  have Rleft (j : Fin n) (hj : j.val ≤ r) : R ((r:ℤ) - j.val) = w j := by
    let i : Fin (r+1) := ⟨r-j.val, by omega⟩
    have dz : (r:ℤ) - j.val = (i.val:ℤ) := by dsimp [i]; omega
    rw [dz]
    refine (hx i).trans ?_
    exact congrArg w (Fin.ext (by dsimp [i]; omega))
  have values (j : Fin n) : R ((r:ℤ) - j.val) = w j := by
    by_cases h : j.val ≤ r
    · exact Rleft j h
    · have hr : j.rev.val ≤ r := by simp only [Fin.val_rev]; omega
      rw [← sym j, ← Rleft j.rev hr]
      have eq : (r:ℤ) - j.rev.val = -((r:ℤ) - j.val) - t := by
        simp only [Fin.val_rev]
        omega
      rw [eq]
      exact Finset.sum_congr rfl fun i _ => by rw [reflect_pair f hf hs]
  have sq : ∑ j : Fin n, w j ^ 2 = 0 := by
    calc
      _ = ∑ j : Fin n, R ((r:ℤ) - j.val) * w j := by simp_rw [values, sq]
      _ = 0 := by
        simp only [R, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro i _
        rw [← mul_zero (x i), ← paired r t size f hf hs w ker i.val (by omega), Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
  funext j
  change v j = 0
  have z := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (w i))).mp sq
    j.val (Finset.mem_univ _)
  rw [left j.val j.property] at z
  exact sq_eq_zero_iff.mp z

end OMA.R_mo_514613_R1_H1_R1
