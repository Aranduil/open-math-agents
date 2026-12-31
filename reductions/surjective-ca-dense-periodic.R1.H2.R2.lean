import OMAReductions.R_surjective_ca_dense_periodic_R1
import Mathlib

-- Reduction surjective-ca-dense-periodic.R1.H2.R2 of step surjective-ca-dense-periodic.R1.H2
-- Credit: @Cube-Oakley

/-!
# Waves, blocking words and a finite test for temporal density

See Boyle and Lee, arXiv:math/0607178, p. 2, just after Conjecture 1.1.
The target asks for temporal density alone. For the two classical cases
compare Boyle and Kitchens, Theorem 4.4, and Blanchard and Tisseur,
arXiv:math/0312137, Proposition 3.1.

* H1 is the lower bound on the number of input words covering a prescribed
  output. It yields a quantitative return estimate without measure theory.
* H2 asks for one finite computation witnessing a return, only for rules
  with specified asymptotic collisions in both directions, no blocking
  word, and no decomposition using smaller automata. The period may vary
  with the word. There is no uniform bound on it assumed here.

The lemmas wave and reverse_wave give an explicit shift speed and period
bound under finite decoding. Theorem finite_test_iff uses two independent
folds, so its conclusion allows different spatial periods on the two tails.
Theorem elementary_surjective_iff characterizes binary radius-one surjectivity
by occurrence of just one specified output word of length 24.
Theorem blocking_period uses H1 alone. The last proof descends on the
alphabet size and then the rule radius, allowing products and time powers.
-/

namespace OMA.R_surjective_ca_dense_periodic_R1_H2_R2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/proofs/surjective-ca-dense-periodic.R1.H1.lean#L7-L17 (via LTS Wiki)
private lemma periodic_add_nat_mul {α : Type*} {L : ℕ} {u : Int → α}
    (hu : ∀ i, u (i + (L : Int)) = u i) :
    ∀ (k : ℕ) (a : Int), u (a + (k : Int) * (L : Int)) = u a := by
  intro k
  induction k with
  | zero => intro a; simp
  | succ k ih =>
    intro a
    have h : a + ((k + 1 : ℕ) : Int) * (L : Int) = (a + (k : Int) * (L : Int)) + (L : Int) := by
      rw [show ((k + 1 : ℕ) : Int) = (k : Int) + 1 by omega, Int.add_mul, Int.one_mul, Int.add_assoc]
    rw [h, hu, ih]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/proofs/surjective-ca-dense-periodic.R1.H1.lean#L19-L30 (via LTS Wiki)
private lemma periodic_add_int_mul {α : Type*} {L : ℕ} {u : Int → α}
    (hu : ∀ i, u (i + (L : Int)) = u i) (q a : Int) :
    u (a + q * (L : Int)) = u a := by
  cases q with
  | ofNat k => exact periodic_add_nat_mul hu k a
  | negSucc k =>
    have h : (a + Int.negSucc k * (L : Int)) + ((k + 1 : ℕ) : Int) * (L : Int) = a := by
      have hn : Int.negSucc k = -((k + 1 : ℕ) : Int) := by omega
      rw [hn, Int.neg_mul]; omega
    have h2 := periodic_add_nat_mul hu (k + 1) (a + Int.negSucc k * (L : Int))
    rw [h] at h2
    exact h2.symm

/-- The lower bound in the balance theorem for finite words. The radius R may
overestimate the actual range. Only finite covers of the preimages are counted. -/
def H1 : Prop :=
  ∀ (n M R : ℕ), 0 < n → 0 < M →
  ∀ F : (ℤ → Fin n) → ℤ → Fin n, Function.Surjective F →
    (∀ (x y : ℤ → Fin n) (i j : ℤ),
      (∀ k : ℤ, k.natAbs ≤ R → x (i + k) = y (j + k)) → F x i = F y j) →
    ∀ (w : Fin M → Fin n) (S : Finset (Fin (M + 2 * R) → Fin n)),
      (∀ x : ℤ → Fin n, (∀ i : Fin M, F x ((R : ℤ) + i.val) = w i) →
        (fun i : Fin (M + 2 * R) => x (i.val : ℤ)) ∈ S) →
      n ^ (2 * R) ≤ S.card

/-- Remaining finite return problem. Beyond binary radius one,
the two instances of C give equal-image
pairs in opposite orientations with a bounded repeating tail. Exclude blocking
words and time powers factored from a product with smaller (alphabet, radius)
in lexicographic order. The conclusion asks for one finite word and one
positive time, both allowed to depend on the prescribed word. -/
def H2 : Prop :=
  ∀ (n r : ℕ) (F : (ℤ → Fin n) → ℤ → Fin n)
    (f : (Fin (2 * r + 1) → Fin n) → Fin n), 2 ≤ n → 1 ≤ r → (2 < n ∨ 1 < r) →
    (∀ x i, F x i = f (fun j => x (i - r + j))) → Function.Surjective F →
    let d := n ^ (4 * r)
    let C := fun G : (ℤ → Fin n) → ℤ → Fin n =>
      ∃ x y : ℤ → Fin n, x 0 ≠ y 0 ∧ (∀ i > 0, x i = y i) ∧ G x = G y ∧
        ∃ p : ℕ, 0 < p ∧ p ≤ d ∧ ∀ i : ℤ, i < (r : ℤ) - d →
          x (i - p) = x i ∧ y (i - p) = y i
    C F → C (fun x i => F (fun t => x (-t)) (-i)) →
    (¬ ∃ (b : ℤ → Fin n) (k : ℕ), ∀ z : ℤ → Fin n,
      (∀ i : ℤ, i.natAbs ≤ k → z i = b i) →
      ∀ (t : ℕ) (i : ℤ), 0 ≤ i → i < r → F^[t] z i = F^[t] b i) →
    (¬ ∃ (k : ℕ) (a : Fin k → ℕ) (T : ∀ j, (ℤ → Fin (a j)) → ℤ → Fin (a j))
      (D : (∀ j, ℤ → Fin (a j)) → ℤ → Fin n) (q : ℕ),
      0 < q ∧ Function.Surjective D ∧
      (∀ (z : ∀ j, ℤ → Fin (a j)) (m : ℕ), ∃ s : ℕ,
        ∀ w : ∀ j, ℤ → Fin (a j), (∀ j (i : ℤ), i.natAbs ≤ s → w j i = z j i) →
          ∀ i : ℤ, i.natAbs ≤ m → D w i = D z i) ∧
      Function.Semiconj D (fun z j => T j (z j)) F^[q] ∧
      ∀ j, 2 ≤ a j ∧ Function.Surjective (T j) ∧
        ∃ (s : ℕ) (g : (Fin (2 * s + 1) → Fin (a j)) → Fin (a j)),
          1 ≤ s ∧ (a j < n ∨ (a j = n ∧ s < r)) ∧
          ∀ z i, T j z i = g (fun h => z (i - s + h))) →
    ∀ (m : ℕ) (w : Fin (2 * m + 1) → Fin n), ∃ p : ℕ, 0 < p ∧
      let N := m + n ^ (2 * (p * r))
      let B := N + p * r
      ∃ u : Fin (2 * B + 1) → Fin n,
        let z := fun i : ℤ => u (Fin.ofNat (2 * B + 1) ((i + B) % (↑(2 * B + 1 : ℕ) : ℤ)).toNat)
        (∀ j : Fin (2 * m + 1), z (j.val - (m : ℤ)) = w j) ∧
        ∀ j : Fin (2 * N + 1), F^[p] z (j.val - (N : ℤ)) = z (j.val - (N : ℤ))

/-- An L-letter register drops its first letter and appends the image of
its leading neighbourhood. Unrolling it gives a one-sided sequence. -/
lemma register {n r L : ℕ} (hL : 2 * r < L)
    (f : (Fin (2 * r + 1) → Fin n) → Fin n) (x : ℕ → Fin n) :
    ∃ s : ℕ → Fin n, (∀ i < L, s i = x i) ∧
      ∀ i, s (i + L) = f (fun j => s (i + j.val)) := by
  let step := fun (t : ℕ) (g : ∀ i : ℕ, i < t → Fin n) =>
    if h : t < L then x t
    else f (fun j => g (t - L + j.val) (by have := j.isLt; omega))
  let s := fun t => Nat.strongRecOn (motive := fun _ => Fin n) t step
  have hs (t : ℕ) : s t = step t (fun i _ => s i) :=
    Nat.strongRecOn_eq (motive := fun _ => Fin n) step t
  refine ⟨s, ?_, ?_⟩
  · intro i hi
    rw [hs]
    exact dif_pos hi
  · intro i
    rw [hs (i + L)]
    unfold step
    simp only [Nat.not_lt_of_ge (Nat.le_add_left L i), ↓reduceDIte, Nat.add_sub_cancel]

lemma repeated_block {n L : ℕ} (s : ℕ → Fin n) :
    ∃ i j : ℕ, i < j ∧ j ≤ n ^ L ∧ ∀ k < L, s (i + k) = s (j + k) := by
  let blocks := fun (i : Fin (n ^ L + 1)) (k : Fin L) => s (i.val + k.val)
  obtain ⟨i, j, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt blocks (by
    simp only [Fintype.card_fun, Fintype.card_fin]
    omega)
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨i.val, j.val, h, Nat.le_of_lt_succ j.isLt,
      fun k hk => congrFun he ⟨k, hk⟩⟩
  · exact ⟨j.val, i.val, h, Nat.le_of_lt_succ i.isLt,
      fun k hk => congrFun he.symm ⟨k, hk⟩⟩

/-- A repeated state forces repetition of the entire future. -/
lemma repeated_tail {n r L : ℕ} (hL : 2 * r < L)
    {f : (Fin (2 * r + 1) → Fin n) → Fin n} {s : ℕ → Fin n}
    (hs : ∀ i, s (i + L) = f (fun j => s (i + j.val)))
    {i j : ℕ} (he : ∀ k < L, s (i + k) = s (j + k)) (k : ℕ) :
    s (i + k) = s (j + k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < L
    · exact he _ hk
    rw [show i + k = i + (k - L) + L by omega, hs,
      show j + k = j + (k - L) + L by omega, hs]
    congr 1
    funext z
    simp only [Nat.add_assoc]
    exact ih _ (by have := z.isLt; omega)

/-- A finite delay suffices to propagate a period backwards to position d.
The only outputs used are already in the two equal tails. -/
lemma rewind {n r L d : ℕ} (hd : d < L)
    {f : (Fin (2 * r + 1) → Fin n) → Fin n}
    (decode : ∀ u v : ℕ → Fin n,
      (∀ j : ℕ, j < 2 * r → u (d + 1 + j) = v (d + 1 + j)) →
      (∀ i : ℕ, i ≤ d → f (fun j => u (i + j.val)) = f (fun j => v (i + j.val))) →
      u d = v d)
    {s : ℕ → Fin n} (hs : ∀ i, s (i + L) = f (fun j => s (i + j.val)))
    {p u : ℕ} (ht : ∀ j ≥ u, s (j + p) = s j) :
    ∀ i ≥ d, s (i + p) = s i := by
  have go (k : ℕ) : ∀ i ≥ d, u ≤ i + k → s (i + p) = s i := by
    induction k with
    | zero => exact fun i _ hi => ht _ hi
    | succ k ih =>
      intro i hi h
      have hdec := decode (fun t => s (i - d + p + t)) (fun t => s (i - d + t))
      simp only [← Nat.add_assoc] at hdec
      have hm : i - d + p + d = i + p := by omega
      rw [hm, Nat.sub_add_cancel hi] at hdec
      apply hdec
      · intro j _
        rw [show i + p + 1 + j = i + 1 + j + p by omega]
        exact ih _ (by omega) (by omega)
      · intro j _
        rw [← hs, ← hs, show i - d + p + j + L = i - d + j + L + p by omega]
        exact ih _ (by omega) (by omega)
  exact fun i hi => go u i hi (by omega)

theorem delayed_period {n r L d : ℕ} (hL : 2 * r < L) (hd : d < L)
    {f : (Fin (2 * r + 1) → Fin n) → Fin n}
    (decode : ∀ u v : ℕ → Fin n,
      (∀ j : ℕ, j < 2 * r → u (d + 1 + j) = v (d + 1 + j)) →
      (∀ i : ℕ, i ≤ d → f (fun j => u (i + j.val)) = f (fun j => v (i + j.val))) →
      u d = v d)
    {s : ℕ → Fin n} (hs : ∀ i, s (i + L) = f (fun j => s (i + j.val))) :
    ∃ p : ℕ, 0 < p ∧ p ≤ n ^ L ∧ ∀ i ≥ d, s (i + p) = s i := by
  obtain ⟨i, j, hij, hbound, he⟩ := repeated_block (L := L) s
  refine ⟨j - i, by omega, by omega, rewind (u := i) hd decode hs ?_⟩
  intro t ht
  rw [show t + (j - i) = j + (t - i) by omega,
    ← repeated_tail hL hs he (t - i), Nat.add_sub_of_le ht]

lemma commutes_shift {n r : ℕ} {F : (ℤ → Fin n) → (ℤ → Fin n)}
    {f : (Fin (2 * r + 1) → Fin n) → Fin n} (hf : ∀ x i, F x i = f (fun j => x (i - r + j)))
    (a : ℤ) : Function.Commute F (fun x i => x (i + a)) := by
  intro x
  funext i
  change F (fun j => x (j + a)) i = F x (i + a)
  rw [hf, hf]
  congr 1
  funext j
  congr 1
  omega

lemma wave_period {n r p : ℕ} {F : (ℤ → Fin n) → (ℤ → Fin n)}
    {f : (Fin (2 * r + 1) → Fin n) → Fin n} (hf : ∀ x i, F x i = f (fun j => x (i - r + j)))
    {y : ℤ → Fin n} (hy : ∀ i, y (i + (p : ℤ)) = y i) (a : ℤ)
    (ha : ∀ i, F y i = y (i + a)) : F^[p] y = y := by
  have hw (t : ℕ) : F^[t] y = fun i => y (i + t * a) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih]
      have hc := commutes_shift hf (t * a) y
      rw [hc]
      funext i
      change F y (i + t * a) = y (i + (↑t.succ : ℤ) * a)
      rw [ha, Nat.cast_succ, add_mul, one_mul, add_assoc]
  rw [hw]
  funext i
  rw [mul_comm (p : ℤ)]
  exact periodic_add_int_mul hy a i

lemma extend_period {n d p : ℕ} {s : ℕ → Fin n} (_hp : 0 < p)
    (hs : ∀ i ≥ d, s (i + p) = s i) :
    ∃ z : ℤ → Fin n, (∀ i : ℕ, z i = s (d + i)) ∧
      ∀ i : ℤ, z (i + (p : ℤ)) = z i := by
  have h (k t : ℕ) : s (d + (t + p * k)) = s (d + t) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc t, ← Nat.add_assoc d, hs _ (by omega), ih]
  refine ⟨fun i => s (d + (i % (p : ℤ)).toNat), ?_, ?_⟩
  · intro i
    dsimp only
    rw [← Int.natCast_emod, Int.toNat_natCast]
    simpa only [Nat.mod_add_div] using (h (i / p) (i % p)).symm
  · intro i
    dsimp only
    rw [Int.add_emod_right]

/-- The recurrence still holds on extending a periodic tail in both directions. -/
lemma extend_rule {n r L d p : ℕ} {f : (Fin (2 * r + 1) → Fin n) → Fin n}
    {s : ℕ → Fin n} (hs : ∀ i, s (i + L) = f (fun j => s (i + j.val)))
    {z : ℤ → Fin n} (hz : ∀ i : ℕ, z i = s (d + i))
    (hp : 0 < p) (hper : ∀ i, z (i + (p : ℤ)) = z i) (i : ℤ) :
    f (fun j => z (i + j.val)) = z (i + L) := by
  let k := (i % (p : ℤ)).toNat
  have ek : (k : ℤ) = i % (p : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have lift (t : ℕ) : z (i + t) = s (d + k + t) := by
    have h := Int.emod_add_mul_ediv i (p : ℤ)
    rw [mul_comm (p : ℤ)] at h
    rw [show i + (t : ℤ) = ((k + t : ℕ) : ℤ) + (i / (p : ℤ)) * (p : ℤ) by omega,
      periodic_add_int_mul hper, hz, Nat.add_assoc]
  simp only [lift]
  exact (hs (d + k)).symm

/-- A quantitative traveling-wave construction with a finite delay d.
For every eligible L and any word of length 2m+1, the word occurs on a
configuration whose time action is a shift by L−r. The spatial period
and a time period can be taken equal and at most n^L. -/
theorem wave {n r d L : ℕ} {F : (ℤ → Fin n) → (ℤ → Fin n)}
    {f : (Fin (2 * r + 1) → Fin n) → Fin n} (hf : ∀ x i, F x i = f (fun j => x (i - r + j)))
    (decode : ∀ u v : ℕ → Fin n,
      (∀ j : ℕ, j < 2 * r → u (d + 1 + j) = v (d + 1 + j)) →
      (∀ i : ℕ, i ≤ d → f (fun j => u (i + j.val)) = f (fun j => v (i + j.val))) →
      u d = v d)
    (x : ℤ → Fin n) (m : ℕ) (hL : 2 * r < L) (hw : d + 2 * m < L) :
    ∃ (y : ℤ → Fin n) (p : ℕ), 0 < p ∧ p ≤ n ^ L ∧ F^[p] y = y ∧
      (∀ i : ℤ, y (i + p) = y i) ∧ (∀ i : ℤ, F y i = y (i + (L - (r : ℤ)))) ∧
      ∀ i : ℤ, i.natAbs ≤ m → y i = x i := by
  obtain ⟨s, hx, hs⟩ := register hL f (fun t => x ((t : ℤ) - d - m))
  obtain ⟨p, hp, hbound, ht⟩ := delayed_period hL (by omega) decode hs
  obtain ⟨z, hz, hper⟩ := extend_period hp ht
  let y := fun i : ℤ => z (i + m)
  have hy (i : ℤ) : y (i + p) = y i := by
    unfold y
    rw [show i + p + (m : ℤ) = i + m + p by omega, hper]
  have hshift (i : ℤ) : F y i = y (i + (L - (r : ℤ))) := by
    rw [hf]
    unfold y
    refine Eq.trans ?_ ((extend_rule hs hz hp hper (i - r + m)).trans ?_)
    · congr 1
      funext j
      congr 1
      omega
    · congr 1
      omega
  refine ⟨y, p, hp, hbound, wave_period hf hy _ hshift, hy, hshift, ?_⟩
  intro i hi
  unfold y
  have ht' : ((i + m).toNat : ℤ) = i + m := Int.toNat_of_nonneg (by omega)
  rw [← ht', hz, hx _ (by omega)]
  congr 1
  omega

lemma reflected {n r : ℕ} {F : (ℤ → Fin n) → (ℤ → Fin n)}
    {f : (Fin (2 * r + 1) → Fin n) → Fin n} (hf : ∀ x i, F x i = f (fun j => x (i - r + j))) :
    ∀ (x : ℤ → Fin n) (i : ℤ), F (fun t => x (-t)) (-i) =
      f (fun j => x (i - r + j.rev.val)) := by
  intro x i
  rw [hf]
  congr 1
  funext j
  congr 1
  have hj : j.rev.val = 2 * r - j.val := by simp [Fin.rev]
  have := j.isLt
  omega

lemma reflect_iterate {n : ℕ} (F : (ℤ → Fin n) → (ℤ → Fin n))
    (y : ℤ → Fin n) (p : ℕ) :
    F^[p] (fun t => y (-t)) =
      fun i => ((fun (x : ℤ → Fin n) (j : ℤ) => F (fun t => x (-t)) (-j))^[p] y) (-i) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    simp only [Function.iterate_succ_apply', ih, neg_neg]

theorem reverse_wave {n r d L : ℕ} {F : (ℤ → Fin n) → (ℤ → Fin n)}
    {f : (Fin (2 * r + 1) → Fin n) → Fin n} (hf : ∀ x i, F x i = f (fun j => x (i - r + j)))
    (decode : ∀ u v : ℕ → Fin n,
      (∀ j : ℕ, j < 2 * r → u (d + 1 + j) = v (d + 1 + j)) →
      (∀ i : ℕ, i ≤ d → f (fun j => u (i + j.rev.val)) = f (fun j => v (i + j.rev.val))) →
      u d = v d)
    (x : ℤ → Fin n) (m : ℕ) (hL : 2 * r < L) (hw : d + 2 * m < L) :
    ∃ (y : ℤ → Fin n) (p : ℕ), 0 < p ∧ p ≤ n ^ L ∧ F^[p] y = y ∧
      (∀ i : ℤ, y (i + p) = y i) ∧ (∀ i : ℤ, F y i = y (i - (L - (r : ℤ)))) ∧
      ∀ i : ℤ, i.natAbs ≤ m → y i = x i := by
  let G := fun (u : ℤ → Fin n) (i : ℤ) => F (fun t => u (-t)) (-i)
  let g := fun u : Fin (2 * r + 1) → Fin n => f (fun j => u j.rev)
  have hg : ∀ x i, G x i = g (fun j => x (i - r + j)) := reflected hf
  obtain ⟨z, p, hp, hbound, he, hz, ha, hmatch⟩ :=
    wave hg decode (fun t => x (-t)) m hL hw
  refine ⟨fun t => z (-t), p, hp, hbound, ?_, ?_, ?_, ?_⟩
  · rw [reflect_iterate]
    change (fun i => (G^[p] z) (-i)) = _
    rw [he]
  · intro i
    have h := (hz (-(i + p))).symm
    rw [show -(i + (p : ℤ)) + p = -i by omega] at h
    exact h
  · intro i
    have h := ha (-i)
    unfold G at h
    rw [neg_neg, show -i + (L - (r : ℤ)) = -(i - (L - r)) by omega] at h
    exact h
  · intro i hi
    simpa using hmatch (-i) (by simpa using hi)

/- One output word suffices to separate the three decodable cases from
the rules which cannot be onto. Each of the eight arguments is a table bit. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
lemma binary_table :
    ∀ a b c d e f g t : Fin 2,
    let h := fun x y z : Fin 2 =>
      if x = 0 then
        if y = 0 then (if z = 0 then a else b) else (if z = 0 then c else d)
      else
        if y = 0 then (if z = 0 then e else f) else (if z = 0 then g else t)
    let step := fun (k : Fin 2) (s : Fin 2 → Fin 2 → Bool) (a b : Fin 2) =>
      (decide (h a b 0 = k) && s b 0) || (decide (h a b 1 = k) && s b 1)
    let s := ([0,0,1,0,0,0,0,1,0,1,1,0,1,0,0,1,1,0,1,1,1,1,0,0] : List (Fin 2)).foldr step (fun _ _ => true)
    (s 0 0 || s 0 1 || s 1 0 || s 1 1) = true →
    (∀ b c, h 0 b c ≠ h 1 b c) ∨ (∀ a b, h a b 0 ≠ h a b 1) ∨
    (∀ a b c d, h a 0 b ≠ h c 1 d) := by
  decide +kernel

/-- Read a candidate output word from right to left. The four entries of
the Boolean table give all possible starting pairs of input symbols. -/
lemma binary_path (h : Fin 2 → Fin 2 → Fin 2 → Fin 2) (w : List (Fin 2))
    (x : ℕ → Fin 2) (he : ∀ i (hi : i < w.length), h (x i) (x (i+1)) (x (i+2)) = w[i]) :
    let step := fun (k : Fin 2) (s : Fin 2 → Fin 2 → Bool) (a b : Fin 2) =>
      (decide (h a b 0 = k) && s b 0) || (decide (h a b 1 = k) && s b 1)
    w.foldr step (fun _ _ => true) (x 0) (x 1) = true := by
  intro step
  induction w generalizing x with
  | nil => rfl
  | cons k w ih =>
    have h0 : h (x 0) (x 1) (x 2) = k := he 0 (by simp)
    have ht := ih (fun i => x (i+1)) (fun i hi => he (i+1) (by simpa using hi))
    change w.foldr step (fun _ _ => true) (x 1) (x 2) = true at ht
    rw [List.foldr_cons]
    rcases show x 2 = 0 ∨ x 2 = 1 by omega with e | e
    · rw [e] at h0 ht
      simp only [step, h0, decide_true, Bool.true_and, Bool.or_eq_true]
      exact Or.inl ht
    · rw [e] at h0 ht
      simp only [step, h0, decide_true, Bool.true_and, Bool.or_eq_true]
      exact Or.inr ht

/-- A single finite pattern in the image forces permutivity at an end
or the recovery of the middle symbol independently of its neighbors. -/
theorem binary_pattern (h : Fin 2 → Fin 2 → Fin 2 → Fin 2) (x : ℕ → Fin 2) :
    let w := ([0,0,1,0,0,0,0,1,0,1,1,0,1,0,0,1,1,0,1,1,1,1,0,0] : List (Fin 2))
    (∀ i (hi : i < w.length), h (x i) (x (i+1)) (x (i+2)) = w[i]) →
    (∀ b c, h 0 b c ≠ h 1 b c) ∨ (∀ a b, h a b 0 ≠ h a b 1) ∨
    (∀ a b c d, h a 0 b ≠ h c 1 d) := by
  intro w he
  let step := fun (k : Fin 2) (s : Fin 2 → Fin 2 → Bool) (a b : Fin 2) =>
      (decide (h a b 0 = k) && s b 0) || (decide (h a b 1 = k) && s b 1)
  let s := w.foldr step (fun _ _ => true)
  have hp : s (x 0) (x 1) = true := binary_path h w x he
  have ht : (s 0 0 || s 0 1 || s 1 0 || s 1 1) = true := by
    simp only [Bool.or_eq_true]
    rcases show x 0 = 0 ∨ x 0 = 1 by omega with a | a <;>
      rcases show x 1 = 0 ∨ x 1 = 1 by omega with b | b <;>
      rw [a, b] at hp <;> tauto
  let g := fun x y z : Fin 2 =>
      if x = 0 then
        if y = 0 then (if z = 0 then h 0 0 0 else h 0 0 1)
        else (if z = 0 then h 0 1 0 else h 0 1 1)
      else
        if y = 0 then (if z = 0 then h 1 0 0 else h 1 0 1)
        else (if z = 0 then h 1 1 0 else h 1 1 1)
  have hg : g = h := by
    funext a b c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl
  have hb := binary_table (h 0 0 0) (h 0 0 1) (h 0 1 0) (h 0 1 1)
    (h 1 0 0) (h 1 0 1) (h 1 1 0) (h 1 1 1)
  change (let step := fun (k : Fin 2) (s : Fin 2 → Fin 2 → Bool) (a b : Fin 2) =>
      (decide (g a b 0 = k) && s b 0) || (decide (g a b 1 = k) && s b 1)
          let s := w.foldr step (fun _ _ => true)
          (s 0 0 || s 0 1 || s 1 0 || s 1 1) = true →
          (∀ b c, g 0 b c ≠ g 1 b c) ∨ (∀ a b, g a b 0 ≠ g a b 1) ∨
          (∀ a b c d, g a 0 b ≠ g c 1 d)) at hb
  rw [hg] at hb
  exact hb ht

lemma binary_cancel {a b : Fin 2} (h : Fin 2 → Fin 2) (e : h a = h b)
    (hne : h 0 ≠ h 1) : a = b := by
  fin_cases a <;> fin_cases b
  · rfl
  · exact (hne e).elim
  · exact (hne e.symm).elim
  · rfl

/-- On a binary radius-one rule a single test gives short, jointly periodic
waves through every word. No balance hypothesis is needed. -/
theorem elementary_waves {F : (ℤ → Fin 2) → ℤ → Fin 2}
    {f : (Fin (2 * 1 + 1) → Fin 2) → Fin 2} (hf : ∀ x i, F x i = f (fun j => x (i - (↑(1 : ℕ) : ℤ) + j))) :
    let w := ([0,0,1,0,0,0,0,1,0,1,1,0,1,0,0,1,1,0,1,1,1,1,0,0] : List (Fin 2))
    (∃ u : ℤ → Fin 2, ∀ i : ℕ, ∀ hi : i < w.length, F u i = w[i]) →
    ∀ (x : ℤ → Fin 2) (m : ℕ), ∃ (y : ℤ → Fin 2) (p : ℕ),
      0 < p ∧ p ≤ 2 ^ (2 * m + 3) ∧ F^[p] y = y ∧
      (∀ i : ℤ, y (i + p) = y i) ∧ ∀ i : ℤ, i.natAbs ≤ m → y i = x i := by
  rintro w ⟨u, hu⟩ x m
  let h := fun a b c : Fin 2 =>
    f (fun j => if j.val = 0 then a else if j.val = 1 then b else c)
  have hlookup (v : Fin (2 * 1 + 1) → Fin 2) : f v = h (v 0) (v 1) (v 2) := by
    unfold h
    congr 1
    funext j
    fin_cases j <;> rfl
  let z := fun i : ℕ => u ((i : ℤ) - 1)
  have hword (i : ℕ) (hi : i < w.length) :
      h (z i) (z (i+1)) (z (i+2)) = w[i] := by
    rw [← hu i hi, hf, hlookup]
    change h (u (i - (1 : ℤ))) (u (↑(i+1 : ℕ) - 1)) (u (↑(i+2 : ℕ) - 1)) =
      h (u (i - (1 : ℤ) + 0)) (u (i - (1 : ℤ) + 1)) (u (i - (1 : ℤ) + 2))
    congr 2 <;> omega
  rcases binary_pattern h z hword with hL | hR | hM
  · have hd : ∀ u v : ℕ → Fin 2,
      (∀ j : ℕ, j < 2 * 1 → u (0 + 1 + j) = v (0 + 1 + j)) →
      (∀ i : ℕ, i ≤ 0 → f (fun j => u (i + j.val)) = f (fun j => v (i + j.val))) →
      u 0 = v 0 := by
      intro a b hab he
      have e := he 0 le_rfl
      rw [hlookup, hlookup] at e
      change h (a 0) (a 1) (a 2) = h (b 0) (b 1) (b 2) at e
      have e1 : a 1 = b 1 := hab 0 (by decide)
      have e2 : a 2 = b 2 := hab 1 (by decide)
      rw [e1, e2] at e
      exact binary_cancel (fun t => h t (b 1) (b 2)) e (hL _ _)
    obtain ⟨y, p, hp, hp', he, hs, _, hm⟩ :=
      wave (r := 1) (L := 2 * m + 3) hf hd x m (by omega) (by omega)
    exact ⟨y, p, hp, hp', he, hs, hm⟩
  · have hd : ∀ u v : ℕ → Fin 2,
      (∀ j : ℕ, j < 2 * 1 → u (0 + 1 + j) = v (0 + 1 + j)) →
      (∀ i : ℕ, i ≤ 0 → f (fun j => u (i + j.rev.val)) = f (fun j => v (i + j.rev.val))) →
      u 0 = v 0 := by
      intro a b hab he
      have e := he 0 le_rfl
      rw [hlookup, hlookup] at e
      change h (a 2) (a 1) (a 0) = h (b 2) (b 1) (b 0) at e
      have e1 : a 1 = b 1 := hab 0 (by decide)
      have e2 : a 2 = b 2 := hab 1 (by decide)
      rw [e1, e2] at e
      exact binary_cancel (h (b 2) (b 1)) e (hR _ _)
    obtain ⟨y, p, hp, hp', he, hs, _, hm⟩ :=
      reverse_wave (r := 1) (L := 2 * m + 3) hf hd x m (by omega) (by omega)
    exact ⟨y, p, hp, hp', he, hs, hm⟩
  · have hd : ∀ u v : ℕ → Fin 2,
      (∀ j : ℕ, j < 2 * 1 → u (1 + 1 + j) = v (1 + 1 + j)) →
      (∀ i : ℕ, i ≤ 1 → f (fun j => u (i + j.val)) = f (fun j => v (i + j.val))) →
      u 1 = v 1 := by
      intro a b _ he
      have e := he 0 (by decide)
      rw [hlookup, hlookup] at e
      change h (a 0) (a 1) (a 2) = h (b 0) (b 1) (b 2) at e
      rcases show a 1 = 0 ∨ a 1 = 1 by omega with e1 | e1 <;>
        rcases show b 1 = 0 ∨ b 1 = 1 by omega with e2 | e2 <;> rw [e1, e2] at e ⊢
      · exact (hM _ _ _ _ e).elim
      · exact (hM _ _ _ _ e.symm).elim
    obtain ⟨y, p, hp, hp', he, hs, _, hm⟩ :=
      wave (r := 1) (L := 2 * m + 3) hf hd x m (by omega) (by omega)
    exact ⟨y, p, hp, hp', he, hs, hm⟩

/-- A closed image containing every finite pattern is the full shift. -/
lemma onto_of_periodic {n r : ℕ} {F : (ℤ → Fin n) → ℤ → Fin n}
    {f : (Fin (2 * r + 1) → Fin n) → Fin n} (hf : ∀ x i, F x i = f (fun j => x (i - r + j)))
    (h : ∀ (x : ℤ → Fin n) (m : ℕ), ∃ (y : ℤ → Fin n) (p : ℕ),
      0 < p ∧ F^[p] y = y ∧ ∀ i : ℤ, i.natAbs ≤ m → y i = x i) : Function.Surjective F := by
  have hc : Continuous F := by
    apply continuous_pi
    intro i
    simp only [hf]
    exact (show Continuous f from continuous_of_discreteTopology).comp
      (continuous_pi fun j => continuous_apply _)
  have hclosed : IsClosed (Set.range F) := (isCompact_range hc).isClosed
  intro x
  choose y p hp he hm using h x
  have ht : Filter.Tendsto y Filter.atTop (nhds x) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact tendsto_const_nhds.congr' ((Filter.eventually_ge_atTop i.natAbs).mono
      fun m e => (hm m i e).symm)
  apply hclosed.mem_of_tendsto ht
  apply Filter.Eventually.of_forall
  intro m
  refine ⟨F^[p m - 1] (y m), ?_⟩
  rw [← Function.iterate_succ_apply' F, show (p m - 1).succ = p m by have := hp m; omega, he]

/-- This particular length-24 word occurs as output exactly for the
surjective elementary rules. No classification theorem is assumed. -/
theorem elementary_surjective_iff {F : (ℤ → Fin 2) → ℤ → Fin 2}
    {f : (Fin (2 * 1 + 1) → Fin 2) → Fin 2} (hf : ∀ x i, F x i = f (fun j => x (i - (↑(1 : ℕ) : ℤ) + j))) :
    let w := ([0,0,1,0,0,0,0,1,0,1,1,0,1,0,0,1,1,0,1,1,1,1,0,0] : List (Fin 2))
    Function.Surjective F ↔ ∃ u : ℤ → Fin 2, ∀ i : ℕ, ∀ hi : i < w.length, F u i = w[i] := by
  intro w
  constructor
  · intro hs
    obtain ⟨u, hu⟩ := hs (fun i => w[i.toNat]?.getD 0)
    refine ⟨u, ?_⟩
    intro i hi
    rw [hu]
    simp [List.getElem?_eq_getElem hi]
  · intro h
    apply onto_of_periodic (r := 1) hf
    intro x m
    obtain ⟨y, p, hp, _, he, _, hm⟩ := elementary_waves hf h x m
    exact ⟨y, p, hp, he, hm⟩

/-- Among N+1 consecutive cuts, two have equal 2R-letter boundary
words, where N is the number of possible boundary words. -/
lemma two_cuts {A : Type*} [Fintype A] (x : ℤ → A) (u : ℤ) (R : ℕ) :
    ∃ a b : ℤ, u ≤ a ∧ a < b ∧ b ≤ u + ((Fintype.card A ^ (2 * R) : ℕ) : ℤ) ∧
      ∀ k : ℤ, -(R : ℤ) ≤ k → k < R → x (a + k) = x (b + k) := by
  let N := Fintype.card A ^ (2 * R)
  let blocks := fun (i : Fin (N + 1)) (j : Fin (2 * R)) => x (u + i.val + (j.val - (R : ℤ)))
  obtain ⟨i, j, hne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt blocks (by
    simp only [N, Fintype.card_fun, Fintype.card_fin]
    omega)
  have h (k : ℤ) (hk : -(R : ℤ) ≤ k) (hk' : k < R) :
      x (u + i.val + k) = x (u + j.val + k) := by
    let t : Fin (2 * R) := ⟨(k + R).toNat, by omega⟩
    have et : (t.val : ℤ) - R = k := by dsimp [t]; omega
    have hw := congrFun e t
    dsimp [blocks] at hw
    rw [et] at hw
    exact hw
  change ∃ a b : ℤ, u ≤ a ∧ a < b ∧ b ≤ u + N ∧ _
  rcases lt_or_gt_of_ne hne with hij | hij
  · exact ⟨u + i.val, u + j.val, by omega, by omega, by omega, h⟩
  · exact ⟨u + j.val, u + i.val, by omega, by omega, by omega,
      fun k h1 h2 => (h k h1 h2).symm⟩

/-- Fold everything beyond a cut into an interval of length b−a.
The overlap condition also covers the case b−a < 2R. -/
lemma fold_at {A : Type*} {x : ℤ → A} {a b : ℤ} {R : ℕ} (hab : a < b)
    (he : ∀ k : ℤ, -(R : ℤ) ≤ k → k < R → x (a + k) = x (b + k)) :
    ∃ z : ℤ → A, (∀ i < b + R, z i = x i) ∧
      (∀ i ≥ a - R, z (i + (b - a)) = z i) ∧
      ∀ i ≥ a, ∃ j : ℤ, a ≤ j ∧ j < b ∧
        ∀ k : ℤ, k.natAbs ≤ R → z (i + k) = x (j + k) := by
  let l := a - R
  let p := b - a
  have hp : 0 < p := by unfold p; omega
  let z := fun i : ℤ => if i < l then x i else x (l + (i - l) % p)
  have per (i : ℤ) (hi : l ≤ i) : z (i + p) = z i := by
    unfold z
    rw [if_neg (by omega : ¬ i + p < l), if_neg (by omega : ¬ i < l),
      show i + p - l = i - l + p by omega, Int.add_emod_right]
  have init (i : ℤ) (hi : i < b + R) : z i = x i := by
    by_cases h : i < l
    · exact if_pos h
    suffices ∀ n : ℕ, l + n < b + R → z (l + n) = x (l + n) by
      have h' : l + ((i - l).toNat : ℤ) = i := by omega
      simpa only [h'] using this (i - l).toNat (by omega)
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hm : (n : ℤ) < p
      · unfold z
        rw [if_neg (by omega : ¬ l + n < l), add_sub_cancel_left,
          Int.emod_eq_of_lt (by omega) hm]
      · let m := ((n : ℤ) - p).toNat
        have em : (m : ℤ) = (n : ℤ) - p := Int.toNat_of_nonneg (by omega)
        have en : l + (n : ℤ) = l + m + p := by omega
        rw [en, per _ (by omega), ih m (by omega) (by omega)]
        have hleft : a + (l + m - a) = l + (m : ℤ) := by omega
        have hright : b + (l + m - a) = l + (m : ℤ) + p := by unfold p; omega
        have hh := he (l + m - a) (by unfold l; omega) (by unfold p at *; omega)
        rwa [hleft, hright] at hh
  refine ⟨z, init, per, ?_⟩
  intro i hi
  let j := a + (i - a) % p
  have hj : a ≤ j := by
    have := Int.emod_nonneg (i - a) hp.ne'
    unfold j
    omega
  have hj' : j < b := by
    have := Int.emod_lt_of_pos (i - a) hp
    unfold j
    unfold p at *
    omega
  refine ⟨j, hj, hj', ?_⟩
  intro k hk
  rw [← init (j + k) (by omega)]
  have hi' : l ≤ i + k := by unfold l; omega
  have hj'' : l ≤ j + k := by unfold l; omega
  unfold z
  rw [if_neg (by omega : ¬ i + k < l), if_neg (by omega : ¬ j + k < l)]
  have ej : j + k - l = (i - a) % p + (a + k - l) := by unfold j; omega
  rw [ej, Int.emod_add_emod, show i - a + (a + k - l) = i + k - l by omega]

/-- Extend to the right using only length-(2R+1) words from the input.
Every new center can be replaced by a center within the first N places. -/
lemma fill_right {A : Type*} [Fintype A] (x : ℤ → A) (u : ℤ) (R : ℕ) :
    let N := Fintype.card A ^ (2 * R)
    ∃ z : ℤ → A, (∀ i ≤ u + R, z i = x i) ∧
      (∃ p : ℕ, 0 < p ∧ p ≤ N ∧ ∀ i : ℤ, u + N ≤ i → z (i + p) = z i) ∧
      ∀ i : ℤ, ∃ j : ℤ, (i < u ∧ j = i ∨ u ≤ i ∧ u ≤ j ∧ j < u + N) ∧
        ∀ k : ℤ, k.natAbs ≤ R → z (i + k) = x (j + k) := by
  intro N
  obtain ⟨a, b, ha, hab, hb, he⟩ := two_cuts x u R
  change b ≤ u + N at hb
  obtain ⟨z, hz, hp, hloc⟩ := fold_at hab he
  refine ⟨z, fun i hi => hz i (by omega), ⟨(b - a).toNat, by omega, by omega, ?_⟩, ?_⟩
  · intro i hi
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ b - a)]
    exact hp i (by omega)
  · intro i
    by_cases h : i < a
    · exact ⟨i, by omega, fun k hk => hz _ (by omega)⟩
    obtain ⟨j, hj, hj', hsame⟩ := hloc i (by omega)
    exact ⟨j, Or.inr ⟨by omega, by omega, by omega⟩, hsame⟩

/-- A failed test on two words produces two inputs disagreeing at zero,
equal to the right, with identical images. Their left tails are periodic
with the same period, bounded by the number of pairs of boundary words. -/
lemma decode_or_collision {n r : ℕ} {F : (ℤ → Fin n) → (ℤ → Fin n)}
    {f : (Fin (2 * r + 1) → Fin n) → Fin n} (hf : ∀ x i, F x i = f (fun j => x (i - r + j))) :
    let d := n ^ (4 * r)
    (∀ u v : ℕ → Fin n,
      (∀ j : ℕ, j < 2 * r → u (d + 1 + j) = v (d + 1 + j)) →
      (∀ i : ℕ, i ≤ d → f (fun j => u (i + j.val)) = f (fun j => v (i + j.val))) →
      u d = v d) ∨
    (∃ x y : ℤ → Fin n, x 0 ≠ y 0 ∧ (∀ i > 0, x i = y i) ∧ F x = F y ∧
      ∃ p : ℕ, 0 < p ∧ p ≤ d ∧ ∀ i : ℤ, i < (r : ℤ) - d →
        x (i - p) = x i ∧ y (i - p) = y i) := by
  intro d
  apply or_iff_not_imp_left.mpr
  intro h
  push Not at h
  obtain ⟨u, v, hright, he, hne⟩ := h
  have hcard : Fintype.card (Fin n × Fin n) ^ (2 * r) = d := by
    simp only [Fintype.card_prod, Fintype.card_fin, ← sq, ← pow_mul]
    rw [show 2 * (2 * r) = 4 * r by omega]
  let s := fun i : ℤ =>
    (u ((d : ℤ) - i).toNat,
      if i < -(2 * (r : ℤ)) then u ((d : ℤ) - i).toNat else v ((d : ℤ) - i).toNat)
  have same (t : ℤ) (ht : t < 0) : (s t).1 = (s t).2 := by
    dsimp [s]
    split
    · rfl
    · rw [show ((d : ℤ) - t).toNat = d + 1 + ((-t - 1).toNat) by omega]
      exact hright _ (by omega)
  have ok (j : ℤ) (hj : j ≤ (d : ℤ) - r) :
      f (fun k => (s (j + (r - (k.val : ℤ)))).1) =
      f (fun k => (s (j + (r - (k.val : ℤ)))).2) := by
    by_cases hneg : j < -(r : ℤ)
    · congr 1
      funext k
      exact same _ (by omega)
    let t := ((d : ℤ) - (j + r)).toNat
    have eqt : (t : ℤ) = (d : ℤ) - (j + r) := Int.toNat_of_nonneg (by omega)
    refine Eq.trans ?_ ((he t (by omega)).trans ?_)
    · congr 1
      funext k
      dsimp only [s]
      congr 1
      omega
    · congr 1
      funext k
      dsimp only [s]
      have := k.isLt
      rw [if_neg (by omega : ¬ j + (r - (k.val : ℤ)) < -(2 * (r : ℤ)))]
      congr 1
      omega
  have filled := fill_right s (1 - (r : ℤ)) r
  dsimp only at filled
  rw [hcard] at filled
  obtain ⟨z, hz, ⟨p, hp, hp', hpz⟩, hl⟩ := filled
  refine ⟨fun i => (z (-i)).1, fun i => (z (-i)).2, ?_, ?_, ?_, p, hp, hp', ?_⟩
  · have hz0 := hz 0 (by omega)
    have h0 : ¬ (0 : ℤ) < -(2 * (r : ℤ)) := by omega
    simpa [hz0, s, h0] using hne
  · intro i hi
    change (z (-i)).1 = (z (-i)).2
    rw [hz _ (by omega)]
    exact same _ (by omega)
  · funext i
    obtain ⟨j, hj, hloc⟩ := hl (-i)
    have hs (k : Fin (2 * r + 1)) :
        z (-(i - r + k.val)) = s (j + (r - (k.val : ℤ))) := by
      rw [show -(i - r + k.val) = -i + (r - (k.val : ℤ)) by omega]
      exact hloc _ (by have := k.isLt; omega)
    rw [hf, hf]
    simp only [hs]
    exact ok j (by omega)
  · intro i hi
    have h' := hpz (-i) (by omega)
    change (z (-(i - p))).1 = (z (-i)).1 ∧ (z (-(i - p))).2 = (z (-i)).2
    rw [show -(i - (p : ℤ)) = -i + p by omega, h']
    exact ⟨rfl, rfl⟩

/-- A finite central patch has a two-sided extension using only windows
from a controlled interval. The resulting tails may have different periods. -/
lemma fill_both {A : Type*} [Fintype A] (x : ℤ → A) (m R : ℕ) :
    let N := Fintype.card A ^ (2 * R)
    ∃ z : ℤ → A, (∀ i : ℤ, i.natAbs ≤ m → z i = x i) ∧
      (∃ p : ℕ, 0 < p ∧ p ≤ N ∧ ∀ i : ℤ, m + (N : ℤ) < i → z (i + p) = z i) ∧
      (∃ q : ℕ, 0 < q ∧ q ≤ N ∧ ∀ i : ℤ, i < -((m : ℤ) + N) → z (i - q) = z i) ∧
      ∀ i : ℤ, ∃ j : ℤ, j.natAbs ≤ m + N ∧
        ∀ k : ℤ, k.natAbs ≤ R → z (i + k) = x (j + k) := by
  intro N
  let u := (m : ℤ) + 1
  obtain ⟨y, hy, ⟨p, hp, hp', hpper⟩, hloc⟩ := fill_right x u R
  obtain ⟨w, hw, ⟨q, hq, hq', hqper⟩, hloc'⟩ := fill_right (fun i => y (-i)) u R
  refine ⟨fun i => w (-i), ?_, ⟨p, hp, hp', ?_⟩, ⟨q, hq, hq', ?_⟩, ?_⟩
  · intro i hi
    change w (-i) = x i
    rw [hw _ (by unfold u; omega), neg_neg, hy _ (by unfold u; omega)]
  · intro i hi
    change w (-(i + (p : ℤ))) = w (-i)
    rw [hw _ (by unfold u; omega), hw _ (by unfold u; omega), neg_neg, neg_neg]
    exact hpper i (by change u + N ≤ i; unfold u; omega)
  · intro i hi
    change w (-(i - (q : ℤ))) = w (-i)
    rw [show -(i - (q : ℤ)) = -i + q by omega]
    exact hqper (-i) (by change u + N ≤ -i; unfold u; omega)
  · intro i
    obtain ⟨a, ha, he⟩ := hloc' (-i)
    obtain ⟨j, hj, h⟩ := hloc (-a)
    refine ⟨j, ?_, ?_⟩
    · change -i < u ∧ a = -i ∨ u ≤ -i ∧ u ≤ a ∧ a < u + N at ha
      change -a < u ∧ j = -a ∨ u ≤ -a ∧ u ≤ j ∧ j < u + N at hj
      unfold u at ha hj
      omega
    · intro k hk
      change w (-(i + k)) = x (j + k)
      rw [show -(i + k) = -i + -k by omega, he (-k) (by omega),
        show -(a + -k) = -a + k by omega, h k hk]

lemma finite_light_cone {n r : ℕ} {F : (ℤ → Fin n) → (ℤ → Fin n)}
    {f : (Fin (2 * r + 1) → Fin n) → Fin n} (hf : ∀ x i, F x i = f (fun j => x (i - r + j)))
    (p : ℕ) {x y : ℤ → Fin n} {i j : ℤ}
    (h : ∀ k : ℤ, k.natAbs ≤ p * r → x (i + k) = y (j + k)) :
    F^[p] x i = F^[p] y j := by
  induction p generalizing i j with
  | zero => simpa using h 0 (by simp)
  | succ p ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hf, hf]
    congr 1
    funext z
    apply ih
    intro k hk
    rw [show i - r + z.val + k = i + ((z.val : ℤ) - r + k) by omega,
      show j - r + z.val + k = j + ((z.val : ℤ) - r + k) by omega]
    apply h
    rw [Nat.succ_mul p r]
    have := z.isLt
    omega

/-- A p-step return on a finite interval yields a p-periodic configuration.
The period may vary. The buffer counts all possible boundary words. -/
theorem pump_return {n r : ℕ} {F : (ℤ → Fin n) → (ℤ → Fin n)}
    {f : (Fin (2 * r + 1) → Fin n) → Fin n} (hf : ∀ x i, F x i = f (fun j => x (i - r + j)))
    (x : ℤ → Fin n) (p m : ℕ)
    (he : ∀ i : ℤ, i.natAbs ≤ m + n ^ (2 * (p * r)) → F^[p] x i = x i) :
    let N := n ^ (2 * (p * r))
    ∃ z : ℤ → Fin n, F^[p] z = z ∧ (∀ i : ℤ, i.natAbs ≤ m → z i = x i) ∧
      (∃ a : ℕ, 0 < a ∧ a ≤ N ∧ ∀ i : ℤ, m + (N : ℤ) < i → z (i + a) = z i) ∧
      (∃ b : ℕ, 0 < b ∧ b ≤ N ∧ ∀ i : ℤ, i < -((m : ℤ) + N) → z (i - b) = z i) := by
  have h := fill_both x m (p * r)
  simp only [Fintype.card_fin] at h
  obtain ⟨z, hz, ha, hb, hlocal⟩ := h
  refine ⟨z, ?_, hz, ha, hb⟩
  funext i
  obtain ⟨j, hj, hk⟩ := hlocal i
  rw [finite_light_cone hf p hk, he j hj]
  simpa using (hk 0 (by simp)).symm

/-- The finite test for a specified period is exact in both directions.
Wrap the candidate word of length 2B+1 on a circle and test only 2N+1 sites.
The resulting time-periodic point itself need not have a spatial period. -/
theorem finite_test_iff {n r : ℕ} {F : (ℤ → Fin n) → ℤ → Fin n}
    {f : (Fin (2 * r + 1) → Fin n) → Fin n} (hf : ∀ x i, F x i = f (fun j => x (i - r + j)))
    (m p : ℕ) (w : Fin (2 * m + 1) → Fin n) :
    (let N := m + n ^ (2 * (p * r))
    let B := N + p * r
    ∃ u : Fin (2 * B + 1) → Fin n,
      let z := fun i : ℤ => u (Fin.ofNat (2 * B + 1) ((i + B) % (↑(2 * B + 1 : ℕ) : ℤ)).toNat)
      (∀ j : Fin (2 * m + 1), z (j.val - (m : ℤ)) = w j) ∧
      ∀ j : Fin (2 * N + 1), F^[p] z (j.val - (N : ℤ)) = z (j.val - (N : ℤ))) ↔
    ∃ y : ℤ → Fin n, F^[p] y = y ∧ ∀ j : Fin (2 * m + 1), y (j.val - (m : ℤ)) = w j := by
  let N := m + n ^ (2 * (p * r))
  let B := N + p * r
  constructor
  · rintro ⟨u, h⟩
    let z := fun i : ℤ => u (Fin.ofNat (2 * B + 1) ((i + B) % (↑(2 * B + 1 : ℕ) : ℤ)).toNat)
    have same (i : ℤ) (hi : i.natAbs ≤ N) : F^[p] z i = z i := by
      let j : Fin (2 * N + 1) := ⟨(i + N).toNat, by omega⟩
      have hj : (j.val : ℤ) - N = i := by dsimp only [j]; omega
      have he : F^[p] z (j.val - (N : ℤ)) = z (j.val - (N : ℤ)) := h.2 j
      rwa [hj] at he
    obtain ⟨y, hy, hm, _⟩ := pump_return hf z p m same
    refine ⟨y, hy, ?_⟩
    intro j
    have := j.isLt
    exact (hm _ (by omega)).trans (h.1 j)
  · rintro ⟨y, he, hy⟩
    let u := fun j : Fin (2 * B + 1) => y (j.val - (B : ℤ))
    let z := fun i : ℤ => u (Fin.ofNat (2 * B + 1) ((i + B) % (↑(2 * B + 1 : ℕ) : ℤ)).toNat)
    have hz (i : ℤ) (hi : i.natAbs ≤ B) : z i = y i := by
      unfold z u
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      change y (↑((i + B).toNat % (2 * B + 1)) - (B : ℤ)) = _
      rw [Nat.mod_eq_of_lt (by omega)]
      congr 1
      omega
    refine ⟨u, ?_, ?_⟩
    · intro j
      have := j.isLt
      have h : m ≤ B := by unfold B N; omega
      exact (hz _ (by omega)).trans (hy j)
    · intro j
      have hj : (j.val : ℤ) < 2 * (N : ℤ) + 1 := by exact_mod_cast j.isLt
      have hb : B = N + p * r := rfl
      change F^[p] z (j.val - (N : ℤ)) = z (j.val - (N : ℤ))
      rw [finite_light_cone hf p (y := y) (j := j.val - (N : ℤ))
        (fun k hk => hz _ (by omega)), he, hz _ (by omega)]

lemma shared_times {U : Type*} [Fintype U] {A B : ℕ}
    (hB : 0 < B) (hu : Fintype.card U = A * B) (S : Fin (A + 1) → Finset U)
    (hs : ∀ i, B ≤ (S i).card) :
    ∃ i j : Fin (A + 1), i.val < j.val ∧ ∃ a, a ∈ S i ∧ a ∈ S j := by
  classical
  by_contra he
  have hd : (↑(Finset.univ : Finset (Fin (A + 1))) : Set _).PairwiseDisjoint S := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro a hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact he ⟨i, j, h, a, hi, hj⟩
    · exact he ⟨j, i, h, a, hj, hi⟩
  have hle : (A + 1) * B ≤ A * B := calc
    _ = ∑ _i : Fin (A + 1), B := by simp
    _ ≤ ∑ i : Fin (A + 1), (S i).card := Finset.sum_le_sum (fun i _ => hs i)
    _ = (Finset.univ.biUnion S).card := (Finset.card_biUnion hd).symm
    _ ≤ Fintype.card U := Finset.card_le_univ _
    _ = _ := hu
  rw [Nat.succ_mul] at hle
  omega

/-- Two distinct iterates can hit the prescribed word on a common input.
Use one overestimated radius for all iterates, including the identity. -/
lemma common_block (balance : H1) {n r M : ℕ} (hn : 0 < n) (hM : 0 < M)
    {F : (ℤ → Fin n) → (ℤ → Fin n)}
    {f : (Fin (2 * r + 1) → Fin n) → Fin n} (hf : ∀ x i, F x i = f (fun j => x (i - r + j)))
    (hsur : Function.Surjective F) (w : Fin M → Fin n) :
    let A := n ^ M
    let R := A * r
    ∃ (u : ℤ → Fin n) (s t : ℕ), s < t ∧ t ≤ A ∧
      ∀ i : Fin M, F^[s] u ((R : ℤ) + i.val) = w i ∧ F^[t] u ((R : ℤ) + i.val) = w i := by
  classical
  intro A R
  let U := Fin (M + 2 * R) → Fin n
  let S := fun t : Fin (A + 1) => (Finset.univ : Finset U).filter fun a =>
    ∃ v : ℤ → Fin n, (∀ i : Fin M, F^[t.val] v ((R : ℤ) + i.val) = w i) ∧
      (fun i : Fin (M + 2 * R) => v (i.val : ℤ)) = a
  have loc (t : Fin (A + 1)) (x y : ℤ → Fin n) (i j : ℤ)
      (hl : ∀ k : ℤ, k.natAbs ≤ R → x (i + k) = y (j + k)) :
      F^[t.val] x i = F^[t.val] y j :=
    finite_light_cone hf _ fun k hk =>
      hl k (hk.trans (Nat.mul_le_mul_right r (show t.val ≤ A from Nat.le_of_lt_succ t.isLt)))
  have hs (t : Fin (A + 1)) : n ^ (2 * R) ≤ (S t).card := by
    apply balance n M R hn hM _ (hsur.iterate t.val) (loc t) w
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, rfl⟩
  have hu : Fintype.card U = A * n ^ (2 * R) := by
    simp [U, pow_add, A]
  obtain ⟨s, t, hst, a, ha, ha'⟩ := shared_times (by positivity) hu S hs
  obtain ⟨u, hu', eu⟩ := (Finset.mem_filter.mp ha).2
  obtain ⟨v, hv, ev⟩ := (Finset.mem_filter.mp ha').2
  refine ⟨u, s.val, t.val, hst, Nat.le_of_lt_succ t.isLt, ?_⟩
  intro i
  refine ⟨hu' i, Eq.trans (loc t u v _ _ ?_) (hv i)⟩
  intro k hk
  let j := (R : ℤ) + i.val + k
  have hi := i.isLt
  have hj : j.toNat < M + 2 * R := by unfold j; omega
  have hj' : (j.toNat : ℤ) = j := by unfold j; omega
  have h := congrFun (eu.trans ev.symm) ⟨j.toNat, hj⟩
  change u (j.toNat : ℤ) = v (j.toNat : ℤ) at h
  rwa [hj'] at h

/-- Return of a cylinder in at most the number of words of its length.
The returning configuration may depend on the cylinder. -/
theorem cylinder_return (balance : H1) {n r : ℕ} (hn : 0 < n)
    {F : (ℤ → Fin n) → (ℤ → Fin n)}
    {f : (Fin (2 * r + 1) → Fin n) → Fin n} (hf : ∀ x i, F x i = f (fun j => x (i - r + j)))
    (hsur : Function.Surjective F) (x : ℤ → Fin n) (m : ℕ) :
    ∃ (z : ℤ → Fin n) (p : ℕ), 0 < p ∧ p ≤ n ^ (2 * m + 1) ∧
      ∀ i : ℤ, i.natAbs ≤ m → z i = x i ∧ F^[p] z i = x i := by
  let M := 2 * m + 1
  let R := n ^ M * r
  let w : Fin M → Fin n := fun i => x ((i.val : ℤ) - m)
  obtain ⟨u, s, t, hst, ht, hw⟩ := common_block balance hn (by unfold M; omega) hf hsur w
  let a := (R : ℤ) + m
  refine ⟨fun i => F^[s] u (i + a), t - s, by omega, (Nat.sub_le _ _).trans ht, ?_⟩
  intro i hi
  let j : Fin M := ⟨(i + m).toNat, by unfold M; omega⟩
  have hj : (j.val : ℤ) = i + m := Int.toNat_of_nonneg (by omega)
  have hpos : (R : ℤ) + j.val = i + a := by unfold a; omega
  have he : w j = x i := by unfold w; rw [hj, add_sub_cancel_right]
  have h := hw j
  change F^[s] u ((R : ℤ) + j.val) = w j ∧ F^[t] u ((R : ℤ) + j.val) = w j at h
  rw [hpos, he] at h
  refine ⟨h.1, ?_⟩
  have hc := (commutes_shift hf a).iterate_left (t - s) (F^[s] u)
  refine Eq.trans (congrFun hc i) ?_
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hst.le]
  exact h.2

/-- Place copies of the same word at both ends of a fundamental domain. -/
lemma insert_barrier {n m k L : ℕ} (x b : ℤ → Fin n) (hL : m + k < L) :
    ∃ y : ℤ → Fin n,
      (∀ i : ℤ, y (i + ↑(2 * L : ℕ)) = y i) ∧
      (∀ i : ℤ, i.natAbs ≤ m → y i = x i) ∧
      ∀ i : ℤ, i.natAbs ≤ k → y (i + L) = b i ∧ y (i + -(L : ℤ)) = b i := by
  let P := (↑(2 * L : ℕ) : ℤ)
  have he : P = 2 * (L : ℤ) := by unfold P; omega
  let word := fun j : ℤ =>
    if j ≤ k then b j else if P - k ≤ j then b (j - P) else x (j - L)
  let y := fun i : ℤ => word ((i + L) % P)
  have hy (i : ℤ) : y (i + P) = y i := by
    unfold y
    rw [show i + P + L = i + L + P by omega, Int.add_emod_right]
  refine ⟨y, hy, ?_, ?_⟩
  · intro i hi
    unfold y word
    rw [Int.emod_eq_of_lt (by omega) (by omega), if_neg (by omega), if_neg (by omega),
      add_sub_cancel_right]
  · intro i hi
    rw [show i + L = i + -(L : ℤ) + P by omega, hy, and_self]
    unfold y
    rw [show i + -(L : ℤ) + L = i by omega]
    by_cases h : 0 ≤ i
    · rw [Int.emod_eq_of_lt h (by omega)]
      exact if_pos (by omega)
    · rw [← Int.add_emod_right i P, Int.emod_eq_of_lt (by omega) (by omega)]
      unfold word
      rw [if_neg (by omega), if_pos (by omega), add_sub_cancel_right]

/-- It is enough for a word to control r consecutive sites at every time. -/
lemma agreement_at_barrier {n r k : ℕ} {F : (ℤ → Fin n) → (ℤ → Fin n)}
    {f : (Fin (2 * r + 1) → Fin n) → Fin n} (hf : ∀ x i, F x i = f (fun j => x (i - r + j)))
    {b : ℤ → Fin n} (hblock : ∀ z : ℤ → Fin n,
      (∀ i : ℤ, i.natAbs ≤ k → z i = b i) →
      ∀ (t : ℕ) (i : ℤ), 0 ≤ i → i < r → F^[t] z i = F^[t] b i)
    (a : ℤ) {u v : ℤ → Fin n}
    (hu : ∀ i : ℤ, i.natAbs ≤ k → u (i + a) = b i)
    (hv : ∀ i : ℤ, i.natAbs ≤ k → v (i + a) = b i)
    (t : ℕ) (i : ℤ) (hi : a ≤ i) (hi' : i < a + r) : F^[t] u i = F^[t] v i := by
  have aux (w : ℤ → Fin n) (hw : ∀ j : ℤ, j.natAbs ≤ k → w (j + a) = b j) :
      F^[t] w i = F^[t] b (i - a) := by
    have h := hblock (fun j => w (j + a)) hw t (i - a) (by omega) (by omega)
    rw [(commutes_shift hf a).iterate_left t w] at h
    simpa only [sub_add_cancel] using h
  exact (aux u hu).trans (aux v hv).symm

/-- A quantitative blocking-word argument. Only a return on a fixed
neighborhood of the chosen fundamental domain is needed. -/
theorem blocking_period (balance : H1) {n r k : ℕ} (hn : 0 < n)
    {F : (ℤ → Fin n) → (ℤ → Fin n)}
    {f : (Fin (2 * r + 1) → Fin n) → Fin n} (hf : ∀ x i, F x i = f (fun j => x (i - r + j)))
    (hsur : Function.Surjective F)
    {b : ℤ → Fin n} (hblock : ∀ z : ℤ → Fin n,
      (∀ i : ℤ, i.natAbs ≤ k → z i = b i) →
      ∀ (t : ℕ) (i : ℤ), 0 ≤ i → i < r → F^[t] z i = F^[t] b i)
    (x : ℤ → Fin n) (m : ℕ) :
    let L := m + k + 1
    ∃ (y : ℤ → Fin n) (p : ℕ), 0 < p ∧ p ≤ n ^ (2 * (L + k + r) + 1) ∧
      F^[p] y = y ∧ (∀ i : ℤ, y (i + ↑(2 * L : ℕ)) = y i) ∧
      ∀ i : ℤ, i.natAbs ≤ m → y i = x i := by
  intro L
  have hL : m + k < L := by unfold L; omega
  obtain ⟨y, hy, hmatch, hw⟩ := insert_barrier x b hL
  obtain ⟨z, p, hp, hp', hz⟩ := cylinder_return balance hn hf hsur y (L + k + r)
  have ha (i : ℤ) (hi : i.natAbs ≤ k) : z (i + L) = b i :=
    (hz _ (by omega)).1.trans (hw i hi).1
  have hb (i : ℤ) (hi : i.natAbs ≤ k) : z (i + -(L : ℤ)) = b i :=
    (hz _ (by omega)).1.trans (hw i hi).2
  have hdom (t : ℕ) (i : ℤ) (hi : -(L : ℤ) ≤ i) (hj : i < (L : ℤ) + r) :
      F^[t] y i = F^[t] z i := by
    induction t generalizing i with
    | zero => exact (hz _ (by omega)).1.symm
    | succ t ih =>
      by_cases h : (L : ℤ) ≤ i
      · exact agreement_at_barrier hf hblock L (fun j e => (hw j e).1) ha _ i h hj
      by_cases h' : i < -(L : ℤ) + r
      · exact agreement_at_barrier hf hblock (-(L : ℤ)) (fun j e => (hw j e).2) hb _ i hi h'
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hf, hf]
      congr 1
      funext j
      have := j.isLt
      exact ih _ (by omega) (by omega)
  refine ⟨y, p, hp, hp', ?_, hy, hmatch⟩
  funext i
  let P := (↑(2 * L : ℕ) : ℤ)
  have hP : P = 2 * (L : ℤ) := by unfold P; omega
  let j := (i + L) % P - L
  let a := (i + L) / P * P
  have hj : -(L : ℤ) ≤ j ∧ j < L := by
    have h := Int.emod_nonneg (i + L) (show P ≠ 0 by omega)
    have h' := Int.emod_lt_of_pos (i + L) (show 0 < P by omega)
    unfold j
    omega
  have he : i = j + a := by
    have e := Int.emod_add_mul_ediv (i + L) P
    rw [mul_comm P] at e
    unfold j a
    omega
  have hper : (fun t => y (t + a)) = y := funext (periodic_add_int_mul hy ((i + L) / P))
  have ht := congrFun ((commutes_shift hf a).iterate_left p y) j
  rw [hper] at ht
  change F^[p] y j = F^[p] y (j + a) at ht
  rw [he, ← ht, hdom p _ hj.1 (by omega), (hz j (by omega)).2]
  exact (congrFun hper j).symm

/-- An arbitrary finite product has one common period for selected periodic points. -/
lemma simultaneous_period {k : ℕ} {a : Fin k → ℕ}
    (T : ∀ j, (ℤ → Fin (a j)) → ℤ → Fin (a j)) (y : ∀ j, ℤ → Fin (a j))
    (h : ∀ j, ∃ p : ℕ, 0 < p ∧ (T j)^[p] (y j) = y j) :
    ∃ p : ℕ, 0 < p ∧ (fun z j => T j (z j))^[p] y = y := by
  choose t ht he using h
  let P := ∏ j, t j
  refine ⟨P, Finset.prod_pos (fun i _ => ht i), ?_⟩
  have aux (p : ℕ) (j : Fin k) :
      ((fun z j => T j (z j))^[p] y) j = (T j)^[p] (y j) := by
    induction p with
    | zero => rfl
    | succ p ih =>
      simp only [Function.iterate_succ_apply', ih]
  funext j
  rw [aux]
  have hd : t j ∣ P := Finset.dvd_prod_of_mem t (Finset.mem_univ _)
  obtain ⟨b, hb⟩ := hd
  rw [hb]
  exact (show Function.IsPeriodicPt (T j) (t j) (y j) from he j).mul_const b

/-- Transfer density to a factor of a finite product. It suffices for the factor
map to intertwine a positive power of the intended time evolution. -/
lemma product_factor {n k q : ℕ} {a : Fin k → ℕ}
    (T : ∀ j, (ℤ → Fin (a j)) → ℤ → Fin (a j)) (D : (∀ j, ℤ → Fin (a j)) → ℤ → Fin n)
    {F : (ℤ → Fin n) → ℤ → Fin n}
    (hq : 0 < q) (hs : Function.Surjective D)
    (hcont : ∀ (z : ∀ j, ℤ → Fin (a j)) (m : ℕ), ∃ s : ℕ,
      ∀ w : ∀ j, ℤ → Fin (a j), (∀ j (i : ℤ), i.natAbs ≤ s → w j i = z j i) →
        ∀ i : ℤ, i.natAbs ≤ m → D w i = D z i)
    (hd : Function.Semiconj D (fun z j => T j (z j)) F^[q])
    (h : ∀ j (x : ℤ → Fin (a j)) (m : ℕ), ∃ (y : ℤ → Fin (a j)) (p : ℕ),
      0 < p ∧ (T j)^[p] y = y ∧ ∀ i : ℤ, i.natAbs ≤ m → y i = x i) :
    ∀ (x : ℤ → Fin n) (m : ℕ), ∃ (y : ℤ → Fin n) (p : ℕ),
      0 < p ∧ F^[p] y = y ∧ ∀ i : ℤ, i.natAbs ≤ m → y i = x i := by
  intro x m
  obtain ⟨z, rfl⟩ := hs x
  obtain ⟨s, hlocal⟩ := hcont z m
  choose y t ht he hm using (fun j => h j (z j) s)
  obtain ⟨p, hp, hP⟩ := simultaneous_period T y fun j => ⟨t j, ht j, he j⟩
  refine ⟨D y, q * p, Nat.mul_pos hq hp, ?_, hlocal y hm⟩
  rw [Function.iterate_mul, ← hd.iterate_right p y, hP]

/-- Lexicographic descent also handles factors in which different components
are decodable in different directions. -/
theorem dense_of_tests (balance : H1) (residual : H2) :
    ∀ (n r : ℕ) (F : (ℤ → Fin n) → ℤ → Fin n)
      (f : (Fin (2 * r + 1) → Fin n) → Fin n), 2 ≤ n → 1 ≤ r →
      (∀ x i, F x i = f (fun j => x (i - r + j))) → Function.Surjective F →
      ∀ (x : ℤ → Fin n) (m : ℕ), ∃ (y : ℤ → Fin n) (p : ℕ),
        0 < p ∧ F^[p] y = y ∧ ∀ i : ℤ, i.natAbs ≤ m → y i = x i := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n smaller =>
    intro r
    induction r using Nat.strong_induction_on with
    | h r narrower =>
      intro F f hn hr hf hsur
      by_cases base : n = 2 ∧ r = 1
      · obtain ⟨rfl, rfl⟩ := base
        intro x m
        obtain ⟨y, p, hp, _, he, _, hm⟩ :=
          elementary_waves hf ((elementary_surjective_iff hf).mp hsur) x m
        exact ⟨y, p, hp, he, hm⟩
      let d := n ^ (4 * r)
      rcases decode_or_collision hf with left | hleft
      · intro x m
        let L := 2 * r + d + 2 * m + 1
        obtain ⟨y, p, hp, _, he, _, _, hm⟩ :=
          wave (L := L) hf left x m (by unfold L; omega) (by unfold L; omega)
        exact ⟨y, p, hp, he, hm⟩
      let G := fun (x : ℤ → Fin n) (i : ℤ) => F (fun t => x (-t)) (-i)
      let g := fun u : Fin (2 * r + 1) → Fin n => f (fun j => u j.rev)
      have hg : ∀ x i, G x i = g (fun j => x (i - r + j)) := reflected hf
      rcases decode_or_collision hg with right | hright
      · intro x m
        let L := 2 * r + d + 2 * m + 1
        obtain ⟨y, p, hp, _, he, _, _, hm⟩ :=
          reverse_wave (L := L) hf right x m (by unfold L; omega) (by unfold L; omega)
        exact ⟨y, p, hp, he, hm⟩
      have core := residual n r F f hn hr (by omega) hf hsur hleft hright
      rcases or_iff_not_imp_left.mpr core with ⟨b, k, hb⟩ | core'
      · intro x m
        obtain ⟨y, p, hp, _, he, _, hm⟩ :=
          blocking_period balance (by omega) hf hsur hb x m
        exact ⟨y, p, hp, he, hm⟩
      rcases or_iff_not_imp_left.mpr core' with
        ⟨k, a, T, D, q, hq, hs, hc, hd, hT⟩ | test
      · apply product_factor T D hq hs hc hd
        intro j
        obtain ⟨hj, ht, s, f', hs', hless, hf'⟩ := hT j
        rcases hless with h | ⟨e, h⟩
        · exact smaller (a j) h s (T j) f' hj hs' hf' ht
        · subst n
          exact narrower s h (T j) f' hj hs' hf' ht
      intro x m
      let w := fun j : Fin (2 * m + 1) => x (j.val - (m : ℤ))
      obtain ⟨p, hp, ht⟩ := test m w
      obtain ⟨y, he, hw⟩ := (finite_test_iff hf m p w).mp ht
      refine ⟨y, p, hp, he, ?_⟩
      intro i hi
      let j : Fin (2 * m + 1) := ⟨(i + m).toNat, by omega⟩
      have hj : (j.val : ℤ) - m = i := by dsimp only [j]; omega
      have h := hw j
      unfold w at h
      rwa [hj] at h

theorem main : H1 → H2 → OMA.R_surjective_ca_dense_periodic_R1.H2 := by
  rintro h₁ h₂ n F hn ⟨r, f, hr, hf⟩ hsur _
  exact dense_of_tests h₁ h₂ n r F f hn hr hf hsur

end OMA.R_surjective_ca_dense_periodic_R1_H2_R2
