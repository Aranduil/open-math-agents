import OMAStatements.S_positivity_general

-- Reduction positivity-general.R1 of Is the Positivity problem for linear recurrences decidable?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_positivity_general_R1

open OMA.S_positivity_general

-- The dominant block is scaled by a positive exponential and a power of n+1.
-- Its leading coefficients give A. All lower polynomial degrees give E.
-- For the progression and rotation methods see F. Baccetti, arXiv:2612.33319,
-- Sections 3–6. Here the lower degrees on the dominant circle are retained.
-- All four bounds must be uniform. No computability structure on ℂ is used.

-- Effective expansion and error control on residue classes. Only mixed signs
-- with nonnegative initial data remain after the elementary window tests.
def H1 : Prop :=
  ∃ f : List ℤ × List ℤ → ℕ, Computable f ∧
  ∀ x : List ℤ × List ℤ, x.1.length = x.2.length →
    (∃ a ∈ x.1, a < 0) → (∃ a ∈ x.1, 0 < a) → (∀ a ∈ x.2, 0 ≤ a) →
    ∀ v : ℕ → ℤ, (∀ i : Fin x.2.length, v i = x.2[i]) →
    (∀ n, v (n + x.2.length) =
      (List.zipWith (· * ·) x.1 (List.ofFn fun i : Fin x.2.length => v (n + i.val)).reverse).sum) →
    let b := f x
    let alg := fun z : ℂ => ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ b ∧
      (∀ i, (p.coeff i).natAbs ≤ b) ∧ p.eval₂ (Int.castRingHom ℂ) z = 0
    ∃ P : ℕ, 0 < P ∧ P ≤ b ∧ ∀ r < P,
      (∀ n ≥ b, v (r + P * n) = 0) ∨
      ∃ (s : ℕ) (_ : s ≤ b) (z a c : Fin s → ℂ) (d : Fin s → ℕ),
        (∀ i, ‖z i‖ = 1 ∧ alg (z i) ∧ alg (a i) ∧ alg (c i) ∧ ‖a i‖ ≤ b ∧ ‖c i‖ ≤ b ∧ d i ≤ b) ∧
        (∀ i j, z i ≠ z j → ∀ m : ℕ, 0 < m → z i ^ m ≠ z j ^ m) ∧
        let A := fun n : ℕ => ∑ i, (a i * z i ^ n).re
        let E := fun n : ℕ => ∑ i, (c i * z i ^ n).re / ((n : ℝ) + 1) ^ (d i + 1)
        (∀ n ≥ b, A n ≠ 0) ∧
        ∃ (ρ : ℝ) (_ : 0 < ρ) (D : ℕ), ∀ n ≥ b,
          |(v (r + P * n) : ℝ) / (ρ ^ n * ((n : ℝ) + 1) ^ D) - (A n + E n)| < |A n + E n|

-- Fixed rotation. A positive infimum has a uniform margin. A negative
-- infimum gives uniformly bounded waits for a visit below a negative margin.
def H2 : Prop :=
  ∃ g : ℕ → ℕ, Computable g ∧
  ∀ b s : ℕ, s ≤ b → ∀ z a : Fin s → ℂ,
    let alg := fun z : ℂ => ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ b ∧
      (∀ i, (p.coeff i).natAbs ≤ b) ∧ p.eval₂ (Int.castRingHom ℂ) z = 0
    (∀ i, ‖z i‖ = 1 ∧ alg (z i) ∧ alg (a i) ∧ ‖a i‖ ≤ b) →
    let A := fun n : ℕ => ∑ i, (a i * z i ^ n).re
    let μ := ⨅ i : ℕ, A (b + i)
    let ε := 1 / ((g b : ℝ) + 1)
    ε ≤ μ ∨ μ = 0 ∨
      (∀ t ≥ b, ∃ n, t ≤ n ∧ n ≤ t + g b ∧ A n ≤ -ε)

-- Contact with zero. Approximate the relative score from above to any
-- positive tolerance. Only the shrinking strip can contain a negative term.
def H3 : Prop :=
  ∃ h : ℕ → ℕ → ℕ, Computable₂ h ∧
  ∀ k : ℕ, ∀ b s : ℕ, s ≤ b → ∀ (z a c : Fin s → ℂ) (d : Fin s → ℕ),
    let alg := fun z : ℂ => ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ b ∧
      (∀ i, (p.coeff i).natAbs ≤ b) ∧ p.eval₂ (Int.castRingHom ℂ) z = 0
    (∀ i, ‖z i‖ = 1 ∧ alg (z i) ∧ alg (a i) ∧ alg (c i) ∧ ‖a i‖ ≤ b ∧ ‖c i‖ ≤ b ∧ d i ≤ b) →
    (∀ i j, z i ≠ z j → ∀ m : ℕ, 0 < m → z i ^ m ≠ z j ^ m) →
    let A := fun n : ℕ => ∑ i, (a i * z i ^ n).re
    let E := fun n : ℕ => ∑ i, (c i * z i ^ n).re / ((n : ℝ) + 1) ^ (d i + 1)
    let S := fun n : ℕ => (A n + E n) / (A n + |E n|)
    (∀ n ≥ b, 0 < A n) → (⨅ i : ℕ, A (b + i)) = 0 →
    (∀ n ≥ b, A n + E n ≠ 0) →
    ∀ n ≥ b, A n < (b : ℝ) ^ 2 / (n + 1) → E n < 0 →
      ∃ m, b ≤ m ∧ m ≤ b + h b k ∧ S m ≤ S n + 1 / ((k : ℝ) + 1)

-- Isolate strictly negative infima on one side of zero. This allows the
-- value zero even when no individual sample attains it. No visit time occurs.
def H4 : Prop :=
  ∃ q : ℕ → ℕ, Computable q ∧
  ∀ b s : ℕ, s ≤ b → ∀ (z a c : Fin s → ℂ) (d : Fin s → ℕ),
    let alg := fun z : ℂ => ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ b ∧
      (∀ i, (p.coeff i).natAbs ≤ b) ∧ p.eval₂ (Int.castRingHom ℂ) z = 0
    (∀ i, ‖z i‖ = 1 ∧ alg (z i) ∧ alg (a i) ∧ alg (c i) ∧ ‖a i‖ ≤ b ∧ ‖c i‖ ≤ b ∧ d i ≤ b) →
    (∀ i j, z i ≠ z j → ∀ m : ℕ, 0 < m → z i ^ m ≠ z j ^ m) →
    let A := fun n : ℕ => ∑ i, (a i * z i ^ n).re
    let E := fun n : ℕ => ∑ i, (c i * z i ^ n).re / ((n : ℝ) + 1) ^ (d i + 1)
    let S := fun n : ℕ => (A n + E n) / (A n + |E n|)
    (∀ n ≥ b, 0 < A n) → (⨅ i : ℕ, A (b + i)) = 0 →
    (∀ n ≥ b, A n + E n ≠ 0) →
    let ν := ⨅ i : ℕ, S (b + i)
    ν < 0 → ν ≤ -(2 / ((q b : ℝ) + 1))

-- Compute the positive and negative parts directly from the integer encoding.
open Encodable

private lemma enc_pos (n : ℕ) : encode (Int.ofNat n) = 2*n := by rfl
private lemma enc_neg (n : ℕ) : encode (Int.negSucc n) = 2*n + 1 := by rfl

private lemma pr_pos : Primrec (fun z : ℤ => z.toNat) := by
  have h : Primrec (fun z : ℤ => encode z % 2) :=
    Primrec.nat_mod.comp Primrec.encode (.const 2)
  refine (Primrec.ite (Primrec.eq.comp h (.const 0))
    (Primrec.nat_div.comp Primrec.encode (.const 2)) (.const 0)).of_eq ?_
  intro z
  cases z with
  | ofNat n => rw [enc_pos]; simp
  | negSucc n => rw [enc_neg]; simp [Nat.add_mod]

private lemma pr_neg : Primrec (fun z : ℤ => (-z).toNat) := by
  have h : Primrec (fun z : ℤ => encode z % 2) :=
    Primrec.nat_mod.comp Primrec.encode (.const 2)
  refine (Primrec.ite (Primrec.eq.comp h (.const 0)) (.const 0)
    (Primrec.nat_add.comp (Primrec.nat_div.comp Primrec.encode (.const 2)) (.const 1))).of_eq ?_
  intro z
  cases z with
  | ofNat n => rw [enc_pos]; simp
  | negSucc n => rw [enc_neg]; simp [Nat.add_mod]; omega

private lemma pr_diff : Primrec₂ (fun a b : ℕ => (a : ℤ) - b) := by
  have h : Primrec (fun p : ℕ × ℕ => encode ((p.1 : ℤ) - p.2)) := by
    refine (Primrec.ite (Primrec.nat_le.comp Primrec.snd Primrec.fst)
      (Primrec.nat_mul.comp (.const 2) (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
      (Primrec.nat_sub.comp (Primrec.nat_mul.comp (.const 2)
        (Primrec.nat_sub.comp Primrec.snd Primrec.fst)) (.const 1))).of_eq ?_
    rintro ⟨a,b⟩
    dsimp
    cases he : (a : ℤ) - b with
    | ofNat n => change (a : ℤ) - b = ↑n at he; rw [enc_pos]; split <;> omega
    | negSucc n => rw [enc_neg]; split <;> omega
  exact ((Primrec.ofNat ℤ).comp h).of_eq fun p => Denumerable.ofNat_encode _

private lemma pr_add : Primrec₂ (fun a b : ℤ => a + b) := by
  apply Primrec₂.mk
  refine (pr_diff.comp
    (Primrec.nat_add.comp (pr_pos.comp Primrec.fst) (pr_pos.comp Primrec.snd))
    (Primrec.nat_add.comp (pr_neg.comp Primrec.fst) (pr_neg.comp Primrec.snd))).of_eq ?_
  intro p
  dsimp
  omega

private lemma pr_mul : Primrec₂ (fun a b : ℤ => a * b) := by
  apply Primrec₂.mk
  refine (pr_diff.comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (pr_pos.comp Primrec.fst) (pr_pos.comp Primrec.snd))
      (Primrec.nat_mul.comp (pr_neg.comp Primrec.fst) (pr_neg.comp Primrec.snd)))
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (pr_pos.comp Primrec.fst) (pr_neg.comp Primrec.snd))
      (Primrec.nat_mul.comp (pr_neg.comp Primrec.fst) (pr_pos.comp Primrec.snd)))).of_eq ?_
  rintro ⟨a,b⟩
  dsimp
  have ha : (a.toNat : ℤ) - (-a).toNat = a := by omega
  have hb : (b.toNat : ℤ) - (-b).toNat = b := by omega
  calc
    _ = ((a.toNat : ℤ) - (-a).toNat) * ((b.toNat : ℤ) - (-b).toNat) := by ring
    _ = a*b := by rw [ha,hb]

private lemma pr_head : Primrec (fun a : List ℤ => a.headD 0) := by
  refine (Primrec.option_getD.comp Primrec.list_head? (.const 0)).of_eq ?_
  intro l
  cases l <;> rfl

-- The accumulator consumes one entry of the second list at each step.
private lemma dot_fold (a b : List ℤ) (z : ℤ) :
    (a.foldl (fun (p : List ℤ × ℤ) x =>
      (p.1.tail, p.2 + x * p.1.headD 0)) (b,z)).2 =
    z + (List.zipWith (· * ·) a b).sum := by
  induction a generalizing b z with
  | nil => simp
  | cons x a ih =>
    cases b with
    | nil => rw [List.foldl_cons, ih]; simp
    | cons y b => rw [List.foldl_cons, ih]; simp [add_assoc]

private lemma pr_step : Primrec₂ step := by
  have h : Primrec₂ (fun a b : List ℤ =>
      (List.zipWith (· * ·) a b).sum) := by
    apply Primrec₂.mk
    have hf : Primrec (fun q : List ℤ × List ℤ =>
        q.1.foldl (fun (p : List ℤ × ℤ) x =>
          (p.1.tail, p.2 + x * p.1.headD 0)) (q.2,0)) := by
      refine Primrec.list_foldl (h := fun (_ : List ℤ × List ℤ) (p : (List ℤ × ℤ) × ℤ) =>
        (p.1.1.tail, p.1.2 + p.2 * p.1.1.headD 0))
        Primrec.fst (Primrec.snd.pair (.const 0)) ?_
      apply Primrec₂.mk
      exact (Primrec.list_tail.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))).pair
        (pr_add.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
          (pr_mul.comp (Primrec.snd.comp Primrec.snd)
            (pr_head.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))))
    refine (Primrec.snd.comp hf).of_eq ?_
    intro p
    rw [dot_fold, zero_add]
  exact Primrec₂.mk (Primrec.list_concat.comp (Primrec.list_tail.comp Primrec.snd)
    (h.comp Primrec.fst (Primrec.list_reverse.comp Primrec.snd)))

private lemma pr_term : Primrec₂ (fun (x : List ℤ × List ℤ) n => term x.1 x.2 n) := by
  have h : Primrec₂ (fun (x : List ℤ × List ℤ) (n : ℕ) =>
      (step x.1)^[n] x.2) := by
    have hrec := Primrec.nat_rec (f := fun x : List ℤ × List ℤ => x.2)
      (g := fun x p => step x.1 p.2) Primrec.snd
      (Primrec₂.mk (pr_step.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.snd.comp Primrec.snd)))
    apply Primrec₂.mk
    refine Primrec.of_eq (hrec.comp Primrec.fst Primrec.snd) ?_
    rintro ⟨x,n⟩
    dsimp
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.rec_add_one, ih, Function.iterate_succ_apply']
  exact Primrec₂.mk (pr_head.comp (h.comp Primrec.fst Primrec.snd))

-- Sum the negative parts. A zero sum detects a nonnegative prefix.
private lemma pr_sum : Primrec₂ (fun (x : List ℤ × List ℤ) m =>
    ∑ i ∈ Finset.range m, (-term x.1 x.2 i).toNat) := by
  have hrec := Primrec.nat_rec (f := fun _ : List ℤ × List ℤ => (0 : ℕ))
    (g := fun x p => p.2 + (-term x.1 x.2 p.1).toNat) (.const 0)
    (Primrec₂.mk (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (pr_neg.comp (pr_term.comp Primrec.fst (Primrec.fst.comp Primrec.snd)))))
  apply Primrec₂.mk
  refine Primrec.of_eq (hrec.comp Primrec.fst Primrec.snd) ?_
  rintro ⟨x,m⟩
  dsimp
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ← ih]

private lemma finite_test (B : List ℤ × List ℤ → ℕ) (hB : Computable B)
    (hit : ∀ x : List ℤ × List ℤ, x.1.length = x.2.length →
      (∃ i, term x.1 x.2 i < 0) → ∃ i < B x, term x.1 x.2 i < 0) :
    ComputablePred Positive := by
  have hp : PrimrecPred (fun p : (List ℤ × List ℤ) × ℕ =>
      p.1.1.length = p.1.2.length ∧
      (∑ i ∈ Finset.range p.2, (-term p.1.1 p.1.2 i).toNat) = 0) :=
    (Primrec.eq.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst))).and
      (Primrec.eq.comp (pr_sum.comp Primrec.fst Primrec.snd) (.const 0))
  obtain ⟨d,hd⟩ := hp.computablePred
  refine ComputablePred.of_eq (p := fun x : List ℤ × List ℤ =>
    x.1.length = x.2.length ∧ (∑ i ∈ Finset.range (B x), (-term x.1 x.2 i).toNat) = 0)
    ⟨fun x => d (x, B x), hd.comp (Computable.id.pair hB)⟩ ?_
  intro x
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le _)]
  constructor
  · rintro ⟨hs,h⟩
    refine ⟨hs, fun i => ?_⟩
    by_contra! hi
    obtain ⟨j,hj,hj'⟩ := hit x hs ⟨i,hi⟩
    have := h j (Finset.mem_range.mpr hj)
    omega
  · rintro ⟨hs,h⟩
    refine ⟨hs, fun i _ => ?_⟩
    have := h i
    omega

-- Recover the ordinary recurrence and the initial values from the windows.
private lemma step_len (c w : List ℤ) (hw : 0 < w.length) :
    (step c w).length = w.length := by
  simp only [step, List.length_append, List.length_tail, List.length_cons, List.length_nil]
  omega

private lemma initial (c u : List ℤ) (i : ℕ) (hi : i < u.length) :
    term c u i = u[i] := by
  induction i generalizing u with
  | zero => cases u with
    | nil => simp at hi
    | cons x u => rfl
  | succ i ih =>
    have h : i < (step c u).length := by rw [step_len _ _ (by omega)]; omega
    change term c (step c u) i = _
    rw [ih _ h]
    unfold step at h ⊢
    have ht : i < u.tail.length := by rw [List.length_tail]; omega
    rw [List.getElem_append_left ht, List.getElem_tail]

private lemma step_last (c u : List ℤ) (hu : 0 < u.length) :
    term c u u.length = (List.zipWith (· * ·) c u.reverse).sum := by
  cases u with
  | nil => simp at hu
  | cons x u =>
    change term c (step c (x :: u)) u.length = _
    rw [initial _ _ _ (by rw [step_len _ _ (by simp)]; simp)]
    unfold step
    rw [List.getElem_append_right (by simp)]
    simp

private lemma recurrence (c u : List ℤ) (hu : 0 < u.length) (n : ℕ) :
    term c u (n + u.length) =
      (List.zipWith (· * ·) c
        (List.ofFn fun i : Fin u.length => term c u (n + i.val)).reverse).sum := by
  have len : ((step c)^[n] u).length = u.length := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', step_len _ _ (by omega), ih]
  have shift (i : ℕ) : term c u (n + i) = term c ((step c)^[n] u) i := by
    unfold term
    rw [Nat.add_comm, Function.iterate_add_apply]
  have hw : (List.ofFn fun i : Fin u.length => term c u (n + i.val)) =
      (step c)^[n] u := by
    apply List.ext_getElem (by simp [len])
    intro i _ hi
    rw [List.getElem_ofFn]
    exact (shift i).trans (initial _ _ _ hi)
  rw [hw, shift, ← len]
  exact step_last _ _ (by omega)

private lemma empty_term (n : ℕ) : term [] [] n = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold term
    rw [Function.iterate_succ_apply]
    change ((step [])^[n] [0]).headD 0 = 0
    rw [Function.iterate_fixed (show step [] [0] = [0] from rfl)]
    rfl

private lemma dot_sign (c w : List ℤ) (hw : ∀ y ∈ w, 0 ≤ y) :
    let v := (List.zipWith (· * ·) c w).sum
    ((∀ x ∈ c, 0 ≤ x) → 0 ≤ v) ∧ ((∀ x ∈ c, x ≤ 0) → v ≤ 0) ∧
    ((∀ y ∈ w, y = 0) → v = 0) := by
  induction c generalizing w with
  | nil => simp
  | cons x xs ih =>
    cases w with
    | nil => simp
    | cons y ys =>
      obtain ⟨hy,hys⟩ := List.forall_mem_cons.mp hw
      obtain ⟨hp,hn,hz⟩ := ih ys hys
      simp only [List.zipWith_cons_cons, List.sum_cons, List.forall_mem_cons]
      exact ⟨fun h => add_nonneg (mul_nonneg h.1 hy) (hp h.2),
        fun h => add_nonpos (mul_nonpos_of_nonpos_of_nonneg h.1 hy) (hn h.2),
        fun h => by rw [h.1, mul_zero, hz h.2, add_zero]⟩

-- With nonpositive coefficients, a nonnegative second block must be zero.
private lemma one_sign (c : List ℤ) (k : ℕ) (v : ℕ → ℤ)
    (hrec : ∀ n, v (n + k) =
      (List.zipWith (· * ·) c (List.ofFn fun i : Fin k => v (n + i.val)).reverse).sum)
    (hc : (∀ x ∈ c, 0 ≤ x) ∨ (∀ x ∈ c, x ≤ 0))
    (hpre : ∀ i < k + k, 0 ≤ v i) (i : ℕ) : 0 ≤ v i := by
  have aux (m : ℕ) : 0 ≤ v m ∧ ((∀ x ∈ c, x ≤ 0) → k ≤ m → v m = 0) := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm : m < k
      · exact ⟨hpre m (by omega), fun _ h => by omega⟩
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hm)
      let w := (List.ofFn fun i : Fin k => v (n + i.val)).reverse
      have hw : ∀ y ∈ w, 0 ≤ y := by
        intro y hy
        obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hy)
        exact (ih (n + j.val) (by omega)).1
      obtain ⟨hp,hn,hz⟩ := dot_sign c w hw
      have z (h : ∀ x ∈ c, x ≤ 0) : v (n + k) = 0 := by
        by_cases hnk : n < k
        · exact le_antisymm ((hrec n).le.trans (hn h)) (hpre _ (by omega))
        rw [hrec]
        apply hz
        intro y hy
        obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hy)
        exact (ih (n + j.val) (by omega)).2 h (by omega)
      refine ⟨?_, fun h _ => z h⟩
      rcases hc with h|h
      · exact (hp h).trans (hrec n).ge
      · exact (z h).ge
  exact (aux i).1

private lemma mixed_test (B : List ℤ × List ℤ → ℕ) (hB : Computable B)
    (hmix : ∀ x : List ℤ × List ℤ, x.1.length = x.2.length →
      (∃ a ∈ x.1, a < 0) → (∃ a ∈ x.1, 0 < a) → (∀ a ∈ x.2, 0 ≤ a) →
      (∃ i, term x.1 x.2 i < 0) → ∃ i < B x, term x.1 x.2 i < 0) :
    ComputablePred Positive := by
  have hl : Computable (fun x : List ℤ × List ℤ => x.2.length) :=
    (Primrec.list_length.comp Primrec.snd).to_comp
  have hadd := Primrec.nat_add.to_comp
  refine finite_test _ (hadd.comp (hadd.comp hl hl) hB) ?_
  intro x hx hneg
  by_contra! h
  have hu : 0 < x.2.length := by
    by_contra! hz
    obtain ⟨n,hn⟩ := hneg
    have he : x.2 = [] := List.length_eq_zero_iff.mp (by omega)
    have hc : x.1 = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hc,he,empty_term] at hn
    omega
  have hi : ∀ a ∈ x.2, 0 ≤ a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ha
    rw [← initial x.1 x.2 i hi]
    exact h i (by omega)
  by_cases hc : (∀ a ∈ x.1, 0 ≤ a) ∨ (∀ a ∈ x.1, a ≤ 0)
  · obtain ⟨n,hn⟩ := hneg
    exact hn.not_ge (one_sign _ _ _ (recurrence _ _ hu) hc
      (fun i hi => h i (by omega)) n)
  push Not at hc
  obtain ⟨i,hi,hi'⟩ := hmix x hx hc.1 hc.2 hi hneg
  exact hi'.not_ge (h i (by omega))

private lemma computable_bound (f : List ℤ × List ℤ → ℕ) (g q : ℕ → ℕ)
    (h : ℕ → ℕ → ℕ) (hf : Computable f) (hg : Computable g) (hq : Computable q)
    (hh : Computable₂ h) :
    Computable (fun x =>
      f x * (f x + f x * f x * (g (f x) + 1) + g (f x) + h (f x) (q (f x)) + 1)) := by
  have add := Primrec.nat_add.to_comp
  have mul := Primrec.nat_mul.to_comp
  have hf2 := mul.comp hf hf
  have hgf := hg.comp hf
  have ht := add.comp hf (mul.comp hf2 (add.comp hgf (Computable.const 1)))
  exact mul.comp hf (add.comp
    (add.comp (add.comp ht hgf) (hh.comp hf (hq.comp hf))) (Computable.const 1))

private lemma real_power_bound (b : ℕ) (z a : ℂ)
    (hz : ‖z‖ = 1) (ha : ‖a‖ ≤ b) (n : ℕ) :
    |(a * z ^ n).re| ≤ (b : ℝ) := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_pow, hz, one_pow, mul_one]
  exact ha

private lemma lead_bound {s b : ℕ} (hs : s ≤ b) (z a : Fin s → ℂ)
    (hz : ∀ i, ‖z i‖ = 1) (ha : ∀ i, ‖a i‖ ≤ b) (n : ℕ) :
    |∑ i, (a i * z i ^ n).re| ≤ (b : ℝ) ^ 2 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (b : ℝ)
    (fun i _ => real_power_bound b _ _ (hz i) (ha i) n)).trans ?_
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_two]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity)

private lemma correction_bound {s b : ℕ} (hs : s ≤ b) (z c : Fin s → ℂ)
    (d : Fin s → ℕ) (hz : ∀ i, ‖z i‖ = 1) (hc : ∀ i, ‖c i‖ ≤ b) (n : ℕ) :
    |∑ i, (c i * z i ^ n).re / ((n : ℝ) + 1) ^ (d i + 1)| ≤
      (b : ℝ) ^ 2 / (n + 1) := by
  have h (i : Fin s) :
      |(c i * z i ^ n).re / ((n : ℝ) + 1) ^ (d i + 1)| ≤ (b : ℝ) / (n + 1) := by
    rw [abs_div, abs_of_pos (show 0 < ((n : ℝ) + 1) ^ (d i + 1) by positivity)]
    refine div_le_div₀ (by positivity) (real_power_bound b _ _ (hz i) (hc i) n)
      (by positivity) ?_
    simpa only [pow_one] using
      pow_le_pow_right₀ (show 1 ≤ (n : ℝ) + 1 by simp) (show 1 ≤ d i + 1 by omega)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ ((b : ℝ) / (n + 1)) (fun i _ => h i)).trans ?_
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc, pow_two]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity)) (by positivity)

private lemma small_tail (b g n : ℕ) (h : b * b * (g + 1) ≤ n) :
    (b : ℝ) ^ 2 / (n + 1) < 1 / ((g : ℝ) + 1) := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, pow_two]
  have hn : (b : ℝ) * b * (g + 1) ≤ n := by exact_mod_cast h
  linarith

private lemma stable_sign {x y : ℝ} (h : |x - y| < |y|) :
    (x < 0 ↔ y < 0) ∧ y ≠ 0 := by
  have hy := lt_of_le_of_lt (abs_nonneg _) h
  have hne := abs_pos.mp hy
  refine ⟨?_,hne⟩
  rcases lt_or_gt_of_ne hne with ha|ha
  · rw [abs_of_neg ha] at h
    exact iff_of_true (by linarith [(abs_lt.mp h).2]) ha
  · rw [abs_of_pos ha] at h
    exact iff_of_false (by linarith [(abs_lt.mp h).1]) (not_lt_of_ge ha.le)

private lemma tail_inf_le (f : ℕ → ℝ) {b n : ℕ} {L : ℝ}
    (hl : ∀ t ≥ b, L ≤ f t) (hn : b ≤ n) :
    (⨅ i : ℕ, f (b + i)) ≤ f n := by
  have hb : BddBelow (Set.range fun i : ℕ => f (b + i)) := by
    refine ⟨L, ?_⟩
    rintro _ ⟨i,rfl⟩
    exact hl _ (Nat.le_add_right _ _)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact ciInf_le hb i

-- A relative gap of twice the approximation error preserves strict negativity.
private lemma contact_hit (A E : ℕ → ℝ) (b k T : ℕ)
    (hA : ∀ n ≥ b, 0 < A n)
    (hE : ∀ n, |E n| ≤ (b : ℝ) ^ 2 / (n + 1)) :
    let S := fun n : ℕ => (A n + E n) / (A n + |E n|)
    (∀ n ≥ b, A n < (b : ℝ) ^ 2 / (n + 1) → E n < 0 →
      ∃ m, b ≤ m ∧ m ≤ b + T ∧ S m ≤ S n + 1 / ((k : ℝ) + 1)) →
    (let ν := ⨅ i : ℕ, S (b + i)
     ν < 0 → ν ≤ -(2 / ((k : ℝ) + 1))) →
    (∃ n ≥ b, A n + E n < 0) →
    ∃ m, b ≤ m ∧ m ≤ b + T ∧ A m + E m < 0 := by
  intro S happrox hgap hneg
  have den (n : ℕ) (hn : b ≤ n) : 0 < A n + |E n| :=
    add_pos_of_pos_of_nonneg (hA n hn) (abs_nonneg _)
  have sgn (n : ℕ) (hn : b ≤ n) : S n < 0 ↔ A n + E n < 0 := by
    dsimp only [S]
    rw [div_lt_iff₀ (den n hn), zero_mul]
  have lower (n : ℕ) (hn : b ≤ n) : -1 ≤ S n := by
    dsimp only [S]
    rw [le_div_iff₀ (den n hn)]
    linarith [hA n hn, neg_le_abs (E n)]
  obtain ⟨n,hn,h⟩ := hneg
  have bound := hgap ((tail_inf_le S lower hn).trans_lt ((sgn n hn).mpr h))
  have hv : (⨅ i : ℕ, S (b + i)) < -(1 / ((k : ℝ) + 1)) := by
    refine lt_of_le_of_lt bound ?_
    apply neg_lt_neg
    exact div_lt_div_of_pos_right (by norm_num) (by positivity)
  obtain ⟨i,hi⟩ := exists_lt_of_ciInf_lt hv
  have hb := Nat.le_add_right b i
  have hs := (sgn (b+i) hb).mp (hi.trans (neg_neg_of_pos (by positivity)))
  have he : E (b+i) < 0 := by linarith [hA _ hb]
  have ha : A (b+i) < (b : ℝ)^2 / ((b+i : ℕ) + 1 : ℝ) := by
    linarith [neg_le_abs (E (b+i)), hE (b+i)]
  obtain ⟨m,hm,ht,hsm⟩ := happrox (b+i) hb ha he
  exact ⟨m,hm,ht,(sgn m hm).mp (by linarith)⟩

-- Beyond b + b²(g+1), the polynomial correction is smaller than the margin.
private lemma bounded_hit (A E : ℕ → ℝ) (b g T : ℕ)
    (hA : ∀ n, |A n| ≤ (b : ℝ) ^ 2)
    (hE : ∀ n, |E n| ≤ (b : ℝ) ^ 2 / (n + 1))
    (hnz : ∀ n ≥ b, A n ≠ 0)
    (hclass :
      let μ := ⨅ i : ℕ, A (b + i)
      let ε := 1 / ((g : ℝ) + 1)
      ε ≤ μ ∨ μ = 0 ∨
        (∀ t ≥ b, ∃ n, t ≤ n ∧ n ≤ t + g ∧ A n ≤ -ε))
    (hcontact : (∀ n ≥ b, 0 < A n) → (⨅ i : ℕ, A (b + i)) = 0 →
      (∃ n ≥ b, A n + E n < 0) →
      ∃ m, b ≤ m ∧ m ≤ b + T ∧ A m + E m < 0)
    (hneg : ∃ n ≥ b, A n + E n < 0) :
    ∃ m, b ≤ m ∧ m ≤ b + b * b * (g + 1) + g + T ∧ A m + E m < 0 := by
  let t := b + b * b * (g + 1)
  have ht (n : ℕ) (hn : t ≤ n) : |E n| < 1 / ((g : ℝ) + 1) :=
    (hE n).trans_lt (small_tail b g n (by dsimp [t] at hn; omega))
  have hmin (n : ℕ) (hn : b ≤ n) : (⨅ i : ℕ, A (b + i)) ≤ A n :=
    tail_inf_le A (L := -((b : ℝ) ^ 2))
      (fun j _ => (neg_le_neg (hA j)).trans (neg_abs_le _)) hn
  rcases hclass with hp|hzero|hvisit
  · obtain ⟨n,hn,hn'⟩ := hneg
    by_cases h : t ≤ n
    · have hlow := hp.trans (hmin n hn)
      linarith [(abs_lt.mp (ht n h)).1]
    exact ⟨n,hn,by dsimp [t] at h; omega,hn'⟩
  · have hpos (n : ℕ) (hn : b ≤ n) : 0 < A n :=
      lt_of_le_of_ne (hzero.ge.trans (hmin n hn)) (hnz n hn).symm
    obtain ⟨m,hm,htm,hm'⟩ := hcontact hpos hzero hneg
    exact ⟨m,hm,by omega,hm'⟩
  · have hb : b ≤ t := Nat.le_add_right _ _
    obtain ⟨n,hn,hu,han⟩ := hvisit t hb
    exact ⟨n,hb.trans hn,hu.trans (Nat.le_add_right _ _),
      by linarith [(abs_lt.mp (ht n hn)).2]⟩

-- Lift a bounded local witness or retain the original index in the short prefix.
private lemma progressions (v : ℕ → ℤ) (P b U : ℕ) (hp : 0 < P)
    (hb : P ≤ b) (hu : b ≤ U)
    (classes : ∀ r < P, (∃ n ≥ b, v (r + P * n) < 0) →
      ∃ m, b ≤ m ∧ m ≤ U ∧ v (r + P * m) < 0)
    (hneg : ∃ i, v i < 0) : ∃ i < b * (U + 1), v i < 0 := by
  obtain ⟨i,hi⟩ := hneg
  let r := i % P
  have hr : r < P := Nat.mod_lt _ hp
  have h : v (r + P * (i / P)) < 0 := by rw [Nat.mod_add_div]; exact hi
  have small (m : ℕ) (hm : m ≤ U) : r + P * m < b * (U + 1) := by
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right (U + 1) hb)
    rw [Nat.mul_succ]
    have := Nat.mul_le_mul_left P hm
    omega
  by_cases hq : b ≤ i / P
  · obtain ⟨m,_,hm,hv⟩ := classes r hr ⟨_,hq,h⟩
    exact ⟨_,small m hm,hv⟩
  exact ⟨_,small _ (by omega : i / P ≤ U),h⟩

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_positivity_general.main := by
  rintro ⟨f,hf,expansion⟩ ⟨g,hg,leading⟩ ⟨h,hh,approx⟩ ⟨q,hq,gap⟩
  refine mixed_test _ (computable_bound f g q h hf hg hq hh) ?_
  intro x hx hn hp hinit bad
  have hu : 0 < x.2.length := by
    obtain ⟨a,ha,_⟩ := hn
    obtain ⟨i,hi,_⟩ := List.mem_iff_getElem.mp ha
    omega
  obtain ⟨P,hP,hb,hr⟩ := expansion x hx hn hp hinit (term x.1 x.2)
    (fun i => initial _ _ i.val i.isLt) (recurrence _ _ hu)
  let b := f x
  let U := b + b * b * (g b + 1) + g b + h b (q b)
  have hu' : b ≤ U := by dsimp [U]; omega
  refine progressions (term x.1 x.2) P b U hP hb hu' ?_ bad
  intro r hr' hrneg
  obtain ⟨n,hn',hvn⟩ := hrneg
  rcases hr r hr' with hzero|hexp
  · rw [hzero n hn'] at hvn
    exact False.elim (lt_irrefl _ hvn)
  obtain ⟨s,hs,z,a,c,d,hdata,htor,hnz,ρ,hρ,D,herr⟩ := hexp
  let A := fun j : ℕ => ∑ i, (a i * z i ^ j).re
  let E := fun j : ℕ => ∑ i, (c i * z i ^ j).re / ((j : ℝ) + 1) ^ (d i + 1)
  have sign (j : ℕ) (hj : b ≤ j) :
      (term x.1 x.2 (r + P * j) < 0 ↔ A j + E j < 0) ∧ A j + E j ≠ 0 := by
    have ht := stable_sign (herr j hj)
    rw [div_lt_iff₀ (by positivity), zero_mul, Int.cast_lt_zero] at ht
    exact ht
  have hz : ∀ i, ‖z i‖ = 1 := fun i => (hdata i).1
  have hA : ∀ j, |A j| ≤ (b : ℝ) ^ 2 :=
    lead_bound hs z a hz (fun i => (hdata i).2.2.2.2.1)
  have hE : ∀ j : ℕ, |E j| ≤ (b : ℝ) ^ 2 / (j + 1) :=
    correction_bound hs z c d hz (fun i => (hdata i).2.2.2.2.2.1)
  have hclass := leading b s hs z a (fun i =>
    ⟨hz i, (hdata i).2.1, (hdata i).2.2.1, (hdata i).2.2.2.2.1⟩)
  have contact (hpos : ∀ j ≥ b, 0 < A j) (hmin : (⨅ i : ℕ, A (b + i)) = 0) :=
    contact_hit A E b (q b) (h b (q b)) hpos hE
      (approx (q b) b s hs z a c d hdata htor hpos hmin (fun j hj => (sign j hj).2))
      (gap b s hs z a c d hdata htor hpos hmin (fun j hj => (sign j hj).2))
  obtain ⟨m,hm,hum,hneg⟩ := bounded_hit A E b (g b) (h b (q b))
    hA hE hnz hclass contact ⟨n,hn',(sign n hn').1.mp hvn⟩
  exact ⟨m,hm,hum,(sign m hm).1.mpr hneg⟩

end OMA.R_positivity_general_R1
