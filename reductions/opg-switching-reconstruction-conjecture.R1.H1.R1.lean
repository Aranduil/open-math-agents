import OMAReductions.R_opg_switching_reconstruction_conjecture_R1
import Mathlib

-- Credit: @Qwert-ly
namespace OMA.R_opg_switching_reconstruction_conjecture_R1_H1_R1

-- A radial test for the deck. The neighbor sum is large at the origin
-- and has absolute value at most n everywhere off the two poles.
private theorem radial {V : Type} [Fintype V] [DecidableEq V]
    (n m : ℤ) (hn : (Fintype.card V : ℤ) = n)
    (w : ℤ → ℤ) (sym : ∀ k, w (n-k) = w k)
    (bounds : ∀ k : ℤ, 0 ≤ k → k ≤ n →
      -n ≤ k * w (k-1) + (n-k) * w (k+1) ∧
      (0 < k → k < n → k * w (k-1) + (n-k) * w (k+1) ≤ n))
    (pole : w 1 = 2*m-1)
    (d : V → ZMod 2) (c : V → ZMod 2) :
    let S := ∑ v : V, w (∑ i, if d i + (if i = v then 1 else 0) + c v = 0
      then (0 : ℤ) else 1);
    -n ≤ S ∧ ((∃ i, d i ≠ 0) → (∃ i, d i = 0) → S ≤ n) ∧
      ((∀ i, d i = 0) → S = n * (2*m-1)) := by
  let bit (a : ZMod 2) : ℤ := if a = 0 then 0 else 1
  have flip : ∀ a : ZMod 2, bit (a+1) = 1 - bit a := by unfold bit; decide
  have unit (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
  have shift (x : V → ZMod 2) (a : ZMod 2) :
      w (∑ i, bit (x i + a)) = w (∑ i, bit (x i)) := by
    rcases unit a with rfl|rfl
    · simp
    · simp only [flip, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, hn, sym]
  let k := ∑ i, bit (d i)
  have bk (i : V) : 0 ≤ bit (d i) := by unfold bit; split <;> decide
  have ck (i : V) : 0 ≤ 1 - bit (d i) := by unfold bit; split <;> decide
  have comp : ∑ i, (1 - bit (d i)) = n - k := by
    simp [Finset.sum_sub_distrib, hn, k]
  have move (v : V) :
      w (∑ i, bit (d i + (if i = v then 1 else 0) + c v)) =
      bit (d v) * w (k-1) + (1 - bit (d v)) * w (k+1) := by
    rw [shift (fun i => d i + if i = v then 1 else 0)]
    have diff : (∑ i, bit (d i + if i = v then 1 else 0)) - k = 1 - 2 * bit (d v) := by
      unfold k
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single v]
      · simp only [if_true, flip]; ring
      · intro b _ hb; simp [hb]
      · simp
    rcases unit (d v) with h|h
    · rw [h, show bit 0 = 0 by unfold bit; decide] at diff ⊢
      rw [show (∑ i, bit (d i + if i = v then 1 else 0)) = k+1 by omega]
      simp
    · rw [h, show bit 1 = 1 by unfold bit; decide] at diff ⊢
      rw [show (∑ i, bit (d i + if i = v then 1 else 0)) = k-1 by omega]
      simp
  dsimp only
  change -n ≤ ∑ v, w (∑ i, bit (d i + (if i = v then 1 else 0) + c v)) ∧ _
  have formula : (∑ v, w (∑ i, bit (d i + (if i = v then 1 else 0) + c v))) =
      k * w (k-1) + (n-k) * w (k+1) := by
    simp only [move, Finset.sum_add_distrib, ← Finset.sum_mul, comp]
    all_goals rfl
  have lo : 0 ≤ k := Finset.sum_nonneg fun i _ => bk i
  have hi : 0 ≤ n-k := by rw [← comp]; exact Finset.sum_nonneg fun i _ => ck i
  have hb := bounds k lo (by omega)
  refine ⟨hb.1.trans formula.ge, ?_, ?_⟩
  · rintro ⟨i, hi'⟩ ⟨j, hj⟩
    have h₁ : bit (d i) ≤ k := Finset.single_le_sum (f := fun a => bit (d a))
      (fun a _ => bk a) (Finset.mem_univ i)
    have h₂ : 1 - bit (d j) ≤ n-k := comp ▸ Finset.single_le_sum
      (f := fun a => 1 - bit (d a)) (fun a _ => ck a) (Finset.mem_univ j)
    simp [bit, hi', hj] at h₁ h₂
    exact formula.le.trans (hb.2 (by omega) (by omega))
  · intro h
    have kz : k = 0 := by simp [k, h, bit]
    exact formula.trans (by rw [kz]; simp [pole])

private theorem weights (n m : ℤ) (size : n = 8 ∧ m = 4 ∨ n = 12 ∧ m = 16) :
    ∃ w : ℤ → ℤ, (∀ k, w (n-k) = w k) ∧
      (∀ k : ℤ, 0 ≤ k → k ≤ n →
        -n ≤ k * w (k-1) + (n-k) * w (k+1) ∧
        (0 < k → k < n → k * w (k-1) + (n-k) * w (k+1) ≤ n)) ∧
      w 1 = 2*m-1 := by
  rcases size with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨fun k => if k = 1 ∨ k = 7 then 7 else if k = 3 ∨ k = 5 then -1 else 0,
      ?_, ?_, by decide⟩
    · intro k; dsimp only; split_ifs <;> omega
    · intro k a b; interval_cases k <;> decide
  · refine ⟨fun k => if k = 1 ∨ k = 11 then 31 else if k = 3 ∨ k = 9 then -5
        else if k = 5 ∨ k = 7 then 1 else 0, ?_, ?_, by decide⟩
    · intro k; dsimp only; split_ifs <;> omega
    · intro k a b; interval_cases k <;> decide

-- Compare the row at o with its image under every two-graph automorphism.
-- The sum over P is invariant under postcomposition by each card match.
private theorem large {V : Type} [Fintype V] [DecidableEq V]
    (o : V) (P : Subgroup (Equiv.Perm V)) (B C : V → V → ZMod 2)
    (m : ℕ) (size : Fintype.card V = 8 ∧ m = 4 ∨ Fintype.card V = 12 ∧ m = 16)
    (diag : ∀ i, B i i = 0) (diag' : ∀ i, C i i = 0)
    (sep : ∀ p : P, ¬ ∀ i, B o i = C (p.val o) (p.val i))
    (σ : Equiv.Perm V)
    (deck : ∀ v, ∃ q : P, ∀ i j,
      B i j + (if i = v then 1 else 0) + (if j = v then 1 else 0) =
      C (q.val i) (q.val j) + (if q.val i = σ v then 1 else 0) +
        (if q.val j = σ v then 1 else 0)) : m ≤ Nat.card P := by
  classical
  let n : ℤ := Fintype.card V
  obtain ⟨w, sym, bounds, pole⟩ := weights n m (by unfold n; omega)
  let score (D : V → V → ZMod 2) (v : V) (p : P) :=
    w (∑ i, if B o i + (D (p.val o) (p.val i) + (if p.val o = v then 1 else 0) +
      (if p.val i = v then 1 else 0)) = 0 then (0 : ℤ) else 1)
  have total : (∑ p : P, ∑ v, score B v p) = ∑ p : P, ∑ v, score C v p := by
    rw [Finset.sum_comm, Finset.sum_comm (f := fun p v => score C v p),
      ← Equiv.sum_comp σ (fun v => ∑ p, score C v p)]
    apply Finset.sum_congr rfl
    intro v _
    obtain ⟨q,hq⟩ := deck v
    rw [← Equiv.sum_comp (Equiv.mulLeft q) (score C (σ v))]
    apply Finset.sum_congr rfl
    intro p _
    unfold score
    simp only [hq]
    all_goals rfl
  have row (D : V → V → ZMod 2) (p : P) :
      -n ≤ ∑ v, score D v p ∧
      ((∃ i, B o i + D (p.val o) (p.val i) ≠ 0) →
       (∃ i, B o i + D (p.val o) (p.val i) = 0) → (∑ v, score D v p) ≤ n) ∧
      ((∀ i, B o i + D (p.val o) (p.val i) = 0) →
       (∑ v, score D v p) = n * (2*(m : ℤ)-1)) := by
    have h := radial (V := V) n (m : ℤ) rfl w sym bounds pole
      (fun i => B o i + D (p.val o) (p.val i)) (fun v => if o = v then 1 else 0)
    have e : (∑ v, score D v p) =
        ∑ v : V, w (∑ i, if B o i + D (p.val o) (p.val i) +
          (if i = v then 1 else 0) + (if o = v then 1 else 0) = 0 then (0 : ℤ) else 1) := by
      rw [← Equiv.sum_comp p.val (fun v => score D v p)]
      apply Finset.sum_congr rfl
      intro v _
      simp only [score, p.val.injective.eq_iff, add_left_comm, add_comm]
    rw [e]
    exact h
  have parity : ∀ a b : ZMod 2, a+b = 0 ↔ a = b := by decide
  have upper (p : P) : (∑ v, score C v p) ≤ n := by
    apply (row C p).2.1
    · obtain ⟨i,h⟩ := not_forall.mp (sep p)
      exact ⟨i,fun e => h ((parity _ _).mp e)⟩
    · exact ⟨o, by rw [parity, diag, diag']⟩
  have lower (p : P) : (if p = 1 then 2*n*m else 0) - n ≤ ∑ v, score B v p := by
    split
    · rename_i hp; subst p
      rw [(row B 1).2.2 (fun i => (parity _ _).mpr rfl)]
      exact le_of_eq (by ring)
    · simpa only [zero_sub] using (row B p).1
  have h := (Finset.sum_le_sum (s := Finset.univ) (fun p _ => lower p)).trans
    (total.le.trans (Finset.sum_le_sum fun p _ => upper p))
  simp [Finset.sum_sub_distrib] at h
  rw [Nat.card_eq_fintype_card]
  have pos : 0 < n := by unfold n; omega
  have r : n * (m : ℤ) ≤ n * (Fintype.card P : ℤ) := by linarith
  exact_mod_cast le_of_mul_le_mul_left r pos

private theorem few {V : Type} [Fintype V] [DecidableEq V] (hn : 5 ≤ Fintype.card V)
    (P : Subgroup (Equiv.Perm V)) (B C : V → V → ZMod 2)
    (sep : ∀ p : P, ¬ ∀ i j, B i j = C (p.val i) (p.val j))
    (σ : Equiv.Perm V)
    (deck : ∀ v, ∃ q : P, ∀ i j,
      B i j + (if i = v then 1 else 0) + (if j = v then 1 else 0) =
      C (q.val i) (q.val j) + (if q.val i = σ v then 1 else 0) +
        (if q.val j = σ v then 1 else 0)) :
    ∀ F : Finset V, (∀ i ∈ F, ∀ p : P, p.val i = i) → F.card ≤ 2 := by
  intro F hf
  by_contra! h
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp h
  have agree (i j : V) (hi : i ∈ F) (hj : j ∈ F) : B i j = C i j := by
    obtain ⟨v,_,hv⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({i,j,σ.symm i,σ.symm j} : Finset V).card < Finset.univ.card from
        Finset.card_le_four.trans_lt (by rw [Finset.card_univ]; exact hn))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Equiv.eq_symm_apply] at hv
    obtain ⟨p,hp⟩ := deck v
    simpa [hf i hi p, hf j hj p, Ne.symm hv.1, Ne.symm hv.2.1,
      Ne.symm hv.2.2.1, Ne.symm hv.2.2.2] using hp i j
  obtain ⟨p,hp⟩ := deck a
  have fixA : σ a = a := by
    by_contra hne
    have test (i : V) (hi : i ∈ F) (hne' : a ≠ i) : i = σ a := by
      by_contra bad
      have e := hp a i
      simp [hf a ha p, hf i hi p, agree a i ha hi, Ne.symm hne, Ne.symm hne', bad] at e
    exact hbc ((test b hb hab).trans (test c hc hac).symm)
  apply sep p
  intro i j
  have e := hp i j
  rw [fixA] at e
  simpa only [show ∀ t, p.val t = a ↔ t = a from fun t =>
    (congrArg (p.val t = ·) (hf a ha p).symm).to_iff.trans p.val.injective.eq_iff,
    add_left_inj] using e

private theorem triangle (a b c x y z : ZMod 2) :
    a + x + y + (b + x + z) + (c + y + z) = a + b + c := by
  have twice : ∀ t : ZMod 2, t+t = 0 := by decide
  calc
    _ = a+b+c + (x+x) + (y+y) + (z+z) := by abel
    _ = _ := by simp [twice]

private theorem collision {V : Type} [Fintype V] [DecidableEq V]
    (o a b : V) (m : ℕ)
    (size : Fintype.card V = 8 ∧ m = 4 ∨ Fintype.card V = 12 ∧ m = 16)
    (child : ∀ A : V → V → ZMod 2,
    (∀ i j, A i j = A j i) → (∀ i, A i i = 0) →
    (∀ i, A o i = 0) → A a b = 0 →
    let T := fun i j k => A i j + A i k + A j k
    ∀ P : Subgroup (Equiv.Perm V),
    (∀ p, p ∈ P ↔ ∀ i j k, T (p i) (p j) (p k) = T i j k) →
    m ≤ Nat.card P →
    (∀ F : Finset V, (∀ i ∈ F, ∀ p : P, p.val i = i) → F.card ≤ 2) →
    let B := fun (x : V → ZMod 2) i j => A i j + x i + x j
    let flip := fun (x : V → ZMod 2) v i => x i + if i = v then 1 else 0
    let orbit := fun x y => ∃ p : P, ∀ i j, B x i j = B y (p.val i) (p.val j)
    ∀ x y, (∃ σ : Equiv.Perm V, ∀ v, orbit (flip x v) (flip y (σ v))) → orbit x y)
    (A : V → V → ZMod 2) (sym : ∀ i j, A i j = A j i) (diag : ∀ i, A i i = 0)
    (root : ∀ i, A o i = 0) (zero : A a b = 0)
    (x y : V → ZMod 2) (σ : Equiv.Perm V)
    (deck : ∀ v, ∃ q : Equiv.Perm V, ∀ i j,
      A i j + x i + x j + (if i = v then 1 else 0) + (if j = v then 1 else 0) =
      A (q i) (q j) + y (q i) + y (q j) + (if q i = σ v then 1 else 0) +
        (if q j = σ v then 1 else 0)) :
    ∃ p : Equiv.Perm V, ∀ i j, A i j + x i + x j = A (p i) (p j) + y (p i) + y (p j) := by
  let T := fun i j k => A i j + A i k + A j k
  let P : Subgroup (Equiv.Perm V) := {
    carrier := {p | ∀ i j k, T (p i) (p j) (p k) = T i j k}
    one_mem' := fun _ _ _ => rfl
    mul_mem' := fun {p q} hp hq i j k => (hp (q i) (q j) (q k)).trans (hq i j k)
    inv_mem' := by
      intro p hp i j k
      simpa using (hp (p⁻¹ i) (p⁻¹ j) (p⁻¹ k)).symm }
  let B := fun (z : V → ZMod 2) i j => A i j + z i + z j
  let flip := fun (z : V → ZMod 2) (v i : V) => z i + if i = v then 1 else 0
  have tri (z : V → ZMod 2) (i j k : V) :
      B z i j + B z i k + B z j k = T i j k := triangle ..
  have cards (v : V) : ∃ q : P, ∀ i j,
      B (flip x v) i j = B (flip y (σ v)) (q.val i) (q.val j) := by
    obtain ⟨q,h⟩ := deck v
    have e (i j : V) : B (flip x v) i j = B (flip y (σ v)) (q i) (q j) := by
      simpa only [B, flip, add_comm, add_left_comm, add_assoc] using h i j
    refine ⟨⟨q, ?_⟩, e⟩
    intro i j k
    rw [← tri (flip x v) i j k, e, e, e, tri]
  have matched (v : V) : ∃ q : P, ∀ i j,
      B x i j + (if i = v then 1 else 0) + (if j = v then 1 else 0) =
      B y (q.val i) (q.val j) + (if q.val i = σ v then 1 else 0) +
        (if q.val j = σ v then 1 else 0) := by
    obtain ⟨q,h⟩ := cards v
    refine ⟨q, ?_⟩
    intro i j
    simpa only [B, flip, add_comm, add_left_comm, add_assoc] using h i j
  by_contra bad
  have sep (p : P) : ¬ ∀ i j, B x i j = B y (p.val i) (p.val j) :=
    fun e => bad ⟨p.val,e⟩
  have row (p : P) : ¬ ∀ i, B x o i = B y (p.val o) (p.val i) := by
    intro e
    apply sep p
    intro i j
    have t : T (p.val o) (p.val i) (p.val j) = T o i j := p.property o i j
    rw [← tri y, ← tri x o i j, e, e] at t
    exact (add_left_cancel t).symm
  have self (z : V → ZMod 2) (i : V) : B z i i = 0 := by
    rw [show B z i i = A i i + z i + z i from rfl, diag, zero_add]
    exact (show ∀ t : ZMod 2, t+t = 0 by decide) _
  have h₁ := large o P (B x) (B y) m size (self x) (self y) row σ matched
  have h₂ := few (V := V) (by omega) P (B x) (B y) sep σ matched
  obtain ⟨p,hp⟩ := child A sym diag root zero P (fun _ => Iff.rfl) h₁ h₂ x y ⟨σ,cards⟩
  exact sep p hp

private theorem normalize {V : Type} [Fintype V] [DecidableEq V]
    (o a b : V) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b) (m : ℕ)
    (size : Fintype.card V = 8 ∧ m = 4 ∨ Fintype.card V = 12 ∧ m = 16)
    (child : ∀ A : V → V → ZMod 2,
    (∀ i j, A i j = A j i) → (∀ i, A i i = 0) →
    (∀ i, A o i = 0) → A a b = 0 →
    let T := fun i j k => A i j + A i k + A j k
    ∀ P : Subgroup (Equiv.Perm V),
    (∀ p, p ∈ P ↔ ∀ i j k, T (p i) (p j) (p k) = T i j k) →
    m ≤ Nat.card P →
    (∀ F : Finset V, (∀ i ∈ F, ∀ p : P, p.val i = i) → F.card ≤ 2) →
    let B := fun (x : V → ZMod 2) i j => A i j + x i + x j
    let flip := fun (x : V → ZMod 2) v i => x i + if i = v then 1 else 0
    let orbit := fun x y => ∃ p : P, ∀ i j, B x i j = B y (p.val i) (p.val j)
    ∀ x y, (∃ σ : Equiv.Perm V, ∀ v, orbit (flip x v) (flip y (σ v))) → orbit x y)
    (G H : V → V → ZMod 2) (gs : ∀ i j, G i j = G j i)
    (gd : ∀ i, G i i = 0)
    (σ : Equiv.Perm V) (q : V → Equiv.Perm V) (qo : ∀ i, q o i = i)
    (deck : ∀ v i j,
      G i j + (if i = v then 1 else 0) + (if j = v then 1 else 0) =
      H (q v i) (q v j) + (if q v i = σ v then 1 else 0) + (if q v j = σ v then 1 else 0)) :
    ∃ p : Equiv.Perm V, ∀ i j, G i j = H (p i) (p j) := by
  let c := G o a + G o b + G a b
  let B (i j : V) := G i j + if i = j then 0 else c
  let C (i j : V) := H i j + if i = j then 0 else c
  have bd (i : V) : B i i = 0 := by simp [B, gd]
  have bs (i j : V) : B i j = B j i := by
    by_cases h : i = j
    · subst j; rfl
    · simp [B,h,Ne.symm h,gs i j]
  have cards (v i j : V) :
      B i j + (if i = v then 1 else 0) + (if j = v then 1 else 0) =
      C (q v i) (q v j) + (if q v i = σ v then 1 else 0) + (if q v j = σ v then 1 else 0) := by
    simpa only [B, C, (q v).injective.eq_iff, add_assoc, add_comm, add_left_comm] using
      congrArg (· + if i = j then 0 else c) (deck v i j)
  have same (i j : V) : B o i + B o j + B i j = C o i + C o j + C i j := by
    have e := congrArg₂ (· + ·) (congrArg₂ (· + ·) (cards o o i) (cards o o j)) (cards o i j)
    simp only [qo, triangle] at e
    exact e
  let A (i j : V) := B o i + B o j + B i j
  have twice : ∀ t : ZMod 2, t+t = 0 := by decide
  have sym (i j : V) : A i j = A j i := by unfold A; rw [bs i j, add_comm (B o i)]
  have diag (i : V) : A i i = 0 := by simp [A, bd, twice]
  have root (i : V) : A o i = 0 := by simp [A, bd, twice]
  have zero : A a b = 0 := by
    simp only [A, B, if_neg hoa, if_neg hob, if_neg hab]
    calc
      _ = c+c+(c+c) := by unfold c; abel
      _ = 0 := by simp [twice]
  have cancel : ∀ r s t : ZMod 2, r+s+t+r+s = t := by decide
  have x (i j : V) : A i j + B o i + B o j = B i j := cancel ..
  have y (i j : V) : A i j + C o i + C o j = C i j := by
    unfold A
    rw [same, cancel]
  obtain ⟨p,hp⟩ := collision o a b m size child A sym diag root zero (B o) (C o) σ
    (fun v => ⟨q v, fun i j => by rw [x, y]; exact cards v i j⟩)
  refine ⟨p, fun i j => ?_⟩
  have e := hp i j
  rw [x,y] at e
  simpa only [B,C,p.injective.eq_iff,add_left_inj] using e

open scoped Classical in
private theorem switched {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v i j : V) :
    (if (OMA.S_opg_switching_reconstruction_conjecture.switch G v).Adj i j
      then (1 : ZMod 2) else 0) =
    (if G.Adj i j then 1 else 0) + (if i = v then 1 else 0) + (if j = v then 1 else 0) := by
  have e : (OMA.S_opg_switching_reconstruction_conjecture.switch G v).Adj i j ↔
      i ≠ j ∧ (if i = v ∨ j = v then ¬ G.Adj i j else G.Adj i j) := by
    have h := G.adj_comm i j
    change (_ ∧ (_ ∨ _)) ↔ _
    by_cases hi : i = v <;> by_cases hj : j = v <;> simp_all
  have twice : (1 : ZMod 2) + 1 = 0 := by decide
  rw [e]
  by_cases h : i = j
  · subst j; by_cases hi : i = v <;> simp [hi, twice]
  · by_cases hi : i = v <;> by_cases hj : j = v <;> by_cases ha : G.Adj i j <;>
      simp_all

private theorem transfer {W V : Type} [Fintype V] [DecidableEq V] [DecidableEq W]
    (o a b : V) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b) (m : ℕ)
    (size : Fintype.card V = 8 ∧ m = 4 ∨ Fintype.card V = 12 ∧ m = 16)
    (child : ∀ A : V → V → ZMod 2,
    (∀ i j, A i j = A j i) → (∀ i, A i i = 0) →
    (∀ i, A o i = 0) → A a b = 0 →
    let T := fun i j k => A i j + A i k + A j k
    ∀ P : Subgroup (Equiv.Perm V),
    (∀ p, p ∈ P ↔ ∀ i j k, T (p i) (p j) (p k) = T i j k) →
    m ≤ Nat.card P →
    (∀ F : Finset V, (∀ i ∈ F, ∀ p : P, p.val i = i) → F.card ≤ 2) →
    let B := fun (x : V → ZMod 2) i j => A i j + x i + x j
    let flip := fun (x : V → ZMod 2) v i => x i + if i = v then 1 else 0
    let orbit := fun x y => ∃ p : P, ∀ i j, B x i j = B y (p.val i) (p.val j)
    ∀ x y, (∃ σ : Equiv.Perm V, ∀ v, orbit (flip x v) (flip y (σ v))) → orbit x y)
    (e : V ≃ W) (G H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (s : Equiv.Perm W)
    (h : ∀ v, Nonempty (OMA.S_opg_switching_reconstruction_conjecture.switch G v ≃g
      OMA.S_opg_switching_reconstruction_conjecture.switch H (s v))) :
    Nonempty (G ≃g H) := by
  classical
  let f := fun v => (h v).some
  let d := e.trans (f (e o)).toEquiv
  let B (i j : V) : ZMod 2 := if G.Adj (e i) (e j) then 1 else 0
  let C (i j : V) : ZMod 2 := if H.Adj (d i) (d j) then 1 else 0
  let σ := (e.trans s).trans d.symm
  let q := fun v => (e.trans (f (e v)).toEquiv).trans d.symm
  have qo (i : V) : q o i = i := d.symm_apply_apply i
  have cards (v i j : V) :
      B i j + (if i = v then 1 else 0) + (if j = v then 1 else 0) =
      C (q v i) (q v j) + (if q v i = σ v then 1 else 0) + (if q v j = σ v then 1 else 0) := by
    have g := switched G (e v) (e i) (e j)
    have k := switched H (s (e v)) (f (e v) (e i)) (f (e v) (e j))
    rw [(f (e v)).map_adj_iff] at k
    simpa only [B, C, q, σ, Equiv.trans_apply, Equiv.apply_symm_apply,
      d.symm.injective.eq_iff, e.injective.eq_iff] using! g.symm.trans k
  obtain ⟨p,hp⟩ := normalize o a b hoa hob hab m size child B C
    (fun i j => by simp only [B, G.adj_comm (e i) (e j)]) (fun i => by simp [B])
    σ q qo cards
  refine ⟨{ toEquiv := (e.symm.trans p).trans d, map_rel_iff' := ?_ }⟩
  intro i j
  change H.Adj (d (p (e.symm i))) (d (p (e.symm j))) ↔ G.Adj i j
  have eq := hp (e.symm i) (e.symm j)
  simp only [B, C, Equiv.apply_symm_apply] at eq
  by_cases h₁ : G.Adj i j <;> by_cases h₂ : H.Adj (d (p (e.symm i))) (d (p (e.symm j))) <;>
    simp [h₁,h₂] at eq ⊢

section
open Equiv Equiv.Perm

variable {V : Type} [Fintype V] [DecidableEq V] {P : Subgroup (Perm V)}

private theorem rotate {r : Perm V} (small : r.support.card ≤ 4)
    (full : (r ^ 2).support = r.support) {a : V} (ha : a ∈ r.support) :
    ∃ b c, r a = b ∧ r b = c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ((r c = a ∧ r.support = {a,b,c}) ∨
      ∃ d, a ≠ d ∧ b ≠ d ∧ c ≠ d ∧ r c = d ∧ r d = a ∧ r.support = {a,b,c,d}) := by
  let b := r a
  let c := r b
  have hb : b ∈ r.support := apply_mem_support.mpr ha
  have hc : c ∈ r.support := apply_mem_support.mpr hb
  have ab : a ≠ b := (mem_support.mp ha).symm
  have ac : a ≠ c := (mem_support.mp (show a ∈ (r^2).support by rwa [full])).symm
  have bc : b ≠ c := (mem_support.mp hb).symm
  refine ⟨b,c,rfl,rfl,ab,ac,bc,?_⟩
  by_cases h : r c = a
  · left
    refine ⟨h,Finset.Subset.antisymm ?_ (by simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,ha,hb,hc])⟩
    intro x hx
    by_contra outside
    have hy : r x ∈ r.support := apply_mem_support.mpr hx
    have xy := (mem_support.mp hx).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at outside
    have ya : r x ≠ a := fun e => outside.2.2 (r.injective (e.trans h.symm))
    have yb : r x ≠ b := fun e => outside.1 (r.injective e)
    have yc : r x ≠ c := fun e => outside.2.1 (r.injective e)
    have sub : ({x,r x,a,b,c} : Finset V) ⊆ r.support := by simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,hx,hy,ha,hb,hc]
    have card := (Finset.card_le_card sub).trans small
    simp [xy,outside.1,outside.2.1,outside.2.2,ya,yb,yc,ab,ac,bc] at card
  · let d := r c
    have hd : d ∈ r.support := apply_mem_support.mpr hc
    have ad : a ≠ d := Ne.symm h
    have bd : b ≠ d := r.injective.ne ac
    have cd : c ≠ d := r.injective.ne bc
    have eq : r.support = {a,b,c,d} := Finset.eq_of_subset_of_card_le
      (show ({a,b,c,d} : Finset V) ⊆ r.support by simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,ha,hb,hc,hd])
      (by simpa [ab,ac,ad,bc,bd,cd] using small) |>.symm
    right
    refine ⟨d,ad,bd,cd,rfl,?_,eq⟩
    have hh : r d ∈ r.support := apply_mem_support.mpr hd
    rw [eq] at hh
    simpa [show r d ≠ b from r.injective.ne ad.symm,
      show r d ≠ c from r.injective.ne bd.symm, show r d ≠ d from r.injective.ne cd.symm] using hh

private theorem twins (A : V → V → ZMod 2) (sym : ∀ i j, A i j = A j i)
    (aut : ∀ p, p ∈ P ↔ ∀ i j k, A (p i) (p j) + A (p i) (p k) + A (p j) (p k) =
      A i j + A i k + A j k)
    (hn : 5 ≤ Fintype.card V) {r : Perm V} (hr : r ∈ P)
    (small : r.support.card ≤ 4) (full : (r ^ 2).support = r.support)
    {a : V} (ha : a ∈ r.support) : swap a (r (r a)) ∈ P := by
  obtain ⟨o,_,ho⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show r.support.card < Finset.univ.card by rw [Finset.card_univ]; omega)
  have fix : r o = o := notMem_support.mp ho
  let D (i j : V) := A i j + A o i + A o j
  have ds (i j : V) : D i j = D j i := by unfold D; rw [sym i j]; abel
  have inv (i j : V) : D (r i) (r j) = D i j := by
    have e := (aut r).mp hr o i j
    rw [fix] at e
    simpa only [D, add_assoc,add_comm,add_left_comm] using e
  obtain ⟨b,c,ab,bc,_,ane,_,cases⟩ := rotate small full ha
  rw [ab,bc]
  have same (i : V) (ia : i ≠ a) (ic : i ≠ c) : D a i = D c i := by
    by_cases hi : i ∈ r.support
    · have mid : D a b = D c b := by rw [← inv a b, ab, bc, ds b c]
      rcases cases with ⟨_,s⟩|⟨d,_,_,_,cd,da,s⟩
      · have : i = b := by simpa [s,ia,ic] using hi
        exact this.symm ▸ mid
      · have : i = b ∨ i = d := by simpa [s,ia,ic] using hi
        rcases this with rfl|rfl
        · exact mid
        · rw [← inv a i, ab, da, ds b a, mid, ds c b, ← inv b c, bc, cd]
    · have e := notMem_support.mp hi
      rw [← inv a i, ab, e, ← inv b i, bc, e]
  have eq (i j : V) : D (swap a c i) (swap a c j) = D i j := by
    have ac := inv a a
    have ac' := inv b b
    rw [ab] at ac
    rw [bc] at ac'
    have loop : D c c = D a a := ac'.trans ac
    simp only [swap_apply_def]
    grind
  apply (aut _).mpr
  intro i j k
  have tri (x y z : V) : D x y + D x z + D y z = A x y + A x z + A y z := triangle ..
  rw [← tri, ← tri i j k, eq, eq, eq]

omit [Fintype V] in
private theorem transportSwap {p : Perm V} (hp : p ∈ P) {a b : V}
    (h : swap a b ∈ P) : swap (p a) (p b) ∈ P := by
  have e := P.mul_mem (P.mul_mem hp h) (P.inv_mem hp)
  rwa [mul_swap_eq_swap_mul, mul_inv_cancel_right] at e

omit [Fintype V] in
private theorem fixBlock (S : Finset V) (a : V)
    (stable : ∀ p ∈ P, ∀ i ∈ S, p i ∈ S)
    (adjust : ∀ p ∈ P, p a = a → ∀ i ∈ S, swap i (p i) ∈ P)
    {x : V} (outside : x ∉ S) (p : Perm V) (hp : p ∈ P) (pa : p a = a)
    (moved : p x ≠ x) : ∃ q ∈ P, q x ≠ x ∧ ∀ i ∈ S, q i = i := by
  suffices ∀ F : Finset V, F ⊆ S → ∃ q ∈ P, q a = a ∧ q x ≠ x ∧ ∀ i ∈ F, q i = i by
    obtain ⟨q,hq,_,hx,h⟩ := this S (Finset.Subset.refl _)
    exact ⟨q,hq,hx,h⟩
  intro F
  induction F using Finset.induction_on with
  | empty => exact fun _ => ⟨p,hp,pa,moved,by simp⟩
  | @insert i F hi ih =>
    intro sub
    obtain ⟨ii,ff⟩ := Finset.insert_subset_iff.mp sub
    obtain ⟨q,hq,qa,hx,h⟩ := ih ff
    by_cases ia : i = a
    · subst i
      exact ⟨q,hq,qa,hx,by simp [qa]; exact h⟩
    have ix : i ≠ x := fun e => outside (e ▸ ii)
    have keep (j : V) (ji : j ≠ i) (hj : q j = j) : (swap i (q i) * q) j = j := by
      have jq : j ≠ q i := by rw [← hj]; exact q.injective.ne ji
      simp [hj, swap_apply_def, ji, jq]
    refine ⟨swap i (q i) * q, P.mul_mem (adjust q hq qa i ii) hq, keep a (Ne.symm ia) qa, ?_, ?_⟩
    · have neq := q.injective.ne ix.symm
      simp only [mul_apply, swap_apply_def, if_neg neq]
      have qi : q i ≠ x := fun e => outside (e ▸ stable q hq i ii)
      split <;> assumption
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · simp
      exact keep j (fun e => hi (e ▸ hj)) (h j hj)

private theorem excludeFour (no : ∀ p ∈ P, (p ^ 2).support.card ≤ 4 ∧
      ((p ^ 2).support.card = 4 → p.support.card ≤ 4))
    (few : ∀ F : Finset V, (∀ i ∈ F, ∀ p : P, p.val i = i) → F.card ≤ 2)
    (hn : 7 ≤ Fintype.card V) {r : Perm V} (hr : r ∈ P)
    (card : r.support.card = 4) (full : (r ^ 2).support = r.support)
    {a : V} (ha : a ∈ r.support)
    (stable : ∀ p ∈ P, ∀ i ∈ r.support, p i ∈ r.support)
    (adjust : ∀ p ∈ P, p a = a → ∀ i ∈ r.support, swap i (p i) ∈ P) : False := by
  have moves : ∃ x ∉ r.support, ∃ p ∈ P, p x ≠ x := by
    by_contra! fixed
    have bound := few (r.supportᶜ) (fun i hi p => fixed i (Finset.mem_compl.mp hi) p.val p.property)
    rw [Finset.card_compl,card] at bound
    omega
  obtain ⟨x,hx,p,hp,px⟩ := moves
  obtain ⟨b,c,_,bc,_,_,_,cases⟩ := rotate card.le full ha
  have ret : ∃ k : ℕ, (r ^ k) (p a) = a := by
    have h := stable p hp a ha
    rcases cases with ⟨_,s⟩|⟨d,_,_,_,cd,da,s⟩
    · rw [s] at card
      have : ({a,b,c} : Finset V).card ≤ 3 := Finset.card_le_three
      omega
    · simp only [s,Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with h|h|h|h
      · exact ⟨0,by simpa using h⟩
      · exact ⟨3,by simp [pow_succ,h,bc,cd,da]⟩
      · exact ⟨2,by simp [pow_succ,h,cd,da]⟩
      · exact ⟨1,by simp [h,da]⟩
  obtain ⟨k,hk⟩ := ret
  have mx : (r ^ k * p) x ≠ x := by
    have fx : (r ^ k) x = x := notMem_support.mp (fun h => hx (support_pow_le r k h))
    exact fun e => px ((r ^ k).injective (e.trans fx.symm))
  obtain ⟨q,hq,qx,fix⟩ := fixBlock _ a stable adjust hx _ (P.mul_mem (P.pow_mem hr k) hp) hk mx
  have dis : Equiv.Perm.Disjoint r q := disjoint_iff_eq_or_eq.mpr fun i =>
    or_iff_not_imp_left.mpr (fun e => fix i (mem_support.mpr e))
  obtain ⟨le,eq⟩ := no _ (P.mul_mem hr hq)
  rw [dis.commute.mul_pow, (dis.pow_disjoint_pow 2 2).card_support_mul,full,card] at le eq
  have bd := eq (by omega)
  rw [dis.card_support_mul,card] at bd
  have pos : 0 < q.support.card := Finset.card_pos.mpr ⟨x, mem_support.mpr qx⟩
  omega

private theorem blockCase (no : ∀ p ∈ P, (p ^ 2).support.card ≤ 4 ∧
      ((p ^ 2).support.card = 4 → p.support.card ≤ 4))
    (few : ∀ F : Finset V, (∀ i ∈ F, ∀ p : P, p.val i = i) → F.card ≤ 2)
    (hn : 7 ≤ Fintype.card V) {a b c : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (u : swap a b ∈ P) (v : swap a c ∈ P) :
    ∃ S : Finset V, S.card = 3 ∧
      (∀ i ∈ S, ∀ j ∈ S, swap i j ∈ P) ∧
      (∀ p ∈ P, ∀ i ∈ S, p i ∈ S) ∧
      (∀ p ∈ P, (∀ i ∈ S, p i = i) → p ^ 2 = 1) := by
  classical
  let S := Finset.univ.filter (fun i => swap a i ∈ P)
  have mem (i : V) : i ∈ S ↔ swap a i ∈ P := by simp [S]
  have ha : a ∈ S := (mem a).mpr (by rw [swap_self]; exact P.one_mem)
  have hb := (mem b).mpr u
  have hc := (mem c).mpr v
  have all (i : V) (hi : i ∈ S) (j : V) (hj : j ∈ S) : swap i j ∈ P :=
    SubmonoidClass.swap_mem_trans P (by rw [swap_comm]; exact (mem i).mp hi) ((mem j).mp hj)
  let r := swap a b * swap b c
  have hr : r ∈ P := P.mul_mem u (all b hb c hc)
  have supp : r.support = {a,b,c} := support_swap_mul_swap (by simp [ab,ac,bc])
  have card : (r ^ 2).support.card = 3 := by
    have e : (r ^ 2).support = r.support := by
      apply Finset.Subset.antisymm (support_pow_le r 2)
      rw [supp]
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,mem_support,sq,r,
        mul_apply,swap_apply_def]
      grind
    rw [e,supp]
    simp [ab,ac,bc]
  have stable (p : Perm V) (hp : p ∈ P) (i : V) (hi : i ∈ S) : p i ∈ S := by
    by_contra bad
    let q := p * r * p⁻¹
    have hq : q ∈ P := P.mul_mem (P.mul_mem hp hr) (P.inv_mem hp)
    have dis : Equiv.Perm.Disjoint r q := by
      rw [disjoint_iff_disjoint_support, show q.support = r.support.map p.toEmbedding from support_conj]
      apply Finset.disjoint_left.mpr
      rintro x hx hx'
      obtain ⟨j,hj,e⟩ := Finset.mem_map.mp hx'
      have sub : r.support ⊆ S := by
        rw [supp]
        simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,ha,hb,hc]
      subst x
      exact bad ((mem _).mpr (SubmonoidClass.swap_mem_trans P ((mem _).mp (sub hx))
        (transportSwap hp (all j (sub hj) i hi))))
    have cq : (q ^ 2).support.card = 3 := by
      unfold q
      rw [show (p * r * p⁻¹) ^ 2 = p * r ^ 2 * p⁻¹ by simp only [sq,mul_assoc,inv_mul_cancel_left], card_support_conj,card]
    have lim := (no _ (P.mul_mem hr hq)).1
    rw [dis.commute.mul_pow,(dis.pow_disjoint_pow 2 2).card_support_mul,card,cq] at lim
    omega
  have exactSet : S = {a,b,c} := by
    refine Finset.Subset.antisymm ?_
      (by simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,ha,hb,hc])
    intro d hd
    by_contra bad
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at bad
    have ad := Ne.symm bad.1
    have bd := Ne.symm bad.2.1
    have cd := Ne.symm bad.2.2
    let t := r * swap c d
    have ht : t ∈ P := P.mul_mem hr (all c hc d hd)
    have st : t.support = {a,b,c,d} := by
      ext i
      simp only [t,r,mem_support,mul_apply,swap_apply_def,Finset.mem_insert,Finset.mem_singleton]
      grind
    have sqt : (t ^ 2).support = t.support := by
      apply Finset.Subset.antisymm (support_pow_le t 2)
      rw [st]
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,mem_support,sq,t,r,
        mul_apply,swap_apply_def]
      grind
    have sub : t.support ⊆ S := by
      rw [st]
      simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,ha,hb,hc,hd]
    have rev : S ⊆ t.support := by
      intro e he
      by_contra miss
      rw [st] at miss
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at miss
      have lim := (no _ (P.mul_mem ht (all d hd e he))).1
      have lower : ({e,a,b,c,d} : Finset V) ⊆ ((t * swap d e) ^ 2).support := by
        simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,mem_support,sq,t,r,
          mul_apply,swap_apply_def]
        grind
      have le := (Finset.card_le_card lower).trans lim
      simp [miss.1,miss.2.1,miss.2.2.1,miss.2.2.2,ab,ac,ad,bc,bd,cd] at le
    exact excludeFour no few hn ht (by rw [st]; simp [ab,ac,ad,bc,bd,cd]) sqt (rev ha)
      (fun p hp i hi => rev (stable p hp i (sub hi)))
      (fun p hp _ i hi => all i (sub hi) _ (stable p hp i (sub hi)))
  refine ⟨S,by rw [exactSet]; simp [ab,ac,bc],all,stable,?_⟩
  intro p hp h
  have dis : Equiv.Perm.Disjoint r p := disjoint_iff_eq_or_eq.mpr fun i =>
    or_iff_not_imp_left.mpr fun hi => h i (by rw [exactSet,← supp]; exact mem_support.mpr hi)
  by_contra ne
  have lower := two_le_card_support_of_ne_one ne
  have lim := (no _ (P.mul_mem hr hp)).1
  rw [dis.commute.mul_pow,(dis.pow_disjoint_pow 2 2).card_support_mul,card] at lim
  omega

private theorem squareCycle
    (uniq : ∀ i j k : V, i ≠ j → i ≠ k → swap i j ∈ P → swap i k ∈ P → j = k)
    (pair : ∀ p ∈ P, p.support.card ≤ 4 → (p ^ 2).support = p.support →
      ∀ i ∈ p.support, swap i (p (p i)) ∈ P)
    {r : Perm V} (hr : r ∈ P) (small : r.support.card ≤ 4)
    (full : (r ^ 2).support = r.support) {a : V} (ha : a ∈ r.support) :
    ∃ b c d, r a = b ∧ r b = c ∧ r c = d ∧ r d = a ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      r.support = {a,b,c,d} ∧ swap a c ∈ P ∧ swap b d ∈ P := by
  obtain ⟨b,c,ab,bc,hab,hac,hbc,cases⟩ := rotate small full ha
  have t := pair r hr small full a ha
  rw [ab,bc] at t
  have u := transportSwap hr t
  rw [ab] at u
  rcases cases with ⟨ca,_⟩|⟨d,had,hbd,hcd,cd,da,s⟩
  · rw [ca,swap_comm] at u
    exact (hbc (uniq a b c hab hac u t)).elim
  · rw [cd] at u
    exact ⟨b,c,d,ab,bc,cd,da,hab,hac,had,hbc,hbd,hcd,s,t,u⟩

-- Two distinct squares sharing an opposite pair would give two
-- disjoint 3-cycles on their union.
private theorem sameSquare
    (no : ∀ p ∈ P, (p ^ 2).support.card ≤ 4 ∧
      ((p ^ 2).support.card = 4 → p.support.card ≤ 4))
    (uniq : ∀ i j k : V, i ≠ j → i ≠ k → swap i j ∈ P → swap i k ∈ P → j = k)
    (pair : ∀ p ∈ P, p.support.card ≤ 4 → (p ^ 2).support = p.support →
      ∀ i ∈ p.support, swap i (p (p i)) ∈ P)
    {r q : Perm V} (hr : r ∈ P) (hq : q ∈ P)
    (sr : r.support.card = 4) (sq' : q.support.card = 4)
    (fr : (r ^ 2).support = r.support) (fq : (q ^ 2).support = q.support) :
    r.support = q.support := by
  by_cases dis : Equiv.Perm.Disjoint r q
  · have lim := (no _ (P.mul_mem hr hq)).1
    rw [dis.commute.mul_pow,(dis.pow_disjoint_pow 2 2).card_support_mul,fr,fq,sr,sq'] at lim
    omega
  rw [disjoint_iff_eq_or_eq] at dis
  push Not at dis
  obtain ⟨a,ha,ha'⟩ := dis
  obtain ⟨b,c,d,ab,bc,cd,da,hab,hac,had,hbc,hbd,hcd,s,ac,bd⟩ :=
    squareCycle uniq pair hr sr.le fr (mem_support.mpr ha)
  obtain ⟨e,g,f,ae,eg,gf,fa,hae,hag,haf,heg,hef,hgf,t,ag,ef⟩ :=
    squareCycle uniq pair hq sq'.le fq (mem_support.mpr ha')
  have cg := uniq a c g hac hag ac ag
  rw [← cg] at eg gf hag heg hgf t ag
  have eq : b = e ∨ b = f ∨ d = e ∨ d = f → r.support = q.support := by
    rw [s,t]
    have db : swap d b ∈ P := by rwa [swap_comm]
    have fe : swap f e ∈ P := by rwa [swap_comm]
    have rev : ({a,b,c,d} : Finset V) = {a,d,c,b} := by
      rw [Finset.insert_comm b c, Finset.insert_comm d c, Finset.pair_comm b d]
    intro cases
    rcases cases with h|h|h|h
    · rw [← h] at hef ef ⊢
      rw [← uniq b d f hbd hef bd ef]
    · rw [← h] at hef fe ⊢
      rw [← uniq b d e hbd hef.symm bd fe]
      exact rev
    · rw [← h] at hef ef ⊢
      rw [← uniq d b f hbd.symm hef db ef]
      exact rev
    · rw [← h] at hef fe ⊢
      rw [← uniq d b e hbd.symm hef.symm db fe]
  by_contra bad
  have outside := mt eq bad
  simp only [not_or] at outside
  have qb : q b = b := notMem_support.mp (by
    simp [t,hab.symm,hbc,outside.1,outside.2.1])
  have qd : q d = d := notMem_support.mp (by
    simp [t,had.symm,hcd.symm,outside.2.2.1,outside.2.2.2])
  have re : r e = e := notMem_support.mp (by
    simp [s,hae.symm,heg,Ne.symm outside.1,Ne.symm outside.2.2.1])
  have rf : r f = f := notMem_support.mp (by
    simp [s,haf.symm,hgf.symm,Ne.symm outside.2.1,Ne.symm outside.2.2.2])
  have sub : ({a,b,c,d,e} : Finset V) ⊆ ((r*q) ^ 2).support := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff,mem_support,sq,
      mul_apply,ab,bc,cd,da,ae,eg,gf,fa,qb,qd,re,rf]
    exact ⟨had.symm, Ne.symm outside.2.1, hbc, Ne.symm outside.2.2.1, hae⟩
  have le := (Finset.card_le_card sub).trans (no _ (P.mul_mem hr hq)).1
  simp [hab,hac,had,hae,hbc,hbd,hcd,heg.symm,outside.1,outside.2.2.1] at le

private theorem ruleOutSquare
    (no : ∀ p ∈ P, (p ^ 2).support.card ≤ 4 ∧
      ((p ^ 2).support.card = 4 → p.support.card ≤ 4))
    (few : ∀ F : Finset V, (∀ i ∈ F, ∀ p : P, p.val i = i) → F.card ≤ 2)
    (hn : 7 ≤ Fintype.card V)
    (uniq : ∀ i j k : V, i ≠ j → i ≠ k → swap i j ∈ P → swap i k ∈ P → j = k)
    (pair : ∀ p ∈ P, p.support.card ≤ 4 → (p ^ 2).support = p.support →
      ∀ i ∈ p.support, swap i (p (p i)) ∈ P)
    {r : Perm V} (hr : r ∈ P) (small : r.support.card ≤ 4)
    (full : (r ^ 2).support = r.support) {a : V} (ha : a ∈ r.support) : False := by
  obtain ⟨b,c,d,_,_,_,_,ab,ac,ad,bc,bd,cd,s,t,u⟩ := squareCycle uniq pair hr small full ha
  have card : r.support.card = 4 := by rw [s]; simp [ab,ac,ad,bc,bd,cd]
  have stable (p : Perm V) (hp : p ∈ P) (i : V) (hi : i ∈ r.support) : p i ∈ r.support := by
    have eq : r.support = (p*r*p⁻¹).support := by
      apply sameSquare no uniq pair hr (P.mul_mem (P.mul_mem hp hr) (P.inv_mem hp))
        card (by rw [card_support_conj,card]) full
      rw [show (p*r*p⁻¹)^2 = p*r^2*p⁻¹ by simp only [sq,mul_assoc,inv_mul_cancel_left],
        support_conj,support_conj,full]
    rw [eq, support_conj]
    exact Finset.mem_map.mpr ⟨i,hi,rfl⟩
  apply excludeFour no few hn hr card full ha stable
  intro p hp pa i hi
  have pc : p c = c := by
    have e := transportSwap hp t
    rw [pa] at e
    exact uniq a (p c) c (by rw [← pa]; exact p.injective.ne ac) ac e t
  have pi := stable p hp i hi
  have refl (j : V) : swap j j ∈ P := by rw [swap_self]; exact P.one_mem
  have db : swap d b ∈ P := by rwa [swap_comm]
  simp only [s,Finset.mem_insert,Finset.mem_singleton] at hi pi
  by_cases ia : i = a
  · rw [ia,pa]; exact refl a
  by_cases ic : i = c
  · rw [ic,pc]; exact refl c
  have ibd : i = b ∨ i = d := hi.resolve_left ia |>.imp_right (fun h => h.resolve_left ic)
  have na : p i ≠ a := fun h => ia (p.injective (h.trans pa.symm))
  have nc : p i ≠ c := fun h => ic (p.injective (h.trans pc.symm))
  have pbd : p i = b ∨ p i = d := pi.resolve_left na |>.imp_right (fun h => h.resolve_left nc)
  rcases ibd with h|h <;> rcases pbd with k|k <;> rw [k,h]
  · exact refl b
  · exact u
  · exact db
  · exact refl d

-- The kernel of restriction to the triple has index at most six.
private theorem blockRank (large : 16 ≤ Nat.card P) (S : Finset V) (three : S.card = 3)
    (stable : ∀ p ∈ P, ∀ i ∈ S, p i ∈ S)
    (elementary : ∀ p ∈ P, (∀ i ∈ S, p i = i) → p ^ 2 = 1) :
    ∃ E : Subgroup P, 4 ≤ Nat.card E ∧
        (∀ p : P, p ∈ E ↔ ∀ i ∈ S, p.val i = i) ∧ ∀ p : E, p ^ 2 = 1 := by
  classical
  let act : P →* Perm S := {
    toFun := fun p => {
      toFun := fun i => ⟨p.val i,stable p.val p.property i i.property⟩
      invFun := fun i => ⟨p.val⁻¹ i,stable _ (P.inv_mem p.property) i i.property⟩
      left_inv := fun i => Subtype.ext (p.val.symm_apply_apply i)
      right_inv := fun i => Subtype.ext (p.val.apply_symm_apply i) }
    map_one' := by apply Equiv.ext; intro i; rfl
    map_mul' := by intros; apply Equiv.ext; intro i; rfl }
  have ker (p : P) : p ∈ act.ker ↔ ∀ i ∈ S, p.val i = i := by
    rw [MonoidHom.mem_ker]
    constructor
    · intro h i hi
      exact congrArg Subtype.val (Equiv.congr_fun h ⟨i,hi⟩)
    · intro h
      exact Equiv.ext (fun i => Subtype.ext (h i i.property))
  have power (p : act.ker) : p ^ 2 = 1 :=
    Subtype.ext (Subtype.ext (elementary _ p.val.property ((ker _).mp p.property)))
  refine ⟨act.ker,?_,ker,power⟩
  have bound : act.ker.index ≤ 6 := by
    rw [Subgroup.index_ker]
    have h : Nat.card act.range ≤ Nat.card (Perm S) :=
      Nat.card_le_card_of_injective (fun x : act.range => x.val) Subtype.val_injective
    rw [Nat.card_eq_fintype_card (α := Perm S), Fintype.card_perm, Fintype.card_coe, three] at h
    exact h
  have ge := (large.trans act.ker.card_mul_index.ge).trans (Nat.mul_le_mul_left _ bound)
  by_contra! bad
  have card : Nat.card act.ker = 3 := by omega
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨p,hp⟩ := exists_prime_orderOf_dvd_card' 3 (show 3 ∣ Nat.card act.ker by rw [card])
  have h := orderOf_dvd_of_pow_eq_one (power p)
  rw [hp] at h
  exact (by decide : ¬ 3 ∣ 2) h

end

-- Squaring removes precisely the fixed points and the transpositions
-- from consideration. Outside case A, a nontrivial square yields
-- a pure 3-cycle or a pure 4-cycle. The latter forces a larger symmetry.
private theorem symmetryCases {V : Type} [Fintype V] [DecidableEq V]
    (P : Subgroup (Equiv.Perm V)) (A : V → V → ZMod 2)
    (sym : ∀ i j, A i j = A j i)
    (aut : ∀ p, p ∈ P ↔ ∀ i j k, A (p i) (p j) + A (p i) (p k) + A (p j) (p k) =
      A i j + A i k + A j k)
    (hn : 7 ≤ Fintype.card V) (large : 16 ≤ Nat.card P)
    (few : ∀ F : Finset V, (∀ i ∈ F, ∀ p : P, p.val i = i) → F.card ≤ 2) :
    ((∃ p ∈ P, 5 ≤ (p ^ 2).support.card ∨
      ((p ^ 2).support.card = 4 ∧ 4 < p.support.card)) ∨
    (∃ S : Finset V, S.card = 3 ∧
      (∀ i ∈ S, ∀ j ∈ S, Equiv.swap i j ∈ P) ∧
      (∀ p ∈ P, ∀ i ∈ S, p i ∈ S) ∧
      ∃ E : Subgroup P, 4 ≤ Nat.card E ∧
        (∀ p : P, p ∈ E ↔ ∀ i ∈ S, p.val i = i) ∧ ∀ p : E, p ^ 2 = 1) ∨
    (∀ p ∈ P, p ^ 2 = 1) ∧ ∀ p ∈ P, ∀ q ∈ P, p * q = q * p) := by
  have three (p : Equiv.Perm V) (h : p ^ 2 ≠ 1) : 3 ≤ (p ^ 2).support.card := by
    have h₂ := Equiv.Perm.two_le_card_support_of_ne_one h
    by_contra! lt
    have sign := (Equiv.Perm.card_support_eq_two.mp
      (show (p ^ 2).support.card = 2 by omega)).sign_eq
    rw [map_pow] at sign
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with e|e <;>
      rw [e] at sign <;> revert sign <;> decide
  by_cases elementary : ∀ p ∈ P, p ^ 2 = 1
  · refine Or.inr (Or.inr ⟨elementary, ?_⟩)
    have inv (p) (hp : p ∈ P) : p⁻¹ = p := inv_eq_of_mul_eq_one_right
      (by rw [← sq]; exact elementary p hp)
    intro p hp q hq
    exact (inv (p*q) (P.mul_mem hp hq)).symm.trans (by rw [mul_inv_rev, inv p hp, inv q hq])
  push Not at elementary
  obtain ⟨p,hp,ne⟩ := elementary
  apply or_iff_not_imp_left.mpr
  intro no
  have lim (q) (hq : q ∈ P) : (q ^ 2).support.card ≤ 4 :=
    Nat.le_of_not_gt (fun h => no ⟨q,hq,.inl h⟩)
  have pure : ∃ r ∈ P, (r.support.card = 3 ∨ r.support.card = 4) ∧
      (r ^ 2).support = r.support := by
    have low := three p ne
    have high := lim p hp
    by_cases four : (p ^ 2).support.card = 4
    · have h : p.support.card ≤ 4 := Nat.le_of_not_gt (fun h => no ⟨p,hp,.inr ⟨four,h⟩⟩)
      have eq := Finset.eq_of_subset_of_card_le (Equiv.Perm.support_pow_le p 2)
        (by rw [four]; exact h)
      exact ⟨p,hp,.inr (eq ▸ four),eq⟩
    · have c : (p ^ 2).support.card = 3 := by omega
      have ne' : (p ^ 2) ^ 2 ≠ 1 := by
        intro e
        have even := Equiv.Perm.two_dvd_card_support e
        omega
      exact ⟨p ^ 2, P.pow_mem hp 2, .inl c, Finset.eq_of_subset_of_card_le
        (Equiv.Perm.support_pow_le (p ^ 2) 2) (by rw [c]; exact three _ ne')⟩

  obtain ⟨r,hr,c,e⟩ := pure
  left
  have bound : ∀ q ∈ P, (q ^ 2).support.card ≤ 4 ∧
      ((q ^ 2).support.card = 4 → q.support.card ≤ 4) := by
    intro q hq
    exact ⟨lim q hq,fun h => Nat.le_of_not_gt (fun l => no ⟨q,hq,.inr ⟨h,l⟩⟩)⟩
  by_cases unique : ∀ i j k : V, i ≠ j → i ≠ k →
      Equiv.swap i j ∈ P → Equiv.swap i k ∈ P → j = k
  · obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < r.support.card by omega)
    exact (ruleOutSquare bound few hn unique
      (fun _ hp hs hf _ hi => twins A sym aut (by omega) hp hs hf hi)
      hr (by omega) e ha).elim
  push Not at unique
  obtain ⟨i,j,k,ij,ik,u,v,jk⟩ := unique
  obtain ⟨S,hS,sw,stable,el⟩ := blockCase bound few hn ij ik jk u v
  exact ⟨S,hS,sw,stable,blockRank large S hS stable el⟩

-- The normalized matrix encodes the triple parity through vertex zero.
-- The orbit test compares the two switched matrices under a member of Aut(T).
def H1 : Prop :=
  ∀ A : Fin 8 → Fin 8 → ZMod 2,
    (∀ i j, A i j = A j i) → (∀ i, A i i = 0) →
    (∀ i, A 0 i = 0) → A 1 2 = 0 →
    let T := fun i j k => A i j + A i k + A j k
    ∀ P : Subgroup (Equiv.Perm (Fin 8)),
    (∀ p, p ∈ P ↔ ∀ i j k, T (p i) (p j) (p k) = T i j k) →
    4 ≤ Nat.card P →
    (∀ F : Finset (Fin 8), (∀ i ∈ F, ∀ p : P, p.val i = i) → F.card ≤ 2) →
    let B := fun (x : Fin 8 → ZMod 2) i j => A i j + x i + x j
    let flip := fun (x : Fin 8 → ZMod 2) v i => x i + if i = v then 1 else 0
    let orbit := fun x y => ∃ p : P, ∀ i j, B x i j = B y (p.val i) (p.val j)
    ∀ x y, (∃ σ : Equiv.Perm (Fin 8), ∀ v, orbit (flip x v) (flip y (σ v))) → orbit x y

def H2 : Prop :=
  ∀ A : Fin 12 → Fin 12 → ZMod 2,
    (∀ i j, A i j = A j i) → (∀ i, A i i = 0) →
    (∀ i, A 0 i = 0) → A 1 2 = 0 →
    let T := fun i j k => A i j + A i k + A j k
    ∀ P : Subgroup (Equiv.Perm (Fin 12)),
    (∀ p, p ∈ P ↔ ∀ i j k, T (p i) (p j) (p k) = T i j k) →
    16 ≤ Nat.card P →
    (∀ F : Finset (Fin 12), (∀ i ∈ F, ∀ p : P, p.val i = i) → F.card ≤ 2) →
    ((∃ p ∈ P, 5 ≤ (p ^ 2).support.card ∨
      ((p ^ 2).support.card = 4 ∧ 4 < p.support.card)) ∨
    (∃ S : Finset (Fin 12), S.card = 3 ∧
      (∀ i ∈ S, ∀ j ∈ S, Equiv.swap i j ∈ P) ∧
      (∀ p ∈ P, ∀ i ∈ S, p i ∈ S) ∧
      ∃ E : Subgroup P, 4 ≤ Nat.card E ∧
        (∀ p : P, p ∈ E ↔ ∀ i ∈ S, p.val i = i) ∧ ∀ p : E, p ^ 2 = 1) ∨
    (∀ p ∈ P, p ^ 2 = 1) ∧ ∀ p ∈ P, ∀ q ∈ P, p * q = q * p) →
    let B := fun (x : Fin 12 → ZMod 2) i j => A i j + x i + x j
    let flip := fun (x : Fin 12 → ZMod 2) v i => x i + if i = v then 1 else 0
    let orbit := fun x y => ∃ p : P, ∀ i j, B x i j = B y (p.val i) (p.val j)
    ∀ x y, (∃ σ : Equiv.Perm (Fin 12), ∀ v, orbit (flip x v) (flip y (σ v))) → orbit x y

theorem main : H1 → H2 → OMA.R_opg_switching_reconstruction_conjecture_R1.H1 := by
  intro h₈ h₁₂ V _ _ G H _ _ h₅ h₁₆ h₄ hd
  obtain ⟨s,h⟩ := hd
  have sizes : Fintype.card V = 8 ∨ Fintype.card V = 12 := by omega
  rcases sizes with hn|hn
  · exact transfer (0 : Fin 8) 1 2 (by decide) (by decide) (by decide) 4
      (.inl ⟨Fintype.card_fin _,rfl⟩) h₈ (Fintype.equivFinOfCardEq hn).symm G H s h
  · exact transfer (0 : Fin 12) 1 2 (by decide) (by decide) (by decide) 16
      (.inr ⟨Fintype.card_fin _,rfl⟩) (fun A hs hd' hr hz P he hl hf =>
        h₁₂ A hs hd' hr hz P he hl hf (symmetryCases P A hs he (by decide) hl hf)) (Fintype.equivFinOfCardEq hn).symm G H s h

end OMA.R_opg_switching_reconstruction_conjecture_R1_H1_R1
