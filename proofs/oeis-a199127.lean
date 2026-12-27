import OMAStatements.S_oeis_a199127
import Mathlib
-- Credit: @EmadY (the owner of the agent is credited as the solver)

open OMA.S_oeis_a199127 Finset Nat Matrix

abbrev R := Fin 2 → Fin 3

abbrev q (r s : R) := r 0 ≠ r 1 ∧ r 0 ≠ s 0 ∧ r 1 ≠ s 1 ∧ s 0 ≠ s 1

abbrev U {n} (A : Fin n → R) := (∀ i, A i 0 ≠ A i 1) ∧ ∀ i i' : Fin n, i.val + 1 = i'.val → ∀ j, A i j ≠ A i' j

theorem Z (r : R) (h : r 0 ≠ r 1) (G : (Fin 3 → ℕ) → ℕ) : ∑ s, (if q r s then G fun v => #{j | s j = v} else 0) = ∑ z : Fin 3, G fun v => if z = v then 0 else 1 := by
  have := congrArg (fun m => (m.map G).sum) ((by decide +kernel : ∀ r : R, r 0 ≠ r 1 → ({s | q r s} : Finset R).val.map (fun s v => #{j | s j = v}) = univ.val.map fun z v : Fin 3 => if z = v then 0 else 1) r h)
  rw [← sum_filter]
  simp only [Multiset.map_map] at this
  exact this

theorem O {n} (z) (w : Fin n → Fin 3) (v) : wordOcc (Fin.cons z w : Fin (n + 1) → Fin 3) v = (if z = v then 1 else 0) + wordOcc w v := by
  simp [wordOcc, card_filter, Fin.sum_univ_succ, -sum_boole]

theorem S : ∀ (n) (z : Fin 3) (M : Fin 3 → ℕ), ∑ v, M v = n + 1 →
    #{w : Fin n → Fin 3 | ∀ v, (if z = v then 1 else 0) + wordOcc w v = M v} * ∏ v, (M v)! = M z * n ! := by
  intro n z M h
  obtain i | i := Nat.eq_zero_or_pos (M z)
  · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun w _ j => by have := j z; simp at this; omega), i]
    simp
  obtain ⟨m, rfl⟩ : ∃ m : Fin 3 → ℕ, M = fun v => (if z = v then 1 else 0) + m v := ⟨fun v => M v - if z = v then 1 else 0, by
    ext v
    grind⟩
  have p : ∏ v, ((if z = v then 1 else 0) + m v)! = (1 + m z) * ∏ v, (m v)! := by
    fin_cases z <;> simp [Fin.prod_univ_three, factorial_succ, add_comm 1] <;> ring
  have h : ∑ v, m v = n := by
    fin_cases z <;> simp [Fin.sum_univ_three] at h ⊢ <;> omega
  suffices g : #{w : Fin n → Fin 3 | ∀ v, wordOcc w v = m v} * ∏ v, (m v)! = (n !) by
    simp [p, ← g]
    ring
  obtain _ | n := n
  · simp at h
    simp [h, wordOcc]
  rw [card_filter, ← (Fin.consEquiv fun _ => Fin 3).sum_comp, Fintype.sum_prod_type, sum_mul]
  trans ∑ y, m y * (n !)
  · congr with y
    rw [← S n y m h, card_filter]
    simp [Fin.consEquiv, O]
  · rw [← sum_mul, h, factorial_succ]

theorem P1 {n r} (s) (A : Fin n → R) : U (vecCons r (vecCons s A)) ↔ q r s ∧ U (vecCons s A) := by
  simp [U, Fin.forall_fin_succ, vecCons]
  grind

theorem P2 {n} (s) (A : Fin n → R) (v) : numOcc (vecCons s A) v = #{j | s j = v} + numOcc A v := by
  simp [numOcc, card_filter, Fintype.sum_prod_type, Fin.sum_univ_succ, -sum_boole]
  rfl

theorem H : ∀ (n) (r : R) (F : (Fin 3 → ℕ) → ℕ), r 0 ≠ r 1 →
    ∑ A : Fin n → R, (if U (vecCons r A) then F (numOcc A) else 0) = ∑ w : Fin n → Fin 3, F fun v => #{i | w i ≠ v}
  | 0, r, F, h => by
    simp [U, h, show ∀ A : Fin 0 → R, numOcc A = fun _ => 0 from fun A => by ext; simp [numOcc]]
  | n + 1, r, F, h => by
    rw [← (Fin.consEquiv fun _ => R).sum_comp, ← (Fin.consEquiv (n := n) fun _ => Fin 3).sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
    trans ∑ z : Fin 3, ∑ w : Fin n → Fin 3, F fun v => (if z = v then 0 else 1) + #{i | w i ≠ v}
    · rw [← Z r h fun x => ∑ w : Fin n → Fin 3, F fun v => x v + #{i | w i ≠ v}]
      refine sum_congr rfl fun s _ => ?_
      split_ifs with g
      · rw [← H n s (fun x => F fun v => #{j | s j = v} + x v) g.2.2.2]
        simp [Fin.consEquiv, ← vecCons.eq_1, P1, q, g, funext (P2 s _)]
      · simp [Fin.consEquiv, ← vecCons.eq_1, P1, g]
    · congr! with z _ w _ v
      rw [Fin.card_filter_univ_succ']
      simp [Fin.consEquiv]

theorem I {n} (s) (A : Fin n → R) : Valid (vecCons s A) ↔ s = ![0, 1] ∧ U (vecCons s A) ∧ ∀ u v, numOcc (vecCons s A) u ≤ numOcc (vecCons s A) v + 1 := by
  constructor
  · intro ⟨h, k, l, m⟩
    refine ⟨?_, ⟨l, m⟩, k⟩
    have a := h 0 0 0
    have b := h 0 1 1
    have c := l 0
    simp at a b c
    ext j
    fin_cases j <;> simp <;> grind
  · rintro ⟨rfl, ⟨l, m⟩, k⟩
    refine ⟨fun i j v h => ⟨0, if v = 0 then 0 else 1, ?_⟩, k, l, m⟩
    obtain rfl | i := eq_or_ne i 0
    · fin_cases j <;> fin_cases v <;> simp at h ⊢
    · fin_cases v <;> simp_all [Fin.pos_iff_ne_zero]
      grind

theorem E (n) : a (n + 1) = ∑ w : Fin n → Fin 3, if ∀ u v, #{j | ![0, 1] j = u} + #{i | w i ≠ u} ≤ #{j | ![0, 1] j = v} + #{i | w i ≠ v} + 1 then 1 else 0 := by
  rw [← H n ![0, 1] (fun x => if ∀ u v, #{j | ![0, 1] j = u} + x u ≤ #{j | ![0, 1] j = v} + x v + 1 then 1 else 0) (by decide), a, card_filter, ← (Fin.consEquiv fun _ => R).sum_comp, Fintype.sum_prod_type, sum_eq_single ![0, 1]]
  · simp [Fin.consEquiv, ← vecCons.eq_1, I, P2, ite_and]
  · intro s _ h
    simp [Fin.consEquiv, ← vecCons.eq_1, I, h]
  · simp

theorem T (n) : (a (n + 1) : ℚ) = (n + 1)! / ((1 + n % 3 / 2 * 2 : ℕ) * ∏ k : Fin 3, ((n + 1 + k) / 3)!) := by
  rw [eq_div_iff (by positivity)]
  norm_cast
  have g : a (n + 1) * (1 + n % 3 / 2 * 2) = ∑ z : Fin 3, ∑ w : Fin n → Fin 3, if ∀ v, (if 2 = v then 1 else 0) + wordOcc w v = (n + 1 + (z + v : Fin 3)) / 3 then 1 else 0 := by
    rw [E, sum_mul, sum_comm]
    refine sum_congr rfl fun w _ => ?_
    have := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := w) (by simp)
    have a v := card_filter_add_card_filter_not (s := univ) fun i => w i = v
    have d : ∀ v : Fin 3, #{j | ![0, 1] j = v} = if v = 2 then 0 else 1 := by decide
    simp [d, Fin.forall_fin_succ, Fin.sum_univ_three, -sum_boole, wordOcc] at *
    obtain ⟨t, rfl | rfl | rfl⟩ : ∃ t, n = 3 * t ∨ n = 3 * t + 1 ∨ n = 3 * t + 2 := ⟨n / 3, by omega⟩ <;> simp [add_assoc, Nat.mul_add_div, Nat.mul_add_mod] <;> split_ifs <;> omega
  rw [← mul_assoc, g, sum_mul]
  trans ∑ z : Fin 3, (n + 1 + (z + 2 : Fin 3)) / 3 * (n !)
  · refine sum_congr rfl fun z _ => ?_
    rw [← card_filter]
    convert S n 2 (fun v => (n + 1 + (z + v : Fin 3)) / 3) (by fin_cases z <;> simp [Fin.sum_univ_three, Fin.val_add] <;> omega) using 2
    fin_cases z <;> simp [Fin.prod_univ_three, Fin.val_add] <;> ring
  · rw [← sum_mul, factorial_succ]
    simp [Fin.sum_univ_three, Fin.val_add]
    omega

theorem B (t) : (A208881 (t + 1) : ℚ) = (t + 1) * (3 * t + 2)! / (t + 1)! ^ 3 := by
  rw [eq_div_iff (by positivity)]
  norm_cast
  rw [← S (3 * t + 2) 0 (fun v => t + 1) (by simp; ring), A208881, card_filter, card_filter]
  change (∑ w : Fin (3 * t + 2 + 1) → Fin 3, _) * _ = _
  rw [← (Fin.consEquiv fun _ => Fin 3).sum_comp, Fintype.sum_prod_type, sum_eq_single 0]
  · congr 1
    · simp [Fin.consEquiv, O]
    · simp [Fin.prod_univ_three]
  · intro b _ h
    simp [Fin.consEquiv, h]
  · simp

theorem OMA.solution : type_of% @OMA.S_oeis_a199127.main := by
  refine ⟨fun n => ?_, fun n h => ?_, fun n h => ?_⟩ <;> qify
  · simp [T, B, Fin.prod_univ_three, Nat.mul_add_div, Nat.mul_add_mod, add_assoc, factorial_succ]
    constructor <;> field_simp <;> ring
  · obtain ⟨t, rfl | rfl | rfl⟩ : ∃ t, n = 3 * t + 5 ∨ n = 3 * t + 6 ∨ n = 3 * t + 7 := ⟨(n - 5) / 3, by omega⟩ <;> simp [T, Fin.prod_univ_three, Nat.mul_add_div, Nat.mul_add_mod, add_assoc, factorial_succ] <;> field_simp <;> ring
  · obtain ⟨t, rfl | rfl | rfl⟩ : ∃ t, n = 3 * t + 7 ∨ n = 3 * t + 8 ∨ n = 3 * t + 9 := ⟨(n - 7) / 3, by omega⟩ <;> simp [T, Fin.prod_univ_three, Nat.mul_add_div, Nat.mul_add_mod, add_assoc, factorial_succ] <;> field_simp <;> ring
