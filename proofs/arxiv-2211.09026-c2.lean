import OMAStatements.S_arxiv_2211_09026_c2
import Mathlib

/-!
Proof of arxiv-2211.09026-c2 (corrected classification of complex ω-Lie algebras).
-/

open OMA.S_arxiv_2211_09026_c2 Matrix
-- part q1
namespace OMA.P_arxiv_2211_09026_c2

theorem oLwr {V : Type*} [AddCommGroup V] [Module ℂ V] {B : V → V → V} {ω : V → V → ℂ}
    (h : IsOmegaLie B ω) : ∀ y, IsLinearMap ℂ (fun x => ω x y) := by
  obtain ⟨_, _, _, h4, _⟩ := h; exact h4
theorem oLBB {V : Type*} [AddCommGroup V] [Module ℂ V] {B : V → V → V} {ω : V → V → ℂ}
    (h : IsOmegaLie B ω) : ∀ x, B x x = 0 := by
  obtain ⟨_, _, _, _, h5, _⟩ := h; exact h5
theorem oLww {V : Type*} [AddCommGroup V] [Module ℂ V] {B : V → V → V} {ω : V → V → ℂ}
    (h : IsOmegaLie B ω) : ∀ x, ω x x = 0 := by
  obtain ⟨_, _, _, _, _, h6, _⟩ := h; exact h6
theorem oLjac {V : Type*} [AddCommGroup V] [Module ℂ V] {B : V → V → V} {ω : V → V → ℂ}
    (h : IsOmegaLie B ω) : ∀ x y z, B (B x y) z + B (B y z) x + B (B z x) y =
      ω x y • z + ω y z • x + ω z x • y := by
  obtain ⟨_, _, _, _, _, _, h7⟩ := h; exact h7

theorem tbr_add {n : ℕ} (l : List (Fin n × Fin n × (Fin n → ℂ))) (u a b : Fin n → ℂ) :
    tbr l u (a + b) = tbr l u a + tbr l u b ∧ tbr l (a + b) u = tbr l a u + tbr l b u := by
  induction l with
  | nil => simp [tbr]
  | cons t l ih =>
    simp only [tbr, List.map_cons, List.sum_cons] at *
    rw [ih.1, ih.2]; simp only [Pi.add_apply]
    constructor
    · rw [show (u t.1 * (a t.2.1 + b t.2.1) - u t.2.1 * (a t.1 + b t.1)) = (u t.1 * a t.2.1 - u t.2.1 * a t.1) + (u t.1 * b t.2.1 - u t.2.1 * b t.1) by ring, add_smul]; abel
    · rw [show ((a t.1 + b t.1) * u t.2.1 - (a t.2.1 + b t.2.1) * u t.1) = (a t.1 * u t.2.1 - a t.2.1 * u t.1) + (b t.1 * u t.2.1 - b t.2.1 * u t.1) by ring, add_smul]; abel

theorem tbr_smul {n : ℕ} (l : List (Fin n × Fin n × (Fin n → ℂ))) (u a : Fin n → ℂ) (c : ℂ) :
    tbr l u (c • a) = c • tbr l u a ∧ tbr l (c • a) u = c • tbr l a u := by
  induction l with
  | nil => simp [tbr]
  | cons t l ih =>
    simp only [tbr, List.map_cons, List.sum_cons] at *
    rw [ih.1, ih.2, smul_add, smul_add, smul_smul, smul_smul]; simp only [Pi.smul_apply, smul_eq_mul]
    constructor <;> congr 2 <;> ring

theorem tom_add {n : ℕ} (l : List (Fin n × Fin n × ℂ)) (u a b : Fin n → ℂ) :
    tom l u (a + b) = tom l u a + tom l u b ∧ tom l (a + b) u = tom l a u + tom l b u := by
  induction l with
  | nil => simp [tom]
  | cons t l ih =>
    simp only [tom, List.map_cons, List.sum_cons] at *
    rw [ih.1, ih.2]; simp only [Pi.add_apply]; constructor <;> ring

theorem tom_smul {n : ℕ} (l : List (Fin n × Fin n × ℂ)) (u a : Fin n → ℂ) (c : ℂ) :
    tom l u (c • a) = c * tom l u a ∧ tom l (c • a) u = c * tom l a u := by
  induction l with
  | nil => simp [tom]
  | cons t l ih =>
    simp only [tom, List.map_cons, List.sum_cons] at *
    rw [ih.1, ih.2]; simp only [Pi.smul_apply, smul_eq_mul]; constructor <;> ring

theorem tbr_self {n : ℕ} (l : List (Fin n × Fin n × (Fin n → ℂ))) (u : Fin n → ℂ) :
    tbr l u u = 0 := by
  induction l with
  | nil => simp [tbr]
  | cons t l ih => simp only [tbr, List.map_cons, List.sum_cons] at *; rw [ih]; simp [mul_comm]

theorem tom_self {n : ℕ} (l : List (Fin n × Fin n × ℂ)) (u : Fin n → ℂ) : tom l u u = 0 := by
  induction l with
  | nil => simp [tom]
  | cons t l ih => simp only [tom, List.map_cons, List.sum_cons] at *; rw [ih]; simp [mul_comm]

theorem valid {n : ℕ} (l : List (Fin n × Fin n × (Fin n → ℂ))) (wl : List (Fin n × Fin n × ℂ))
    (hj : ∀ x y z, tbr l (tbr l x y) z + tbr l (tbr l y z) x + tbr l (tbr l z x) y
      = tom wl x y • z + tom wl y z • x + tom wl z x • y)
    (i j : Fin n) (hw : tom wl (Pi.single i 1) (Pi.single j 1) ≠ 0) :
    IsOmegaLie (tbr l) (tom wl) ∧ tom wl ≠ 0 := by
  refine ⟨⟨fun x => ⟨fun a b => (tbr_add l x a b).1, fun c a => (tbr_smul l x a c).1⟩,
    fun y => ⟨fun a b => (tbr_add l y a b).2, fun c a => (tbr_smul l y a c).2⟩,
    fun x => ⟨fun a b => (tom_add wl x a b).1, fun c a => (tom_smul wl x a c).1⟩,
    fun y => ⟨fun a b => (tom_add wl y a b).2, fun c a => (tom_smul wl y a c).2⟩,
    tbr_self l, tom_self wl, hj⟩, fun h => hw (by rw [h]; rfl)⟩

set_option maxHeartbeats 2000000 in
theorem d4_0 : IsOmegaLie (tbr ((l1 ++ [(3, 1, ![0, 0, 0, -1])]) : List (Fin 4 × Fin 4 × (Fin 4 → ℂ)))) (tom ([(0, 1, 1)] : List (Fin 4 × Fin 4 × ℂ))) ∧ tom ([(0, 1, 1)] : List (Fin 4 × Fin 4 × ℂ)) ≠ 0 :=
  valid _ _ (fun x y z => by funext i; fin_cases i <;> simp [tbr, tom, l1, l2] <;> ring) 0 1 (by simp [tom])

set_option maxHeartbeats 2000000 in
theorem d4_1 : IsOmegaLie (tbr ((l1 ++ [(3, 0, ![0, 0, 1, 0]), (3, 1, ![0, 0, 0, -1])]) : List (Fin 4 × Fin 4 × (Fin 4 → ℂ)))) (tom ([(0, 1, 1)] : List (Fin 4 × Fin 4 × ℂ))) ∧ tom ([(0, 1, 1)] : List (Fin 4 × Fin 4 × ℂ)) ≠ 0 :=
  valid _ _ (fun x y z => by funext i; fin_cases i <;> simp [tbr, tom, l1, l2] <;> ring) 0 1 (by simp [tom])

set_option maxHeartbeats 2000000 in
theorem d4_2 : IsOmegaLie (tbr ((l1 ++ [(3, 0, ![0, 1, 0, 0]), (3, 1, ![0, 0, 0, -1])]) : List (Fin 4 × Fin 4 × (Fin 4 → ℂ)))) (tom ([(0, 1, 1), (3, 0, 1)] : List (Fin 4 × Fin 4 × ℂ))) ∧ tom ([(0, 1, 1), (3, 0, 1)] : List (Fin 4 × Fin 4 × ℂ)) ≠ 0 :=
  valid _ _ (fun x y z => by funext i; fin_cases i <;> simp [tbr, tom, l1, l2] <;> ring) 0 1 (by simp [tom])

set_option maxHeartbeats 2000000 in
theorem d4_3 : IsOmegaLie (tbr ((l1 ++ [(3, 0, ![0, 1, 1, 0]), (3, 1, ![0, 0, 0, -1])]) : List (Fin 4 × Fin 4 × (Fin 4 → ℂ)))) (tom ([(0, 1, 1), (3, 0, 1)] : List (Fin 4 × Fin 4 × ℂ))) ∧ tom ([(0, 1, 1), (3, 0, 1)] : List (Fin 4 × Fin 4 × ℂ)) ≠ 0 :=
  valid _ _ (fun x y z => by funext i; fin_cases i <;> simp [tbr, tom, l1, l2] <;> ring) 0 1 (by simp [tom])

set_option maxHeartbeats 2000000 in
theorem d4_4 : IsOmegaLie (tbr ((l1 ++ [(3, 0, ![0, 0, 0, 1]), (3, 1, ![0, 0, 0, -1])]) : List (Fin 4 × Fin 4 × (Fin 4 → ℂ)))) (tom ([(0, 1, 1)] : List (Fin 4 × Fin 4 × ℂ))) ∧ tom ([(0, 1, 1)] : List (Fin 4 × Fin 4 × ℂ)) ≠ 0 :=
  valid _ _ (fun x y z => by funext i; fin_cases i <;> simp [tbr, tom, l1, l2] <;> ring) 0 1 (by simp [tom])

set_option maxHeartbeats 2000000 in
theorem d4_5 : IsOmegaLie (tbr ((l1 ++ [(3, 0, ![0, 1, 0, 1]), (3, 1, ![0, 0, 0, -1])]) : List (Fin 4 × Fin 4 × (Fin 4 → ℂ)))) (tom ([(0, 1, 1), (3, 0, 1)] : List (Fin 4 × Fin 4 × ℂ))) ∧ tom ([(0, 1, 1), (3, 0, 1)] : List (Fin 4 × Fin 4 × ℂ)) ≠ 0 :=
  valid _ _ (fun x y z => by funext i; fin_cases i <;> simp [tbr, tom, l1, l2] <;> ring) 0 1 (by simp [tom])

set_option maxHeartbeats 2000000 in
theorem d4_6 : IsOmegaLie (tbr ((l1 ++ [(3, 0, ![0, 0, 0, 1]), (3, 1, ![0, 0, 1, -1])]) : List (Fin 4 × Fin 4 × (Fin 4 → ℂ)))) (tom ([(0, 1, 1)] : List (Fin 4 × Fin 4 × ℂ))) ∧ tom ([(0, 1, 1)] : List (Fin 4 × Fin 4 × ℂ)) ≠ 0 :=
  valid _ _ (fun x y z => by funext i; fin_cases i <;> simp [tbr, tom, l1, l2] <;> ring) 0 1 (by simp [tom])

set_option maxHeartbeats 2000000 in
theorem d4_7 : IsOmegaLie (tbr ((l1 ++ [(3, 0, ![0, 1, 0, 1]), (3, 1, ![0, 0, 1, -1])]) : List (Fin 4 × Fin 4 × (Fin 4 → ℂ)))) (tom ([(0, 1, 1), (3, 0, 1)] : List (Fin 4 × Fin 4 × ℂ))) ∧ tom ([(0, 1, 1), (3, 0, 1)] : List (Fin 4 × Fin 4 × ℂ)) ≠ 0 :=
  valid _ _ (fun x y z => by funext i; fin_cases i <;> simp [tbr, tom, l1, l2] <;> ring) 0 1 (by simp [tom])

set_option maxHeartbeats 2000000 in
theorem d4_8 : IsOmegaLie (tbr (l2 : List (Fin 4 × Fin 4 × (Fin 4 → ℂ)))) (tom ([(0, 2, 1)] : List (Fin 4 × Fin 4 × ℂ))) ∧ tom ([(0, 2, 1)] : List (Fin 4 × Fin 4 × ℂ)) ≠ 0 :=
  valid _ _ (fun x y z => by funext i; fin_cases i <;> simp [tbr, tom, l1, l2] <;> ring) 0 2 (by simp [tom])

set_option maxHeartbeats 2000000 in
theorem d4_9 : IsOmegaLie (tbr ((l2 ++ [(3, 0, ![0, 0, 1, 0])]) : List (Fin 4 × Fin 4 × (Fin 4 → ℂ)))) (tom ([(0, 2, 1)] : List (Fin 4 × Fin 4 × ℂ))) ∧ tom ([(0, 2, 1)] : List (Fin 4 × Fin 4 × ℂ)) ≠ 0 :=
  valid _ _ (fun x y z => by funext i; fin_cases i <;> simp [tbr, tom, l1, l2] <;> ring) 0 2 (by simp [tom])

set_option maxHeartbeats 2000000 in
theorem d4_10 : IsOmegaLie (tbr ((l2 ++ [(3, 0, ![0, 0, 0, 1])]) : List (Fin 4 × Fin 4 × (Fin 4 → ℂ)))) (tom ([(0, 2, 1)] : List (Fin 4 × Fin 4 × ℂ))) ∧ tom ([(0, 2, 1)] : List (Fin 4 × Fin 4 × ℂ)) ≠ 0 :=
  valid _ _ (fun x y z => by funext i; fin_cases i <;> simp [tbr, tom, l1, l2] <;> ring) 0 2 (by simp [tom])

set_option maxHeartbeats 2000000 in
theorem d4_11 : IsOmegaLie (tbr ((l2 ++ [(3, 0, ![0, 0, 1, 1])]) : List (Fin 4 × Fin 4 × (Fin 4 → ℂ)))) (tom ([(0, 2, 1)] : List (Fin 4 × Fin 4 × ℂ))) ∧ tom ([(0, 2, 1)] : List (Fin 4 × Fin 4 × ℂ)) ≠ 0 :=
  valid _ _ (fun x y z => by funext i; fin_cases i <;> simp [tbr, tom, l1, l2] <;> ring) 0 2 (by simp [tom])

set_option maxHeartbeats 2000000 in
theorem d4_12 : IsOmegaLie (tbr ([(0, 1, ![0, 1, 0, 0]), (0, 2, ![0, 1, 1, 0]), (1, 2, ![1, 0, 0, 0]), (3, 0, ![0, 0, 0, -2])] : List (Fin 4 × Fin 4 × (Fin 4 → ℂ)))) (tom ([(1, 2, 2)] : List (Fin 4 × Fin 4 × ℂ))) ∧ tom ([(1, 2, 2)] : List (Fin 4 × Fin 4 × ℂ)) ≠ 0 :=
  valid _ _ (fun x y z => by funext i; fin_cases i <;> simp [tbr, tom, l1, l2] <;> ring) 1 2 (by simp [tom])

set_option maxHeartbeats 2000000 in
theorem d4_E4 (α : ℂ) : IsOmegaLie (tbr (E4 α).1) (tom (E4 α).2) ∧ tom (E4 α).2 ≠ 0 :=
  valid _ _ (fun x y z => by funext i; fin_cases i <;> simp [tbr, tom, l1, E4] <;> ring) 0 1 (by simp [tom, E4])

set_option maxHeartbeats 2000000 in
theorem d4_F4 (α : ℂ) : IsOmegaLie (tbr (F4 α).1) (tom (F4 α).2) ∧ tom (F4 α).2 ≠ 0 :=
  valid _ _ (fun x y z => by funext i; fin_cases i <;> simp [tbr, tom, l1, F4] <;> ring) 0 1 (by simp [tom, F4])

set_option maxHeartbeats 2000000 in
theorem d4_G4 (α : ℂ) : IsOmegaLie (tbr (G4 α).1) (tom (G4 α).2) ∧ tom (G4 α).2 ≠ 0 :=
  valid _ _ (fun x y z => by funext i; fin_cases i <;> simp [tbr, tom, l1, G4] <;> ring) 0 1 (by simp [tom, G4])

set_option maxHeartbeats 2000000 in
theorem d4_H4 (α : ℂ) : IsOmegaLie (tbr (H4 α).1) (tom (H4 α).2) ∧ tom (H4 α).2 ≠ 0 :=
  valid _ _ (fun x y z => by funext i; fin_cases i <;> simp [tbr, tom, l1, H4] <;> ring) 0 1 (by simp [tom, H4])

set_option maxHeartbeats 2000000 in
theorem d4_A4 (α : ℂ) : IsOmegaLie (tbr (A4 α).1) (tom (A4 α).2) ∧ tom (A4 α).2 ≠ 0 :=
  valid _ _ (fun x y z => by funext i; fin_cases i <;> simp [tbr, tom, l1, A4] <;> ring) 1 2 (by simp [tom, A4])

set_option maxHeartbeats 2000000 in
theorem d4_C4 (α : ℂ) (h : α ≠ -1) : IsOmegaLie (tbr (C4 α).1) (tom (C4 α).2) ∧ tom (C4 α).2 ≠ 0 :=
  valid _ _ (fun x y z => by funext i; fin_cases i <;> simp [tbr, tom, l1, C4] <;> ring) 1 2 (by simp [tom, C4]; intro h'; exact h (by linear_combination h'))

theorem tables : ∀ n t, IsTableModel n t → IsOmegaLie (tbr t.1) (tom t.2) ∧ tom t.2 ≠ 0 := by
  intro n t ht
  match n, t, ht with
  | 2, t, ht =>
    simp only [IsTableModel, dim2, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact valid _ _ (fun x y z => by funext i; fin_cases i <;> simp [tbr, tom] <;> ring) 0 1 (by simp [tom])
    · exact valid _ _ (fun x y z => by funext i; fin_cases i <;> simp [tbr, tom] <;> ring) 0 1 (by simp [tom])
  | 3, t, ht =>
    simp only [IsTableModel, dim3, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with (rfl | rfl | rfl) | ⟨α, rfl⟩ | ⟨α, h0, h1, rfl⟩
    · exact valid _ _ (fun x y z => by funext i; fin_cases i <;> simp [tbr, tom] <;> ring) 0 1 (by simp [tom])
    · exact valid _ _ (fun x y z => by funext i; fin_cases i <;> simp [tbr, tom] <;> ring) 0 2 (by simp [tom])
    · exact valid _ _ (fun x y z => by funext i; fin_cases i <;> simp [tbr, tom] <;> ring) 1 2 (by simp [tom])
    · exact valid _ _ (fun x y z => by funext i; fin_cases i <;> simp [tbr, tom, A3] <;> ring) 1 2 (by simp [tom, A3])
    · refine valid _ _ (fun x y z => by funext i; fin_cases i <;> simp [tbr, tom, C3] <;> ring) 1 2 ?_
      simp [tom, C3]; intro h; exact h1 (by linear_combination h)
  | 4, t, ht =>
    simp only [IsTableModel, dim4, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
      ⟨α, h0, h1, rfl | rfl⟩ | ⟨α, rfl | rfl | rfl⟩ | ⟨α, h0, h1, rfl⟩
    exacts [d4_0, d4_1, d4_2, d4_3, d4_4, d4_5, d4_6, d4_7, d4_8, d4_9, d4_10, d4_11, d4_12,
      d4_E4 α, d4_F4 α, d4_G4 α, d4_H4 α, d4_A4 α, d4_C4 α h1]
  | 0, _, ht => exact ht.elim
  | 1, _, ht => exact ht.elim
  | n + 5, _, ht => exact ht.elim

end OMA.P_arxiv_2211_09026_c2

-- part q2
namespace OMA.P_arxiv_2211_09026_c2



theorem om3_ok (m : ℕ) : IsOmegaLie (fun _ _ => (0 : E3 m)) om3 → True := fun _ => trivial

theorem om3_ne (m : ℕ) : (om3 : E3 m → E3 m → ℂ) ≠ 0 := by
  intro h; have := congrFun (congrFun h (0, 1, 0, 0)) (0, 0, 1, 0); simp [om3] at this

theorem om2_ne (m : ℕ) : (om2 : E2 m → E2 m → ℂ) ≠ 0 := by
  intro h; have := congrFun (congrFun h (0, 1, 0)) (0, 0, 1); simp [om2] at this

theorem om3_lin (m : ℕ) : (∀ x : E3 m, IsLinearMap ℂ (om3 x)) ∧
    (∀ y : E3 m, IsLinearMap ℂ (fun x => om3 x y)) ∧ ∀ x : E3 m, om3 x x = 0 := by
  refine ⟨fun x => ⟨fun a b => ?_, fun c a => ?_⟩, fun y => ⟨fun a b => ?_, fun c a => ?_⟩, fun x => ?_⟩ <;>
    simp only [om3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

theorem om2_lin (m : ℕ) : (∀ x : E2 m, IsLinearMap ℂ (om2 x)) ∧
    (∀ y : E2 m, IsLinearMap ℂ (fun x => om2 x y)) ∧ ∀ x : E2 m, om2 x x = 0 := by
  refine ⟨fun x => ⟨fun a b => ?_, fun c a => ?_⟩, fun y => ⟨fun a b => ?_, fun c a => ?_⟩, fun x => ?_⟩ <;>
    simp only [om2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

theorem mk3 {m : ℕ} (B : E3 m → E3 m → E3 m)
    (h1 : ∀ x a b, B x (a + b) = B x a + B x b) (h2 : ∀ x (c : ℂ) a, B x (c • a) = c • B x a)
    (h3 : ∀ y a b, B (a + b) y = B a y + B b y) (h4 : ∀ y (c : ℂ) a, B (c • a) y = c • B a y)
    (h5 : ∀ x, B x x = 0)
    (hj : ∀ x y z, B (B x y) z + B (B y z) x + B (B z x) y = om3 x y • z + om3 y z • x + om3 z x • y) :
    IsOmegaLie B om3 ∧ (om3 : E3 m → E3 m → ℂ) ≠ 0 :=
  ⟨⟨fun x => ⟨h1 x, fun c a => h2 x c a⟩, fun y => ⟨h3 y, fun c a => h4 y c a⟩, (om3_lin m).1,
    (om3_lin m).2.1, h5, (om3_lin m).2.2, hj⟩, om3_ne m⟩

theorem mk2 {m : ℕ} (B : E2 m → E2 m → E2 m)
    (h1 : ∀ x a b, B x (a + b) = B x a + B x b) (h2 : ∀ x (c : ℂ) a, B x (c • a) = c • B x a)
    (h3 : ∀ y a b, B (a + b) y = B a y + B b y) (h4 : ∀ y (c : ℂ) a, B (c • a) y = c • B a y)
    (h5 : ∀ x, B x x = 0)
    (hj : ∀ x y z, B (B x y) z + B (B y z) x + B (B z x) y = om2 x y • z + om2 y z • x + om2 z x • y) :
    IsOmegaLie B om2 ∧ (om2 : E2 m → E2 m → ℂ) ≠ 0 :=
  ⟨⟨fun x => ⟨h1 x, fun c a => h2 x c a⟩, fun y => ⟨h3 y, fun c a => h4 y c a⟩, (om2_lin m).1,
    (om2_lin m).2.1, h5, (om2_lin m).2.2, hj⟩, om2_ne m⟩

theorem np2_ok {m : ℕ} (G : Matrix (Fin m) (Fin m) ℂ) (h₁ h₂ h₃ : Fin m → ℂ) (b₂ d₁ : ℂ)
    (hc : (G + d₁ • 1) *ᵥ (h₁ - b₂ • h₂) = 0) :
    IsOmegaLie (NP2 (b₂ • G) G h₁ h₂ h₃ b₂ d₁) om3 ∧ (om3 : E3 m → E3 m → ℂ) ≠ 0 := by
  refine mk3 _ (fun x a b => by (simp only [NP2, NP3, P2, NP4, pq, om3, Prod.mk_add_mk, Prod.smul_mk, Prod.mk.injEq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, dotProduct_smul, smul_mulVec, Prod.fst_zero, Prod.snd_zero, Prod.mk_eq_zero, Prod.fst_sub, Prod.snd_sub]; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | module | ring)) (fun x c a => by (simp only [NP2, NP3, P2, NP4, pq, om3, Prod.mk_add_mk, Prod.smul_mk, Prod.mk.injEq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, dotProduct_smul, smul_mulVec, Prod.fst_zero, Prod.snd_zero, Prod.mk_eq_zero, Prod.fst_sub, Prod.snd_sub]; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | module | ring)) (fun x a b => by (simp only [NP2, NP3, P2, NP4, pq, om3, Prod.mk_add_mk, Prod.smul_mk, Prod.mk.injEq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, dotProduct_smul, smul_mulVec, Prod.fst_zero, Prod.snd_zero, Prod.mk_eq_zero, Prod.fst_sub, Prod.snd_sub]; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | module | ring))
    (fun x c a => by (simp only [NP2, NP3, P2, NP4, pq, om3, Prod.mk_add_mk, Prod.smul_mk, Prod.mk.injEq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, dotProduct_smul, smul_mulVec, Prod.fst_zero, Prod.snd_zero, Prod.mk_eq_zero, Prod.fst_sub, Prod.snd_sub]; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | module | ring)) (fun x => by (simp only [NP2, NP3, P2, NP4, pq, om3, Prod.mk_add_mk, Prod.smul_mk, Prod.mk.injEq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, dotProduct_smul, smul_mulVec, Prod.fst_zero, Prod.snd_zero, Prod.mk_eq_zero, Prod.fst_sub, Prod.snd_sub]; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | module | ring)) ?_
  intro x y z
  obtain ⟨hx, x1, x2, x3⟩ := x
  obtain ⟨hy, y1, y2, y3⟩ := y
  obtain ⟨hz, z1, z2, z3⟩ := z
  have hc' : G *ᵥ h₁ = b₂ • G *ᵥ h₂ - d₁ • h₁ + (b₂ * d₁) • h₂ := by
    simp only [add_mulVec, mulVec_sub, smul_mulVec, one_mulVec, mulVec_smul] at hc
    linear_combination (norm := module) hc
  simp only [NP2, pq, om3, Prod.mk_add_mk, Prod.smul_mk, Prod.mk.injEq, smul_eq_mul,
    mulVec_add, mulVec_sub, mulVec_smul, smul_mulVec]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hc']; module
  all_goals ring

theorem np3_ok {m : ℕ} (F : Matrix (Fin m) (Fin m) ℂ) (h₁ h₂ h₃ : Fin m → ℂ) (b₂ d₂ : ℂ)
    (hc : F *ᵥ h₂ = d₂ • h₂) :
    IsOmegaLie (NP3 F h₁ h₂ h₃ b₂ d₂) om3 ∧ (om3 : E3 m → E3 m → ℂ) ≠ 0 := by
  refine mk3 _ (fun x a b => by (simp only [NP2, NP3, P2, NP4, pq, om3, Prod.mk_add_mk, Prod.smul_mk, Prod.mk.injEq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, dotProduct_smul, smul_mulVec, Prod.fst_zero, Prod.snd_zero, Prod.mk_eq_zero, Prod.fst_sub, Prod.snd_sub]; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | module | ring)) (fun x c a => by (simp only [NP2, NP3, P2, NP4, pq, om3, Prod.mk_add_mk, Prod.smul_mk, Prod.mk.injEq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, dotProduct_smul, smul_mulVec, Prod.fst_zero, Prod.snd_zero, Prod.mk_eq_zero, Prod.fst_sub, Prod.snd_sub]; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | module | ring)) (fun x a b => by (simp only [NP2, NP3, P2, NP4, pq, om3, Prod.mk_add_mk, Prod.smul_mk, Prod.mk.injEq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, dotProduct_smul, smul_mulVec, Prod.fst_zero, Prod.snd_zero, Prod.mk_eq_zero, Prod.fst_sub, Prod.snd_sub]; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | module | ring))
    (fun x c a => by (simp only [NP2, NP3, P2, NP4, pq, om3, Prod.mk_add_mk, Prod.smul_mk, Prod.mk.injEq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, dotProduct_smul, smul_mulVec, Prod.fst_zero, Prod.snd_zero, Prod.mk_eq_zero, Prod.fst_sub, Prod.snd_sub]; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | module | ring)) (fun x => by (simp only [NP2, NP3, P2, NP4, pq, om3, Prod.mk_add_mk, Prod.smul_mk, Prod.mk.injEq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, dotProduct_smul, smul_mulVec, Prod.fst_zero, Prod.snd_zero, Prod.mk_eq_zero, Prod.fst_sub, Prod.snd_sub]; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | module | ring)) ?_
  intro x y z
  obtain ⟨hx, x1, x2, x3⟩ := x
  obtain ⟨hy, y1, y2, y3⟩ := y
  obtain ⟨hz, z1, z2, z3⟩ := z
  simp only [NP3, pq, om3, Prod.mk_add_mk, Prod.smul_mk, Prod.mk.injEq, smul_eq_mul,
    mulVec_add, mulVec_sub, mulVec_smul, smul_mulVec]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hc]; module
  all_goals ring

theorem p2_ok {m : ℕ} (h₁ h₂ h₃ : Fin m → ℂ) (b₁ b₂ c₁ : ℂ) (hc : b₁ + c₁ + 1 = 0) :
    IsOmegaLie (P2 h₁ h₂ h₃ b₁ b₂ c₁) om3 ∧ (om3 : E3 m → E3 m → ℂ) ≠ 0 := by
  refine mk3 _ (fun x a b => by (simp only [NP2, NP3, P2, NP4, pq, om3, Prod.mk_add_mk, Prod.smul_mk, Prod.mk.injEq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, dotProduct_smul, smul_mulVec, Prod.fst_zero, Prod.snd_zero, Prod.mk_eq_zero, Prod.fst_sub, Prod.snd_sub]; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | module | ring)) (fun x c a => by (simp only [NP2, NP3, P2, NP4, pq, om3, Prod.mk_add_mk, Prod.smul_mk, Prod.mk.injEq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, dotProduct_smul, smul_mulVec, Prod.fst_zero, Prod.snd_zero, Prod.mk_eq_zero, Prod.fst_sub, Prod.snd_sub]; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | module | ring)) (fun x a b => by (simp only [NP2, NP3, P2, NP4, pq, om3, Prod.mk_add_mk, Prod.smul_mk, Prod.mk.injEq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, dotProduct_smul, smul_mulVec, Prod.fst_zero, Prod.snd_zero, Prod.mk_eq_zero, Prod.fst_sub, Prod.snd_sub]; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | module | ring))
    (fun x c a => by (simp only [NP2, NP3, P2, NP4, pq, om3, Prod.mk_add_mk, Prod.smul_mk, Prod.mk.injEq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, dotProduct_smul, smul_mulVec, Prod.fst_zero, Prod.snd_zero, Prod.mk_eq_zero, Prod.fst_sub, Prod.snd_sub]; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | module | ring)) (fun x => by (simp only [NP2, NP3, P2, NP4, pq, om3, Prod.mk_add_mk, Prod.smul_mk, Prod.mk.injEq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, dotProduct_smul, smul_mulVec, Prod.fst_zero, Prod.snd_zero, Prod.mk_eq_zero, Prod.fst_sub, Prod.snd_sub]; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | module | ring)) ?_
  intro x y z
  obtain ⟨hx, x1, x2, x3⟩ := x
  obtain ⟨hy, y1, y2, y3⟩ := y
  obtain ⟨hz, z1, z2, z3⟩ := z
  have hc1 : c₁ = -1 - b₁ := by linear_combination hc
  subst hc1
  simp only [P2, pq, om3, Prod.mk_add_mk, Prod.smul_mk, Prod.mk.injEq, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · module
  all_goals ring

theorem np4_ok {m : ℕ} (F : Matrix (Fin m) (Fin m) ℂ) (l h₃ h₄ : Fin m → ℂ) (c₂ d₁ : ℂ) :
    IsOmegaLie (NP4 F l h₃ h₄ c₂ d₁) om3 ∧ (om3 : E3 m → E3 m → ℂ) ≠ 0 := by
  refine mk3 _ (fun x a b => by (simp only [NP2, NP3, P2, NP4, pq, om3, Prod.mk_add_mk, Prod.smul_mk, Prod.mk.injEq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, dotProduct_smul, smul_mulVec, Prod.fst_zero, Prod.snd_zero, Prod.mk_eq_zero, Prod.fst_sub, Prod.snd_sub]; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | module | ring)) (fun x c a => by (simp only [NP2, NP3, P2, NP4, pq, om3, Prod.mk_add_mk, Prod.smul_mk, Prod.mk.injEq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, dotProduct_smul, smul_mulVec, Prod.fst_zero, Prod.snd_zero, Prod.mk_eq_zero, Prod.fst_sub, Prod.snd_sub]; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | module | ring)) (fun x a b => by (simp only [NP2, NP3, P2, NP4, pq, om3, Prod.mk_add_mk, Prod.smul_mk, Prod.mk.injEq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, dotProduct_smul, smul_mulVec, Prod.fst_zero, Prod.snd_zero, Prod.mk_eq_zero, Prod.fst_sub, Prod.snd_sub]; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | module | ring))
    (fun x c a => by (simp only [NP2, NP3, P2, NP4, pq, om3, Prod.mk_add_mk, Prod.smul_mk, Prod.mk.injEq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, dotProduct_smul, smul_mulVec, Prod.fst_zero, Prod.snd_zero, Prod.mk_eq_zero, Prod.fst_sub, Prod.snd_sub]; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | module | ring)) (fun x => by (simp only [NP2, NP3, P2, NP4, pq, om3, Prod.mk_add_mk, Prod.smul_mk, Prod.mk.injEq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, dotProduct_smul, smul_mulVec, Prod.fst_zero, Prod.snd_zero, Prod.mk_eq_zero, Prod.fst_sub, Prod.snd_sub]; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | module | ring)) ?_
  intro x y z
  obtain ⟨hx, x1, x2, x3⟩ := x
  obtain ⟨hy, y1, y2, y3⟩ := y
  obtain ⟨hz, z1, z2, z3⟩ := z
  simp only [NP4, pq, om3, Prod.mk_add_mk, Prod.smul_mk, Prod.mk.injEq, smul_eq_mul,
    mulVec_add, mulVec_sub, mulVec_smul, smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · module
  all_goals ring

theorem np1_ok {m : ℕ} (F G : Matrix (Fin m) (Fin m) ℂ) (h₁ : Fin m → ℂ)
    (hc : (F - 1) * G - G * (F - 1) = F - 1) :
    IsOmegaLie (NP1 F G h₁) om2 ∧ (om2 : E2 m → E2 m → ℂ) ≠ 0 := by
  refine mk2 _ (fun x a b => by (simp only [NP1, P1, om2, Prod.mk_add_mk, Prod.smul_mk, Prod.mk.injEq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mulVec_add, mulVec_sub, mulVec_smul, smul_mulVec, Pi.add_apply, Pi.smul_apply, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Prod.mk_eq_zero]; refine ⟨?_, ?_, ?_⟩ <;> first | trivial | module | ring)) (fun x c a => by (simp only [NP1, P1, om2, Prod.mk_add_mk, Prod.smul_mk, Prod.mk.injEq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mulVec_add, mulVec_sub, mulVec_smul, smul_mulVec, Pi.add_apply, Pi.smul_apply, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Prod.mk_eq_zero]; refine ⟨?_, ?_, ?_⟩ <;> first | trivial | module | ring)) (fun x a b => by (simp only [NP1, P1, om2, Prod.mk_add_mk, Prod.smul_mk, Prod.mk.injEq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mulVec_add, mulVec_sub, mulVec_smul, smul_mulVec, Pi.add_apply, Pi.smul_apply, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Prod.mk_eq_zero]; refine ⟨?_, ?_, ?_⟩ <;> first | trivial | module | ring))
    (fun x c a => by (simp only [NP1, P1, om2, Prod.mk_add_mk, Prod.smul_mk, Prod.mk.injEq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mulVec_add, mulVec_sub, mulVec_smul, smul_mulVec, Pi.add_apply, Pi.smul_apply, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Prod.mk_eq_zero]; refine ⟨?_, ?_, ?_⟩ <;> first | trivial | module | ring)) (fun x => by (simp only [NP1, P1, om2, Prod.mk_add_mk, Prod.smul_mk, Prod.mk.injEq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mulVec_add, mulVec_sub, mulVec_smul, smul_mulVec, Pi.add_apply, Pi.smul_apply, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Prod.mk_eq_zero]; refine ⟨?_, ?_, ?_⟩ <;> first | trivial | module | ring)) ?_
  have hc' : ∀ h : Fin m → ℂ, F *ᵥ (G *ᵥ h) = G *ᵥ (F *ᵥ h) + F *ᵥ h - h := by
    intro h
    have e : F * G = G * F + F - 1 := by
      have := hc; simp only [sub_mul, mul_sub, one_mul, mul_one] at this
      linear_combination (norm := abel) this
    rw [mulVec_mulVec, e, sub_mulVec, add_mulVec, ← mulVec_mulVec, one_mulVec]
  intro x y z
  obtain ⟨hx, x1, x2⟩ := x
  obtain ⟨hy, y1, y2⟩ := y
  obtain ⟨hz, z1, z2⟩ := z
  simp only [NP1, om2, Prod.mk_add_mk, Prod.smul_mk, Prod.mk.injEq, smul_eq_mul,
    mulVec_add, mulVec_sub, mulVec_smul, hc']
  refine ⟨?_, ?_, ?_⟩
  · module
  all_goals ring

theorem p1_ok {m : ℕ} (a : ℂ) (h₁ h₂ : Fin m → ℂ) (i0 : Fin m) (ha : a ≠ 0) (h0 : h₂ i0 = 0) :
    IsOmegaLie (P1 a h₁ h₂ i0) om2 ∧ (om2 : E2 m → E2 m → ℂ) ≠ 0 := by
  refine mk2 _ (fun x a b => by (simp only [NP1, P1, om2, Prod.mk_add_mk, Prod.smul_mk, Prod.mk.injEq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mulVec_add, mulVec_sub, mulVec_smul, smul_mulVec, Pi.add_apply, Pi.smul_apply, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Prod.mk_eq_zero]; refine ⟨?_, ?_, ?_⟩ <;> first | trivial | module | ring)) (fun x c a => by (simp only [NP1, P1, om2, Prod.mk_add_mk, Prod.smul_mk, Prod.mk.injEq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mulVec_add, mulVec_sub, mulVec_smul, smul_mulVec, Pi.add_apply, Pi.smul_apply, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Prod.mk_eq_zero]; refine ⟨?_, ?_, ?_⟩ <;> first | trivial | module | ring)) (fun x a b => by (simp only [NP1, P1, om2, Prod.mk_add_mk, Prod.smul_mk, Prod.mk.injEq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mulVec_add, mulVec_sub, mulVec_smul, smul_mulVec, Pi.add_apply, Pi.smul_apply, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Prod.mk_eq_zero]; refine ⟨?_, ?_, ?_⟩ <;> first | trivial | module | ring))
    (fun x c a => by (simp only [NP1, P1, om2, Prod.mk_add_mk, Prod.smul_mk, Prod.mk.injEq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mulVec_add, mulVec_sub, mulVec_smul, smul_mulVec, Pi.add_apply, Pi.smul_apply, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Prod.mk_eq_zero]; refine ⟨?_, ?_, ?_⟩ <;> first | trivial | module | ring)) (fun x => by (simp only [NP1, P1, om2, Prod.mk_add_mk, Prod.smul_mk, Prod.mk.injEq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mulVec_add, mulVec_sub, mulVec_smul, smul_mulVec, Pi.add_apply, Pi.smul_apply, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Prod.mk_eq_zero]; refine ⟨?_, ?_, ?_⟩ <;> first | trivial | module | ring)) ?_
  intro x y z
  obtain ⟨hx, x1, x2⟩ := x
  obtain ⟨hy, y1, y2⟩ := y
  obtain ⟨hz, z1, z2⟩ := z
  simp only [P1, om2, Prod.mk_add_mk, Prod.smul_mk, Prod.mk.injEq, smul_eq_mul, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, h0]
  refine ⟨?_, ?_, ?_⟩
  · match_scalars <;> field_simp <;> ring
  all_goals field_simp; ring

end OMA.P_arxiv_2211_09026_c2

-- part q3
namespace OMA.P_arxiv_2211_09026_c2

theorem models2 : ∀ m B, IsModel2 m B → IsOmegaLie B om2 ∧ (om2 : E2 m → E2 m → ℂ) ≠ 0 := by
  rintro m B (⟨F, G, h₁, rfl, -, -, hc⟩ | ⟨a, h₁, h₂, i0, ha, h0, rfl⟩)
  · exact np1_ok F G h₁ hc
  · exact p1_ok a h₁ h₂ i0 ha h0

theorem models3 : ∀ m B, IsModel3 m B → IsOmegaLie B om3 ∧ (om3 : E3 m → E3 m → ℂ) ≠ 0 := by
  rintro m B (⟨F, G, h₁, h₂, h₃, b₂, d₁, rfl, rfl, hc⟩ | ⟨F, h₁, h₂, h₃, b₂, d₂, rfl, hc⟩ |
    ⟨h₁, h₂, h₃, b₁, b₂, c₁, rfl, -, -, hc⟩ | ⟨F, l, h₃, h₄, c₂, d₁, rfl, -⟩)
  · exact np2_ok G h₁ h₂ h₃ b₂ d₁ hc
  · exact np3_ok F h₁ h₂ h₃ b₂ d₂ hc
  · exact p2_ok h₁ h₂ h₃ b₁ b₂ c₁ hc
  · exact np4_ok F l h₃ h₄ c₂ d₁

end OMA.P_arxiv_2211_09026_c2

-- part q4
namespace OMA.P_arxiv_2211_09026_c2

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The table bracket as a bilinear map. -/
def tbrL {n : ℕ} (l : List (Fin n × Fin n × (Fin n → ℂ))) :
    (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
  LinearMap.mk₂ ℂ (tbr l) (fun a b u => (tbr_add l u a b).2) (fun c a u => (tbr_smul l u a c).2)
    (fun u a b => (tbr_add l u a b).1) (fun c u a => (tbr_smul l u a c).1)

def tomL {n : ℕ} (l : List (Fin n × Fin n × ℂ)) : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (tom l) (fun a b u => (tom_add l u a b).2) (fun c a u => (tom_smul l u a c).2)
    (fun u a b => (tom_add l u a b).1) (fun c u a => (tom_smul l u a c).1)

/-- The bracket of an ω-Lie algebra as a bilinear map. -/
def BL {B : V → V → V} {ω : V → V → ℂ} (h : IsOmegaLie B ω) : V →ₗ[ℂ] V →ₗ[ℂ] V :=
  LinearMap.mk₂ ℂ B (fun a b u => (h.2.1 u).map_add a b) (fun c a u => (h.2.1 u).map_smul c a)
    (fun u a b => (h.1 u).map_add a b) (fun c u a => (h.1 u).map_smul c a)

def ωL {B : V → V → V} {ω : V → V → ℂ} (h : IsOmegaLie B ω) : V →ₗ[ℂ] V →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ ω (fun a b u => ((oLwr h) u).map_add a b) (fun c a u => ((oLwr h) u).map_smul c a)
    (fun u a b => (h.2.2.1 u).map_add a b) (fun c u a => (h.2.2.1 u).map_smul c a)

theorem iso_of_basis {n : ℕ} {B : V → V → V} {ω : V → V → ℂ} (h : IsOmegaLie B ω)
    (f : Module.Basis (Fin n) ℂ V) (l : List (Fin n × Fin n × (Fin n → ℂ)))
    (wl : List (Fin n × Fin n × ℂ))
    (hB : ∀ i j, f.equivFun (B (f i) (f j)) = tbr l (Pi.single i 1) (Pi.single j 1))
    (hω : ∀ i j, ω (f i) (f j) = tom wl (Pi.single i 1) (Pi.single j 1)) :
    IsIso B ω (tbr l) (tom wl) := by
  refine ⟨f.equivFun, fun x y => ⟨?_, ?_⟩⟩
  · have : (BL h).compr₂ f.equivFun.toLinearMap =
        (tbrL l).compl₁₂ f.equivFun.toLinearMap f.equivFun.toLinearMap := by
      refine f.ext fun i => f.ext fun j => ?_
      simp [BL, tbrL, hB, Finsupp.single_eq_pi_single]
    exact congrArg (fun F => F x y) this
  · have : ωL h = (tomL wl).compl₁₂ f.equivFun.toLinearMap f.equivFun.toLinearMap := by
      refine f.ext fun i => f.ext fun j => ?_
      simp [ωL, tomL, hω, Finsupp.single_eq_pi_single]
    exact (congrArg (fun F => F x y) this).symm

end OMA.P_arxiv_2211_09026_c2

-- part q5
namespace OMA.P_arxiv_2211_09026_c2

variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem B_anti {B : V → V → V} {ω : V → V → ℂ} (h : IsOmegaLie B ω) (x y : V) :
    B y x = -B x y := by
  have := (oLBB h) (x + y)
  rw [(h.1 (x + y)).map_add, (h.2.1 x).map_add, (h.2.1 y).map_add, (oLBB h) x,
    (oLBB h) y] at this
  linear_combination (norm := abel) this

theorem ω_anti {B : V → V → V} {ω : V → V → ℂ} (h : IsOmegaLie B ω) (x y : V) :
    ω y x = -ω x y := by
  have := (oLww h) (x + y)
  rw [(h.2.2.1 (x + y)).map_add, ((oLwr h) x).map_add, ((oLwr h) y).map_add,
    (oLww h) x, (oLww h) y] at this
  linear_combination this

theorem Bsl {B : V → V → V} {ω : V → V → ℂ} (h : IsOmegaLie B ω) (s : ℂ) (x y : V) :
    B (s • x) y = s • B x y := (h.2.1 y).map_smul s x
theorem Bsr {B : V → V → V} {ω : V → V → ℂ} (h : IsOmegaLie B ω) (s : ℂ) (x y : V) :
    B x (s • y) = s • B x y := (h.1 x).map_smul s y
theorem Bal {B : V → V → V} {ω : V → V → ℂ} (h : IsOmegaLie B ω) (x x' y : V) :
    B (x + x') y = B x y + B x' y := (h.2.1 y).map_add x x'
theorem Bar {B : V → V → V} {ω : V → V → ℂ} (h : IsOmegaLie B ω) (x y y' : V) :
    B x (y + y') = B x y + B x y' := (h.1 x).map_add y y'
theorem Bnl {B : V → V → V} {ω : V → V → ℂ} (h : IsOmegaLie B ω) (x y : V) :
    B (-x) y = -B x y := by rw [← neg_one_smul ℂ x, Bsl h, neg_one_smul]
theorem Bnr {B : V → V → V} {ω : V → V → ℂ} (h : IsOmegaLie B ω) (x y : V) :
    B x (-y) = -B x y := by rw [← neg_one_smul ℂ y, Bsr h, neg_one_smul]
theorem ωsl {B : V → V → V} {ω : V → V → ℂ} (h : IsOmegaLie B ω) (s : ℂ) (x y : V) :
    ω (s • x) y = s * ω x y := ((oLwr h) y).map_smul s x
theorem ωsr {B : V → V → V} {ω : V → V → ℂ} (h : IsOmegaLie B ω) (s : ℂ) (x y : V) :
    ω x (s • y) = s * ω x y := (h.2.2.1 x).map_smul s y
theorem ωal {B : V → V → V} {ω : V → V → ℂ} (h : IsOmegaLie B ω) (x x' y : V) :
    ω (x + x') y = ω x y + ω x' y := ((oLwr h) y).map_add x x'
theorem ωar {B : V → V → V} {ω : V → V → ℂ} (h : IsOmegaLie B ω) (x y y' : V) :
    ω x (y + y') = ω x y + ω x y' := (h.2.2.1 x).map_add y y'
theorem ωnl {B : V → V → V} {ω : V → V → ℂ} (h : IsOmegaLie B ω) (x y : V) :
    ω (-x) y = -ω x y := by rw [← neg_one_smul ℂ x, ωsl h]; ring
theorem ωnr {B : V → V → V} {ω : V → V → ℂ} (h : IsOmegaLie B ω) (x y : V) :
    ω x (-y) = -ω x y := by rw [← neg_one_smul ℂ y, ωsr h]; ring

theorem iso2 {B : V → V → V} {ω : V → V → ℂ} (h : IsOmegaLie B ω) (f : Module.Basis (Fin 2) ℂ V)
    (v : Fin 2 → ℂ) (r : ℂ) (hB : f.equivFun (B (f 0) (f 1)) = v) (hω : ω (f 0) (f 1) = r) :
    IsIso B ω (tbr [(0, 1, v)]) (tom [(0, 1, r)]) := by
  refine iso_of_basis h f _ _ (fun i j => ?_) (fun i j => ?_)
  · fin_cases i <;> fin_cases j
    · simp [(oLBB h), tbr]
    · simp [hB, tbr]
    · simp [B_anti h (f 0) (f 1), tbr]; simpa using hB
    · simp [(oLBB h), tbr]
  · fin_cases i <;> fin_cases j
    · simp [(oLww h), tom]
    · simp [hω, tom]
    · simp [ω_anti h (f 0) (f 1), hω, tom]
    · simp [(oLww h), tom]

theorem ω01_ne {B : V → V → V} {ω : V → V → ℂ} (h : IsOmegaLie B ω) (hω : ω ≠ 0)
    (b : Module.Basis (Fin 2) ℂ V) : ω (b 0) (b 1) ≠ 0 := by
  intro h0; apply hω
  have : ωL h = 0 := by
    refine b.ext fun i => b.ext fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [ωL, h0, ω_anti h (b 0) (b 1), (oLww h)]
  funext x y; exact congrArg (fun F => F x y) this

theorem dim2_complete (B : V → V → V) (ω : V → V → ℂ) [FiniteDimensional ℂ V]
    (h : IsOmegaLie B ω) (hω : ω ≠ 0) (h2 : Module.finrank ℂ V = 2) :
    ∃ t, IsTableModel 2 t ∧ IsIso B ω (tbr t.1) (tom t.2) := by
  let b := Module.finBasisOfFinrankEq ℂ V h2
  set w := ω (b 0) (b 1) with hw
  have w0 : w ≠ 0 := ω01_ne h hω b
  set c := B (b 0) (b 1) with hc
  by_cases hc0 : c = 0
  · let f := b.unitsSMul ![Units.mk0 w⁻¹ (inv_ne_zero w0), 1]
    refine ⟨([], [(0, 1, 1)]), by simp [IsTableModel, dim2], ?_⟩
    have := iso2 h f 0 1 ?_ ?_
    · have e : tbr ([(0, 1, 0)] : List (Fin 2 × Fin 2 × (Fin 2 → ℂ))) = tbr [] := by
        funext u w; simp [tbr]
      simpa [e] using this
    · simp [f, Module.Basis.unitsSMul_apply, (h.1 _).map_smul, (h.2.1 _).map_smul, ← hc, hc0]
    · simp [f, Module.Basis.unitsSMul_apply, (h.2.2.1 _).map_smul, ((oLwr h) _).map_smul, ← hw, w0]
  · have hcs := b.sum_repr c
    rw [Fin.sum_univ_two] at hcs
    have key : ∀ u0 : V, B u0 c = c → ω u0 c = w → LinearIndependent ℂ ![u0, c] →
        IsIso B ω (tbr [(0, 1, ![0, 1])]) (tom [(0, 1, 1)]) := by
      intro u0 hb hw' li
      have li' : LinearIndependent ℂ ![u0, w⁻¹ • c] := by
        rw [LinearIndependent.pair_iff] at li ⊢
        intro s t hst
        have := li s (t * w⁻¹) (by rw [mul_smul]; exact hst)
        exact ⟨this.1, by simpa [w0] using this.2⟩
      let f := basisOfLinearIndependentOfCardEqFinrank li' (by simp [h2])
      refine iso2 h f _ _ ?_ ?_
      · have e1 : B (f 0) (f 1) = f 1 := by
          simp [f, (h.1 _).map_smul, hb]
        rw [e1]; simp [Module.Basis.equivFun_self]; funext i; fin_cases i <;> simp
      · simp [f, (h.2.2.1 _).map_smul, hw', w0]
    refine ⟨([(0, 1, ![0, 1])], [(0, 1, 1)]), by simp [IsTableModel, dim2], ?_⟩
    set c0 := b.repr c 0
    set c1 := b.repr c 1
    by_cases h1 : c1 = 0
    · have h0 : c0 ≠ 0 := by
        intro h0; apply hc0; rw [← hcs, h0, h1]; simp
      refine key (-(c0⁻¹) • b 1) ?_ ?_ ?_
      · conv_lhs => rw [← hcs]
        simp [Bsl h, Bsr h, Bnl h, Bar h, h1, B_anti h (b 0) (b 1), ← hc, h0]
      · conv_lhs => rw [← hcs]
        simp [ωsl h, ωsr h, ωnl h, ωar h, h1, ω_anti h (b 0) (b 1), ← hw, h0, (oLww h)]
      · rw [LinearIndependent.pair_iff]; intro s t hst
        rw [← hcs, h1] at hst
        have := congrArg b.repr hst
        have e0 := congrFun (congrArg (⇑) this) 0
        have e1 := congrFun (congrArg (⇑) this) 1
        simp at e0 e1
        exact ⟨e1.resolve_right h0, e0.resolve_right h0⟩
    · refine key (c1⁻¹ • b 0) ?_ ?_ ?_
      · conv_lhs => rw [← hcs]
        simp [Bsl h, Bsr h, Bar h, ← hc, h1, (oLBB h)]
      · conv_lhs => rw [← hcs]
        simp [ωsl h, ωsr h, ωar h, ← hw, h1, (oLww h)]
      · rw [LinearIndependent.pair_iff]; intro s t hst
        rw [← hcs] at hst
        have := congrArg b.repr hst
        have e0 := congrFun (congrArg (⇑) this) 0
        have e1 := congrFun (congrArg (⇑) this) 1
        simp at e0 e1
        have ht := e1.resolve_right h1
        subst ht
        simp [h1] at e0
        exact ⟨e0, rfl⟩

end OMA.P_arxiv_2211_09026_c2

-- part D5.lean
namespace OMA.P_arxiv_2211_09026_c2
namespace D5

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {B : V → V → V} {ω : V → V → ℂ} (h : IsOmegaLie B ω)
theorem jac (h : IsOmegaLie B ω) (x y z : V) :
    B (B x y) z + B (B y z) x + B (B z x) y =
    ω x y • z + ω y z • x + ω z x • y := by
  obtain ⟨_, _, _, _, _, _, hj⟩ := h
  exact hj x y z

theorem negLeft (h : IsOmegaLie B ω) (x y : V) : B (-x) y = -B x y := by
  rw [← neg_one_smul ℂ x, (h.2.1 y).map_smul, neg_one_smul]

theorem negForm (h : IsOmegaLie B ω) (x y : V) : ω (-x) y = -ω x y := by
  obtain ⟨_, _, _, l, _⟩ := h
  rw [← neg_one_smul ℂ x, (l y).map_smul, neg_one_smul]

theorem stepFour (h : IsOmegaLie B ω) (x y z t : V) :
    B (B (B z t) x) y - B (B (B z t) y) x - B (B (B x y) t) z -
      B (B (B y z) x) t - B (B (B z x) y) t =
    ω (B z t) x • y - ω (B z t) y • x + ω (B x y) z • t - ω (B x y) t • z +
      ω z t • B x y - ω y z • B x t - ω z x • B y t := by
  have a := jac h x y (B z t)
  have b := jac h (B x y) z t
  have c := congrArg (fun v => B v t) (jac h x y z)
  change B _ t = B _ t at c
  rw [B_anti h (B z t) y, negLeft h, ω_anti h (B z t) y] at a
  rw [B_anti h (B x y) (B z t), B_anti h (B x y) t, negLeft h,
    ω_anti h (B x y) t] at b
  simp only [(h.2.1 t).map_add, (h.2.1 t).map_smul] at c
  linear_combination (norm := module) a + b - c

def dw (B : V → V → V) (ω : V → V → ℂ) (x y z : V) : ℂ :=
  ω (B x y) z + ω (B z x) y + ω (B y z) x

theorem four (h : IsOmegaLie B ω) (x y z t : V) :
    ω z t • B x y + ω t y • B x z + ω y z • B x t +
      ω x t • B y z + ω z x • B y t + ω x y • B z t =
    dw B ω t z y • x + dw B ω z t x • y + dw B ω y x t • z + dw B ω x y z • t := by
  have a := stepFour h x y z t
  have b := stepFour h y t z x
  have c := stepFour h t x z y
  have d := congrArg (fun v => B v z) (jac h x y t)
  change B _ z = B _ z at d
  simp only [(h.2.1 z).map_add, (h.2.1 z).map_smul] at d
  simp only [dw, B_anti h z t, B_anti h y z, B_anti h x t, B_anti h x y,
    B_anti h x z, B_anti h y t, ω_anti h z t, ω_anti h y z, ω_anti h x t,
    ω_anti h x y, ω_anti h x z, ω_anti h y t, negLeft h, neg_smul,
    add_smul, negForm h] at a b c d ⊢
  linear_combination (norm := module) a + b + c + d

def ort (ω : V → V → ℂ) (x y u : V) : Prop := ω u x = 0 ∧ ω u y = 0

theorem swapOrt (h : IsOmegaLie B ω) {x y z t : V}
    (hx : ort ω z t x) (hy : ort ω z t y) : ort ω x y z ∧ ort ω x y t := by
  unfold ort at *
  rw [ω_anti h x z, ω_anti h y z, ω_anti h x t, ω_anti h y t]
  simp [hx, hy]

theorem diagForm (h : IsOmegaLie B ω) (x : V) : ω x x = 0 := by
  obtain ⟨_, _, _, _, _, hd, _⟩ := h
  exact hd x

theorem linForm (h : IsOmegaLie B ω) (x : V) : IsLinearMap ℂ (fun v => ω v x) := by
  obtain ⟨_, _, _, l, _⟩ := h
  exact l x

theorem cyclicDw (B : V → V → V) (ω : V → V → ℂ) (x y z : V) :
    dw B ω y z x = dw B ω x y z := by unfold dw; ring

theorem swapDw (h : IsOmegaLie B ω) (x y z : V) :
    dw B ω y x z = -dw B ω x y z := by
  simp only [dw, B_anti h x y, B_anti h z x, B_anti h y z, negForm h]
  ring

theorem crossRaw (h : IsOmegaLie B ω) (x y z t : V)
    (hz : ort ω z t x) (hy : ort ω z t y) (hxy : ω x y = 0) (ht : ω z t = 1) :
    B x y = -dw B ω z t y • x + dw B ω z t x • y - dw B ω x y t • z +
      dw B ω x y z • t := by
  have e := four h x y z t
  simp only [ω_anti h y t, ω_anti h x z, hz.1, hz.2, hy.1, hy.2, hxy, ht,
    neg_zero, zero_smul, one_smul, zero_add, add_zero, swapDw h z t, swapDw h x y,
    neg_smul] at e
  linear_combination (norm := module) e

theorem crossCoeff (h : IsOmegaLie B ω) (x y z t : V)
    (hz : ort ω z t x) (hy : ort ω z t y) (hxy : ω x y = 0) (ht : ω z t = 1) :
    ω (B x y) z = -dw B ω x y z := by
  rw [crossRaw h x y z t hz hy hxy ht]
  simp only [(linForm h z).map_add, (linForm h z).map_sub, (linForm h z).map_smul,
    smul_eq_mul, hz.1, hy.1, diagForm h, ω_anti h z t, ht]
  ring

theorem cross (h : IsOmegaLie B ω) (x y z t : V)
    (hz : ort ω z t x) (hy : ort ω z t y) (hxy : ω x y = 0) (ht : ω z t = 1)
    (cz : dw B ω x y z = 0) (ct : dw B ω x y t = 0) :
    B x y = -dw B ω z t y • x + dw B ω z t x • y := by
  rw [crossRaw h x y z t hz hy hxy ht, cz, ct]
  simp

theorem tripleDw (h : IsOmegaLie B ω) (u x y z t : V)
    (hx : ω x y = 1) (hz : ω z t = 1)
    (h1 : ort ω z t x) (h2 : ort ω z t y)
    (h3 : ort ω x y u) (h4 : ort ω z t u) : dw B ω u x z = 0 := by
  have h5 := (swapOrt h h1 h2).1
  have a := crossCoeff h u x z t h4 h1 h3.1 hz
  have b := crossCoeff h u z x y h3 h5 h4.1 hx
  rw [swapDw h z u x, ← cyclicDw B ω z u x] at b
  by_cases hu : ∀ v, ω u v = 0
  · have c := ω_anti h u (B x z)
    rw [hu, neg_zero] at c
    unfold dw at *
    simp only [B_anti h u z, negForm h] at a b ⊢
    linear_combination (a - b + c) / 3
  · push Not at hu
    obtain ⟨v, hv⟩ := hu
    let w := v - ω x v • y - ω z v • t
    have e : ω u w = ω u v := by
      simp [w, (h.2.2.1 u).map_sub, (h.2.2.1 u).map_smul, h3.2, h4.2]
    let s := (ω u v)⁻¹ • w
    have hs : ω u s = 1 := by simp [s, (h.2.2.1 u).map_smul, e, hv]
    have xs : ort ω u s x := by
      refine ⟨by rw [ω_anti h u x, h3.1, neg_zero], ?_⟩
      simp [s, w, (h.2.2.1 x).map_sub, (h.2.2.1 x).map_smul, hx, h1.2]
    have zs : ort ω u s z := by
      refine ⟨by rw [ω_anti h u z, h4.1, neg_zero], ?_⟩
      simp [s, w, (h.2.2.1 z).map_sub, (h.2.2.1 z).map_smul, hz, h5.2]
    have c := crossCoeff h x z u s xs zs h1.1 hs
    rw [cyclicDw B ω u x z] at c
    unfold dw at *
    simp only [B_anti h u z, negForm h] at a b c ⊢
    linear_combination (a - b + c) / 4

theorem adjPair (h : IsOmegaLie B ω) (u x y : V) (hx : ω x y = 1)
    (hu : ort ω x y u) (a b c : ℂ)
    (ex : B u x = a • x - b • u) (ey : B u y = a • y - c • u) :
    B u (B x y) = 2 • (a • B x y) - a • (b • y - c • x) - u := by
  have j := jac h u x y
  rw [B_anti h u (B x y), B_anti h u y, ex, ey, ω_anti h u y, hu.1, hu.2, hx] at j
  simp only [negLeft h, (h.2.1 _).map_sub, (h.2.1 _).map_smul, B_anti h x y,
    ex, ey, zero_smul, neg_zero, one_smul, smul_sub, smul_smul, two_smul] at j ⊢
  linear_combination (norm := module) -j

theorem onPlane (h : IsOmegaLie B ω) (u x y z t : V)
    (hx : ω x y = 1) (hz : ω z t = 1)
    (h1 : ort ω z t x) (h2 : ort ω z t y)
    (h3 : ort ω x y u) (h4 : ort ω z t u) :
    B u x = dw B ω z t u • x - dw B ω z t x • u ∧
    B u y = dw B ω z t u • y - dw B ω z t y • u := by
  have hz' : ω t (-z) = 1 := by rw [(h.2.2.1 t).map_neg, ω_anti h z t, hz, neg_neg]
  have hx' : ω y (-x) = 1 := by rw [(h.2.2.1 y).map_neg, ω_anti h x y, hx, neg_neg]
  have huy : ort ω y (-x) u := ⟨h3.2, by rw [(h.2.2.1 u).map_neg, h3.1, neg_zero]⟩
  have ht' : ort ω z t (-x) := by
    unfold ort
    rw [negForm h, negForm h, h1.1, h1.2, neg_zero]
    exact ⟨rfl, rfl⟩
  have u1 := tripleDw h u x y z t hx hz h1 h2 h3 h4
  have u2 := tripleDw h u x y t (-z) hx hz'
    ⟨h1.2, by rw [(h.2.2.1 x).map_neg, h1.1, neg_zero]⟩
    ⟨h2.2, by rw [(h.2.2.1 y).map_neg, h2.1, neg_zero]⟩ h3
    ⟨h4.2, by rw [(h.2.2.1 u).map_neg, h4.1, neg_zero]⟩
  have u3 := tripleDw h u y (-x) z t hx' hz h2 ht' huy h4
  have u4 := tripleDw h u y (-x) t (-z) hx' hz'
    ⟨h2.2, by rw [(h.2.2.1 y).map_neg, h2.1, neg_zero]⟩
    ⟨ht'.2, by rw [(h.2.2.1 (-x)).map_neg, ht'.1, neg_zero]⟩ huy
    ⟨h4.2, by rw [(h.2.2.1 u).map_neg, h4.1, neg_zero]⟩
  rw [cross h u x z t h4 h1 h3.1 hz u1 u2, cross h u y z t h4 h2 h3.2 hz u3 u4]
  constructor <;> module

theorem twoPlanes (h : IsOmegaLie B ω) (x y z t u : V)
    (hx : ω x y = 1) (hz : ω z t = 1)
    (h1 : ort ω z t x) (h2 : ort ω z t y)
    (h3 : ort ω x y u) (h4 : ort ω z t u) : u = 0 := by
  have ⟨ux, uy⟩ := onPlane h u x y z t hx hz h1 h2 h3 h4
  have ⟨uz, ut⟩ := onPlane h u z t x y hz hx (swapOrt h h1 h2).1 (swapOrt h h1 h2).2 h4 h3
  have hz1 := (swapOrt h h1 h2).1
  have hz2 := (swapOrt h h1 h2).2
  have he := onPlane h u (x + z) t x (y - t)
    (by rw [(linForm h t).map_add, h1.2, hz, zero_add])
    (by rw [(h.2.2.1 x).map_sub, hx, h1.2, sub_zero])
    ⟨by rw [(linForm h x).map_add, diagForm h, hz1.1, add_zero],
      by rw [(linForm h (y-t)).map_add, (h.2.2.1 x).map_sub, (h.2.2.1 z).map_sub,
        hx, h1.2, hz1.2, hz]; ring⟩
    ⟨hz2.1, by rw [(h.2.2.1 t).map_sub, hz2.2, diagForm h, sub_zero]⟩
    ⟨by rw [(h.2.2.1 u).map_add, h3.1, h4.1, add_zero], h4.2⟩
    ⟨h3.1, by rw [(h.2.2.1 u).map_sub, h3.2, h4.2, sub_zero]⟩
  have e := he.1
  rw [(h.1 u).map_add, ux, uz] at e
  have ey := congrArg (fun v => ω v y) e
  have et := congrArg (fun v => ω v t) e
  simp only [(linForm h _).map_add, (linForm h _).map_sub, (linForm h _).map_smul,
    smul_eq_mul, h3.2, h4.2, hz1.2, h1.2, hx, hz] at ey et
  have eq : dw B ω x y u = dw B ω z t u := by linear_combination et - ey
  rw [eq] at uz ut
  have a := adjPair h u x y hx h3 _ _ _ ux uy
  have b := adjPair h u z t hz h4 _ _ _ uz ut
  have f := four h x y z t
  rw [ω_anti h y t, ω_anti h x z, h1.1, h1.2, h2.1, h2.2, hx, hz,
    swapDw h z t y, swapDw h x y t] at f
  simp only [neg_zero, zero_smul, one_smul, zero_add, add_zero, neg_smul] at f
  have d := congrArg (B u) f
  simp only [(h.1 u).map_add, (h.1 u).map_neg, (h.1 u).map_smul, a, b, ux, uy, uz, ut,
    smul_sub, smul_smul, two_smul] at d
  have g := congrArg (fun v => dw B ω z t u • v) f
  have e0 : u + u = 0 := by linear_combination (norm := module) (2 : ℂ) • g - d
  exact (smul_eq_zero.mp (show (2 : ℂ) • u = 0 by rw [two_smul, e0])).resolve_left (by norm_num)

variable [FiniteDimensional ℂ V]

def rad (h : IsOmegaLie B ω) : Submodule ℂ V where
  carrier := {u | ∀ v, ω u v = 0}
  zero_mem' := fun v => (linForm h v).map_zero
  add_mem' := by
    intro x y hx hy v
    rw [(linForm h v).map_add, hx v, hy v, add_zero]
  smul_mem' := by
    intro c x hx v
    rw [(linForm h v).map_smul, hx v, smul_zero]

theorem planeExists (h : IsOmegaLie B ω) (hw : ω ≠ 0) : ∃ x y, ω x y = 1 := by
  by_contra hn
  apply hw
  funext x y
  by_contra he
  apply hn
  exact ⟨x, (ω x y)⁻¹ • y, by rw [(h.2.2.1 x).map_smul, smul_eq_mul, inv_mul_cancel₀ he]⟩

theorem smallKernel (h : IsOmegaLie B ω) (h5 : 5 ≤ Module.finrank ℂ V)
    (x y z t : V) : ∃ u, u ≠ 0 ∧ ort ω x y u ∧ ort ω z t u := by
  let f : V →ₗ[ℂ] ℂ × ℂ × ℂ × ℂ :=
    ((linForm h x).mk' _).prod (((linForm h y).mk' _).prod
      (((linForm h z).mk' _).prod ((linForm h t).mk' _)))
  have hr := f.finrank_range_add_finrank_ker
  have hb := (LinearMap.range f).finrank_le
  simp only [Module.finrank_prod, Module.finrank_self] at hb
  have hp : 0 < Module.finrank ℂ (LinearMap.ker f) := by omega
  obtain ⟨u, hu⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hp
  have e := LinearMap.mem_ker.mp u.property
  change (ω u.val x, ω u.val y, ω u.val z, ω u.val t) = (0,0,0,0) at e
  simp only [Prod.mk.injEq] at e
  exact ⟨u.val, fun h0 => hu (Subtype.ext h0), ⟨e.1,e.2.1⟩, e.2.2⟩

theorem radEq (h : IsOmegaLie B ω) (h5 : 5 ≤ Module.finrank ℂ V)
    (x y : V) (hx : ω x y = 1) (z : V) : z ∈ rad h ↔ ort ω x y z := by
  refine ⟨fun e => ⟨e x, e y⟩, ?_⟩
  intro hz
  change ∀ v, ω z v = 0
  intro v
  by_contra hv
  let t := (ω z v)⁻¹ • (v - ω x v • y + ω y v • x)
  have ht : ω z t = 1 := by
    simp [t, (h.2.2.1 z).map_add, (h.2.2.1 z).map_sub, (h.2.2.1 z).map_smul, hz.1, hz.2, hv]
  have h1 : ort ω z t x := by
    refine ⟨by rw [ω_anti h z x, hz.1, neg_zero], ?_⟩
    simp [t, (h.2.2.1 x).map_add, (h.2.2.1 x).map_sub, (h.2.2.1 x).map_smul, diagForm h, hx]
  have h2 : ort ω z t y := by
    refine ⟨by rw [ω_anti h z y, hz.2, neg_zero], ?_⟩
    simp [t, (h.2.2.1 y).map_add, (h.2.2.1 y).map_sub, (h.2.2.1 y).map_smul,
      diagForm h, ω_anti h x y, hx]
  obtain ⟨u, hn, hu, hu'⟩ := smallKernel h h5 x y z t
  exact hn (twoPlanes h x y z t u hx ht h1 h2 hu hu')

set_option maxHeartbeats 600000 in
noncomputable def splitRad (h : IsOmegaLie B ω) (h5 : 5 ≤ Module.finrank ℂ V)
    (x y : V) (hx : ω x y = 1) : V ≃ₗ[ℂ] rad h × ℂ × ℂ where
  toFun v := (⟨v - ω v y • x + ω v x • y, (radEq h h5 x y hx _).mpr (by
    constructor <;> simp [(linForm h _).map_add, (linForm h _).map_sub, (linForm h _).map_smul,
      diagForm h, ω_anti h x y, hx])⟩, ω v y, -ω v x)
  invFun p := p.1.val + p.2.1 • x + p.2.2 • y
  left_inv := by intro v; dsimp; rw [neg_smul]; abel
  right_inv := by
    rintro ⟨u,a,b⟩
    have hu := (radEq h h5 x y hx _).mp u.property
    apply Prod.ext
    · apply Subtype.ext
      simp only [(linForm h _).map_add, (linForm h _).map_smul, smul_eq_mul,
        hu.1, hu.2, diagForm h, ω_anti h x y, hx]
      module
    · simp [(linForm h _).map_add, (linForm h _).map_smul, hu.1, hu.2, diagForm h,
        ω_anti h x y, hx]
  map_add' := by
    intro u v
    apply Prod.ext
    · apply Subtype.ext
      change u + v - ω (u+v) y • x + ω (u+v) x • y =
        (u - ω u y • x + ω u x • y) + (v - ω v y • x + ω v x • y)
      rw [(linForm h y).map_add, (linForm h x).map_add, add_smul, add_smul]
      abel
    · change (ω (u+v) y,-ω (u+v) x) = (ω u y + ω v y,-ω u x + -ω v x)
      rw [(linForm h y).map_add, (linForm h x).map_add, neg_add]
  map_smul' := by
    intro c v
    apply Prod.ext
    · apply Subtype.ext
      change c • v - ω (c • v) y • x + ω (c • v) x • y = c • (v - ω v y • x + ω v x • y)
      rw [(linForm h y).map_smul, (linForm h x).map_smul, smul_add, smul_sub,
        smul_smul, smul_smul, smul_eq_mul, smul_eq_mul]
    · simp [(linForm h _).map_smul]

theorem radBracket (h : IsOmegaLie B ω) (x y : V) (hx : ω x y = 1)
    (r s : V) (hr : r ∈ rad h) (hs : s ∈ rad h) :
    B r s = dw B ω x y r • s - dw B ω x y s • r := by
  have a := crossCoeff h r s x y ⟨hr x, hr y⟩ ⟨hs x, hs y⟩ (hr s) hx
  have b := crossCoeff h r s y (-x)
    ⟨hr y, hr (-x)⟩ ⟨hs y, hs (-x)⟩ (hr s)
    (by rw [(h.2.2.1 y).map_neg, ω_anti h x y, hx, neg_neg])
  have e : ∀ v, dw B ω r s v = ω (B r s) v := by
    intro v
    unfold dw
    rw [ω_anti h s (B v r), ω_anti h r (B s v), hs _, hr _]
    ring
  rw [e] at a b
  have ax : dw B ω r s x = 0 := by rw [e]; linear_combination a / 2
  have ay : dw B ω r s y = 0 := by rw [e]; linear_combination b / 2
  rw [cross h r s x y ⟨hr x, hr y⟩ ⟨hs x, hs y⟩ (hr s) hx ax ay]
  module

theorem radClosed (h : IsOmegaLie B ω) (x y : V) (hx : ω x y = 1)
    (r s : V) (hr : r ∈ rad h) (hs : s ∈ rad h) : B r s ∈ rad h := by
  rw [radBracket h x y hx r s hr hs]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hs) (Submodule.smul_mem _ _ hr)

def radChar (h : IsOmegaLie B ω) (x y : V) : rad h →ₗ[ℂ] ℂ where
  toFun u := dw B ω x y u.val
  map_add' := by
    intro u v
    simp only [Submodule.coe_add, dw, (h.2.2.1 _).map_add, (h.2.1 _).map_add,
      (h.1 _).map_add, (linForm h _).map_add]
    ring
  map_smul' := by
    intro c v
    simp only [Submodule.coe_smul, dw, (h.2.2.1 _).map_smul, (h.2.1 _).map_smul,
      (h.1 _).map_smul, (linForm h _).map_smul, smul_eq_mul, RingHom.id_apply]
    ring

def coeffA (h : IsOmegaLie B ω) (x y : V) : rad h →ₗ[ℂ] ℂ :=
  (linForm h y).mk' _ ∘ₗ (((h.2.1 x).mk' _) ∘ₗ (rad h).subtype)

def coeffB (h : IsOmegaLie B ω) (x y : V) : rad h →ₗ[ℂ] ℂ :=
  (linForm h y).mk' _ ∘ₗ (((h.2.1 y).mk' _) ∘ₗ (rad h).subtype)

def coeffC (h : IsOmegaLie B ω) (x y : V) : rad h →ₗ[ℂ] ℂ :=
  -((linForm h x).mk' _ ∘ₗ (((h.2.1 x).mk' _) ∘ₗ (rad h).subtype))

theorem coeffTrace (h : IsOmegaLie B ω) (x y : V) (r : rad h) :
    -ω (B r.val y) x = radChar h x y r - coeffA h x y r := by
  change -ω (B r.val y) x = dw B ω x y r.val - ω (B r.val x) y
  unfold dw
  rw [ω_anti h r.val (B x y), r.property _, B_anti h r.val y, negForm h]
  ring

theorem actFormula (h : IsOmegaLie B ω) (h5 : 5 ≤ Module.finrank ℂ V) (x y : V)
    (hx : ω x y = 1) (r : rad h) (v : V) :
    ω (B r.val v) y = coeffA h x y r * ω v y - coeffB h x y r * ω v x ∧
    -ω (B r.val v) x = coeffC h x y r * ω v y -
      (radChar h x y r - coeffA h x y r) * ω v x := by
  let u := (splitRad h h5 x y hx v).1
  have hv : v = u.val + ω v y • x + (-ω v x) • y :=
    ((splitRad h h5 x y hx).symm_apply_apply v).symm
  have hr := radClosed h x y hx _ _ r.property u.property
  have ey : ω (B r.val u.val) y = 0 := hr y
  have ex : ω (B r.val u.val) x = 0 := hr x
  constructor
  · conv_lhs => rw [hv]
    simp only [(h.1 _).map_add, (h.1 _).map_smul, (linForm h _).map_add, (linForm h _).map_smul,
      smul_eq_mul, ey, coeffA, coeffB, LinearMap.comp_apply, Submodule.subtype_apply,
      IsLinearMap.mk'_apply]
    ring
  · conv_lhs => rw [hv]
    rw [← coeffTrace]
    simp only [(h.1 _).map_add, (h.1 _).map_smul, (linForm h _).map_add, (linForm h _).map_smul,
      smul_eq_mul, ex, coeffC, LinearMap.neg_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      IsLinearMap.mk'_apply]
    ring

theorem actionJac (h : IsOmegaLie B ω) (x y : V) (hx : ω x y = 1)
    (r s : rad h) (v : V) :
    B r.val (B s.val v) - B s.val (B r.val v) =
      radChar h x y r • B s.val v - radChar h x y s • B r.val v := by
  have j := jac h r.val s.val v
  rw [radBracket h x y hx _ _ r.property s.property, B_anti h r.val (B s.val v),
    B_anti h r.val v, negLeft h, B_anti h s.val (B r.val v),
    r.property _, s.property _, ω_anti h r.val v, r.property _] at j
  simp only [(h.2.1 _).map_sub, (h.2.1 _).map_smul, zero_smul, neg_zero,
    add_zero, zero_add] at j
  change _ = dw B ω x y r.val • B s.val v - dw B ω x y s.val • B r.val v
  linear_combination (norm := module) -j

theorem actionEquations (h : IsOmegaLie B ω) (h5 : 5 ≤ Module.finrank ℂ V) (x y : V)
    (hx : ω x y = 1) (r s : rad h) :
    let a := coeffA h x y
    let b := coeffB h x y
    let c := coeffC h x y
    let d := radChar h x y
    b r * c s - b s * c r = d r * a s - d s * a r ∧
    (2 * a r - d r) * b s - (2 * a s - d s) * b r = d r * b s - d s * b r ∧
    (2 * a s - d s) * c r - (2 * a r - d r) * c s = d r * c s - d s * c r := by
  dsimp only
  have ex := actionJac h x y hx r s x
  have ey := actionJac h x y hx r s y
  have p := congrArg (fun v => ω v y) ex
  have q := congrArg (fun v => ω v y) ey
  have t := congrArg (fun v => -ω v x) ex
  have eq (u : rad h) (v : V) : ω (B u.val v) x = -(coeffC h x y u * ω v y -
      (radChar h x y u - coeffA h x y u) * ω v x) := neg_eq_iff_eq_neg.mp (actFormula h h5 x y hx u v).2
  simp only [(linForm h _).map_sub, (linForm h _).map_smul, smul_eq_mul,
    (actFormula h h5 x y hx _ _).1, eq,
    diagForm h, ω_anti h x y, hx] at p q t
  refine ⟨?_, ?_, ?_⟩
  · linear_combination p
  · linear_combination q
  · linear_combination t

theorem scalarAction (a b c : ℂ) (p q r : ℂ)
    (h1 : b * r = q * c) (h2 : a * q = p * b) (h3 : p * c = a * r)
    (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ∃ k, p = k * a ∧ q = k * b ∧ r = k * c := by
  rcases hn with ha|hb|hc
  · refine ⟨p/a, by field_simp, ?_, ?_⟩
    · field_simp; linear_combination h2
    · field_simp; linear_combination -h3
  · refine ⟨q/b, ?_, by field_simp, ?_⟩
    · field_simp; linear_combination -h2
    · field_simp; linear_combination h1
  · refine ⟨r/c, ?_, ?_, by field_simp⟩
    · field_simp; linear_combination h3
    · field_simp; linear_combination -h1

theorem zeroAction (h : IsOmegaLie B ω) (h5 : 5 ≤ Module.finrank ℂ V) (x y : V)
    (hx : ω x y = 1) (r : rad h)
    (hr : radChar h x y r = 0)
    (ha : coeffA h x y r = 0) (hb : coeffB h x y r = 0) (hc : coeffC h x y r = 0)
    (v : V) : B r.val v ∈ rad h := by
  have q := actFormula h h5 x y hx r v
  rw [hr, ha, hb, hc] at q
  apply (radEq h h5 x y hx _).mpr
  simpa [ort, and_comm] using q

theorem charZero (h : IsOmegaLie B ω) (x y : V) (hx : ω x y = 1)
    (hz : radChar h x y = 0) (r s : rad h) : B r.val s.val = 0 := by
  rw [radBracket h x y hx _ _ r.property s.property]
  change radChar h x y r • s.val - radChar h x y s • r.val = 0
  simp [hz]

theorem noDet (h : IsOmegaLie B ω) (h5 : 5 ≤ Module.finrank ℂ V) (x y : V)
    (hx : ω x y = 1) (hz : radChar h x y = 0) (r s : rad h) (hs : s ≠ 0)
    (ha : coeffA h x y s = 0) (hb : coeffB h x y s = 0) (hc : coeffC h x y s = 0) :
    coeffA h x y r ^ 2 + coeffB h x y r * coeffC h x y r = 0 := by
  have k (v : V) : B s.val (B r.val v) = 0 := by
    have t := actionJac h x y hx r s v
    have z := charZero h x y hx hz r ⟨_, zeroAction h h5 x y hx s (by simp [hz]) ha hb hc v⟩
    change B r.val (B s.val v) = 0 at z
    rw [z] at t
    simp [hz] at t
    exact t
  have kx := k x
  have ky := k y
  have f (v : V) : B s.val v = ω v y • B s.val x - ω v x • B s.val y := by
    let u := (splitRad h h5 x y hx v).1
    have hv : v = u.val + ω v y • x + (-ω v x) • y :=
      ((splitRad h h5 x y hx).symm_apply_apply v).symm
    conv_lhs => rw [hv]
    rw [(h.1 _).map_add, (h.1 _).map_add, (h.1 _).map_smul, (h.1 _).map_smul,
      charZero h x y hx hz s u]
    module
  rw [f, (actFormula h h5 x y hx r x).1] at kx
  rw [f, (actFormula h h5 x y hx r y).1] at ky
  have p := (actFormula h h5 x y hx r x).2
  have q := (actFormula h h5 x y hx r y).2
  simp only [hz, LinearMap.zero_apply, hx, diagForm h, ω_anti h x y, mul_zero, mul_one,
    zero_sub, mul_neg, neg_neg, sub_zero] at kx ky p q
  rw [neg_eq_iff_eq_neg.mp p] at kx
  rw [neg_eq_iff_eq_neg.mp q] at ky
  by_contra hn
  have e1 : B s.val x = 0 := by
    apply (smul_eq_zero.mp (show (coeffA h x y r ^ 2 + coeffB h x y r * coeffC h x y r) • B s.val x = 0 by
      linear_combination (norm := module) coeffA h x y r • kx + coeffC h x y r • ky)).resolve_left hn
  have e2 : B s.val y = 0 := by
    apply (smul_eq_zero.mp (show (coeffA h x y r ^ 2 + coeffB h x y r * coeffC h x y r) • B s.val y = 0 by
      linear_combination (norm := module) coeffB h x y r • kx - coeffA h x y r • ky)).resolve_left hn
  have j := jac h s.val x y
  rw [e1, B_anti h s.val y, e2, B_anti h s.val (B x y), f, e1, e2, s.property _,
    ω_anti h s.val y, s.property _, hx] at j
  simp [(h.2.1 _).map_zero] at j
  exact hs (Subtype.ext j.symm)

theorem abelianNil (h : IsOmegaLie B ω) (h5 : 5 ≤ Module.finrank ℂ V) (x y : V)
    (hx : ω x y = 1) (hz : radChar h x y = 0) (r : rad h)
    (hn : coeffA h x y r ≠ 0 ∨ coeffB h x y r ≠ 0 ∨ coeffC h x y r ≠ 0) :
    (coeffA h x y r ^ 2 + coeffB h x y r * coeffC h x y r = 0) ∧
    ∀ s : rad h, ∃ k, coeffA h x y s = k * coeffA h x y r ∧
      coeffB h x y s = k * coeffB h x y r ∧ coeffC h x y s = k * coeffC h x y r := by
  have eq (s : rad h) : ∃ k, coeffA h x y s = k * coeffA h x y r ∧
      coeffB h x y s = k * coeffB h x y r ∧ coeffC h x y s = k * coeffC h x y r := by
    obtain ⟨p,q,t⟩ := actionEquations h h5 x y hx r s
    simp only [hz, LinearMap.zero_apply, zero_mul, sub_zero] at p q t
    apply scalarAction _ _ _ _ _ _ (sub_eq_zero.mp p) _ _ hn
    · linear_combination q / 2
    · linear_combination t / 2
  refine ⟨?_, eq⟩
  let f := if coeffA h x y r ≠ 0 then coeffA h x y else
    if coeffB h x y r ≠ 0 then coeffB h x y else coeffC h x y
  have hf : f r ≠ 0 := by
    dsimp [f]
    by_cases ha : coeffA h x y r ≠ 0
    · rw [if_pos ha]; exact ha
    rw [if_neg ha]
    by_cases hb : coeffB h x y r ≠ 0
    · rw [if_pos hb]; exact hb
    rw [if_neg hb]
    exact (hn.resolve_left ha).resolve_left hb
  have hd := (splitRad h h5 x y hx).finrank_eq
  simp only [Module.finrank_prod, Module.finrank_self] at hd
  have hr := f.finrank_range_add_finrank_ker
  have hb := (LinearMap.range f).finrank_le
  rw [Module.finrank_self] at hb
  obtain ⟨s, hs⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℂ (LinearMap.ker f) by omega)
  have e := LinearMap.mem_ker.mp s.property
  obtain ⟨k, a, b, c⟩ := eq s.val
  have ek : f s.val = k * f r := by
    dsimp [f]
    split_ifs <;> assumption
  have hk := (mul_eq_zero.mp (ek.symm.trans e)).resolve_right hf
  subst k
  exact noDet h h5 x y hx hz r s.val (fun he => hs (Subtype.ext he))
    (by simpa using a) (by simpa using b) (by simpa using c)

theorem formCoords (h : IsOmegaLie B ω) (h5 : 5 ≤ Module.finrank ℂ V)
    (x y : V) (hx : ω x y = 1) (v w : V) :
    ω v w = ω v x * ω w y - ω v y * ω w x := by
  let u := (splitRad h h5 x y hx w).1
  have hw : w = u.val + ω w y • x + (-ω w x) • y :=
    ((splitRad h h5 x y hx).symm_apply_apply w).symm
  conv_lhs => rw [hw]
  rw [(h.2.2.1 v).map_add, (h.2.2.1 v).map_add, (h.2.2.1 v).map_smul,
    (h.2.2.1 v).map_smul, ω_anti h u.val v, u.property _]
  simp only [smul_eq_mul]
  ring

theorem nilImage (h : IsOmegaLie B ω) (h5 : 5 ≤ Module.finrank ℂ V)
    (x y : V) (hx : ω x y = 1) (r : rad h)
    (hr : radChar h x y r = 0)
    (hd : coeffA h x y r ^ 2 + coeffB h x y r * coeffC h x y r = 0)
    (v : V) : B r.val (B r.val v) ∈ rad h := by
  apply (radEq h h5 x y hx _).mpr
  have e := actFormula h h5 x y hx r (B r.val v)
  have a := (actFormula h h5 x y hx r v).1
  have b := (actFormula h h5 x y hx r v).2
  rw [hr] at e b
  constructor
  · linear_combination -e.2 - coeffC h x y r * a + coeffA h x y r * b + ω v x * hd
  · linear_combination e.1 + coeffA h x y r * a + coeffB h x y r * b + ω v y * hd

theorem chooseFrame (h : IsOmegaLie B ω) (h5 : 5 ≤ Module.finrank ℂ V)
    (x y : V) (hx : ω x y = 1) (hz : radChar h x y = 0) (r : rad h)
    (hn : coeffA h x y r ≠ 0 ∨ coeffB h x y r ≠ 0 ∨ coeffC h x y r ≠ 0) :
    ∃ u v : V, ω u v = 1 ∧ (∀ s : rad h, B u s.val ∈ rad h) ∧
      (∀ s : rad h, ω (B v s.val) u = 0) ∧ ω (B v r.val) v ≠ 0 := by
  obtain ⟨hd, eq⟩ := abelianNil h h5 x y hx hz r hn
  have e : ∃ w, ω (B r.val w) w ≠ 0 := by
    by_cases hb : coeffB h x y r ≠ 0
    · exact ⟨y, hb⟩
    by_cases hc : coeffC h x y r ≠ 0
    · exact ⟨x, fun hh => hc (neg_eq_zero.mpr hh)⟩
    have ha := (hn.resolve_right (not_or.mpr ⟨hb,hc⟩))
    rw [not_ne_iff.mp hb, not_ne_iff.mp hc, zero_mul, add_zero] at hd
    exact (ha (sq_eq_zero_iff.mp hd)).elim
  obtain ⟨w, hw⟩ := e
  let k := (ω (B r.val w) w)⁻¹
  let u := k • B r.val w
  have hu : ω u w = 1 := by simp [u, k, (linForm h w).map_smul, hw]
  have g (s : rad h) (q : V) : ∃ c : ℂ, B s.val q - c • B r.val q ∈ rad h := by
    obtain ⟨c,a,b,d⟩ := eq s
    refine ⟨c,(radEq h h5 x y hx _).mpr ?_⟩
    have f := actFormula h h5 x y hx s q
    have t := actFormula h h5 x y hx r q
    simp only [hz, LinearMap.zero_apply, a,b,d] at f t
    constructor
    · rw [(linForm h x).map_sub, (linForm h x).map_smul, smul_eq_mul]
      linear_combination -f.2 + c * t.2
    · rw [(linForm h y).map_sub, (linForm h y).map_smul, smul_eq_mul]
      linear_combination f.1 - c * t.1
  refine ⟨u,w,hu,?_,?_,?_⟩
  · intro s
    obtain ⟨c,hc⟩ := g s (B r.val w)
    have hf := nilImage h h5 x y hx r (by simp [hz]) hd w
    have hm := (rad h).add_mem hc ((rad h).smul_mem c hf)
    rw [sub_add_cancel] at hm
    rw [B_anti h s.val u, show u = k • B r.val w from rfl, (h.1 _).map_smul]
    exact (rad h).neg_mem ((rad h).smul_mem k hm)
  · intro s
    obtain ⟨c,hc⟩ := g s w
    have f : ω (B s.val w - c • B r.val w) u = 0 := hc u
    rw [B_anti h s.val w, negForm h]
    rw [(linForm h u).map_sub, (linForm h u).map_smul] at f
    have e0 : ω (B r.val w) u = 0 := by
      simp [u, (h.2.2.1 _).map_smul, diagForm h]
    simp [e0] at f
    exact neg_eq_zero.mpr f
  · rw [B_anti h r.val w, negForm h]
    exact neg_ne_zero.mpr hw

open Matrix

theorem commonVector (A G : Module.End ℂ V) [Nontrivial V]
    (h : ∀ x, A (G x) - G (A x) = A x) :
    ∃ v : V, v ≠ 0 ∧ A v = 0 ∧ ∃ c : ℂ, G v = c • v := by
  classical
  have he : {c | G.HasEigenvalue c}.Nonempty := Module.End.exists_eigenvalue G
  let s := G.finite_hasEigenvalue.toFinset
  obtain ⟨c,hc,hm⟩ := s.exists_min_image Complex.re (by simpa [s] using he)
  have hc : G.HasEigenvalue c := by simpa [s] using hc
  obtain ⟨v, hv, hn⟩ := hc.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hv
  refine ⟨v,hn,?_,c,hv⟩
  by_contra ha
  have e : G.HasEigenvalue (c-1) := by
    apply Module.End.hasEigenvalue_of_hasEigenvector
    refine ⟨?_,ha⟩
    rw [Module.End.mem_eigenspace_iff]
    have t := h v
    rw [hv, map_smul] at t
    linear_combination (norm := module) -t
  have p := hm (c-1) (by simpa [s] using e)
  simp at p
  linarith

theorem triangleCoord (n : ℕ) : ∀ (W : Type) [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W], Module.finrank ℂ W = n →
    ∀ A G : Module.End ℂ W, (∀ x, A (G x) - G (A x) = A x) →
    ∃ e : W ≃ₗ[ℂ] (Fin n → ℂ), ∀ v i,
      ((∀ j, i < j → e v j = 0) → e (A v) i = 0) ∧
      ((∀ j, i ≤ j → e v j = 0) → e (G v) i = 0) := by
  induction n with
  | zero =>
    intro W _ _ _ hd A G he
    exact ⟨(Module.finBasisOfFinrankEq ℂ W hd).equivFun, fun _ i => Fin.elim0 i⟩
  | succ n ih =>
    intro W _ _ _ hd A G he
    haveI : Nontrivial W := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℂ W)
    obtain ⟨v,hv,hA,c,hG⟩ := commonVector A G he
    let p := Submodule.span ℂ {v}
    have hAp : p ≤ p.comap A := by
      intro x hx
      obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hx
      change A _ ∈ p
      rw [map_smul,hA,smul_zero]
      exact p.zero_mem
    have hGp : p ≤ p.comap G := by
      intro x hx
      obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hx
      change G _ ∈ p
      rw [map_smul,hG]
      exact p.smul_mem _ (p.smul_mem _ (Submodule.mem_span_singleton_self v))
    obtain ⟨q,hq⟩ := Submodule.exists_isCompl p
    have hp : Module.finrank ℂ p = 1 := finrank_span_singleton hv
    have hq' := Submodule.finrank_add_eq_of_isCompl hq
    have hquot : Module.finrank ℂ (W ⧸ p) = n := by
      rw [(p.quotientEquivOfIsCompl q hq).finrank_eq]
      omega
    obtain ⟨b,hb⟩ := ih (W ⧸ p) hquot (p.mapQ p A hAp) (p.mapQ p G hGp) (by
      intro x
      obtain ⟨y,rfl⟩ := p.mkQ_surjective x
      change p.mkQ (A (G y)) - p.mkQ (G (A y)) = p.mkQ (A y)
      rw [← map_sub, he])
    let f := (Module.finBasisOfFinrankEq ℂ p hp).equivFun.trans (LinearEquiv.funUnique (Fin 1) ℂ ℂ)
    let g := (p.quotientEquivOfIsCompl q hq).symm.trans b
    let e := ((p.prodEquivOfIsCompl q hq).symm.trans (f.prodCongr g)).trans
      (Fin.consLinearEquiv ℂ (fun _ : Fin (n+1) => ℂ))
    have htail (x : W) (i : Fin n) : e x i.succ = b (p.mkQ x) i := by
      simp only [e, LinearEquiv.trans_apply, Fin.consLinearEquiv_apply, Fin.cons_succ,
        LinearEquiv.prodCongr_apply, Fin.consEquiv_apply, Fin.cons_succ]
      have p0 : ((p.prodEquivOfIsCompl q hq).symm x).2 = q.projectionOnto p hq.symm x := by
        rw [Submodule.projectionOnto, ← p.prodComm_trans_prodEquivOfIsCompl q hq]
        rfl
      rw [p0]
      rw [← p.quotientEquivOfIsCompl_apply_mk hq x]
      simp only [g, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
      rfl
    refine ⟨e,fun x i => ?_⟩
    induction i using Fin.cases with
    | zero =>
      constructor
      · intro hh
        have hx : b (p.mkQ x) = 0 := funext fun j => (htail x j).symm.trans (hh _ (Fin.succ_pos _))
        have hx' : x ∈ p := by
          apply (Submodule.Quotient.mk_eq_zero p).mp
          exact b.injective (hx.trans (map_zero b).symm)
        obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hx'
        rw [map_smul,hA,smul_zero,map_zero]
        rfl
      · intro hh
        have hx : e x = 0 := funext fun j => hh j (Fin.zero_le j)
        have xz := e.injective (hx.trans (map_zero e).symm)
        simp [xz]
    | succ i =>
      constructor
      · intro hh
        rw [htail]
        exact (hb (p.mkQ x) i).1 (fun j hj => (htail x j).symm.trans (hh _ (Fin.succ_lt_succ_iff.mpr hj)))
      · intro hh
        rw [htail]
        exact (hb (p.mkQ x) i).2 (fun j hj => (htail x j).symm.trans (hh _ (Fin.succ_le_succ_iff.mpr hj)))

theorem form2 (h : IsOmegaLie B ω) (h5 : 5 ≤ Module.finrank ℂ V)
    (x y : V) (hx : ω x y = 1) {m : ℕ} (g : rad h ≃ₗ[ℂ] (Fin m → ℂ)) :
    ∃ e : V ≃ₗ[ℂ] E2 m,
      (∀ u : rad h, e u.val = (g u,0,0)) ∧ e x = (0,1,0) ∧ e y = (0,0,1) ∧
      ∀ u v, om2 (e u) (e v) = ω u v := by
  let f := splitRad h h5 x y hx
  let e := f.trans (g.prodCongr (LinearEquiv.refl ℂ (ℂ × ℂ)))
  refine ⟨e,?_,?_,?_,?_⟩
  · intro u
    have a : f.symm (u,0,0) = u.val := by
      change u.val + (0 : ℂ) • x + (0 : ℂ) • y = _
      simp
    rw [← a]
    simp [e]
  · have a : f.symm (0,1,0) = x := by
      change (0 : V) + (1 : ℂ) • x + (0 : ℂ) • y = _
      simp
    rw [← a]
    simp [e]
  · have a : f.symm (0,0,1) = y := by
      change (0 : V) + (0 : ℂ) • x + (1 : ℂ) • y = _
      simp
    rw [← a]
    simp [e]
  · intro u v
    change ω u y * -ω v x - (-ω u x) * ω v y = ω u v
    rw [formCoords h h5 x y hx u v]
    ring

theorem expand2 (h : IsOmegaLie B ω) (x y : V)
    (r s : rad h) (hr : B r.val s.val = 0) (a b c d : ℂ) :
    B (r.val + a • x + b • y) (s.val + c • x + d • y) =
      (a*d-b*c) • B x y + a • B x s.val - c • B x r.val +
      b • B y s.val - d • B y r.val := by
  have hd : ∀ u, B u u = 0 := by obtain ⟨_,_,_,_,hd,_⟩ := h; exact hd
  simp only [(h.1 _).map_add, (h.1 _).map_smul, (h.2.1 _).map_add, (h.2.1 _).map_smul,
    hr, hd, B_anti h x r.val, B_anti h y r.val, B_anti h x y]
  module

theorem toCoords {W : Type} [AddCommGroup W] [Module ℂ W] {m : ℕ}
    (g : W ≃ₗ[ℂ] (Fin m → ℂ)) (T : W →ₗ[ℂ] W) :
    ∃ M : Matrix (Fin m) (Fin m) ℂ, ∀ w, M *ᵥ (g w) = g (T w) := by
  let f := g.toLinearMap ∘ₗ T ∘ₗ g.symm.toLinearMap
  refine ⟨LinearMap.toMatrix' f,fun w => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  simp [f]

theorem np1Frame (h : IsOmegaLie B ω) (h5 : 5 ≤ Module.finrank ℂ V)
    (x y : V) (hx : ω x y = 1) (r : rad h) (e : B x y = r.val + x)
    (z : ∀ u v : rad h, B u.val v.val = 0)
    (f : ∀ u : rad h, B x u.val ∈ rad h) (g : ∀ u : rad h, B y u.val ∈ rad h) :
    ∃ m B', Module.finrank ℂ V = m + 2 ∧ IsModel2 m B' ∧ IsIso B ω B' om2 := by
  let F : Module.End ℂ (rad h) := LinearMap.codRestrict (rad h)
    (((h.1 x).mk' _) ∘ₗ (rad h).subtype) f
  let G : Module.End ℂ (rad h) := LinearMap.codRestrict (rad h)
    (((h.1 y).mk' _) ∘ₗ (rad h).subtype) g
  let A := F - LinearMap.id
  have hc (u : rad h) : A (G u) - G (A u) = A u := by
    have j := jac h x y u.val
    rw [e, (h.2.1 _).map_add, z, B_anti h x (B y u.val), B_anti h x u.val, negLeft h,
      B_anti h y (B x u.val), hx, u.property _, ω_anti h u.val y, u.property _] at j
    simp only [zero_add, neg_neg, zero_smul, one_smul, add_zero, neg_zero] at j
    apply Subtype.ext
    rw [show A u = F u - u from rfl, map_sub]
    change (B x (B y u.val) - B y u.val) - (B y (B x u.val) - B y u.val) = B x u.val - u.val
    linear_combination (norm := abel) -j
  let m := Module.finrank ℂ (rad h)
  obtain ⟨b,hb⟩ := triangleCoord m (rad h) rfl A G hc
  obtain ⟨M,hM⟩ := toCoords b F
  obtain ⟨N,hN⟩ := toCoords b G
  have hA (v : rad h) : (M-1) *ᵥ b v = b (A v) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hM, show A v = F v - v from rfl, map_sub]
  have lin (i j : Fin m) (hij : j ≤ i) : (M-1) i j = 0 := by
    let v := b.symm (Pi.single j 1)
    have he := congrFun (hA v) i
    have ht := (hb v i).1 (by
      intro k hk
      simp [v, Pi.single_eq_of_ne (ne_of_gt (lt_of_le_of_lt hij hk))]
    )
    rw [ht] at he
    simpa [v, Matrix.mulVec_single] using he
  have lin' (i j : Fin m) (hij : j < i) : N i j = 0 := by
    let v := b.symm (Pi.single j 1)
    have he := congrFun (hN v) i
    have ht := (hb v i).2 (by
      intro k hk
      simp [v, Pi.single_eq_of_ne (ne_of_gt (lt_of_lt_of_le hij hk))])
    rw [ht] at he
    simpa [v, Matrix.mulVec_single] using he
  have com : (M-1)*N - N*(M-1) = M-1 := by
    apply Matrix.ext
    intro i j
    let v := b.symm (Pi.single j 1)
    have he : ((M-1)*N - N*(M-1)) *ᵥ b v = (M-1) *ᵥ b v := by
      rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hN, hA, hA, hN, ← map_sub, hc]
    simpa [v, Matrix.mulVec_single] using congrFun he i
  obtain ⟨k,kr,kx,ky,ko⟩ := form2 h h5 x y hx b
  refine ⟨m, NP1 M N (b r), ?_, Or.inl ⟨M,N,b r,rfl,lin,lin',com⟩, k, ?_⟩
  · have hd := (splitRad h h5 x y hx).finrank_eq
    simp only [Module.finrank_prod, Module.finrank_self] at hd
    omega
  · intro u v
    refine ⟨?_,ko u v⟩
    obtain ⟨⟨s,a,c⟩,rfl⟩ := (splitRad h h5 x y hx).symm.surjective u
    obtain ⟨⟨t,d,l⟩,rfl⟩ := (splitRad h h5 x y hx).symm.surjective v
    change k (B (s.val + a • x + c • y) (t.val + d • x + l • y)) =
      NP1 M N (b r) (k (s.val + a • x + c • y)) (k (t.val + d • x + l • y))
    rw [expand2 h x y s t (z s t), e]
    have kf (w : rad h) : k (B x w.val) = (M *ᵥ b w,0,0) := by
      rw [hM]; exact kr (F w)
    have kg (w : rad h) : k (B y w.val) = (N *ᵥ b w,0,0) := by
      rw [hN]; exact kr (G w)
    simp only [map_add,map_sub,map_smul,kr,kx,ky,kf,kg,NP1,om2,Prod.mk_add_mk,Prod.smul_mk,
      Prod.mk_sub_mk,Prod.mk.injEq,smul_eq_mul,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_zero,smul_zero,add_zero]
    refine ⟨?_,?_,?_⟩ <;> first | module | ring

theorem shiftX (h : IsOmegaLie B ω) (h5 : 5 ≤ Module.finrank ℂ V)
    (x v : V) (hx : ω x v = 1) (r : rad h)
    (hR : ∀ u w : rad h, B u.val w.val = 0)
    (hf : ∀ u : rad h, B x u.val ∈ rad h)
    (hg : ∀ u : rad h, ω (B v u.val) x = 0)
    (hr : ω (B v r.val) v = 1) :
    ∃ y : V, ω y v = 1 ∧ (∀ u : rad h, B y u.val ∈ rad h) ∧
      (∀ u : rad h, ω (B v u.val) y = 0) ∧
      ω (B v r.val) v = 1 ∧ ω (B y v) v = 0 := by
  let b := ω (B x v) v
  refine ⟨x + b • r.val, ?_, ?_, ?_, hr, ?_⟩
  · simp [(linForm h v).map_add, (linForm h v).map_smul, hx, r.property v]
  · intro u
    rw [(h.2.1 _).map_add, (h.2.1 _).map_smul, hR, smul_zero, add_zero]
    exact hf u
  · intro u
    rw [(h.2.2.1 _).map_add, (h.2.2.1 _).map_smul, hg, ω_anti h r.val, r.property,
      neg_zero, smul_zero, add_zero]
  · rw [(h.2.1 _).map_add, (h.2.1 _).map_smul, B_anti h v r.val,
      (linForm h v).map_add, (linForm h v).map_smul, negForm h, hr]
    simp [b]

theorem p1Shape (h : IsOmegaLie B ω) (h5 : 5 ≤ Module.finrank ℂ V)
    (x v : V) (hx : ω x v = 1) (r : rad h)
    (hR : ∀ u w : rad h, B u.val w.val = 0)
    (hf : ∀ u : rad h, B x u.val ∈ rad h)
    (hg : ∀ u : rad h, ω (B v u.val) x = 0)
    (hr : ω (B v r.val) v = 1) (hb : ω (B x v) v = 0) :
    let b := -ω (B x v) x
    let f := B x r.val
    let g := B v r.val - x
    B x v - b • v ∈ rad h ∧ g ∈ rad h ∧
    ω (B v f) v = -b ∧
    (∀ u : rad h, ω (B v u.val) v = 0 → B x u.val = 0) := by
  dsimp only
  have g : B v r.val - x ∈ rad h := by
    apply (radEq h h5 x v hx _).mpr
    simp [ort, (linForm h _).map_sub, hg, hr, diagForm h, hx]
  have p : B x v - (-ω (B x v) x) • v ∈ rad h := by
    apply (radEq h h5 x v hx _).mpr
    simp only [ort, (linForm h _).map_sub, (linForm h _).map_smul, hb, ω_anti h x v,
      hx, diagForm h, smul_eq_mul]
    constructor <;> ring
  have eq : B x v = (B x v - (-ω (B x v) x) • v) + (-ω (B x v) x) • v :=
    (sub_add_cancel ..).symm
  have eq' : B v r.val = (B v r.val - x) + x := (sub_add_cancel ..).symm
  refine ⟨p,g,?_,?_⟩
  · have j := jac h x v r.val
    rw [B_anti h x r.val, negLeft h, B_anti h v (B x r.val), eq, eq',
      (h.2.1 _).map_add, (h.2.1 _).map_smul, (h.2.1 _).map_add] at j
    have h0 := hR ⟨_,p⟩ r
    change B (B x v - (-ω (B x v) x) • v) r.val = 0 at h0
    have q := congrArg (fun u => ω u v) j
    have xx : B x x = 0 := by obtain ⟨_,_,_,_,hd,_⟩ := h; exact hd x
    simp only [h0, xx, (linForm h _).map_zero, (linForm h _).map_add, (linForm h _).map_smul, smul_eq_mul,
      (hf ⟨_,g⟩) v, B_anti h x (B v r.val - x), negForm h, hr, r.property v,
      ω_anti h r.val v, r.property _, hx, diagForm h, zero_smul, neg_zero, one_smul] at q
    linear_combination q
  · intro u hu
    have q : B v u.val ∈ rad h := (radEq h h5 x v hx _).mpr ⟨hg u, hu⟩
    have j := jac h v r.val u.val
    rw [eq', (h.2.1 _).map_add, hR, B_anti h v u.val, negLeft h, r.property _,
      u.property _, ω_anti h r.val v, r.property _] at j
    have a := hR ⟨_,g⟩ u
    have b := hR ⟨_,q⟩ r
    simp only [Submodule.coe_mk] at a b
    simp [a, b, (h.2.1 _).map_zero] at j
    exact j

theorem p1Normalized (h : IsOmegaLie B ω) (h5 : 5 ≤ Module.finrank ℂ V)
    (x v : V) (hx : ω x v = 1) (r : rad h)
    (hR : ∀ u w : rad h, B u.val w.val = 0)
    (hf : ∀ u : rad h, B x u.val ∈ rad h)
    (hg : ∀ u : rad h, ω (B v u.val) x = 0)
    (hr : ω (B v r.val) v = 1) (hb : ω (B x v) v = 0) :
    ∃ b : ℂ, ∃ s : rad h, b ≠ 0 ∧ ω (B v s.val) v = 1 ∧ B x v - b • v ∈ rad h ∧
      (∀ u : rad h, B x u.val = -(b * ω (B v u.val) v) • s.val) ∧
      (∃ t : rad h, ω (B v t.val) v = 0 ∧ ∀ u : rad h,
        B v u.val = b⁻¹ • u.val + ω (B v u.val) v • (t.val + x)) := by
  let b := -ω (B x v) x
  let f := B x r.val
  obtain ⟨p,g,hf0,hh⟩ := p1Shape h h5 x v hx r hR hf hg hr hb
  let l : rad h →ₗ[ℂ] ℂ := (linForm h v).mk' _ ∘ₗ (((h.1 v).mk' _) ∘ₗ (rad h).subtype)
  have ex (u : rad h) : B x u.val = l u • f := by
    have e := hh (u - l u • r) (by
      change ω (B v (u.val - l u • r.val)) v = 0
      rw [(h.1 v).map_sub,(h.1 v).map_smul,(linForm h v).map_sub,(linForm h v).map_smul,
        smul_eq_mul,hr,mul_one]
      change l u - l u = 0
      exact sub_self _)
    change B x (u.val - l u • r.val) = 0 at e
    rw [(h.1 x).map_sub,(h.1 x).map_smul] at e
    exact sub_eq_zero.mp e
  have step (u : rad h) (hu : l u = 0) :
      u.val = b • B v u.val - ω (B v (B v u.val)) v • f := by
    have w : B v u.val ∈ rad h := (radEq h h5 x v hx _).mpr ⟨hg _,hu⟩
    have j := jac h x v u.val
    have e : B x v = (B x v - b • v) + b • v := (sub_add_cancel ..).symm
    have t := hR ⟨_,p⟩ u
    change B (B x v - b • v) u.val = 0 at t
    have q := ex ⟨_,w⟩
    change B x (B v u.val) = ω (B v (B v u.val)) v • f at q
    rw [B_anti h x u.val, ex, hu, zero_smul, e, (h.2.1 _).map_add, (h.2.1 _).map_smul,
      t, B_anti h x (B v u.val), q, neg_zero, (h.2.1 _).map_zero, hx, u.property _,
      ω_anti h u.val v, u.property _] at j
    simp only [zero_add,add_zero,zero_smul,neg_zero,one_smul] at j
    linear_combination (norm := abel) -j
  have bn : b ≠ 0 := by
    intro bz
    have hd := (splitRad h h5 x v hx).finrank_eq
    simp only [Module.finrank_prod,Module.finrank_self] at hd
    have hrk := l.finrank_range_add_finrank_ker
    have hb' := (LinearMap.range l).finrank_le
    rw [Module.finrank_self] at hb'
    let F : rad h := ⟨f,hf r⟩
    have sub : LinearMap.ker l ≤ Submodule.span ℂ {F} := by
      intro u hu
      have e := step u (LinearMap.mem_ker.mp hu)
      rw [bz,zero_smul,zero_sub,← neg_smul] at e
      exact Submodule.mem_span_singleton.mpr ⟨_,Subtype.ext e.symm⟩
    have t := Submodule.finrank_mono sub
    have bf : Module.finrank ℂ (Submodule.span ℂ {F}) ≤ 1 := by
      by_cases k : F = 0
      · rw [k, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]; exact Nat.zero_le _
      · rw [finrank_span_singleton k]
    omega
  let s : rad h := ⟨(-b⁻¹) • f,(rad h).smul_mem _ (hf r)⟩
  have hs : l s = 1 := by
    change ω (B v ((-b⁻¹) • f)) v = 1
    rw [(h.1 v).map_smul, (linForm h v).map_smul, smul_eq_mul, show ω (B v f) v = -b from hf0]
    field_simp
  have xeq (u : rad h) : B x u.val = -(b * l u) • s.val := by
    rw [ex]
    change _ = _ • ((-b⁻¹) • f)
    rw [smul_smul]
    congr 1
    field_simp
  have eq0 (u : rad h) (hu : l u = 0) : B v u.val = b⁻¹ • u.val := by
    have e := step u hu
    have q := congrArg (fun v' => ω (B v v') v) e
    simp only [(h.1 v).map_sub, (h.1 v).map_smul, (linForm h v).map_sub,
      (linForm h v).map_smul, smul_eq_mul, show ω (B v f) v = -b from hf0,
      show ω (B v u.val) v = 0 from hu] at q
    have t : ω (B v (B v u.val)) v = 0 := by
      apply (mul_eq_zero.mp (show b * ω (B v (B v u.val)) v = 0 by linear_combination -q / 2)).resolve_left bn
    rw [t,zero_smul,sub_zero] at e
    exact (congrArg (fun w => b⁻¹ • w) e).trans (inv_smul_smul₀ bn _) |>.symm
  have ht : B v s.val - x ∈ rad h := by
    apply (radEq h h5 x v hx _).mpr
    simp [ort, (linForm h _).map_sub, hg, diagForm h, hx, show ω (B v s.val) v = 1 from hs]
  let t : rad h := ⟨B v s.val - x,ht⟩
  have lt : l t = b⁻¹ := by
    have j := jac h x v s.val
    have e : B x v = (B x v - b • v) + b • v := (sub_add_cancel ..).symm
    have a := hR ⟨_,p⟩ s
    change B (B x v - b • v) s.val = 0 at a
    have ew : B v s.val = t.val + x := (sub_add_cancel ..).symm
    have xx : B x x = 0 := by obtain ⟨_,_,_,_,he,_⟩ := h; exact he x
    rw [B_anti h x s.val, xeq, hs, e, (h.2.1 _).map_add, (h.2.1 _).map_smul, a,
      B_anti h x (B v s.val), ew, (h.1 _).map_add, xeq, xx,
      negLeft h, (h.2.1 _).map_smul, B_anti h v s.val, hx, s.property _,
      ω_anti h s.val v, s.property _] at j
    rw [ew] at j
    have q := congrArg (fun v' => ω (B v v') v) j
    simp only [(h.1 v).map_add,(h.1 v).map_smul,(h.1 v).map_neg,
      (linForm h v).map_add,(linForm h v).map_smul,(linForm h v).map_neg,
      (h.1 v).map_zero,(linForm h v).map_zero,smul_eq_mul,one_smul,zero_smul,neg_zero,
      show ω (B v s.val) v = 1 from hs,show ω (B v t.val) v = l t from rfl] at q
    exact eq_inv_of_mul_eq_one_left (show l t * b = 1 by linear_combination q)
  refine ⟨b,s,bn,hs,p,xeq,t - b⁻¹ • s,?_,?_⟩
  · change l (t - b⁻¹ • s) = 0
    simp [lt,hs]
  · intro u
    have e := eq0 (u - l u • s) (by simp [hs])
    change B v (u.val - l u • s.val) = b⁻¹ • (u.val - l u • s.val) at e
    rw [(h.1 v).map_sub,(h.1 v).map_smul] at e
    change _ = b⁻¹ • u.val + l u • ((B v s.val - x - b⁻¹ • s.val) + x)
    linear_combination (norm := module) e

theorem firstCoord {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (l : W →ₗ[ℂ] ℂ) (s : W) (hs : l s = 1) :
    ∃ (m : ℕ) (g : W ≃ₗ[ℂ] (Fin m → ℂ)) (i : Fin m),
      Module.finrank ℂ W = m ∧ g s = Pi.single i 1 ∧ ∀ u, g u i = l u := by
  let n := Module.finrank ℂ (LinearMap.ker l)
  let b := Module.finBasisOfFinrankEq ℂ (LinearMap.ker l) (rfl : Module.finrank ℂ _ = n)
  have hi (c : ℂ) (v : W) (hv : v ∈ LinearMap.ker l) (he : c • s + v = 0) : c = 0 := by
    have hq := congrArg l he
    simpa [hs, LinearMap.mem_ker.mp hv] using hq
  have sp (v : W) : ∃ c : ℂ, v + c • s ∈ LinearMap.ker l := by
    exact ⟨-l v, by simp [LinearMap.mem_ker,hs]⟩
  let f := Module.Basis.mkFinCons s b hi sp
  have k : f 0 = s := by simp [f]
  refine ⟨n+1,f.equivFun,0,?_,?_,?_⟩
  · simpa using Module.finrank_eq_card_basis f
  · rw [← k]
    funext i
    simp [Module.Basis.equivFun_self,Pi.single_apply,eq_comm]
  · have q : l = f.coord 0 := by
      apply f.ext
      intro j
      induction j using Fin.cases with
      | zero => rw [Module.Basis.coord_apply,Module.Basis.repr_self,k,hs]; simp
      | succ j =>
        have e := LinearMap.mem_ker.mp (b j).property
        rw [Module.Basis.coord_apply,Module.Basis.repr_self]
        simpa [f] using e
    intro u
    exact (congrArg (fun F => F u) q).symm

theorem p1Iso (h : IsOmegaLie B ω) (h5 : 5 ≤ Module.finrank ℂ V)
    (x v : V) (hx : ω x v = 1)
    (hR : ∀ u w : rad h, B u.val w.val = 0)
    (a : ℂ) (s t : rad h) (ha : a ≠ 0) (hs : ω (B v s.val) v = 1)
    (ht : ω (B v t.val) v = 0) (p : B x v - a • v ∈ rad h)
    (f : ∀ u : rad h, B x u.val = -(a * ω (B v u.val) v) • s.val)
    (g : ∀ u : rad h, B v u.val = a⁻¹ • u.val + ω (B v u.val) v • (t.val + x)) :
    ∃ m B', Module.finrank ℂ V = m + 2 ∧ IsModel2 m B' ∧ IsIso B ω B' om2 := by
  let l : rad h →ₗ[ℂ] ℂ := (linForm h v).mk' _ ∘ₗ (((h.1 v).mk' _) ∘ₗ (rad h).subtype)
  obtain ⟨m,b,i,hd,hb,hl⟩ := firstCoord l s hs
  obtain ⟨k,kr,kx,kv,ko⟩ := form2 h h5 x v hx b
  let r : rad h := ⟨B x v - a • v,p⟩
  refine ⟨m,P1 a (b r) (b t) i, ?_, Or.inr ⟨a,b r,b t,i,ha, (hl t).trans ht,rfl⟩, k, ?_⟩
  · have d := (splitRad h h5 x v hx).finrank_eq
    simp only [Module.finrank_prod, Module.finrank_self] at d
    omega
  · intro u w
    refine ⟨?_,ko u w⟩
    obtain ⟨⟨u,c,d⟩,rfl⟩ := (splitRad h h5 x v hx).symm.surjective u
    obtain ⟨⟨w,e,j⟩,rfl⟩ := (splitRad h h5 x v hx).symm.surjective w
    change k (B (u.val + c • x + d • v) (w.val + e • x + j • v)) =
      P1 a (b r) (b t) i (k (u.val + c • x + d • v)) (k (w.val + e • x + j • v))
    have z : B x v = r.val + a • v := (sub_add_cancel ..).symm
    rw [expand2 h x v u w (hR u w),z,g w,g u,f w,f u]
    have e0 (z : rad h) : ω (B v z.val) v = b z i := (hl z).symm
    simp only [e0, map_add,map_sub,map_smul,kr,kx,kv,hb,P1,om2,Prod.mk_add_mk,Prod.smul_mk,
      Prod.mk_sub_mk,Prod.mk.injEq,smul_eq_mul,Pi.add_apply,Pi.smul_apply,Pi.zero_apply,
      Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd]
    refine ⟨?_,?_,?_⟩ <;> first | module | ring

theorem abelianComplete (h : IsOmegaLie B ω) (h5 : 5 ≤ Module.finrank ℂ V)
    (x y : V) (hx : ω x y = 1) (hz : radChar h x y = 0) :
    ∃ m B', Module.finrank ℂ V = m + 2 ∧ IsModel2 m B' ∧ IsIso B ω B' om2 := by
  have hR := charZero h x y hx hz
  by_cases hn : ∃ r : rad h,
    coeffA h x y r ≠ 0 ∨ coeffB h x y r ≠ 0 ∨ coeffC h x y r ≠ 0
  · obtain ⟨r,hr⟩ := hn
    obtain ⟨u,v,hu,hf,hg,hw⟩ := chooseFrame h h5 x y hx hz r hr
    let s := (ω (B v r.val) v)⁻¹ • r
    have hs : ω (B v s.val) v = 1 := by
      change ω (B v ((ω (B v r.val) v)⁻¹ • r.val)) v = 1
      rw [(h.1 v).map_smul, (linForm h v).map_smul, smul_eq_mul, inv_mul_cancel₀ hw]
    obtain ⟨z,he,hf',hg',hs',hp⟩ := shiftX h h5 u v hu s hR hf hg hs
    obtain ⟨a,l,ha,hl,h1,h2,t,ht,h3⟩ := p1Normalized h h5 z v he s hR hf' hg' hs' hp
    exact p1Iso h h5 z v he hR a l t ha hl ht h1 h2 h3
  · push Not at hn
    have hh (w : V) (u : rad h) : B w u.val ∈ rad h := by
      rw [B_anti h u.val w]
      exact (rad h).neg_mem (zeroAction h h5 x y hx u (by simp [hz])
        (hn u).1 (hn u).2.1 (hn u).2.2 w)
    let a := ω (B x y) y
    let b := -ω (B x y) x
    let r := (splitRad h h5 x y hx (B x y)).1
    have he : B x y = r.val + a • x + b • y :=
      ((splitRad h h5 x y hx).symm_apply_apply (B x y)).symm
    have hnon : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h0
      push Not at h0
      have d := (splitRad h h5 x y hx).finrank_eq
      simp only [Module.finrank_prod, Module.finrank_self] at d
      let F : Module.End ℂ (rad h) := LinearMap.codRestrict (rad h)
        (((h.1 x).mk' _) ∘ₗ (rad h).subtype) (hh x)
      let G : Module.End ℂ (rad h) := LinearMap.codRestrict (rad h)
        (((h.1 y).mk' _) ∘ₗ (rad h).subtype) (hh y)
      have eq : G * F - F * G = 1 := by
        apply LinearMap.ext
        intro u
        apply Subtype.ext
        change B y (B x u.val) - B x (B y u.val) = u.val
        have j := jac h x y u.val
        rw [he,h0.1,h0.2,zero_smul,zero_smul,add_zero,add_zero,hR,
          B_anti h x (B y u.val), B_anti h x u.val, negLeft h, B_anti h y (B x u.val),
          hx, u.property _, ω_anti h u.val y, u.property _] at j
        simp only [zero_add,neg_neg,zero_smul,one_smul,add_zero,neg_zero] at j
        linear_combination (norm := abel) j
      have tr := congrArg (LinearMap.trace ℂ (rad h)) eq
      rw [map_sub, LinearMap.trace_mul_comm, sub_self, LinearMap.trace_one] at tr
      have h0' : Module.finrank ℂ (rad h) = 0 := by exact_mod_cast tr.symm
      omega
    let u := a • x + b • y
    have hu : B x y = r.val + u := by rw [he]; dsimp [u]; abel
    obtain ⟨v,hv,e⟩ : ∃ v, ω u v = 1 ∧ B u v = B x y := by
      rcases hnon with ha|hb
      · refine ⟨a⁻¹ • y,?_,?_⟩
        · simp [u,(h.2.2.1 _).map_smul,(linForm h _).map_add,(linForm h _).map_smul,diagForm h,hx,ha]
        · have hd : ∀ u, B u u = 0 := by obtain ⟨_,_,_,_,hd,_⟩ := h; exact hd
          simp [u,(h.1 _).map_smul,(h.2.1 _).map_add,(h.2.1 _).map_smul,hd,ha]
      · refine ⟨(-b⁻¹) • x,?_,?_⟩
        · simp [u,(h.2.2.1 _).map_neg,(h.2.2.1 _).map_smul,(linForm h _).map_add,(linForm h _).map_smul,
            diagForm h,ω_anti h x y,hx,hb]
        · have hd : ∀ u, B u u = 0 := by obtain ⟨_,_,_,_,hd,_⟩ := h; exact hd
          simp [u,(h.1 _).map_neg,(h.1 _).map_smul,(h.2.1 _).map_add,(h.2.1 _).map_smul,hd,B_anti h x y,hb]
    exact np1Frame h h5 u v hv r (e.trans hu) hR (hh u) (hh v)

def idealH (h : IsOmegaLie B ω) (x y : V) : Submodule ℂ V :=
  (LinearMap.ker (radChar h x y)).map (rad h).subtype

theorem memH (h : IsOmegaLie B ω) (x y v : V) :
    v ∈ idealH h x y ↔ ∃ hv : v ∈ rad h, radChar h x y ⟨v,hv⟩ = 0 := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r.property, LinearMap.mem_ker.mp hr⟩
  · rintro ⟨hr, he⟩
    exact ⟨⟨v,hr⟩,LinearMap.mem_ker.mpr he,rfl⟩

theorem bracketH (h : IsOmegaLie B ω) (x y : V) (hx : ω x y = 1)
    (r : rad h) (u : V) (hu : u ∈ idealH h x y) :
    B r.val u = radChar h x y r • u := by
  obtain ⟨p,q⟩ := (memH h x y u).mp hu
  rw [radBracket h x y hx _ _ r.property p]
  change radChar h x y r • u - radChar h x y ⟨u,p⟩ • r.val = _
  rw [q, zero_smul, sub_zero]

theorem hDim (h : IsOmegaLie B ω) (h5 : 5 ≤ Module.finrank ℂ V)
    (x y : V) (hx : ω x y = 1) : 2 ≤ Module.finrank ℂ (idealH h x y) := by
  have hd := (splitRad h h5 x y hx).finrank_eq
  simp only [Module.finrank_prod, Module.finrank_self] at hd
  have hr := (radChar h x y).finrank_range_add_finrank_ker
  have hb := (LinearMap.range (radChar h x y)).finrank_le
  rw [Module.finrank_self] at hb
  rw [idealH, ← (Submodule.equivMapOfInjective _ (rad h).subtype_injective _).finrank_eq]
  omega

theorem hAction (h : IsOmegaLie B ω) (h5 : 5 ≤ Module.finrank ℂ V)
    (x y : V) (hx : ω x y = 1) (z : V)
    (hz : ∀ u ∈ idealH h x y, B z u ∈ rad h) :
    ∀ u ∈ idealH h x y, B z u ∈ idealH h x y := by
  intro u hu
  refine (memH h x y (B z u)).mpr ⟨hz u hu, ?_⟩
  let d := radChar h x y ⟨B z u,hz u hu⟩
  by_contra hn
  have q (w : idealH h x y) : w.val ∈ Submodule.span ℂ {u} := by
    have j := jac h z u w.val
    obtain ⟨p,_⟩ := (memH h x y u).mp hu
    obtain ⟨s,_⟩ := (memH h x y w.val).mp w.property
    rw [bracketH h x y hx ⟨B z u,hz u hu⟩ w.val w.property,
      bracketH h x y hx ⟨u,p⟩ w.val w.property, B_anti h z w.val, negLeft h,
      bracketH h x y hx ⟨B z w.val,hz _ w.property⟩ u hu,
      ω_anti h u z, p _, p _, s _] at j
    have e : radChar h x y ⟨u,p⟩ = 0 := by obtain ⟨_,e⟩ := (memH h x y u).mp hu; exact e
    simp only [e, zero_smul, neg_zero, (h.2.1 _).map_zero, add_zero] at j
    have ew : w.val = (d⁻¹ * radChar h x y ⟨B z w.val,hz _ w.property⟩) • u := by
      rw [mul_smul]
      have h0 : d • w.val = radChar h x y ⟨B z w.val,hz _ w.property⟩ • u := by
        dsimp [d]
        linear_combination (norm := abel) j
      rw [← h0,inv_smul_smul₀ hn]
    rw [ew]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have t : idealH h x y ≤ Submodule.span ℂ {u} := fun w hw => q ⟨w,hw⟩
  have ne := Submodule.finrank_mono t
  have e := hDim h h5 x y hx
  have b : Module.finrank ℂ (Submodule.span ℂ {u}) ≤ 1 := by
    by_cases h0 : u = 0
    · rw [h0,Submodule.span_singleton_eq_bot.mpr rfl,finrank_bot]; exact Nat.zero_le _
    · rw [finrank_span_singleton h0]
  omega

theorem axisH (h : IsOmegaLie B ω) (h5 : 5 ≤ Module.finrank ℂ V)
    (x y : V) (hx : ω x y = 1) (u : rad h)
    (hu : radChar h x y u = 0)
    (a : rad h) (ha : radChar h x y a = 1) :
    let p := coeffA h x y
    let q := coeffB h x y
    let t := coeffC h x y
    q a * t u - q u * t a = p u ∧
    (p a - 1) * q u = p u * q a ∧
    p u * t a = p a * t u := by
  obtain ⟨i,j,k⟩ := actionEquations h h5 x y hx a u
  dsimp only
  rw [hu,ha] at i j k
  refine ⟨?_,?_,?_⟩
  · linear_combination i
  · linear_combination j / 2
  · linear_combination k / 2

theorem lineH (p q t : ℂ) (x y z : ℂ)
    (i : q*z - y*t = x) (j : (p-1)*y = x*q) (k : x*t = p*z)
    (ne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    p * (p-1) + q*t = 0 ∧ x^2+y*z = 0 := by
  have e : x^2 + y*z = 0 := by linear_combination -x * i - z * j - y * k
  refine ⟨?_,e⟩
  by_cases hx : x = 0
  · rw [hx] at i j k e ne
    rw [zero_pow (by decide : 2 ≠ 0), zero_add] at e
    rcases ne.resolve_left (not_not.mpr rfl) with hy|hz
    · have hz := (mul_eq_zero.mp e).resolve_left hy
      rw [hz] at i
      have ht : t = 0 := by
        apply (mul_eq_zero.mp (show y*t = 0 by linear_combination -i)).resolve_left hy
      have hp : p - 1 = 0 := by
        apply (mul_eq_zero.mp (show (p-1)*y = 0 by linear_combination j)).resolve_right hy
      rw [ht,hp]; ring
    · have hy := (mul_eq_zero.mp e).resolve_right hz
      rw [hy] at i
      have hq : q = 0 := by
        apply (mul_eq_zero.mp (show q*z = 0 by linear_combination i)).resolve_right hz
      have hp : p = 0 := by
        apply (mul_eq_zero.mp (show p*z = 0 by linear_combination -k)).resolve_right hz
      rw [hq,hp]; ring
  · apply (mul_eq_zero.mp (show x^2 * (p * (p-1) + q*t) = 0 by
      linear_combination p*(p-1)*e - x*t*j + (p-1)*y*k)).resolve_left (pow_ne_zero 2 hx)

theorem charPlane (h : IsOmegaLie B ω) (h5 : 5 ≤ Module.finrank ℂ V)
    (x y : V) (hx : ω x y = 1) (r : rad h) (v w : V) :
    dw B ω v w r.val = ω v w * radChar h x y r := by
  have e (u : V) : ω (B r.val u) x = -(coeffC h x y r * ω u y -
      (radChar h x y r - coeffA h x y r) * ω u x) := neg_eq_iff_eq_neg.mp
        (actFormula h h5 x y hx r u).2
  unfold dw
  rw [ω_anti h r.val (B v w), r.property _, B_anti h r.val w, negForm h,
    formCoords h h5 x y hx (B r.val v) w, formCoords h h5 x y hx (B r.val w) v,
    formCoords h h5 x y hx v w, (actFormula h h5 x y hx r v).1,
    (actFormula h h5 x y hx r w).1, e, e]
  ring

theorem changePlane (h : IsOmegaLie B ω) (h5 : 5 ≤ Module.finrank ℂ V)
    (x y : V) (hx : ω x y = 1) (v w : V) (hv : ω v w = 1) :
    radChar h v w = radChar h x y := by
  apply LinearMap.ext
  intro r
  change dw B ω v w r.val = _
  rw [charPlane h h5 x y hx, hv, one_mul]

theorem hRad (h : IsOmegaLie B ω) (x y : V) (u : idealH h x y) :
    u.val ∈ rad h := ((memH h x y u.val).mp u.property).choose

theorem hForm (h : IsOmegaLie B ω) (x y : V) (u : idealH h x y) (v : V) :
    ω u.val v = 0 := hRad h x y u v

theorem hAbelian (h : IsOmegaLie B ω) (x y : V) (hx : ω x y = 1)
    (u v : idealH h x y) : B u.val v.val = 0 := by
  obtain ⟨p,hp⟩ := (memH h x y u.val).mp u.property
  rw [bracketH h x y hx ⟨u.val,p⟩ _ v.property,hp,zero_smul]

theorem hSplit (h : IsOmegaLie B ω) (x y : V) (a : rad h)
    (ha : radChar h x y a = 1) (r : rad h) :
    ∃ u : idealH h x y, r.val = u.val + radChar h x y r • a.val := by
  let z := r - radChar h x y r • a
  have hz : z.val ∈ idealH h x y := (memH h x y _).mpr
    ⟨z.property,by change radChar h x y z = 0; simp [z, ha]⟩
  exact ⟨⟨z.val,hz⟩, (sub_add_cancel ..).symm⟩

theorem decompThree (h : IsOmegaLie B ω) (h5 : 5 ≤ Module.finrank ℂ V)
    (x y : V) (hx : ω x y = 1) (a : rad h)
    (ha : radChar h x y a = 1) (v : V) :
    ∃ (u : idealH h x y) (c : ℂ),
      v = u.val + c • a.val + ω v y • x + (-ω v x) • y := by
  let r := (splitRad h h5 x y hx v).1
  obtain ⟨u,e⟩ := hSplit h x y a ha r
  refine ⟨u,radChar h x y r,?_⟩
  rw [← e]
  exact ((splitRad h h5 x y hx).symm_apply_apply v).symm

theorem axisNormal (h : IsOmegaLie B ω) (h5 : 5 ≤ Module.finrank ℂ V)
    (x y : V) (hx : ω x y = 1) (a : rad h)
    (ha : radChar h x y a = 1) :
    ∃ u v : V, ω u v = 1 ∧ ω (B a.val v) v = 0 ∧
      (∀ r : rad h, radChar h x y r = 0 → ω (B r.val v) v = 0 ∧
       ω (B r.val v) u = 0 ∧ ω (B r.val u) v = 0) := by
  by_cases hn : ∃ r : rad h, radChar h x y r = 0 ∧
      (coeffA h x y r ≠ 0 ∨ coeffB h x y r ≠ 0 ∨ coeffC h x y r ≠ 0)
  · obtain ⟨r,hr,hn⟩ := hn
    have eq (s : rad h) (hs : radChar h x y s = 0) : ∃ k,
        coeffA h x y s = k * coeffA h x y r ∧ coeffB h x y s = k * coeffB h x y r ∧
        coeffC h x y s = k * coeffC h x y r := by
      obtain ⟨p,q,t⟩ := actionEquations h h5 x y hx r s
      simp only [hr,hs,zero_mul,sub_zero] at p q t
      apply scalarAction _ _ _ _ _ _ (sub_eq_zero.mp p) _ _ hn
      · linear_combination q / 2
      · linear_combination t / 2
    obtain ⟨p,q,t⟩ := axisH h h5 x y hx r hr a ha
    have hd := (lineH _ _ _ _ _ _ p q t hn).2
    have e : ∃ w, ω (B r.val w) w ≠ 0 := by
      by_cases hb : coeffB h x y r ≠ 0
      · exact ⟨y,hb⟩
      by_cases hc : coeffC h x y r ≠ 0
      · exact ⟨x,fun hh => hc (neg_eq_zero.mpr hh)⟩
      have h0 := hn.resolve_right (not_or.mpr ⟨hb,hc⟩)
      rw [not_ne_iff.mp hb,not_ne_iff.mp hc,zero_mul,add_zero] at hd
      exact (h0 (sq_eq_zero_iff.mp hd)).elim
    obtain ⟨w,hw⟩ := e
    let v := B r.val w
    let u := (ω v w)⁻¹ • w
    have hu : ω u v = -1 := by
      rw [(linForm h v).map_smul,smul_eq_mul,ω_anti h v w]
      exact (mul_neg _ _).trans (congrArg Neg.neg (inv_mul_cancel₀ hw))
    have h0 : B r.val v ∈ rad h := nilImage h h5 x y hx r hr hd w
    have e0 : ω (B a.val v) v = 0 := by
      have j := actionJac h x y hx a r w
      rw [hr,ha,zero_smul,one_smul,sub_zero] at j
      have g := congrArg (fun z => ω z v) j
      rw [(linForm h v).map_sub] at g
      change ω (B a.val v) v - ω (B r.val (B a.val w)) v = ω v v at g
      rw [diagForm h] at g
      have t : ω (B r.val (B a.val w)) v = 0 := by
        have q := charPlane h h5 x y hx r (B a.val w) v
        unfold dw at q
        rw [ω_anti h r.val (B (B a.val w) v), r.property _, B_anti h r.val v,
          negForm h, h0 _, hr] at q
        linear_combination q
      exact sub_eq_zero.mp g |>.trans t
    refine ⟨-u,v,by rw [negForm h,hu,neg_neg],e0,?_⟩
    intro s hs
    obtain ⟨k,p',q',t'⟩ := eq s hs
    have e1 (z : V) : B s.val z - k • B r.val z ∈ rad h := by
      apply (radEq h h5 x y hx _).mpr
      have g1 := actFormula h h5 x y hx r z
      have g2 := actFormula h h5 x y hx s z
      rw [hs,p',q',t'] at g2
      rw [hr] at g1
      constructor
      · rw [(linForm h x).map_sub,(linForm h x).map_smul,smul_eq_mul]
        linear_combination -g2.2 + k * g1.2
      · rw [(linForm h y).map_sub,(linForm h y).map_smul,smul_eq_mul]
        linear_combination g2.1 - k * g1.1
    have e2 : B s.val v ∈ rad h := by
      have f := (rad h).add_mem (e1 v) ((rad h).smul_mem k h0)
      rw [sub_add_cancel] at f
      exact f
    refine ⟨e2 _,e2 _,?_⟩
    have h3 : ω (B r.val (-u)) v = 0 := by
      simp [u,(h.1 _).map_neg,(h.1 _).map_smul,negForm h,(linForm h _).map_smul,v,diagForm h]
    have f : ω (B s.val (-u) - k • B r.val (-u)) v = 0 := e1 (-u) v
    rwa [(linForm h v).map_sub,(linForm h v).map_smul,h3,smul_zero,sub_zero] at f
  · push Not at hn
    let L := splitRad h h5 x y hx
    let A : Module.End ℂ (ℂ × ℂ) := {
      toFun := fun p => (L (B a.val (L.symm (0,p)))).2
      map_add' := by
        intro p q
        rw [show ((0 : rad h),p+q) = (0,p)+(0,q) by simp, map_add,
          (h.1 _).map_add,map_add]
        rfl
      map_smul' := by
        intro c p
        rw [show ((0 : rad h),c • p) = c • (0,p) by simp, map_smul,
          (h.1 _).map_smul,map_smul]
        rfl }
    obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue A
    obtain ⟨p,hp,hp0⟩ := hc.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hp
    let v := L.symm (0,p)
    have ep : L v = (0,p) := L.apply_symm_apply _
    have ev : ω (B a.val v) v = 0 := by
      have t : (L (B a.val v)).2 = c • (L v).2 := by rw [ep]; exact hp
      have i := congrArg Prod.fst t
      have j := congrArg Prod.snd t
      change ω (B a.val v) y = c * ω v y at i
      change -ω (B a.val v) x = c * -ω v x at j
      rw [formCoords h h5 x y hx, i, neg_eq_iff_eq_neg.mp j]
      ring
    obtain ⟨u,hu⟩ : ∃ u, ω u v = 1 := by
      by_contra h0
      have w : v ∈ rad h := by
        intro z
        rw [ω_anti h z v]
        exact neg_eq_zero.mpr (by
          by_contra he
          exact h0 ⟨(ω z v)⁻¹ • z,by rw [(linForm h v).map_smul,smul_eq_mul,inv_mul_cancel₀ he]⟩)
      have q := congrArg Prod.snd ep
      change (ω v y,-ω v x) = p at q
      apply hp0
      rw [← q,w y,w x,neg_zero]
      rfl
    refine ⟨u,v,hu,ev,fun r hr => ?_⟩
    specialize hn r hr
    have e := zeroAction h h5 x y hx r hr hn.1 hn.2.1 hn.2.2
    exact ⟨e v v,e v u,e u v⟩

theorem hOff (h : IsOmegaLie B ω) (h5 : 5 ≤ Module.finrank ℂ V)
    (x y : V) (hx : ω x y = 1)
    (hz : ∀ u : idealH h x y, B y u.val = 0)
    (hf : ∀ u : idealH h x y, B x u.val - (-ω (B x u.val) x) • y ∈ rad h) :
    ∀ u : idealH h x y, B x u.val - (-ω (B x u.val) x) • y ∈ idealH h x y := by
  intro u
  let l := fun w : idealH h x y => -ω (B x w.val) x
  let f := fun w : idealH h x y => B x w.val - l w • y
  let d := fun w : idealH h x y => radChar h x y ⟨f w,hf w⟩
  refine (memH h x y _).mpr ⟨hf u,?_⟩
  change d u = 0
  by_contra hn
  have e (w : idealH h x y) : d u • w.val =
      d w • u.val + l w • B y u.val - l u • B y w.val := by
    have j := jac h x u.val w.val
    have eu : B x u.val = f u + l u • y := (sub_add_cancel ..).symm
    have ew : B x w.val = f w + l w • y := (sub_add_cancel ..).symm
    rw [hAbelian h x y hx u w, (h.2.1 x).map_zero, B_anti h x w.val,negLeft h,eu,ew,
      (h.2.1 _).map_add,(h.2.1 _).map_add,(h.2.1 _).map_smul,(h.2.1 _).map_smul,
      hForm h x y u, hForm h x y w,ω_anti h u.val x,hForm h x y u] at j
    have a := bracketH h x y hx ⟨f u,hf u⟩ w.val w.property
    have b := bracketH h x y hx ⟨f w,hf w⟩ u.val u.property
    change B (f u) w.val = d u • w.val at a
    change B (f w) u.val = d w • u.val at b
    rw [a,b] at j
    simp only [zero_smul,neg_zero,zero_add,add_zero] at j
    linear_combination (norm := abel) j
  have t : idealH h x y ≤ Submodule.span ℂ {u.val} := by
    intro w hw
    have p := e ⟨w,hw⟩
    rw [hz,hz,smul_zero,smul_zero,add_zero,sub_zero] at p
    apply Submodule.mem_span_singleton.mpr
    exact ⟨(d u)⁻¹ * d ⟨w,hw⟩,by rw [mul_smul,← p,inv_smul_smul₀ hn]⟩
  have ne := Submodule.finrank_mono t
  have hd := hDim h h5 x y hx
  have b : Module.finrank ℂ (Submodule.span ℂ {u.val}) ≤ 1 := by
    by_cases he : u.val = 0
    · rw [he,Submodule.span_singleton_eq_bot.mpr rfl,finrank_bot]; exact Nat.zero_le _
    · rw [finrank_span_singleton he]
  omega

theorem nonzeroCase (h : IsOmegaLie B ω) (h5 : 5 ≤ Module.finrank ℂ V)
    (x y : V) (hx : ω x y = 1) (a : rad h) (ha : radChar h x y a = 1)
    (hy : ω (B a.val y) y = 0)
    (hr : ∀ u : idealH h x y, ω (B y u.val) y = 0 ∧ ω (B y u.val) x = 0 ∧
      ω (B x u.val) y = 0)
    (gh : ∀ u : idealH h x y, B y u.val ∈ idealH h x y)
    (fx : ∀ u : idealH h x y, B x u.val - (-ω (B x u.val) x) • y ∈ rad h)
    (hn : ¬ ∀ u : idealH h x y, B x u.val ∈ rad h) :
    ω (B y a.val) x = 1 ∧ ∃ b : ℂ, ∀ u : idealH h x y, B y u.val = b • u.val := by
  let c := ω (B y a.val) x
  have e : ω (B x a.val) y = c - 1 := by
    change dw B ω x y a.val = 1 at ha
    unfold dw at ha
    rw [ω_anti h a.val (B x y), a.property _, B_anti h x a.val, negForm h] at ha
    dsimp [c]
    linear_combination -ha
  have ty : ω (B y a.val) y = 0 := by rw [B_anti h a.val y,negForm h,hy,neg_zero]
  obtain ⟨u,hu⟩ := not_forall.mp hn
  have ln0 : ω (B x u.val) x ≠ 0 := by
    intro he
    exact hu ((radEq h h5 x y hx _).mpr ⟨he,(hr u).2.2⟩)
  have e0 : c = 1 := by
    have j := jac h x a.val u.val
    have q := bracketH h x y hx a _ u.property
    have z := radBracket h x y hx _ _ a.property (fx u)
    rw [(h.1 _).map_sub,(h.1 _).map_smul] at z
    change _ = radChar h x y a • _ - _ at z
    rw [ha,one_smul] at z
    have t := congrArg (fun v => ω v x) z
    have g := actFormula h h5 x y hx ⟨u.val,hRad h x y u⟩ (B x a.val)
    have t1 : ω (B (B x a.val) u.val) x = (c-1) * ω (B x u.val) x := by
      have r : radChar h x y ⟨u.val,hRad h x y u⟩ = 0 := by
        obtain ⟨p,hp⟩ := (memH h x y _).mp u.property
        exact hp
      have w : coeffA h x y ⟨u.val,hRad h x y u⟩ = 0 := by
        change ω (B u.val x) y = _
        rw [B_anti h x u.val,negForm h,(hr u).2.2,neg_zero]
      have w' : coeffC h x y ⟨u.val,hRad h x y u⟩ = ω (B x u.val) x := by
        change -ω (B u.val x) x = _
        rw [B_anti h x u.val,negForm h,neg_neg]
      rw [B_anti h u.val (B x a.val),negForm h,g.2,w,w',r,e]
      ring
    rw [q,ha,one_smul,B_anti h x u.val,negLeft h,B_anti h a.val (B x u.val),
      ω_anti h a.val x,a.property _,a.property _,hForm h x y u] at j
    have f := congrArg (fun v => ω v x) j
    simp only [(linForm h x).map_add,(linForm h x).map_sub,(linForm h x).map_smul,
      (linForm h x).map_zero,negForm h,smul_eq_mul,t1,diagForm h,ω_anti h x y,hx,a.property x,
      B_anti h y u.val, B_anti h y a.val,neg_zero,zero_smul] at f t
    dsimp [c] at f t ⊢
    apply (sub_eq_zero.mp (show ω (B y a.val) x - 1 = 0 by
      apply (mul_eq_zero.mp (show (ω (B y a.val) x - 1) * ω (B x u.val) x = 0 by
        linear_combination (f - t) / 2)).resolve_right ln0))
  refine ⟨e0,?_⟩
  obtain ⟨w,b,ew⟩ := decompThree h h5 x y hx a ha (B y a.val)
  rw [ty,zero_smul,add_zero,show ω (B y a.val) x = 1 from e0,neg_one_smul] at ew
  have eq (u : idealH h x y) : B y u.val = b • u.val := by
    have j := jac h y a.val u.val
    have p := bracketH h x y hx a _ u.property
    have q := bracketH h x y hx a _ (gh u)
    change B a.val (B y u.val) = _ at q
    rw [p,ha,one_smul,B_anti h y u.val,negLeft h,B_anti h a.val (B y u.val),q,ha,one_smul,
      ew,(h.2.1 _).map_add,(h.2.1 _).map_add,(h.2.1 _).map_smul,negLeft h,
      hAbelian h x y hx w u,p,ha,one_smul,ω_anti h a.val y,a.property _,a.property _,
      hForm h x y u] at j
    simp only [neg_zero,zero_smul,neg_neg,zero_add,add_zero] at j
    linear_combination (norm := abel) -j
  exact ⟨b,eq⟩

theorem hCase (h : IsOmegaLie B ω) (h5 : 5 ≤ Module.finrank ℂ V)
    (x y : V) (hx : ω x y = 1) (a : rad h) (ha : radChar h x y a = 1)
    (hy : ω (B a.val y) y = 0)
    (hH : ∀ r : rad h, radChar h x y r = 0 → ω (B r.val y) y = 0 ∧
      ω (B r.val y) x = 0 ∧ ω (B r.val x) y = 0) :
    (∀ u : idealH h x y, B y u.val ∈ idealH h x y) ∧
    ((∀ u : idealH h x y, B x u.val ∈ idealH h x y) ∨
      (ω (B y a.val) x = 1 ∧ ∃ b : ℂ, ∀ u : idealH h x y, B y u.val = b • u.val)) := by
  have hr (u : idealH h x y) : ω (B y u.val) y = 0 ∧ ω (B y u.val) x = 0 ∧
      ω (B x u.val) y = 0 := by
    obtain ⟨p,q⟩ := (memH h x y u.val).mp u.property
    obtain ⟨i,j,k⟩ := hH ⟨_,p⟩ q
    change ω (B u.val y) y = 0 at i
    change ω (B u.val y) x = 0 at j
    change ω (B u.val x) y = 0 at k
    simp [B_anti h u.val y,B_anti h u.val x,negForm h,i,j,k]
  have gy (u : idealH h x y) : B y u.val ∈ rad h :=
    (radEq h h5 x y hx _).mpr ⟨(hr u).2.1,(hr u).1⟩
  have gh (u : idealH h x y) : B y u.val ∈ idealH h x y :=
    hAction h h5 x y hx y (fun w hw => gy ⟨w,hw⟩) _ u.property
  have fx (u : idealH h x y) : B x u.val - (-ω (B x u.val) x) • y ∈ rad h := by
    apply (radEq h h5 x y hx _).mpr
    simp only [ort,(linForm h _).map_sub,(linForm h _).map_smul,smul_eq_mul,
      ω_anti h x y,hx,diagForm h,(hr u).2.2]
    constructor <;> ring
  refine ⟨gh,?_⟩
  by_cases hn : ∀ u : idealH h x y, B x u.val ∈ rad h
  · exact Or.inl fun u => hAction h h5 x y hx x (fun w hw => hn ⟨w,hw⟩) _ u.property
  · exact Or.inr (nonzeroCase h h5 x y hx a ha hy hr gh fx hn)

theorem firstCase (h : IsOmegaLie B ω) (h5 : 5 ≤ Module.finrank ℂ V)
    (x y : V) (hx : ω x y = 1) (a : rad h) (ha : radChar h x y a = 1)
    (hy : ω (B a.val y) y = 0)
    (hH : ∀ r : rad h, radChar h x y r = 0 → ω (B r.val y) y = 0 ∧
      ω (B r.val y) x = 0 ∧ ω (B r.val x) y = 0) :
    ∃ v : V, ω x v = 1 ∧ ω (B a.val v) v = 0 ∧
      (∀ u : idealH h x v, B v u.val ∈ idealH h x v) ∧
      (∀ u : idealH h x v, B x u.val - (-ω (B x u.val) x) • v ∈ idealH h x v) ∧
      ((∀ u : idealH h x v, B x u.val ∈ idealH h x v) ∨
        (ω (B v a.val) x = 1 ∧ ∀ u : idealH h x v, B v u.val = 0)) := by
  obtain ⟨gh,hh⟩ := hCase h h5 x y hx a ha hy hH
  rcases hh with hf|⟨c,b,t⟩
  · exact ⟨y,hx,hy,gh,fun u => by
      rw [show ω (B x u.val) x = 0 from hRad h x y ⟨_,hf u⟩ x,neg_zero,zero_smul,sub_zero]
      exact hf u,Or.inl hf⟩
  let v := y - b • a.val
  have hv : ω x v = 1 := by
    rw [(h.2.2.1 x).map_sub,(h.2.2.1 x).map_smul,ω_anti h a.val x,a.property _,
      hx,neg_zero,smul_zero,sub_zero]
  have hd : idealH h x v = idealH h x y := by
    unfold idealH
    rw [changePlane h h5 x y hx x v hv]
  have q (u : idealH h x v) : B v u.val = 0 := by
    have hu : u.val ∈ idealH h x y := hd ▸ u.property
    have z := t ⟨u.val,hu⟩
    change B y u.val = b • u.val at z
    change B (y - b • a.val) u.val = 0
    rw [(h.2.1 _).map_sub,(h.2.1 _).map_smul,
      z,bracketH h x y hx a _ hu,ha,one_smul,sub_self]
  have zz : B a.val a.val = 0 := by obtain ⟨_,_,_,_,he,_⟩ := h; exact he _
  have f (u : idealH h x v) : B x u.val - (-ω (B x u.val) x) • v ∈ rad h := by
    have hu : u.val ∈ idealH h x y := hd ▸ u.property
    obtain ⟨p,k⟩ := (memH h x y _).mp hu
    have j := (hH ⟨_,p⟩ k).2.2
    change ω (B u.val x) y = 0 at j
    apply (radEq h h5 x y hx _).mpr
    simp only [ort,(linForm h _).map_sub,(linForm h _).map_smul,smul_eq_mul,
      show v = y - b • a.val from rfl, ω_anti h x y,hx,diagForm h,a.property _,
      B_anti h x u.val,negForm h,j]
    rw [B_anti h x u.val,negForm h] at j
    rw [neg_eq_zero.mp j]
    constructor <;> ring
  refine ⟨v,hv,?_,fun u => by rw [q]; exact Submodule.zero_mem _,hOff h h5 x v hv q f,
    Or.inr ⟨?_,q⟩⟩
  · rw [show v = y - b • a.val from rfl,(h.1 _).map_sub,(h.1 _).map_smul,
      zz,smul_zero,sub_zero,(h.2.2.1 _).map_sub,(h.2.2.1 _).map_smul,
      ω_anti h a.val (B a.val y),a.property _,hy,neg_zero,smul_zero,sub_zero]
  · rw [show v = y - b • a.val from rfl,(h.2.1 _).map_sub,(h.2.1 _).map_smul,
      zz,smul_zero,sub_zero,c]

theorem splitActs (h : IsOmegaLie B ω) (h5 : 5 ≤ Module.finrank ℂ V)
    (x y : V) (hx : ω x y = 1) (a : rad h) (ha : radChar h x y a = 1)
    (hy : ω (B a.val y) y = 0) :
    ∃ (s t w : idealH h x y) (p q b c d e k : ℂ),
      B x a.val = s.val + p • a.val + (c-1) • x + b • y ∧
      B y a.val = t.val + q • a.val + (-c) • y ∧
      B x y = w.val + k • a.val + d • x + e • y := by
  obtain ⟨s,p,u⟩ := decompThree h h5 x y hx a ha (B x a.val)
  obtain ⟨t,q,v⟩ := decompThree h h5 x y hx a ha (B y a.val)
  obtain ⟨w,k,j⟩ := decompThree h h5 x y hx a ha (B x y)
  refine ⟨s,t,w,p,q,-ω (B x a.val) x,ω (B y a.val) x,ω (B x y) y,-ω (B x y) x,k,?_,?_,j⟩
  · change dw B ω x y a.val = 1 at ha
    unfold dw at ha
    rw [ω_anti h a.val (B x y),a.property _, B_anti h x a.val, negForm h] at ha
    have e : ω (B x a.val) y = ω (B y a.val) x - 1 := by linear_combination -ha
    exact u.trans (by rw [e])
  · rw [B_anti h a.val y,negForm h,hy,neg_zero,zero_smul,add_zero] at v
    rw [B_anti h a.val y]
    exact v

theorem actH (h : IsOmegaLie B ω) (x y : V) (hx : ω x y = 1)
    (a : rad h) (ha : radChar h x y a = 1) (u : idealH h x y) :
    B a.val u.val = u.val := by rw [bracketH h x y hx a _ u.property,ha,one_smul]

theorem actHT (h : IsOmegaLie B ω) (x y : V) (hx : ω x y = 1)
    (a : rad h) (ha : radChar h x y a = 1)
    (gh : ∀ u : idealH h x y, B y u.val ∈ idealH h x y)
    (u : idealH h x y) : B (B y a.val) u.val = 0 := by
  have j := jac h y a.val u.val
  rw [actH h x y hx a ha u,B_anti h y u.val,negLeft h,B_anti h a.val (B y u.val),
    actH h x y hx a ha ⟨_,gh u⟩,ω_anti h a.val y,a.property _,
    a.property _,hForm h x y u] at j
  simp only [neg_zero,zero_smul,add_zero,neg_neg] at j
  change B (B y a.val) u.val + -B y u.val + B y u.val = 0 at j
  linear_combination (norm := abel) j

theorem actHU (h : IsOmegaLie B ω) (x y : V) (hx : ω x y = 1)
    (a : rad h) (ha : radChar h x y a = 1)
    (fh : ∀ u : idealH h x y, B x u.val - (-ω (B x u.val) x) • y ∈ idealH h x y)
    (u : idealH h x y) :
    B (B x a.val) u.val = (-ω (B x u.val) x) • (y + B y a.val) := by
  have j := jac h x a.val u.val
  have e := actH h x y hx a ha ⟨_,fh u⟩
  change B a.val (B x u.val - (-ω (B x u.val) x) • y) =
    B x u.val - (-ω (B x u.val) x) • y at e
  rw [(h.1 _).map_sub,(h.1 _).map_smul,B_anti h y a.val] at e
  rw [actH h x y hx a ha u,B_anti h x u.val,negLeft h,B_anti h a.val (B x u.val),
    ω_anti h a.val x,a.property _,a.property _,hForm h x y u] at j
  simp only [neg_zero,zero_smul,add_zero,neg_neg] at j
  linear_combination (norm := module) j - e

theorem actHS (h : IsOmegaLie B ω) (x y : V) (hx : ω x y = 1)
    (u : idealH h x y) :
    B (B x y) u.val = u.val + B x (B y u.val) - B y (B x u.val) := by
  have j := jac h x y u.val
  rw [B_anti h x (B y u.val),B_anti h x u.val,negLeft h,B_anti h y (B x u.val),
    hx,ω_anti h u.val y,hForm h x y u,hForm h x y u] at j
  simp only [one_smul,neg_zero,zero_smul,add_zero,neg_neg] at j
  linear_combination (norm := abel) j

theorem actHXY (h : IsOmegaLie B ω) (x y : V) (hx : ω x y = 1)
    (a : rad h) :
    B (B x y) a.val = a.val + B x (B y a.val) - B y (B x a.val) := by
  have j := jac h x y a.val
  rw [B_anti h x (B y a.val),B_anti h x a.val,negLeft h,B_anti h y (B x a.val),
    hx,ω_anti h a.val y,a.property _,a.property _] at j
  simp only [one_smul,neg_zero,zero_smul,add_zero,neg_neg] at j
  linear_combination (norm := abel) j

theorem adjustH (h : IsOmegaLie B ω) (h5 : 5 ≤ Module.finrank ℂ V)
    (x y : V) (hx : ω x y = 1) (a : rad h) (ha : radChar h x y a = 1)
    (hy : ω (B a.val y) y = 0)
    (gh : ∀ u : idealH h x y, B y u.val ∈ idealH h x y)
    (fh : ∀ u : idealH h x y, B x u.val - (-ω (B x u.val) x) • y ∈ idealH h x y)
    (alt : (∀ u : idealH h x y, B x u.val ∈ idealH h x y) ∨
        (ω (B y a.val) x = 1 ∧ ∀ u : idealH h x y, B y u.val = 0)) :
    ∃ (u v : V) (s t : idealH h x y) (b c : ℂ),
      ω u v = 1 ∧ B u a.val = s.val + (c-1) • u + b • v ∧
      B v a.val = t.val + (-c) • v ∧
      (∀ w : idealH h x y, B v w.val ∈ idealH h x y) ∧
      (∀ w : idealH h x y, B u w.val - (-ω (B u w.val) u) • v ∈ idealH h x y) ∧
      (c ≠ 0 → ∀ w : idealH h x y, B v w.val = 0) ∧
      ((∀ w : idealH h x y, B u w.val ∈ idealH h x y) ∨ c = 1) := by
  obtain ⟨s,t,z,p,q,b,c,d,e,k,ex,ey,_⟩ := splitActs h h5 x y hx a ha hy
  obtain ⟨w,hw⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℂ (idealH h x y) by have := hDim h h5 x y hx; omega)
  have hw0 : w.val ≠ 0 := fun he => hw (Subtype.ext he)
  have ac : B a.val a.val = 0 := by obtain ⟨_,_,_,_,hd,_⟩ := h; exact hd _
  have ty (r : idealH h x y) : q • r.val = c • B y r.val := by
    have j := actHT h x y hx a ha gh r
    rw [ey,(h.2.1 _).map_add,(h.2.1 _).map_add,(h.2.1 _).map_smul,(h.2.1 _).map_smul,
      hAbelian h x y hx t r,actH h x y hx a ha r] at j
    linear_combination (norm := module) j
  have q0 : c = 0 → q = 0 := by
    intro hc
    exact (smul_eq_zero.mp (show q • w.val = 0 by rw [ty,hc,zero_smul])).resolve_right hw0
  have cz : (∀ r : idealH h x y, B y r.val = 0) → q = 0 := by
    intro h0
    exact (smul_eq_zero.mp (show q • w.val = 0 by rw [ty,h0,smul_zero])).resolve_right hw0
  let m := q/c
  have me : q = c*m := by
    by_cases hc : c = 0
    · simp [hc,q0 hc]
    · dsimp [m]; field_simp
  have v0 (r : idealH h x y) : c ≠ 0 → B y r.val = m • r.val := by
    intro hc
    apply (smul_right_injective V hc)
    change c • B y r.val = c • m • r.val
    rw [← ty,smul_smul,← me]
  let L : idealH h x y →ₗ[ℂ] ℂ := (linForm h x).mk' _ ∘ₗ (((h.1 x).mk' _) ∘ₗ (idealH h x y).subtype)
  have hz := L.finrank_range_add_finrank_ker
  have hL := (LinearMap.range L).finrank_le
  rw [Module.finrank_self] at hL
  have hd := hDim h h5 x y hx
  obtain ⟨r,hr⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℂ (LinearMap.ker L) by omega)
  have hr0 : r.val.val ≠ 0 := fun e => hr (Subtype.ext (Subtype.ext e))
  have l0 : ω (B x r.val.val) x = 0 := LinearMap.mem_ker.mp r.property
  have cm : c = 1 → p + b*m = 0 := by
    intro hc
    have g := actHU h x y hx a ha fh r.val
    rw [ex,ey,(h.2.1 _).map_add,(h.2.1 _).map_add,(h.2.1 _).map_add,
      (h.2.1 _).map_smul,(h.2.1 _).map_smul,(h.2.1 _).map_smul,hAbelian h x y hx s r.val,
      actH h x y hx a ha r.val,hc,sub_self,zero_smul,v0 r.val (by rw [hc]; exact one_ne_zero)] at g
    rw [l0,neg_zero,zero_smul] at g
    exact (smul_eq_zero.mp (show (p+b*m) • r.val.val = 0 by linear_combination (norm := module) g)).resolve_right hr0
  let n := -(p+b*m)/(c-1)
  have ne : p + b*m = -((c-1)*n) := by
    by_cases hc : c = 1
    · simp [hc,cm hc]
    · dsimp [n]
      field_simp [sub_ne_zero.mpr hc]
  let u := x - n • a.val
  let v := y - m • a.val
  have hv : ω u v = 1 := by
    simp only [u,v,(linForm h _).map_sub,(linForm h _).map_smul,
      (h.2.2.1 _).map_sub,(h.2.2.1 _).map_smul,ω_anti h a.val x,a.property _,hx]
    ring
  have f (r : idealH h x y) : B v r.val ∈ idealH h x y := by
    rw [show v = y - m • a.val from rfl,(h.2.1 _).map_sub,(h.2.1 _).map_smul,actH h x y hx a ha]
    exact (idealH h x y).sub_mem (gh r) ((idealH h x y).smul_mem _ r.property)
  have g (r : idealH h x y) : B u r.val = B x r.val - n • r.val := by
    rw [show u = x - n • a.val from rfl,(h.2.1 _).map_sub,(h.2.1 _).map_smul,actH h x y hx a ha]
  refine ⟨u,v,s,t,b,c,hv,?_,?_,f,?_,?_,?_⟩
  · rw [show u = x - n • a.val from rfl,(h.2.1 _).map_sub,(h.2.1 _).map_smul,ac,smul_zero,sub_zero,ex]
    change _ = s.val + (c-1) • (x - n • a.val) + b • (y - m • a.val)
    linear_combination (norm := module) ne • a.val
  · rw [show v = y - m • a.val from rfl,(h.2.1 _).map_sub,(h.2.1 _).map_smul,ac,smul_zero,sub_zero,ey,me]
    module
  · intro r
    have h0 : ω (B u r.val) u = ω (B x r.val) x := by
      rw [g,show u = x - n • a.val from rfl,(h.2.2.1 _).map_sub,(h.2.2.1 _).map_smul,
        (linForm h _).map_sub,(linForm h _).map_smul,hForm h x y r,
        ω_anti h a.val (B x r.val - n • r.val),a.property _]
      ring
    rw [h0,g]
    have k : ω (B x r.val) x = 0 ∨ m = 0 := by
      rcases alt with h0|⟨_,t⟩
      · exact Or.inl (hRad h x y ⟨_,h0 r⟩ x)
      · exact Or.inr (by simp [m,cz t])
    have e : (-ω (B x r.val) x) • v = (-ω (B x r.val) x) • y := by
      rcases k with k|k
      · rw [k,neg_zero,zero_smul,zero_smul]
      · simp [v,k]
    rw [e,sub_right_comm]
    exact (idealH h x y).sub_mem (fh r) ((idealH h x y).smul_mem _ r.property)
  · intro hc r
    rw [show v = y - m • a.val from rfl,(h.2.1 _).map_sub,(h.2.1 _).map_smul,
      actH h x y hx a ha,v0 r hc,sub_self]
  · rcases alt with h0|⟨c1,_⟩
    · left
      intro r
      rw [g]
      exact (idealH h x y).sub_mem (h0 r) ((idealH h x y).smul_mem _ r.property)
    · have eq := congrArg (fun v => ω v x) ey
      simp only [(linForm h x).map_add,(linForm h x).map_smul,hForm h x y t,
        a.property _,ω_anti h x y,hx,c1,smul_eq_mul] at eq
      exact Or.inr (by linear_combination -eq)

theorem lastCase (h : IsOmegaLie B ω) (h5 : 5 ≤ Module.finrank ℂ V)
    (x y : V) (hx : ω x y = 1) (a : rad h) (ha : radChar h x y a = 1)
    (s t w : idealH h x y) (b c k d e : ℂ)
    (ex : B x a.val = s.val + (c-1) • x + b • y)
    (ey : B y a.val = t.val + (-c) • y)
    (ez : B x y = w.val + k • a.val + d • x + e • y)
    (gh : ∀ u : idealH h x y, B y u.val ∈ idealH h x y)
    (fh : ∀ u : idealH h x y, B x u.val - (-ω (B x u.val) x) • y ∈ idealH h x y)
    (g0 : c ≠ 0 → ∀ u : idealH h x y, B y u.val = 0)
    (alt : (∀ u : idealH h x y, B x u.val ∈ idealH h x y) ∨ c = 1) :
    k = 1 ∧ (c ≠ 0 → d = 0) ∧ (c-1)*e = b*d ∧
    B x t.val - B y s.val = d • s.val + e • t.val ∧
    (∀ u : idealH h x y, (c-1) • B x u.val + b • B y u.val = (-ω (B x u.val) x) • t.val) := by
  have h1 (u : idealH h x y) :
      (c-1) • B x u.val + b • B y u.val = (-ω (B x u.val) x) • t.val := by
    have j := actHU h x y hx a ha fh u
    rw [ex,ey,(h.2.1 _).map_add,(h.2.1 _).map_add,(h.2.1 _).map_smul,
      (h.2.1 _).map_smul,hAbelian h x y hx s u] at j
    have eq : (-ω (B x u.val) x) * (1-c) = 0 := by
      rcases alt with f|c1
      · rw [show ω (B x u.val) x = 0 from hRad h x y ⟨_,f u⟩ x,neg_zero,zero_mul]
      · rw [c1,sub_self,mul_zero]
    linear_combination (norm := module) j + eq • y
  have j := actHXY h x y hx a
  have paa : B a.val a.val = 0 := by obtain ⟨_,_,_,_,he,_⟩ := h; exact he _
  rw [ez,(h.2.1 _).map_add,(h.2.1 _).map_add,(h.2.1 _).map_add,
    (h.2.1 _).map_smul,(h.2.1 _).map_smul,(h.2.1 _).map_smul,paa,
    B_anti h a.val w.val,actH h x y hx a ha w,ex,ey,
    (h.1 _).map_add,(h.1 _).map_add,(h.1 _).map_add,
    (h.1 _).map_smul,(h.1 _).map_smul,(h.1 _).map_smul,B_anti h x y,ez] at j
  have yy : B y y = 0 := by obtain ⟨_,_,_,_,he,_⟩ := h; exact he _
  rw [yy,smul_zero] at j
  have u := congrArg (fun v => ω v y) j
  have v := congrArg (fun v => ω v x) j
  have hx0 : ω (B x t.val) y = 0 := by
    have q := hRad h x y ⟨_,fh t⟩ y
    change ω (B x t.val - (-ω (B x t.val) x) • y) y = 0 at q
    rw [(linForm h y).map_sub,(linForm h y).map_smul,diagForm h,smul_zero,sub_zero] at q
    exact q
  have hy0 (v : V) : ω (B y s.val) v = 0 := hRad h x y ⟨_,gh s⟩ v
  simp only [(linForm h _).map_add,(linForm h _).map_sub,(linForm h _).map_smul,
    (linForm h _).map_neg,(linForm h _).map_zero,hForm h x y,a.property _,hy0,diagForm h,ω_anti h x y,hx,
    smul_eq_mul,hx0] at u v
  have hd : c*d = 0 := by linear_combination u
  have he : (c-1)*e = b*d + ω (B x t.val) x := by linear_combination v
  have t0 : ω (B x t.val) x = 0 := by
    by_cases hc : c = 1
    · have q := h1 t
      rw [hc,sub_self,zero_smul,g0 (by rw [hc]; exact one_ne_zero),smul_zero,add_zero] at q
      by_cases ht : t.val = 0
      · rw [ht,(h.1 _).map_zero,(linForm h _).map_zero]
      exact neg_eq_zero.mp ((smul_eq_zero.mp q.symm).resolve_right ht)
    · have q := h1 t
      have z := congrArg (fun u => ω u x) q
      simp only [(linForm h _).map_add,(linForm h _).map_smul,smul_eq_mul,hForm h x y,
        show ω (B y t.val) x = 0 from hRad h x y ⟨_,gh t⟩ x] at z
      exact (mul_eq_zero.mp (show (c-1)*ω (B x t.val) x = 0 by linear_combination z)).resolve_left
        (sub_ne_zero.mpr hc)
  rw [t0,add_zero] at he
  have diff : B x t.val - B y s.val = d • s.val + e • t.val + (k-1) • a.val := by
    linear_combination (norm := module) -j + hd • x - he • y
  have hq : k = 1 := by
    have hT : B x t.val ∈ idealH h x y := by
      have q := fh t
      rw [t0,neg_zero,zero_smul,sub_zero] at q
      exact q
    have h1' : (k-1) • a.val ∈ idealH h x y := by
      rw [show (k-1) • a.val = B x t.val - B y s.val - (d • s.val + e • t.val) by
        linear_combination (norm := abel) -diff]
      exact (idealH h x y).sub_mem ((idealH h x y).sub_mem hT (gh s))
        ((idealH h x y).add_mem ((idealH h x y).smul_mem _ s.property)
          ((idealH h x y).smul_mem _ t.property))
    obtain ⟨p,hp⟩ := (memH h x y _).mp h1'
    change radChar h x y ((k-1) • a) = 0 at hp
    simpa [ha,sub_eq_zero] using hp
  refine ⟨hq,fun hc => (mul_eq_zero.mp hd).resolve_left hc,he,?_,h1⟩
  rw [hq,sub_self,zero_smul,add_zero] at diff
  exact diff

theorem chart3 (h : IsOmegaLie B ω) (h5 : 5 ≤ Module.finrank ℂ V)
    (x y : V) (hx : ω x y = 1) (a : rad h)
    (ha : radChar h x y a = 1) {m : ℕ} (g : idealH h x y ≃ₗ[ℂ] (Fin m → ℂ)) :
    ∃ e : V ≃ₗ[ℂ] E3 m, (∀ u : idealH h x y, e u.val = (g u,0,0,0)) ∧
      e x = (0,1,0,0) ∧ e y = (0,0,1,0) ∧ e a.val = (0,0,0,1) ∧
      ∀ u v, om3 (e u) (e v) = ω u v := by
  let f : E3 m →ₗ[ℂ] V := {
    toFun := fun p => (g.symm p.1).val + p.2.2.2 • a.val + p.2.1 • x + p.2.2.1 • y
    map_add' := by
      intro p q
      simp only [Prod.fst_add, Prod.snd_add,map_add,Submodule.coe_add,add_smul]
      abel
    map_smul' := by
      intro c p
      simp only [Prod.smul_fst,Prod.smul_snd,map_smul,Submodule.coe_smul,smul_add,smul_smul]
      rfl }
  have inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u,b,c,d⟩ he
    change (g.symm u).val + d • a.val + b • x + c • y = 0 at he
    have t := congrArg (fun z => ω z y) he
    have q := congrArg (fun z => ω z x) he
    simp only [(linForm h _).map_add,(linForm h _).map_smul,(linForm h _).map_zero,
      hForm h x y,a.property _,diagForm h,ω_anti h x y,hx,smul_eq_mul] at t q
    have hb : b = 0 := by linear_combination t
    have hc : c = 0 := by linear_combination -q
    rw [hb,hc,zero_smul,zero_smul,add_zero,add_zero] at he
    let r : rad h := ⟨(g.symm u).val,hRad h x y _⟩
    have hr : radChar h x y r = 0 := by
      obtain ⟨_,z⟩ := (memH h x y _).mp (g.symm u).property
      exact z
    have e : r + d • a = 0 := Subtype.ext he
    have p := congrArg (radChar h x y) e
    simp [hr,ha] at p
    subst d
    rw [zero_smul,add_zero] at he
    have z : g.symm u = 0 := Subtype.ext he
    have k := congrArg g z
    simpa [hb,hc] using k
  have sur : Function.Surjective f := by
    intro v
    obtain ⟨u,c,e⟩ := decompThree h h5 x y hx a ha v
    refine ⟨(g u,ω v y,-ω v x,c),?_⟩
    change (g.symm (g u)).val + c • a.val + ω v y • x + (-ω v x) • y = v
    rw [LinearEquiv.symm_apply_apply,← e]
  let e := (LinearEquiv.ofBijective f ⟨inj,sur⟩).symm
  have test (v : V) (p : E3 m) (hp : f p = v) : e v = p := by
    rw [← hp]
    exact (LinearEquiv.ofBijective f ⟨inj,sur⟩).symm_apply_apply p
  refine ⟨e,fun u => test _ _ ?_,test _ _ ?_,test _ _ ?_,test _ _ ?_,?_⟩
  · simp [f]
  · simp [f]
  · simp [f]
  · simp [f]
  · intro u v
    have c (z : V) : e z = ((e z).1,ω z y,-ω z x,(e z).2.2.2) := by
      obtain ⟨p,c,hz⟩ := decompThree h h5 x y hx a ha z
      have et := test z (g p,ω z y,-ω z x,c) (by
        change (g.symm (g p)).val + c • a.val + ω z y • x + (-ω z x) • y = z
        rw [LinearEquiv.symm_apply_apply,← hz])
      rw [et]
    rw [c u,c v,formCoords h h5 x y hx u v]
    simp only [om3]
    ring

theorem mul3 (h : IsOmegaLie B ω) (x y a u v : V) (hu : B u v = 0)
    (p q r l n s : ℂ) :
    B (u + r • a + p • x + q • y) (v + s • a + l • x + n • y) =
      (p*n-q*l) • B x y + (p*s-r*l) • B x a + (q*s-r*n) • B y a +
      p • B x v - l • B x u + q • B y v - n • B y u + r • B a v - s • B a u := by
  have hd : ∀ z, B z z = 0 := by obtain ⟨_,_,_,_,he,_⟩ := h; exact he
  simp only [(h.1 _).map_add,(h.1 _).map_smul,(h.2.1 _).map_add,(h.2.1 _).map_smul,
    hu,hd,B_anti h x u,B_anti h y u,B_anti h a u,B_anti h x y,B_anti h x a,B_anti h y a]
  module

open Matrix

def modelFormula {m : ℕ} (F G : Matrix (Fin m) (Fin m) ℂ)
    (L : (Fin m → ℂ) →ₗ[ℂ] ℂ) (S T W : E3 m) (u v : E3 m) : E3 m :=
  (pq u v).1 • W + (pq u v).2.1 • S + (pq u v).2.2 • T +
    u.2.1 • (F *ᵥ v.1,0,L v.1,0) - v.2.1 • (F *ᵥ u.1,0,L u.1,0) +
    u.2.2.1 • (G *ᵥ v.1,0,0,0) - v.2.2.1 • (G *ᵥ u.1,0,0,0) +
    u.2.2.2 • (v.1,0,0,0) - v.2.2.2 • (u.1,0,0,0)

theorem transportThree (h : IsOmegaLie B ω) (h5 : 5 ≤ Module.finrank ℂ V)
    (x y : V) (hx : ω x y = 1) (a : rad h) (ha : radChar h x y a = 1)
    {m : ℕ} (g : idealH h x y ≃ₗ[ℂ] (Fin m → ℂ)) (e : V ≃ₗ[ℂ] E3 m)
    (eh : ∀ u : idealH h x y, e u.val = (g u,0,0,0))
    (ex : e x = (0,1,0,0)) (ey : e y = (0,0,1,0)) (ea : e a.val = (0,0,0,1))
    (eo : ∀ u v, om3 (e u) (e v) = ω u v)
    (F G : Matrix (Fin m) (Fin m) ℂ) (L : (Fin m → ℂ) →ₗ[ℂ] ℂ)
    (hf : ∀ u : idealH h x y, e (B x u.val) = (F *ᵥ g u,0,L (g u),0))
    (hg : ∀ u : idealH h x y, e (B y u.val) = (G *ᵥ g u,0,0,0)) :
    IsIso B ω (modelFormula F G L (e (B x a.val)) (e (B y a.val)) (e (B x y))) om3 := by
  refine ⟨e,fun u v => ⟨?_,eo u v⟩⟩
  obtain ⟨p,r,hu⟩ := decompThree h h5 x y hx a ha u
  obtain ⟨q,s,hv⟩ := decompThree h h5 x y hx a ha v
  rw [hu,hv,mul3 h x y a.val p.val q.val (hAbelian h x y hx p q),
    actH h x y hx a ha p, actH h x y hx a ha q]
  simp only [map_add,map_sub,map_smul,eh,ex,ey,ea,hf,hg,modelFormula,pq,
    Prod.mk_add_mk,Prod.mk_sub_mk,Prod.smul_mk,Prod.mk.injEq,smul_eq_mul,
    zero_smul,smul_zero,one_smul,mul_one,add_zero,zero_add,
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd]
  apply Prod.ext
  · simp only [Prod.fst_add,Prod.fst_sub,Prod.smul_fst]
    module
  · apply Prod.ext
    · simp only [Prod.snd_add,Prod.snd_sub,Prod.smul_snd,Prod.fst_add,Prod.fst_sub,
        Prod.smul_fst,smul_eq_mul]
      ring
    · apply Prod.ext <;> simp only [Prod.snd_add,Prod.snd_sub,Prod.smul_snd,Prod.fst_add,
        Prod.fst_sub,Prod.smul_fst,smul_eq_mul] <;> ring

theorem inCoords (h : IsOmegaLie B ω) (h5 : 5 ≤ Module.finrank ℂ V)
    (x y : V) (hx : ω x y = 1) (a : rad h) (ha : radChar h x y a = 1)
    (s t w : idealH h x y) (b c d e : ℂ)
    (ex : B x a.val = s.val + (c-1) • x + b • y)
    (ey : B y a.val = t.val + (-c) • y)
    (ez : B x y = w.val + a.val + d • x + e • y)
    (gh : ∀ u : idealH h x y, B y u.val ∈ idealH h x y)
    (fh : ∀ u : idealH h x y, B x u.val - (-ω (B x u.val) x) • y ∈ idealH h x y)
    (g0 : c ≠ 0 → ∀ u : idealH h x y, B y u.val = 0)
    (alt : (∀ u : idealH h x y, B x u.val ∈ idealH h x y) ∨ c = 1)
    (de : c ≠ 0 → d = 0) (be : (c-1)*e = b*d)
    (se : B x t.val - B y s.val = d • s.val + e • t.val)
    (he : ∀ u : idealH h x y, (c-1) • B x u.val + b • B y u.val = (-ω (B x u.val) x) • t.val) :
    ∃ m B', Module.finrank ℂ V = m + 3 ∧ IsModel3 m B' ∧ IsIso B ω B' om3 := by
  let m := Module.finrank ℂ (idealH h x y)
  let g := (Module.finBasisOfFinrankEq ℂ (idealH h x y) (rfl : Module.finrank ℂ _ = m)).equivFun
  obtain ⟨k,ku,kx,ky,ka,ko⟩ := chart3 h h5 x y hx a ha g
  let l0' : idealH h x y →ₗ[ℂ] ℂ :=
    -((linForm h x).mk' _ ∘ₗ (((h.1 x).mk' _) ∘ₗ (idealH h x y).subtype))
  let L := l0' ∘ₗ g.symm.toLinearMap
  let F₀ : Module.End ℂ (idealH h x y) := {
    toFun := fun u => ⟨B x u.val - l0' u • y,fh u⟩
    map_add' := by
      intro u v
      apply Subtype.ext
      change B x (u.val + v.val) - l0' (u+v) • y =
        B x u.val - l0' u • y + (B x v.val - l0' v • y)
      rw [(h.1 x).map_add,map_add,add_smul]
      abel
    map_smul' := by
      intro c u
      apply Subtype.ext
      change B x (c • u.val) - l0' (c • u) • y = c • (B x u.val - l0' u • y)
      rw [(h.1 x).map_smul,map_smul,smul_eq_mul,smul_sub,smul_smul] }
  let G₀ : Module.End ℂ (idealH h x y) :=
    LinearMap.codRestrict (idealH h x y) (((h.1 y).mk' _) ∘ₗ (idealH h x y).subtype) gh
  obtain ⟨F,hF⟩ := toCoords g F₀
  obtain ⟨G,hG⟩ := toCoords g G₀
  have fe (u : idealH h x y) : k (B x u.val) = (F *ᵥ g u,0,L (g u),0) := by
    have eq : B x u.val = (F₀ u).val + l0' u • y := (sub_add_cancel ..).symm
    rw [eq,map_add,map_smul,ku,ky,hF]
    simp [L]
  have ge (u : idealH h x y) : k (B y u.val) = (G *ᵥ g u,0,0,0) := by
    rw [hG]
    exact ku (G₀ u)
  have iso := transportThree h h5 x y hx a ha g k ku kx ky ka ko F G L fe ge
  rw [ex,ey,ez] at iso
  simp only [map_add,map_smul,ku,kx,ky,ka,Prod.mk_add_mk,Prod.smul_mk,smul_eq_mul,
    zero_add,add_zero,mul_one,mul_zero,smul_zero] at iso
  let Q := modelFormula F G L (g s,c-1,b,0) (g t,0,-c,0) (g w,d,e,1)
  refine ⟨m,Q,?_,?_,iso⟩
  · have hd := k.finrank_eq
    simp [E3,Module.finrank_prod,Module.finrank_pi] at hd
    omega
  have zeroG (hc : c ≠ 0) : G = 0 := by
    ext i j
    let u := g.symm (Pi.single j 1)
    have eq := congrFun (hG u) i
    have v : G₀ u = 0 := Subtype.ext (g0 hc u)
    simpa [u,v,Matrix.mulVec_single] using eq
  have zeroL (hf : ∀ u : idealH h x y, B x u.val ∈ idealH h x y) : L = 0 := by
    apply LinearMap.ext
    intro v
    change -ω (B x (g.symm v).val) x = 0
    rw [show ω (B x (g.symm v).val) x = 0 from hRad h x y ⟨_,hf _⟩ x,neg_zero]
  have se' : F *ᵥ g t - G *ᵥ g s = d • g s + e • g t := by
    have q := congrArg (fun v => (k v).1) se
    simp only [map_add,map_sub,map_smul,fe,ge,ku,Prod.fst_sub,Prod.fst_add,Prod.smul_fst] at q
    exact q
  have map0 (u : idealH h x y) :
      (c-1) • F *ᵥ g u + b • G *ᵥ g u = L (g u) • g t := by
    have q := congrArg (fun v => (k v).1) (he u)
    simp only [map_add,map_smul,fe,ge,ku,Prod.fst_add,Prod.smul_fst] at q
    rw [show L (g u) = -ω (B x u.val) x from by simp [L,l0']]
    exact q
  by_cases hc : c = 0
  · have hl := zeroL (alt.resolve_right (by rw [hc]; exact zero_ne_one))
    have f0 : F = b • G := by
      ext i j
      let u := g.symm (Pi.single j 1)
      have q := congrFun (map0 u) i
      simp [u,hc,hl,Matrix.mulVec_single] at q
      rw [Matrix.smul_apply,smul_eq_mul]
      linear_combination -q
    have e0 : e = -(b*d) := by rw [hc] at be; linear_combination -be
    have q : (G + d • 1) *ᵥ (g s - b • g t) = 0 := by
      rw [f0,e0,Matrix.smul_mulVec] at se'
      rw [Matrix.add_mulVec,Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.smul_mulVec,Matrix.one_mulVec]
      linear_combination (norm := module) -se'
    refine Or.inl ⟨F,G,g s,g t,g w,b,d,?_,f0,q⟩
    funext v u
    simp only [Q,modelFormula,NP2,pq,hc,hl,e0,Prod.mk_add_mk,Prod.mk_sub_mk,Prod.smul_mk,
      Prod.mk.injEq,LinearMap.zero_apply,smul_eq_mul]
    refine ⟨?_,?_,?_,?_⟩ <;> first | module | ring
  have gg := zeroG hc
  have dd := de hc
  by_cases c1 : c = 1
  · have st : F *ᵥ g t = e • g t := by simpa [gg,dd] using se'
    by_cases l0 : L = 0
    · refine Or.inr (Or.inl ⟨F,g s,g t,g w,b,e,?_,st⟩)
      funext v u
      simp only [Q,modelFormula,NP3,pq,c1,gg,l0,dd,Prod.mk_add_mk,Prod.mk_sub_mk,
        Prod.smul_mk,Prod.mk.injEq,LinearMap.zero_apply,Matrix.zero_mulVec,smul_eq_mul]
      refine ⟨?_,?_,?_,?_⟩ <;> first | module | ring
    · obtain ⟨z,hz⟩ := Function.ne_iff.mp (show (L : (Fin m → ℂ) → ℂ) ≠ 0 from by
        intro q; apply l0; exact LinearMap.ext (fun x => congrFun q x))
      have t0 : g t = 0 := by
        have q := map0 (g.symm z)
        rw [c1,gg,Matrix.zero_mulVec,sub_self,zero_smul,smul_zero,add_zero,
          LinearEquiv.apply_symm_apply] at q
        exact (smul_eq_zero.mp q.symm).resolve_left hz
      let l := fun i : Fin m => L (Pi.single i 1)
      have le (u : Fin m → ℂ) : L u = l ⬝ᵥ u := by
        conv_lhs => rw [← show ∑ i : Fin m, u i • Pi.single i 1 = u from by
          funext j; simp [Finset.sum_apply,Pi.single_apply]]
        simp only [map_sum,map_smul,smul_eq_mul,dotProduct,l,mul_comm]
      have ln : l ≠ 0 := by
        intro h0
        exact hz (by rw [le,h0,zero_dotProduct]; rfl)
      refine Or.inr (Or.inr (Or.inr ⟨F,l,g w,g s,b,e,?_,ln⟩))
      funext v u
      simp only [Q,modelFormula,NP4,pq,c1,gg,dd,t0,le,Prod.mk_add_mk,Prod.mk_sub_mk,
        Prod.smul_mk,Prod.mk.injEq,Matrix.zero_mulVec,smul_eq_mul]
      refine ⟨?_,?_,?_,?_⟩ <;> first | module | ring
  have l0 := zeroL (alt.resolve_right c1)
  have f0 : F = 0 := by
    ext i j
    have q := map0 (g.symm (Pi.single j 1))
    rw [gg,Matrix.zero_mulVec,smul_zero,add_zero,l0,LinearMap.zero_apply,zero_smul] at q
    rw [LinearEquiv.apply_symm_apply] at q
    have eq := (smul_eq_zero.mp q).resolve_left (sub_ne_zero.mpr c1)
    simpa [Matrix.mulVec_single] using congrFun eq i
  have e0 : e = 0 := (mul_eq_zero.mp (be.trans (by rw [dd,mul_zero]))).resolve_left (sub_ne_zero.mpr c1)
  refine Or.inr (Or.inr (Or.inl ⟨g s,g t,g w,c-1,b,-c,?_,sub_ne_zero.mpr c1,neg_ne_zero.mpr hc,by ring⟩))
  funext v u
  simp only [Q,modelFormula,P2,pq,f0,gg,dd,e0,l0,Prod.mk_add_mk,Prod.mk_sub_mk,
    Prod.smul_mk,Prod.mk.injEq,LinearMap.zero_apply,Matrix.zero_mulVec,smul_eq_mul]
  refine ⟨?_,?_,?_,?_⟩ <;> first | module | ring

theorem frameResult (h : IsOmegaLie B ω) (h5 : 5 ≤ Module.finrank ℂ V)
    (x y : V) (hx : ω x y = 1) (a : rad h) (ha : radChar h x y a = 1)
    (s t : idealH h x y) (b c : ℂ)
    (ex : B x a.val = s.val + (c-1) • x + b • y)
    (ey : B y a.val = t.val + (-c) • y)
    (gh : ∀ u : idealH h x y, B y u.val ∈ idealH h x y)
    (fh : ∀ u : idealH h x y, B x u.val - (-ω (B x u.val) x) • y ∈ idealH h x y)
    (g0 : c ≠ 0 → ∀ u : idealH h x y, B y u.val = 0)
    (alt : (∀ u : idealH h x y, B x u.val ∈ idealH h x y) ∨ c = 1) :
    ∃ m B', Module.finrank ℂ V = m + 3 ∧ IsModel3 m B' ∧ IsIso B ω B' om3 := by
  obtain ⟨w,k,ez⟩ := decompThree h h5 x y hx a ha (B x y)
  obtain ⟨hk,d,e,se,he⟩ := lastCase h h5 x y hx a ha s t w b c k
    (ω (B x y) y) (-ω (B x y) x) ex ey ez gh fh g0 alt
  rw [hk,one_smul] at ez
  exact inCoords h h5 x y hx a ha s t w b c _ _ ex ey ez gh fh g0 alt d e se he

theorem nonabelianComplete (h : IsOmegaLie B ω) (h5 : 5 ≤ Module.finrank ℂ V)
    (x y : V) (hx : ω x y = 1) (hz : radChar h x y ≠ 0) :
    ∃ m B', Module.finrank ℂ V = m + 3 ∧ IsModel3 m B' ∧ IsIso B ω B' om3 := by
  obtain ⟨r,hr⟩ : ∃ r : rad h, radChar h x y r ≠ 0 := by
    by_contra hn
    apply hz
    apply LinearMap.ext
    intro r
    exact not_not.mp (fun he => hn ⟨r,he⟩)
  let a := (radChar h x y r)⁻¹ • r
  have ha : radChar h x y a = 1 := by simp [a,hr]
  obtain ⟨u,v,hv,hy,hH⟩ := axisNormal h h5 x y hx a ha
  have hu := changePlane h h5 x y hx u v hv
  have ha' : radChar h u v a = 1 := by rw [hu,ha]
  obtain ⟨w,hw,hy',gh,fh,alt⟩ := firstCase h h5 u v hv a ha' hy (by
    intro r hr
    exact hH r (by rw [← hu,hr]))
  have ha'' : radChar h u w a = 1 := by rw [changePlane h h5 u v hv u w hw,ha']
  obtain ⟨p,q,s,t,b,c,hq,ex,ey,gg,ff,g0,alt'⟩ :=
    adjustH h h5 u w hw a ha'' hy' gh fh alt
  have hq' := changePlane h h5 u w hw p q hq
  have ha''' : radChar h p q a = 1 := by rw [hq',ha'']
  have eq : idealH h p q = idealH h u w := by unfold idealH; rw [hq']
  have res := frameResult h h5 p q hq a ha'''
  revert ex ey gg ff g0 alt' s t
  rw [← eq]
  intro s t ex ey gg ff g0 alt'
  exact res s t b c ex ey gg ff g0 alt'

end D5

theorem dim5_complete {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (B : V → V → V) (ω : V → V → ℂ) (h : IsOmegaLie B ω) (hω : ω ≠ 0)
    (h5 : 5 ≤ Module.finrank ℂ V) :
    (∃ m B', Module.finrank ℂ V = m + 2 ∧ IsModel2 m B' ∧ IsIso B ω B' om2) ∨
    ∃ m B', Module.finrank ℂ V = m + 3 ∧ IsModel3 m B' ∧ IsIso B ω B' om3 := by
  obtain ⟨x,y,hx⟩ := D5.planeExists h hω
  by_cases hz : D5.radChar h x y = 0
  · exact Or.inl (D5.abelianComplete h h5 x y hx hz)
  · exact Or.inr (D5.nonabelianComplete h h5 x y hx hz)
end OMA.P_arxiv_2211_09026_c2

-- part q6
namespace OMA.P_arxiv_2211_09026_c2

theorem iso_mat {n : ℕ} (l l' : List (Fin n × Fin n × (Fin n → ℂ))) (wl wl' : List (Fin n × Fin n × ℂ))
    (h : IsOmegaLie (tbr l) (tom wl)) (P : Matrix (Fin n) (Fin n) ℂ) (hP : P.det ≠ 0)
    (hB : ∀ i j, tbr l (P *ᵥ Pi.single i 1) (P *ᵥ Pi.single j 1) = P *ᵥ tbr l' (Pi.single i 1) (Pi.single j 1))
    (hω : ∀ i j, tom wl (P *ᵥ Pi.single i 1) (P *ᵥ Pi.single j 1) = tom wl' (Pi.single i 1) (Pi.single j 1)) :
    IsIso (tbr l) (tom wl) (tbr l') (tom wl') := by
  let hI : Invertible P := Matrix.invertibleOfIsUnitDet P (isUnit_iff_ne_zero.mpr hP)
  let f := (Pi.basisFun ℂ (Fin n)).map (Matrix.toLinearEquiv' P hI)
  have hf : ∀ i, f i = P *ᵥ Pi.single i 1 := by
    intro i; simp [f, Matrix.toLinearEquiv', Matrix.toLin'_apply]
  have hfe : ∀ v, f.equivFun (P *ᵥ v) = v := by
    intro v
    have : P *ᵥ v = ∑ i, v i • f i := by
      simp only [hf, ← mulVec_smul, ← mulVec_sum]
      congr 1; ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [this, ← Module.Basis.equivFun_symm_apply, LinearEquiv.apply_symm_apply]
  refine iso_of_basis h f l' wl' (fun i j => ?_) (fun i j => ?_)
  · rw [hf, hf, hB, hfe]
  · rw [hf, hf, hω]

theorem iso_trans {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {B₁ : U → U → U} {ω₁ : U → U → ℂ} {B₂ : V → V → V}
    {ω₂ : V → V → ℂ} {B₃ : W → W → W} {ω₃ : W → W → ℂ}
    (h₁ : IsIso B₁ ω₁ B₂ ω₂) (h₂ : IsIso B₂ ω₂ B₃ ω₃) : IsIso B₁ ω₁ B₃ ω₃ := by
  obtain ⟨e₁, he₁⟩ := h₁; obtain ⟨e₂, he₂⟩ := h₂
  refine ⟨e₁.trans e₂, fun x y => ⟨?_, ?_⟩⟩
  · simp [(he₁ x y).1, (he₂ (e₁ x) (e₁ y)).1]
  · simp [(he₂ (e₁ x) (e₁ y)).2, (he₁ x y).2]

theorem iso_symm {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {B₁ : V → V → V} {ω₁ : V → V → ℂ} {B₂ : W → W → W} {ω₂ : W → W → ℂ}
    (h : IsIso B₁ ω₁ B₂ ω₂) : IsIso B₂ ω₂ B₁ ω₁ := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun x y => ⟨?_, ?_⟩⟩
  · apply e.injective; rw [(he _ _).1]; simp
  · rw [← (he (e.symm x) (e.symm y)).2]; simp

theorem iso_refl {V : Type} [AddCommGroup V] [Module ℂ V] (B : V → V → V) (ω : V → V → ℂ) :
    IsIso B ω B ω := ⟨LinearEquiv.refl ℂ V, fun _ _ => ⟨rfl, rfl⟩⟩

end OMA.P_arxiv_2211_09026_c2

-- part q7
namespace OMA.P_arxiv_2211_09026_c2


theorem det_ne_of_inv {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℂ) (h : Q * P = 1) : P.det ≠ 0 := by
  intro h0; have := congrArg Matrix.det h; rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
  exact zero_ne_one this


theorem ok4 (t) (h : IsTableModel 4 t) : IsOmegaLie (tbr t.1) (tom t.2) := (tables 4 t h).1

set_option maxHeartbeats 8000000 in
theorem r_L11 : IsIso (tbr ((dim4.get ⟨0, by decide⟩)).1) (tom ((dim4.get ⟨0, by decide⟩)).2) (tbr (E4 0).1) (tom (E4 0).2) := by
  
  refine iso_mat _ _ _ _ (tables 4 _ (by simp [IsTableModel, dim4])).1 (Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]])ᵀ ?_ ?_ ?_
  · (simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ] <;> (try field_simp) <;> ring_nf <;> simp_all)
  · simp only [dim4, E4, List.get]; (intro i j; fin_cases i <;> fin_cases j <;> (try funext k) <;> (try fin_cases k) <;> simp [tbr, tom, l1, l2, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, Pi.single_apply] <;> (try field_simp) <;> (try ring_nf) <;> (try simp_all))
  · simp only [dim4, E4, List.get]; (intro i j; fin_cases i <;> fin_cases j <;> (try funext k) <;> (try fin_cases k) <;> simp [tbr, tom, l1, l2, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, Pi.single_apply] <;> (try field_simp) <;> (try ring_nf) <;> (try simp_all))

set_option maxHeartbeats 8000000 in
theorem r_L13 : IsIso (tbr ((dim4.get ⟨2, by decide⟩)).1) (tom ((dim4.get ⟨2, by decide⟩)).2) (tbr ((irr4.get ⟨5, by decide⟩)).1) (tom ((irr4.get ⟨5, by decide⟩)).2) := by
  
  refine iso_mat _ _ _ _ (tables 4 _ (by simp [IsTableModel, dim4])).1 (Matrix.of ![![1, -1, 0, -1], ![0, 1, 0, 1], ![0, 0, 0, -1], ![0, 0, 1, 0]])ᵀ ?_ ?_ ?_
  · (simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ] <;> (try field_simp) <;> ring_nf <;> simp_all)
  · simp only [dim4, irr4, List.get]; (intro i j; fin_cases i <;> fin_cases j <;> (try funext k) <;> (try fin_cases k) <;> simp [tbr, tom, l1, l2, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, Pi.single_apply] <;> (try field_simp) <;> (try ring_nf) <;> (try simp_all))
  · simp only [dim4, irr4, List.get]; (intro i j; fin_cases i <;> fin_cases j <;> (try funext k) <;> (try fin_cases k) <;> simp [tbr, tom, l1, l2, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, Pi.single_apply] <;> (try field_simp) <;> (try ring_nf) <;> (try simp_all))

set_option maxHeartbeats 8000000 in
theorem r_L14 : IsIso (tbr ((dim4.get ⟨3, by decide⟩)).1) (tom ((dim4.get ⟨3, by decide⟩)).2) (tbr ((irr4.get ⟨5, by decide⟩)).1) (tom ((irr4.get ⟨5, by decide⟩)).2) := by
  
  refine iso_mat _ _ _ _ (tables 4 _ (by simp [IsTableModel, dim4])).1 (Matrix.of ![![1, -1, -1, -1], ![0, 1, 0, 1], ![0, 0, 1, -1], ![0, 0, 1, 0]])ᵀ ?_ ?_ ?_
  · (simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ] <;> (try field_simp) <;> ring_nf <;> simp_all)
  · simp only [dim4, irr4, List.get]; (intro i j; fin_cases i <;> fin_cases j <;> (try funext k) <;> (try fin_cases k) <;> simp [tbr, tom, l1, l2, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, Pi.single_apply] <;> (try field_simp) <;> (try ring_nf) <;> (try simp_all))
  · simp only [dim4, irr4, List.get]; (intro i j; fin_cases i <;> fin_cases j <;> (try funext k) <;> (try fin_cases k) <;> simp [tbr, tom, l1, l2, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, Pi.single_apply] <;> (try field_simp) <;> (try ring_nf) <;> (try simp_all))

set_option maxHeartbeats 8000000 in
theorem r_L15 : IsIso (tbr ((dim4.get ⟨4, by decide⟩)).1) (tom ((dim4.get ⟨4, by decide⟩)).2) (tbr (E4 1).1) (tom (E4 1).2) := by
  
  refine iso_mat _ _ _ _ (tables 4 _ (by simp [IsTableModel, dim4])).1 (Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]])ᵀ ?_ ?_ ?_
  · (simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ] <;> (try field_simp) <;> ring_nf <;> simp_all)
  · simp only [dim4, E4, List.get]; (intro i j; fin_cases i <;> fin_cases j <;> (try funext k) <;> (try fin_cases k) <;> simp [tbr, tom, l1, l2, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, Pi.single_apply] <;> (try field_simp) <;> (try ring_nf) <;> (try simp_all))
  · simp only [dim4, E4, List.get]; (intro i j; fin_cases i <;> fin_cases j <;> (try funext k) <;> (try fin_cases k) <;> simp [tbr, tom, l1, l2, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, Pi.single_apply] <;> (try field_simp) <;> (try ring_nf) <;> (try simp_all))

set_option maxHeartbeats 8000000 in
theorem r_L16 : IsIso (tbr ((dim4.get ⟨5, by decide⟩)).1) (tom ((dim4.get ⟨5, by decide⟩)).2) (tbr ((irr4.get ⟨3, by decide⟩)).1) (tom ((irr4.get ⟨3, by decide⟩)).2) := by
  
  refine iso_mat _ _ _ _ (tables 4 _ (by simp [IsTableModel, dim4])).1 (Matrix.of ![![1, 0, 0, -1], ![0, 1, 0, 1], ![0, 0, 0, -1], ![0, 0, 1, 0]])ᵀ ?_ ?_ ?_
  · (simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ] <;> (try field_simp) <;> ring_nf <;> simp_all)
  · simp only [dim4, irr4, List.get]; (intro i j; fin_cases i <;> fin_cases j <;> (try funext k) <;> (try fin_cases k) <;> simp [tbr, tom, l1, l2, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, Pi.single_apply] <;> (try field_simp) <;> (try ring_nf) <;> (try simp_all))
  · simp only [dim4, irr4, List.get]; (intro i j; fin_cases i <;> fin_cases j <;> (try funext k) <;> (try fin_cases k) <;> simp [tbr, tom, l1, l2, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, Pi.single_apply] <;> (try field_simp) <;> (try ring_nf) <;> (try simp_all))

set_option maxHeartbeats 8000000 in
theorem r_L24 : IsIso (tbr ((dim4.get ⟨11, by decide⟩)).1) (tom ((dim4.get ⟨11, by decide⟩)).2) (tbr ((irr4.get ⟨4, by decide⟩)).1) (tom ((irr4.get ⟨4, by decide⟩)).2) := by
  
  refine iso_mat _ _ _ _ (tables 4 _ (by simp [IsTableModel, dim4])).1 (Matrix.of ![![1, 1/2, 1/4, 1/8], ![0, 1, 0, -1/4], ![0, 0, 1, 1/2], ![0, 0, 0, 1]])ᵀ ?_ ?_ ?_
  · (simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ] <;> (try field_simp) <;> ring_nf <;> simp_all)
  · simp only [dim4, irr4, List.get]; (intro i j; fin_cases i <;> fin_cases j <;> (try funext k) <;> (try fin_cases k) <;> simp [tbr, tom, l1, l2, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, Pi.single_apply] <;> (try field_simp) <;> (try ring_nf) <;> (try simp_all))
  · simp only [dim4, irr4, List.get]; (intro i j; fin_cases i <;> fin_cases j <;> (try funext k) <;> (try fin_cases k) <;> simp [tbr, tom, l1, l2, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, Pi.single_apply] <;> (try field_simp) <;> (try ring_nf) <;> (try simp_all))

set_option maxHeartbeats 8000000 in
theorem r_F (α : ℂ) (h0 : α ≠ 0) (h1 : α ≠ 1) : IsIso (tbr (F4 α).1) (tom (F4 α).2) (tbr ((irr4.get ⟨5, by decide⟩)).1) (tom ((irr4.get ⟨5, by decide⟩)).2) := by
  have h1' : (1 - α) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  refine iso_mat _ _ _ _ (tables 4 _ (by simp only [IsTableModel]; exact Or.inr (Or.inl ⟨α, h0, h1, Or.inr rfl⟩))).1 (Matrix.of ![![(1 - α)⁻¹, -1, 0, -(1 - α)⁻¹], ![0, 1, 0, 1], ![0, 0, 0, α - 1], ![0, 0, 1, 0]])ᵀ ?_ ?_ ?_
  · (simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ] <;> (try field_simp) <;> ring_nf <;> simp_all)
  · simp only [F4, irr4, List.get]; (intro i j; fin_cases i <;> fin_cases j <;> (try funext k) <;> (try fin_cases k) <;> simp [tbr, tom, l1, l2, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, Pi.single_apply] <;> (try field_simp) <;> (try ring_nf) <;> (try simp_all))
  · simp only [F4, irr4, List.get]; (intro i j; fin_cases i <;> fin_cases j <;> (try funext k) <;> (try fin_cases k) <;> simp [tbr, tom, l1, l2, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, Pi.single_apply] <;> (try field_simp) <;> (try ring_nf) <;> (try simp_all))

set_option maxHeartbeats 8000000 in
theorem r_G0 : IsIso (tbr (G4 0).1) (tom (G4 0).2) (tbr (A4 0).1) (tom (A4 0).2) := by
  
  refine iso_mat _ _ _ _ (tables 4 _ (by simp only [IsTableModel]; exact Or.inr (Or.inr (Or.inl ⟨0, Or.inl rfl⟩)))).1 (Matrix.of ![![0, 0, 0, -1], ![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0]])ᵀ ?_ ?_ ?_
  · exact det_ne_of_inv _ (Matrix.of ![![0, 0, 0, -1], ![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0]]) (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> (try field_simp) <;> ring)
  · simp only [G4, A4]; (intro i j; fin_cases i <;> fin_cases j <;> (try funext k) <;> (try fin_cases k) <;> simp [tbr, tom, l1, l2, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, Pi.single_apply] <;> (try field_simp) <;> (try ring_nf) <;> (try simp_all))
  · simp only [G4, A4]; (intro i j; fin_cases i <;> fin_cases j <;> (try funext k) <;> (try fin_cases k) <;> simp [tbr, tom, l1, l2, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, Pi.single_apply] <;> (try field_simp) <;> (try ring_nf) <;> (try simp_all))

set_option maxHeartbeats 8000000 in
theorem r_G4 : IsIso (tbr (G4 4).1) (tom (G4 4).2) (tbr ((irr4.get ⟨6, by decide⟩)).1) (tom ((irr4.get ⟨6, by decide⟩)).2) := by
  
  refine iso_mat _ _ _ _ (tables 4 _ (by simp only [IsTableModel]; exact Or.inr (Or.inr (Or.inl ⟨4, Or.inl rfl⟩)))).1 (Matrix.of ![![0, 2, 0, 1/2], ![-1, 0, 0, 1/2], ![1, 0, 0, 0], ![0, 0, 1, 0]])ᵀ ?_ ?_ ?_
  · exact det_ne_of_inv _ (Matrix.of ![![0, 1/2, 0, 0], ![0, -1/2, 0, 2], ![1, -1/2, 0, 2], ![0, 0, 1, 0]]) (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> (try field_simp) <;> ring)
  · simp only [G4, irr4, List.get]; (intro i j; fin_cases i <;> fin_cases j <;> (try funext k) <;> (try fin_cases k) <;> simp [tbr, tom, l1, l2, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, Pi.single_apply] <;> (try field_simp) <;> (try ring_nf) <;> (try simp_all))
  · simp only [G4, irr4, List.get]; (intro i j; fin_cases i <;> fin_cases j <;> (try funext k) <;> (try fin_cases k) <;> simp [tbr, tom, l1, l2, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, Pi.single_apply] <;> (try field_simp) <;> (try ring_nf) <;> (try simp_all))

set_option maxHeartbeats 8000000 in
theorem r_Gb (β : ℂ) (h0 : β ≠ 0) (h1 : β ≠ 1) (h2 : β ≠ -1) : IsIso (tbr (G4 ((1 + β) ^ 2 / β)).1) (tom (G4 ((1 + β) ^ 2 / β)).2) (tbr (C4 β).1) (tom (C4 β).2) := by
  have h1' : β - 1 ≠ 0 := sub_ne_zero.mpr h1
  have h2' : β + 1 ≠ 0 := by intro h; exact h2 (by linear_combination h)
  have h2'' : 1 + β ≠ 0 := by rw [add_comm]; exact h2'
  have h3 : β ^ 2 - 1 ≠ 0 := by
    have : β ^ 2 - 1 = (β - 1) * (β + 1) := by ring
    rw [this]; exact mul_ne_zero h1' h2'
  have h4 : β ^ 3 + β ^ 2 - β - 1 ≠ 0 := by
    have : β ^ 3 + β ^ 2 - β - 1 = (β - 1) * (β + 1) ^ 2 := by ring
    rw [this]; exact mul_ne_zero h1' (pow_ne_zero 2 h2')
  have h5 : -1 - β + β ^ 2 + β ^ 3 ≠ 0 := by convert h4 using 1; ring
  refine iso_mat _ _ _ _ (tables 4 _ (by simp only [IsTableModel]; exact Or.inr (Or.inr (Or.inl ⟨_, Or.inl rfl⟩)))).1 (Matrix.of ![![0, 1 + β, 0, β / (1 + β)], ![-(1 + β), 0, 0, 1], ![-(β / ((β + 1) ^ 2 * (β - 1))) * (1 + β), 0, 0, β / ((β + 1) ^ 2 * (β - 1)) * β], ![0, 0, 1, 0]])ᵀ ?_ ?_ ?_
  · exact det_ne_of_inv _ (Matrix.of ![![0, 1 / (β + 1), 0, 0], ![-β / (β ^ 2 - 1), β / (β ^ 3 + β ^ 2 - β - 1), 0, -1 / (β - 1)], ![(β + 1) / β, -1, 0, β + 2 + 1 / β], ![0, 0, 1, 0]]) (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> (try field_simp) <;> first | ring1 | linear_combination β * mul_inv_cancel₀ h5)
  · simp only [G4, C4]; (intro i j; fin_cases i <;> fin_cases j <;> (try funext k) <;> (try fin_cases k) <;> simp [tbr, tom, l1, l2, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, Pi.single_apply] <;> (try field_simp) <;> (try ring_nf) <;> (try simp_all))
  · simp only [G4, C4]; (intro i j; fin_cases i <;> fin_cases j <;> (try funext k) <;> (try fin_cases k) <;> simp [tbr, tom, l1, l2, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, Pi.single_apply] <;> (try field_simp) <;> (try ring_nf) <;> (try simp_all))

set_option maxHeartbeats 8000000 in
theorem r_H (α : ℂ) : IsIso (tbr (H4 α).1) (tom (H4 α).2) (tbr (G4 α).1) (tom (G4 α).2) := by
  
  refine iso_mat _ _ _ _ (tables 4 _ (by simp only [IsTableModel]; exact Or.inr (Or.inr (Or.inl ⟨α, Or.inr (Or.inl rfl)⟩)))).1 (Matrix.of ![![1, 0, 1, 0], ![0, 1, -1, 0], ![0, 0, 1, 0], ![0, 0, α, 1]])ᵀ ?_ ?_ ?_
  · (simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ] <;> (try field_simp) <;> ring_nf <;> simp_all)
  · simp only [H4, G4]; (intro i j; fin_cases i <;> fin_cases j <;> (try funext k) <;> (try fin_cases k) <;> simp [tbr, tom, l1, l2, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, Pi.single_apply] <;> (try field_simp) <;> (try ring_nf) <;> (try simp_all))
  · simp only [H4, G4]; (intro i j; fin_cases i <;> fin_cases j <;> (try funext k) <;> (try fin_cases k) <;> simp [tbr, tom, l1, l2, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, Pi.single_apply] <;> (try field_simp) <;> (try ring_nf) <;> (try simp_all))

set_option maxHeartbeats 8000000 in
theorem r_A4 (α : ℂ) : IsIso (tbr (A4 α).1) (tom (A4 α).2) (tbr (A4 0).1) (tom (A4 0).2) := by
  
  refine iso_mat _ _ _ _ (tables 4 _ (by simp only [IsTableModel]; exact Or.inr (Or.inr (Or.inl ⟨α, Or.inr (Or.inr rfl)⟩)))).1 (Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![α / 2, 0, 1, 0], ![0, 0, 0, 1]])ᵀ ?_ ?_ ?_
  · (simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ] <;> (try field_simp) <;> ring_nf <;> simp_all)
  · simp only [A4]; (intro i j; fin_cases i <;> fin_cases j <;> (try funext k) <;> (try fin_cases k) <;> simp [tbr, tom, l1, l2, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, Pi.single_apply] <;> (try field_simp) <;> (try ring_nf) <;> (try simp_all))
  · simp only [A4]; (intro i j; fin_cases i <;> fin_cases j <;> (try funext k) <;> (try fin_cases k) <;> simp [tbr, tom, l1, l2, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, Pi.single_apply] <;> (try field_simp) <;> (try ring_nf) <;> (try simp_all))

set_option maxHeartbeats 8000000 in
theorem r_A3 (α : ℂ) : IsIso (tbr (A3 α).1) (tom (A3 α).2) (tbr (A3 0).1) (tom (A3 0).2) := by
  
  refine iso_mat _ _ _ _ (tables 3 _ (by simp only [IsTableModel]; exact Or.inr (Or.inl ⟨α, rfl⟩))).1 (Matrix.of ![![1, 0, 0], ![0, 1, 0], ![α / 2, 0, 1]])ᵀ ?_ ?_ ?_
  · (simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ] <;> (try field_simp) <;> ring_nf <;> simp_all)
  · simp only [A3]; (intro i j; fin_cases i <;> fin_cases j <;> (try funext k) <;> (try fin_cases k) <;> simp [tbr, tom, l1, l2, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, Pi.single_apply] <;> (try field_simp) <;> (try ring_nf) <;> (try simp_all))
  · simp only [A3]; (intro i j; fin_cases i <;> fin_cases j <;> (try funext k) <;> (try fin_cases k) <;> simp [tbr, tom, l1, l2, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, Pi.single_apply] <;> (try field_simp) <;> (try ring_nf) <;> (try simp_all))

end OMA.P_arxiv_2211_09026_c2

-- part q8
namespace OMA.P_arxiv_2211_09026_c2

theorem exists_beta (α : ℂ) (h0 : α ≠ 0) (h4 : α ≠ 4) :
    ∃ β : ℂ, β ≠ 0 ∧ β ≠ 1 ∧ β ≠ -1 ∧ α = (1 + β) ^ 2 / β := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self ((2 - α) ^ 2 - 4)
  set β := (-(2 - α) + s) / 2
  have hq : β ^ 2 + (2 - α) * β + 1 = 0 := by
    simp only [β]; linear_combination (-1/4 : ℂ) * hs
  have hb0 : β ≠ 0 := by intro h; rw [h] at hq; norm_num at hq
  refine ⟨β, hb0, ?_, ?_, ?_⟩
  · intro h; rw [h] at hq; apply h4; linear_combination -hq
  · intro h; rw [h] at hq; apply h0; linear_combination hq
  · field_simp; linear_combination -hq

theorem red_ok (n : ℕ) (t t' : List (Fin n × Fin n × (Fin n → ℂ)) × List (Fin n × Fin n × ℂ))
    (h : IsIrr n t') (hi : IsIso (tbr t.1) (tom t.2) (tbr t'.1) (tom t'.2)) :
    ∃ t', IsIrr n t' ∧ IsIso (tbr t.1) (tom t.2) (tbr t'.1) (tom t'.2) := ⟨t', h, hi⟩

theorem reduce : ∀ n t, IsTableModel n t →
    ∃ t', IsIrr n t' ∧ IsIso (tbr t.1) (tom t.2) (tbr t'.1) (tom t'.2) := by
  intro n t ht
  match n, t, ht with
  | 2, t, ht => exact ⟨t, ht, iso_refl _ _⟩
  | 3, t, ht =>
    simp only [IsTableModel] at ht
    rcases ht with h | ⟨α, rfl⟩ | h
    · exact ⟨t, Or.inl h, iso_refl _ _⟩
    · exact ⟨A3 0, Or.inr (Or.inl rfl), r_A3 α⟩
    · exact ⟨t, Or.inr (Or.inr h), iso_refl _ _⟩
  | 4, t, ht =>
    simp only [IsTableModel] at ht
    rcases ht with h | ⟨α, h0, h1, rfl | rfl⟩ | ⟨α, rfl | rfl | rfl⟩ | h
    · simp only [dim4, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨E4 0, Or.inl ⟨0, rfl⟩, r_L11⟩
      · exact ⟨_, Or.inr (Or.inl (by simp [irr4])), iso_refl _ _⟩
      · exact ⟨_, Or.inr (Or.inl (by simp [irr4])), r_L13⟩
      · exact ⟨_, Or.inr (Or.inl (by simp [irr4])), r_L14⟩
      · exact ⟨E4 1, Or.inl ⟨1, rfl⟩, r_L15⟩
      · exact ⟨_, Or.inr (Or.inl (by simp [irr4])), r_L16⟩
      · exact ⟨_, Or.inr (Or.inl (by simp [irr4])), iso_refl _ _⟩
      · exact ⟨_, Or.inr (Or.inl (by simp [irr4])), iso_refl _ _⟩
      · exact ⟨_, Or.inr (Or.inl (by simp [irr4])), iso_refl _ _⟩
      · exact ⟨_, Or.inr (Or.inl (by simp [irr4])), iso_refl _ _⟩
      · exact ⟨_, Or.inr (Or.inl (by simp [irr4])), iso_refl _ _⟩
      · exact ⟨_, Or.inr (Or.inl (by simp [irr4])), r_L24⟩
      · exact ⟨_, Or.inr (Or.inl (by simp [irr4])), iso_refl _ _⟩
    · exact ⟨E4 α, Or.inl ⟨α, rfl⟩, iso_refl _ _⟩
    · exact ⟨_, Or.inr (Or.inl (by simp [irr4])), r_F α h0 h1⟩
    · by_cases a0 : α = 0
      · subst a0; exact ⟨A4 0, Or.inr (Or.inr (Or.inl rfl)), r_G0⟩
      by_cases a4 : α = 4
      · subst a4; exact ⟨_, Or.inr (Or.inl (by simp [irr4])), r_G4⟩
      obtain ⟨β, b0, b1, b2, rfl⟩ := exists_beta α a0 a4
      refine ⟨C4 β, Or.inr (Or.inr (Or.inr ⟨β, b0, b2, rfl⟩)), r_Gb β b0 b1 b2⟩
    · by_cases a0 : α = 0
      · subst a0; exact ⟨A4 0, Or.inr (Or.inr (Or.inl rfl)), iso_trans (r_H 0) r_G0⟩
      by_cases a4 : α = 4
      · subst a4; exact ⟨_, Or.inr (Or.inl (by simp [irr4])), iso_trans (r_H 4) r_G4⟩
      obtain ⟨β, b0, b1, b2, rfl⟩ := exists_beta α a0 a4
      exact ⟨C4 β, Or.inr (Or.inr (Or.inr ⟨β, b0, b2, rfl⟩)), iso_trans (r_H _) (r_Gb β b0 b1 b2)⟩
    · exact ⟨A4 0, Or.inr (Or.inr (Or.inl rfl)), r_A4 α⟩
    · exact ⟨t, Or.inr (Or.inr (Or.inr h)), iso_refl _ _⟩
  | 0, _, ht => exact ht.elim
  | 1, _, ht => exact ht.elim
  | n + 5, _, ht => exact ht.elim

end OMA.P_arxiv_2211_09026_c2

-- part q9
namespace OMA.P_arxiv_2211_09026_c2

theorem tr_eval {n : ℕ} (f : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    LinearMap.trace ℂ (Fin n → ℂ) f = ∑ i, f (Pi.single i 1) i := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin n))]
  simp [Matrix.trace, LinearMap.toMatrix_apply]

theorem tbrL_apply {n : ℕ} (l : List (Fin n × Fin n × (Fin n → ℂ))) (u w : Fin n → ℂ) :
    tbrL l u w = tbr l u w := rfl

theorem conj_of_iso {n : ℕ} (l l' : List (Fin n × Fin n × (Fin n → ℂ)))
    (wl wl' : List (Fin n × Fin n × ℂ)) (k k' : Fin n → ℂ) (m : Fin n)
    (hk : ∀ w, tom wl k w = 0) (hk' : ∀ u, (∀ w, tom wl' u w = 0) → u = u m • k') (hk0 : k ≠ 0)
    (h : IsIso (tbr l) (tom wl) (tbr l') (tom wl')) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ),
      tbrL l k = c • (e.symm.toLinearMap ∘ₗ tbrL l' k' ∘ₗ e.toLinearMap) := by
  obtain ⟨e, he⟩ := h
  have hek : e k = (e k) m • k' := by
    apply hk'; intro w
    rw [← e.apply_symm_apply w, (he _ _).2, hk]
  refine ⟨(e k) m, ?_, e, ?_⟩
  · intro h0; apply hk0; apply e.injective; rw [hek, h0, zero_smul, map_zero]
  · refine LinearMap.ext fun v => ?_
    apply e.injective
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, map_smul,
      LinearEquiv.apply_symm_apply, tbrL_apply]
    rw [(he k v).1]
    conv_lhs => rw [hek]
    rw [(tbr_smul l' (e v) k' ((e k) m)).2]

theorem trace_inv {n : ℕ} (A A' : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (c : ℂ)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) (hA : A = c • (e.symm.toLinearMap ∘ₗ A' ∘ₗ e.toLinearMap)) :
    LinearMap.trace ℂ _ A = c * LinearMap.trace ℂ _ A' ∧
    LinearMap.trace ℂ _ (A ∘ₗ A) = c ^ 2 * LinearMap.trace ℂ _ (A' ∘ₗ A') ∧
    (A' ∘ₗ A' = 0 → A ∘ₗ A = 0) ∧ (c = 1 → A' ∘ₗ A' = A' → A ∘ₗ A = A) := by
  have hsq : A ∘ₗ A = c ^ 2 • (e.symm.toLinearMap ∘ₗ (A' ∘ₗ A') ∘ₗ e.toLinearMap) := by
    rw [hA]; refine LinearMap.ext fun v => ?_; simp [pow_two, mul_smul]
  have tconj : ∀ X : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ),
      LinearMap.trace ℂ _ (e.symm.toLinearMap ∘ₗ X ∘ₗ e.toLinearMap) = LinearMap.trace ℂ _ X := by
    intro X
    rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc]
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hA, map_smul, tconj, smul_eq_mul]
  · rw [hsq, map_smul, tconj, smul_eq_mul]
  · intro h0; rw [hsq, h0]; refine LinearMap.ext fun v => ?_; simp
  · intro hc h1; rw [hsq, h1, hc, one_pow, one_smul, hA, hc, one_smul]

end OMA.P_arxiv_2211_09026_c2

-- part q10
namespace OMA.P_arxiv_2211_09026_c2

abbrev T3 := List (Fin 3 × Fin 3 × (Fin 3 → ℂ)) × List (Fin 3 × Fin 3 × ℂ)

def tL1 : T3 := ([(1, 2, ![0, 0, 1]), (0, 1, ![0, 1, 0])], [(0, 1, 1)])
def tL2 : T3 := ([(0, 2, ![0, 1, 0]), (1, 2, ![0, 0, 1])], [(0, 2, 1)])
def tB : T3 := ([(0, 1, ![0, 1, 0]), (0, 2, ![0, 1, 1]), (1, 2, ![1, 0, 0])], [(1, 2, 2)])

/-- Data of a model: kernel vector, its coordinate, trace of ad and of its square. -/
structure Data3 (t : T3) where
  k : Fin 3 → ℂ
  m : Fin 3
  k0 : k ≠ 0
  hk : ∀ w, tom t.2 k w = 0
  hk' : ∀ u, (∀ w, tom t.2 u w = 0) → u = u m • k
  τ : ℂ
  σ : ℂ
  hτ : LinearMap.trace ℂ _ (tbrL t.1 k) = τ
  hσ : LinearMap.trace ℂ _ (tbrL t.1 k ∘ₗ tbrL t.1 k) = σ


def dL1 : Data3 tL1 where
  k := Pi.single 2 1
  m := 2
  k0 := by intro h; have := congrFun h 2; simp at this
  hk := by intro w; simp [tL1, tom]
  hk' := by simp only [tL1]; (intro u hu; have h1 := hu (Pi.single 0 1); have h2 := hu (Pi.single 1 1); simp [tom, Pi.single_apply] at h1 h2; funext r; fin_cases r <;> simp_all)
  τ := 0
  σ := 0
  hτ := by rw [tr_eval]; simp [tL1, tbrL_apply, tbr, Fin.sum_univ_three]
  hσ := by rw [tr_eval]; simp [tL1, tbrL_apply, tbr, Fin.sum_univ_three]

def dL2 : Data3 tL2 where
  k := Pi.single 1 1
  m := 1
  k0 := by intro h; have := congrFun h 1; simp at this
  hk := by intro w; simp [tL2, tom]
  hk' := by simp only [tL2]; (intro u hu; have h1 := hu (Pi.single 0 1); have h2 := hu (Pi.single 2 1); simp [tom, Pi.single_apply] at h1 h2; funext r; fin_cases r <;> simp_all)
  τ := 1
  σ := 1
  hτ := by rw [tr_eval]; simp [tL2, tbrL_apply, tbr, Fin.sum_univ_three]
  hσ := by rw [tr_eval]; simp [tL2, tbrL_apply, tbr, Fin.sum_univ_three]

def dB : Data3 tB where
  k := Pi.single 0 1
  m := 0
  k0 := by intro h; have := congrFun h 0; simp at this
  hk := by intro w; simp [tB, tom]
  hk' := by simp only [tB]; (intro u hu; have h1 := hu (Pi.single 1 1); have h2 := hu (Pi.single 2 1); simp [tom, Pi.single_apply] at h1 h2; funext r; fin_cases r <;> simp_all)
  τ := 2
  σ := 2
  hτ := by rw [tr_eval]; simp [tB, tbrL_apply, tbr, Fin.sum_univ_three]; norm_num
  hσ := by rw [tr_eval]; simp [tB, tbrL_apply, tbr, Fin.sum_univ_three]; norm_num

def dA : Data3 (A3 0) where
  k := Pi.single 0 1
  m := 0
  k0 := by intro h; have := congrFun h 0; simp at this
  hk := by intro w; simp [A3, tom]
  hk' := by simp only [A3]; (intro u hu; have h1 := hu (Pi.single 1 1); have h2 := hu (Pi.single 2 1); simp [tom, Pi.single_apply] at h1 h2; funext r; fin_cases r <;> simp_all)
  τ := 0
  σ := 0
  hτ := by rw [tr_eval]; simp [A3, tbrL_apply, tbr, Fin.sum_univ_three]
  hσ := by rw [tr_eval]; simp [A3, tbrL_apply, tbr, Fin.sum_univ_three]

def dC (α : ℂ) (h1 : α ≠ -1) : Data3 (C3 α) where
  k := Pi.single 0 1
  m := 0
  k0 := by intro h; have := congrFun h 0; simp at this
  hk := by intro w; simp [C3, tom]
  hk' := by
    have h1' : 1 + α ≠ 0 := by intro h; exact h1 (by linear_combination h)
    simp only [C3]; (intro u hu; have h1 := hu (Pi.single 1 1); have h2 := hu (Pi.single 2 1); simp [tom, Pi.single_apply] at h1 h2; funext r; fin_cases r <;> simp_all)
  τ := 1 + α
  σ := 1 + α ^ 2
  hτ := by rw [tr_eval]; simp [C3, tbrL_apply, tbr, Fin.sum_univ_three]
  hσ := by rw [tr_eval]; simp [C3, tbrL_apply, tbr, Fin.sum_univ_three]; ring

theorem inv3 {t t' : T3} (d : Data3 t) (d' : Data3 t') (h : IsIso (tbr t.1) (tom t.2) (tbr t'.1) (tom t'.2)) :
    ∃ c : ℂ, c ≠ 0 ∧ d.τ = c * d'.τ ∧ d.σ = c ^ 2 * d'.σ ∧
      (tbrL t'.1 d'.k ∘ₗ tbrL t'.1 d'.k = 0 → tbrL t.1 d.k ∘ₗ tbrL t.1 d.k = 0) ∧
      (c = 1 → tbrL t'.1 d'.k ∘ₗ tbrL t'.1 d'.k = tbrL t'.1 d'.k →
        tbrL t.1 d.k ∘ₗ tbrL t.1 d.k = tbrL t.1 d.k) := by
  obtain ⟨c, hc, e, he⟩ := conj_of_iso t.1 t'.1 t.2 t'.2 d.k d'.k d'.m d.hk d'.hk' d.k0 h
  obtain ⟨h1, h2, h3, h4⟩ := trace_inv _ _ c e he
  exact ⟨c, hc, by rw [← d.hτ, ← d'.hτ, h1], by rw [← d.hσ, ← d'.hσ, h2], h3, h4⟩

end OMA.P_arxiv_2211_09026_c2

-- part q11
namespace OMA.P_arxiv_2211_09026_c2

abbrev Iso3 (t t' : T3) := IsIso (tbr t.1) (tom t.2) (tbr t'.1) (tom t'.2)

theorem n_L1_L2 (h : Iso3 tL1 tL2) : False := by
  obtain ⟨c, hc, e1, -⟩ := inv3 dL1 dL2 h; simp [dL1, dL2] at e1; exact hc e1.symm
theorem n_L1_B (h : Iso3 tL1 tB) : False := by
  obtain ⟨c, hc, e1, -⟩ := inv3 dL1 dB h; simp [dL1, dB] at e1; exact hc e1
theorem n_L1_C (α : ℂ) (h1 : α ≠ -1) (h : Iso3 tL1 (C3 α)) : False := by
  obtain ⟨c, hc, e1, -⟩ := inv3 dL1 (dC α h1) h; simp [dL1, dC] at e1
  rcases e1 with e | e
  · exact hc e
  · exact h1 (by linear_combination e)
theorem n_A_L1 (h : Iso3 (A3 0) tL1) : False := by
  obtain ⟨c, hc, -, -, n1, -⟩ := inv3 dA dL1 h
  have z : tbrL tL1.1 dL1.k ∘ₗ tbrL tL1.1 dL1.k = 0 := by
    refine LinearMap.ext fun v => ?_; funext i
    fin_cases i <;> simp [dL1, tL1, tbrL_apply, tbr]
  have := congrFun (LinearMap.congr_fun (n1 z) (Pi.single 2 1)) 0
  simp [dA, A3, tbrL_apply, tbr] at this
theorem n_L2_B (h : Iso3 tL2 tB) : False := by
  obtain ⟨c, hc, e1, e2, -⟩ := inv3 dL2 dB h; simp [dL2, dB] at e1 e2
  have : c = 1 / 2 := by linear_combination -e1 / 2
  subst this; norm_num at e2
theorem n_L2_A (h : Iso3 tL2 (A3 0)) : False := by
  obtain ⟨c, hc, e1, -⟩ := inv3 dL2 dA h; simp [dL2, dA] at e1
theorem n_L2_C (α : ℂ) (h0 : α ≠ 0) (h1 : α ≠ -1) (h : Iso3 tL2 (C3 α)) : False := by
  obtain ⟨c, hc, e1, e2, -⟩ := inv3 dL2 (dC α h1) h; simp [dL2, dC] at e1 e2
  have : c ^ 2 * α = 0 := by linear_combination (-(c * (1 + α) + 1)) / 2 * e1 + e2 / 2
  rcases mul_eq_zero.mp this with h' | h'
  · exact hc (pow_eq_zero_iff (by norm_num) |>.mp h')
  · exact h0 h'
theorem n_B_A (h : Iso3 tB (A3 0)) : False := by
  obtain ⟨c, hc, e1, -⟩ := inv3 dB dA h; simp [dB, dA] at e1
theorem n_B_C (α : ℂ) (h1 : α ≠ -1) (h : Iso3 tB (C3 α)) : False := by
  obtain ⟨c, hc, e1, e2, -, n2⟩ := inv3 dB (dC α h1) h; simp [dB, dC] at e1 e2
  have hα : α = 1 := by
    have q1 : c ^ 2 * α = 1 := by linear_combination (-(c * (1 + α) + 2)) / 2 * e1 + e2 / 2
    have q2 : (α - 1) ^ 2 = 0 := by linear_combination (-α) * e2 - (1 + α ^ 2) * q1
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp q2
    linear_combination this
  subst hα
  have hc1 : c = 1 := by linear_combination -e1 / 2
  have idem : tbrL (C3 1).1 (dC 1 h1).k ∘ₗ tbrL (C3 1).1 (dC 1 h1).k = tbrL (C3 1).1 (dC 1 h1).k := by
    refine LinearMap.ext fun v => ?_; funext i
    fin_cases i <;> simp [dC, C3, tbrL_apply, tbr]
  have := congrFun (LinearMap.congr_fun (n2 hc1 idem) (Pi.single 2 1)) 1
  simp [dB, tB, tbrL_apply, tbr] at this
theorem n_A_C (α : ℂ) (h1 : α ≠ -1) (h : Iso3 (A3 0) (C3 α)) : False := by
  obtain ⟨c, hc, e1, -⟩ := inv3 dA (dC α h1) h; simp [dA, dC] at e1
  rcases e1 with e | e
  · exact hc e
  · exact h1 (by linear_combination e)
theorem cc (α β : ℂ) (h0 : α ≠ 0) (h1 : α ≠ -1) (h1' : β ≠ -1) (h : Iso3 (C3 α) (C3 β)) :
    β = α ∨ β = α⁻¹ := by
  obtain ⟨c, hc, e1, e2, -⟩ := inv3 (dC α h1) (dC β h1') h; simp [dC] at e1 e2
  have : (α - β) * (1 - α * β) = 0 := by
    linear_combination (-β * (1 + α + c * (1 + β)) + (1 + β) ^ 2 / 2 * (1 + α + c * (1 + β))) * e1 -
      (1 + β) ^ 2 / 2 * e2
  rcases mul_eq_zero.mp this with h' | h'
  · left; linear_combination -h'
  · right; field_simp; linear_combination -h'

theorem r_C3 (α : ℂ) (h0 : α ≠ 0) (h1 : α ≠ -1) : Iso3 (C3 α) (C3 α⁻¹) := by
  refine iso_mat _ _ _ _ (tables 3 _ (by simp only [IsTableModel]; exact Or.inr (Or.inr ⟨α, h0, h1, rfl⟩))).1
    (Matrix.of ![![α⁻¹, 0, 0], ![0, 0, 1], ![0, -α⁻¹, 0]])ᵀ ?_ ?_ ?_
  · exact det_ne_of_inv _ (Matrix.of ![![α, 0, 0], ![0, 0, 1], ![0, -α, 0]]) (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, h0])
  · simp only [C3]; (intro i j; fin_cases i <;> fin_cases j <;> (try funext k) <;> (try fin_cases k) <;> simp [tbr, tom, l1, l2, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, Pi.single_apply] <;> (try field_simp) <;> (try ring_nf) <;> (try simp_all))
  · simp only [C3]; (intro i j; fin_cases i <;> fin_cases j <;> (try funext k) <;> (try fin_cases k) <;> simp [tbr, tom, l1, l2, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, Pi.single_apply] <;> (try field_simp) <;> (try ring_nf) <;> (try simp_all))

end OMA.P_arxiv_2211_09026_c2

-- part q12
namespace OMA.P_arxiv_2211_09026_c2

theorem n_D2 (h : IsIso (tbr ([] : List (Fin 2 × Fin 2 × (Fin 2 → ℂ)))) (tom [((0 : Fin 2), (1 : Fin 2), (1 : ℂ))])
    (tbr [((0 : Fin 2), (1 : Fin 2), (![0, 1] : Fin 2 → ℂ))]) (tom [((0 : Fin 2), (1 : Fin 2), (1 : ℂ))])) : False := by
  obtain ⟨e, he⟩ := h
  have := (he (e.symm (Pi.single 0 1)) (e.symm (Pi.single 1 1))).1
  simp only [LinearEquiv.apply_symm_apply] at this
  have := congrFun this 1
  simp [tbr] at this

theorem classes2 (t t' : List (Fin 2 × Fin 2 × (Fin 2 → ℂ)) × List (Fin 2 × Fin 2 × ℂ))
    (ht : IsIrr 2 t) (ht' : IsIrr 2 t') :
    IsIso (tbr t.1) (tom t.2) (tbr t'.1) (tom t'.2) ↔ SameIrr 2 t t' := by
  simp only [IsIrr, SameIrr, dim2, List.mem_cons, List.not_mem_nil, or_false] at ht ht' ⊢
  constructor
  · intro h
    rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl
    · rfl
    · exact (n_D2 h).elim
    · exact (n_D2 (iso_symm h)).elim
    · rfl
  · rintro rfl; exact iso_refl _ _

theorem C3_inj {α β : ℂ} (h : C3 α = C3 β) : α = β := by
  have := congrArg (fun t => t.2) h
  simp [C3] at this
  linear_combination this

theorem classes3 (t t' : T3) (ht : IsIrr 3 t) (ht' : IsIrr 3 t') :
    IsIso (tbr t.1) (tom t.2) (tbr t'.1) (tom t'.2) ↔ SameIrr 3 t t' := by
  simp only [IsIrr, SameIrr, dim3, List.mem_cons, List.not_mem_nil, or_false] at ht ht' ⊢
  constructor
  · intro h
    rcases ht with (rfl | rfl | rfl) | rfl | ⟨α, a0, a1, rfl⟩ <;>
      rcases ht' with (rfl | rfl | rfl) | rfl | ⟨β, b0, b1, rfl⟩
    all_goals first
      | exact Or.inl rfl
      | (exfalso; first
          | exact n_L1_L2 h | exact n_L1_L2 (iso_symm h)
          | exact n_L1_B h | exact n_L1_B (iso_symm h)
          | exact n_L1_C _ b1 h | exact n_L1_C _ a1 (iso_symm h)
          | exact n_A_L1 h | exact n_A_L1 (iso_symm h)
          | exact n_L2_B h | exact n_L2_B (iso_symm h)
          | exact n_L2_A h | exact n_L2_A (iso_symm h)
          | exact n_L2_C _ b0 b1 h | exact n_L2_C _ a0 a1 (iso_symm h)
          | exact n_B_A h | exact n_B_A (iso_symm h)
          | exact n_B_C _ b1 h | exact n_B_C _ a1 (iso_symm h)
          | exact n_A_C _ b1 h | exact n_A_C _ a1 (iso_symm h))
      | skip
    rcases cc α β a0 a1 b1 h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨α, rfl, rfl⟩
  · rintro (rfl | ⟨α, rfl, rfl⟩)
    · exact iso_refl _ _
    · rcases ht with h | h | ⟨α', a0, a1, he⟩
      · simp [C3] at h
      · simp [C3, A3] at h
      · rw [C3_inj he]; exact r_C3 α' a0 a1

end OMA.P_arxiv_2211_09026_c2

-- part q13
namespace OMA.P_arxiv_2211_09026_c2

/-- A general table in dimension 3 from the brackets and form values on `e₀, e₁, e₂`. -/
def gen3 (P Q S : Fin 3 → ℂ) (a b c : ℂ) : T3 :=
  ([(0, 1, P), (0, 2, Q), (1, 2, S)], [(0, 1, a), (0, 2, b), (1, 2, c)])


theorem gen3_tbr (P Q S : Fin 3 → ℂ) (a b c : ℂ) (u v : Fin 3 → ℂ) :
    tbr (gen3 P Q S a b c).1 u v = (u 0 * v 1 - u 1 * v 0) • P + (u 0 * v 2 - u 2 * v 0) • Q +
      (u 1 * v 2 - u 2 * v 1) • S := by
  simp [gen3, tbr, add_assoc]

theorem gen3_tom (P Q S : Fin 3 → ℂ) (a b c : ℂ) (u v : Fin 3 → ℂ) :
    tom (gen3 P Q S a b c).2 u v = (u 0 * v 1 - u 1 * v 0) * a + (u 0 * v 2 - u 2 * v 0) * b +
      (u 1 * v 2 - u 2 * v 1) * c := by
  simp [gen3, tom, add_assoc]

theorem tbr_anti {n : ℕ} (l : List (Fin n × Fin n × (Fin n → ℂ))) (u w : Fin n → ℂ) :
    tbr l w u = -tbr l u w := by
  induction l with
  | nil => simp [tbr]
  | cons a l ih =>
    simp only [tbr, List.map_cons, List.sum_cons] at *
    rw [ih, neg_add, ← neg_smul]; congr 2; ring

theorem tom_anti {n : ℕ} (l : List (Fin n × Fin n × ℂ)) (u w : Fin n → ℂ) :
    tom l w u = -tom l u w := by
  induction l with
  | nil => simp [tom]
  | cons a l ih =>
    simp only [tom, List.map_cons, List.sum_cons] at *
    rw [ih]; ring

theorem omegaLie_of_iso {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {B : V → V → V} {ω : V → V → ℂ} {B' : W → W → W} {ω' : W → W → ℂ}
    (h : IsOmegaLie B ω) (hi : IsIso B ω B' ω') : IsOmegaLie B' ω' := by
  obtain ⟨e, he⟩ := hi
  have hB : ∀ x y, B' x y = e (B (e.symm x) (e.symm y)) := fun x y => by
    rw [(he _ _).1]; simp
  have hω : ∀ x y, ω' x y = ω (e.symm x) (e.symm y) := fun x y => by
    rw [← (he _ _).2]; simp
  refine ⟨fun x => ⟨fun a b => ?_, fun c a => ?_⟩, fun y => ⟨fun a b => ?_, fun c a => ?_⟩,
    fun x => ⟨fun a b => ?_, fun c a => ?_⟩, fun y => ⟨fun a b => ?_, fun c a => ?_⟩, fun x => ?_,
    fun x => ?_, fun x y z => ?_⟩
  · simp only [hB, map_add, Bar h]
  · simp only [hB, map_smul, Bsr h]
  · simp only [hB, map_add, Bal h]
  · simp only [hB, map_smul, Bsl h]
  · simp only [hω, map_add, ωar h]
  · simp only [hω, map_smul, ωsr h, smul_eq_mul]
  · simp only [hω, map_add, ωal h]
  · simp only [hω, map_smul, ωsl h, smul_eq_mul]
  · rw [hB, (oLBB h), map_zero]
  · rw [hω, (oLww h)]
  · simp only [hB, hω, LinearEquiv.symm_apply_apply]
    rw [← map_add, ← map_add, (oLjac h)]
    simp [map_add, map_smul]


theorem cols3 (t t' : T3) (h : IsOmegaLie (tbr t.1) (tom t.2)) (x y z : Fin 3 → ℂ)
    (d : ℂ) (hdv : x 0 * (y 1 * z 2 - y 2 * z 1) - y 0 * (x 1 * z 2 - x 2 * z 1) + z 0 * (x 1 * y 2 - x 2 * y 1) = d)
    (hd : d ≠ 0)
    (h01 : tbr t.1 x y = tbr t'.1 (Pi.single 0 1) (Pi.single 1 1) 0 • x +
      tbr t'.1 (Pi.single 0 1) (Pi.single 1 1) 1 • y + tbr t'.1 (Pi.single 0 1) (Pi.single 1 1) 2 • z)
    (h02 : tbr t.1 x z = tbr t'.1 (Pi.single 0 1) (Pi.single 2 1) 0 • x +
      tbr t'.1 (Pi.single 0 1) (Pi.single 2 1) 1 • y + tbr t'.1 (Pi.single 0 1) (Pi.single 2 1) 2 • z)
    (h12 : tbr t.1 y z = tbr t'.1 (Pi.single 1 1) (Pi.single 2 1) 0 • x +
      tbr t'.1 (Pi.single 1 1) (Pi.single 2 1) 1 • y + tbr t'.1 (Pi.single 1 1) (Pi.single 2 1) 2 • z)
    (w01 : tom t.2 x y = tom t'.2 (Pi.single 0 1) (Pi.single 1 1))
    (w02 : tom t.2 x z = tom t'.2 (Pi.single 0 1) (Pi.single 2 1))
    (w12 : tom t.2 y z = tom t'.2 (Pi.single 1 1) (Pi.single 2 1)) : Iso3 t t' := by
  let M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => (![x, y, z] j) i
  have hc : ∀ j, M *ᵥ Pi.single j 1 = ![x, y, z] j := by
    intro j; funext i; simp [M, mulVec, dotProduct, Pi.single_apply]
  have hv : ∀ w : Fin 3 → ℂ, M *ᵥ w = w 0 • x + w 1 • y + w 2 • z := by
    intro w; funext i; simp [M, mulVec, dotProduct, Fin.sum_univ_three]; ring
  have hdet : M.det ≠ 0 := by
    have : M.det = x 0 * (y 1 * z 2 - y 2 * z 1) - y 0 * (x 1 * z 2 - x 2 * z 1) +
        z 0 * (x 1 * y 2 - x 2 * y 1) := by
      simp [M, Matrix.det_fin_three]; ring
    rw [this, hdv]; exact hd
  refine iso_mat _ _ _ _ h M hdet (fun i j => ?_) (fun i j => ?_)
  · rw [hc, hc, hv]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, tbr_self, Pi.zero_apply, zero_smul,
        add_zero]
    all_goals first
      | exact h01 | exact h02 | exact h12
      | (rw [tbr_anti t.1, tbr_anti t'.1, h01]; simp only [Pi.neg_apply, neg_smul]; abel)
      | (rw [tbr_anti t.1, tbr_anti t'.1, h02]; simp only [Pi.neg_apply, neg_smul]; abel)
      | (rw [tbr_anti t.1, tbr_anti t'.1, h12]; simp only [Pi.neg_apply, neg_smul]; abel)
  · rw [hc, hc]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, tom_self]
    all_goals first
      | exact w01 | exact w02 | exact w12
      | (rw [tom_anti t.2, tom_anti t'.2, w01])
      | (rw [tom_anti t.2, tom_anti t'.2, w02])
      | (rw [tom_anti t.2, tom_anti t'.2, w12])

end OMA.P_arxiv_2211_09026_c2

-- part q14
namespace OMA.P_arxiv_2211_09026_c2

/-- Normalized source: `ker ω = ⟨e₀⟩`, `ω(e₁, e₂) = 1`, `[e₀, e₁] ∈ ⟨e₀, e₁⟩`. -/
def src (p0 q0 m n t s0 s1 s2 : ℂ) : T3 := gen3 ![p0, m, 0] ![q0, t, n] ![s0, s1, s2] 0 0 1

theorem c_a1 (p0 q0 s0 s2 : ℂ) (hp : p0 ≠ 0)
    (h : IsOmegaLie (tbr (src p0 q0 0 0 0 s0 (-(1 + q0 * s2) / p0) s2).1) (tom (src p0 q0 0 0 0 s0 (-(1 + q0 * s2) / p0) s2).2)) :
    Iso3 (src p0 q0 0 0 0 s0 (-(1 + q0 * s2) / p0) s2) tL1 := by
  refine cols3 _ _ h ![0, -q0, p0] ![s0, -(1 + q0 * s2) / p0, s2] ![1, 0, 0] (1) ?_ (one_ne_zero) ?_ ?_ ?_ ?_ ?_ ?_
  · (simp <;> field_simp <;> ring)
  · (simp only [src, gen3_tbr]; funext i; fin_cases i <;> simp [tL1, tL2, tB, A3, C3, tbr, Pi.single_apply] <;> field_simp <;> ring)
  · (simp only [src, gen3_tbr]; funext i; fin_cases i <;> simp [tL1, tL2, tB, A3, C3, tbr, Pi.single_apply] <;> field_simp <;> ring)
  · (simp only [src, gen3_tbr]; funext i; fin_cases i <;> simp [tL1, tL2, tB, A3, C3, tbr, Pi.single_apply] <;> field_simp <;> ring)
  · (simp only [src, gen3_tom]; simp [tL1, tL2, tB, A3, C3, tom, Pi.single_apply] <;> field_simp <;> ring)
  · (simp only [src, gen3_tom]; simp [tL1, tL2, tB, A3, C3, tom, Pi.single_apply] <;> field_simp <;> ring)
  · (simp only [src, gen3_tom]; simp [tL1, tL2, tB, A3, C3, tom, Pi.single_apply] <;> field_simp <;> ring)

theorem c_a2 (q0 s0 s1 : ℂ) (hq : q0 ≠ 0)
    (h : IsOmegaLie (tbr (src 0 q0 0 0 0 s0 s1 (-1 / q0)).1) (tom (src 0 q0 0 0 0 s0 s1 (-1 / q0)).2)) :
    Iso3 (src 0 q0 0 0 0 s0 s1 (-1 / q0)) tL1 := by
  refine cols3 _ _ h ![0, -q0, 0] ![s0, s1, -1 / q0] ![1, 0, 0] (1) ?_ (one_ne_zero) ?_ ?_ ?_ ?_ ?_ ?_
  · (simp <;> field_simp <;> ring)
  · (simp only [src, gen3_tbr]; funext i; fin_cases i <;> simp [tL1, tL2, tB, A3, C3, tbr, Pi.single_apply] <;> field_simp <;> ring)
  · (simp only [src, gen3_tbr]; funext i; fin_cases i <;> simp [tL1, tL2, tB, A3, C3, tbr, Pi.single_apply] <;> field_simp <;> ring)
  · (simp only [src, gen3_tbr]; funext i; fin_cases i <;> simp [tL1, tL2, tB, A3, C3, tbr, Pi.single_apply] <;> field_simp <;> ring)
  · (simp only [src, gen3_tom]; simp [tL1, tL2, tB, A3, C3, tom, Pi.single_apply] <;> field_simp <;> ring)
  · (simp only [src, gen3_tom]; simp [tL1, tL2, tB, A3, C3, tom, Pi.single_apply] <;> field_simp <;> ring)
  · (simp only [src, gen3_tom]; simp [tL1, tL2, tB, A3, C3, tom, Pi.single_apply] <;> field_simp <;> ring)

theorem c_b (p0 q0 t s0 : ℂ) (hp : p0 ≠ 0) (ht : t ≠ 0)
    (h : IsOmegaLie (tbr (src p0 q0 0 0 t s0 (-q0 - 1 / p0) p0).1) (tom (src p0 q0 0 0 t s0 (-q0 - 1 / p0) p0).2)) :
    Iso3 (src p0 q0 0 0 t s0 (-q0 - 1 / p0) p0) (A3 0) := by
  refine cols3 _ _ h ![-1 / (p0 ^ 2 * t), 0, 0] ![0, 1 / p0, 0] ![-s0 / 2, q0 + 1 / p0, -p0] (1 / (p0 ^ 2 * t)) ?_ (by simp [hp, ht]) ?_ ?_ ?_ ?_ ?_ ?_
  · (simp <;> field_simp <;> ring)
  · (simp only [src, gen3_tbr]; funext i; fin_cases i <;> simp [tL1, tL2, tB, A3, C3, tbr, Pi.single_apply] <;> field_simp <;> ring)
  · (simp only [src, gen3_tbr]; funext i; fin_cases i <;> simp [tL1, tL2, tB, A3, C3, tbr, Pi.single_apply] <;> field_simp <;> ring)
  · (simp only [src, gen3_tbr]; funext i; fin_cases i <;> simp [tL1, tL2, tB, A3, C3, tbr, Pi.single_apply] <;> field_simp <;> ring)
  · (simp only [src, gen3_tom]; simp [tL1, tL2, tB, A3, C3, tom, Pi.single_apply] <;> field_simp <;> ring)
  · (simp only [src, gen3_tom]; simp [tL1, tL2, tB, A3, C3, tom, Pi.single_apply] <;> field_simp <;> ring)
  · (simp only [src, gen3_tom]; simp [tL1, tL2, tB, A3, C3, tom, Pi.single_apply] <;> field_simp <;> ring)

theorem c_d (p0 q0 m : ℂ) (hm : m ≠ 0)
    (h : IsOmegaLie (tbr (src p0 q0 m m 0 (1 / (2 * m)) q0 (-p0)).1) (tom (src p0 q0 m m 0 (1 / (2 * m)) q0 (-p0)).2)) :
    Iso3 (src p0 q0 m m 0 (1 / (2 * m)) q0 (-p0)) (C3 1) := by
  refine cols3 _ _ h ![1 / m, 0, 0] ![p0 / m, 1, 0] ![2 * q0 / m, 0, 2] (2 / m) ?_ (by simp [hm]) ?_ ?_ ?_ ?_ ?_ ?_
  · (simp <;> field_simp <;> ring)
  · (simp only [src, gen3_tbr]; funext i; fin_cases i <;> simp [tL1, tL2, tB, A3, C3, tbr, Pi.single_apply] <;> field_simp <;> ring)
  · (simp only [src, gen3_tbr]; funext i; fin_cases i <;> simp [tL1, tL2, tB, A3, C3, tbr, Pi.single_apply] <;> field_simp <;> ring)
  · (simp only [src, gen3_tbr]; funext i; fin_cases i <;> simp [tL1, tL2, tB, A3, C3, tbr, Pi.single_apply] <;> field_simp <;> ring)
  · (simp only [src, gen3_tom]; simp [tL1, tL2, tB, A3, C3, tom, Pi.single_apply] <;> field_simp <;> ring)
  · (simp only [src, gen3_tom]; simp [tL1, tL2, tB, A3, C3, tom, Pi.single_apply] <;> field_simp <;> ring)
  · (simp only [src, gen3_tom]; simp [tL1, tL2, tB, A3, C3, tom, Pi.single_apply] <;> field_simp <;> ring)

theorem c_e (p0 q0 m c : ℂ) (hm : m ≠ 0) (hc : c ≠ 0)
    (h : IsOmegaLie (tbr (src p0 q0 m m (m * c ^ 2 / 2) ((1 + p0 * (q0 - 2 * p0 * (m * c ^ 2 / 2) / m) - q0 * p0) / (2 * m)) (q0 - 2 * p0 * (m * c ^ 2 / 2) / m) (-p0)).1) (tom (src p0 q0 m m (m * c ^ 2 / 2) ((1 + p0 * (q0 - 2 * p0 * (m * c ^ 2 / 2) / m) - q0 * p0) / (2 * m)) (q0 - 2 * p0 * (m * c ^ 2 / 2) / m) (-p0)).2)) :
    Iso3 (src p0 q0 m m (m * c ^ 2 / 2) ((1 + p0 * (q0 - 2 * p0 * (m * c ^ 2 / 2) / m) - q0 * p0) / (2 * m)) (q0 - 2 * p0 * (m * c ^ 2 / 2) / m) (-p0)) tB := by
  refine cols3 _ _ h ![1 / m, 0, 0] ![c * p0 / m, c, 0] ![c * (2 * q0 - c ^ 2 * p0) / (c ^ 2 * m), 0, 2 / c] (2 / m) ?_ (by simp [hm]) ?_ ?_ ?_ ?_ ?_ ?_
  · (simp <;> field_simp <;> ring)
  · (simp only [src, gen3_tbr]; funext i; fin_cases i <;> simp [tL1, tL2, tB, A3, C3, tbr, Pi.single_apply] <;> field_simp <;> ring)
  · (simp only [src, gen3_tbr]; funext i; fin_cases i <;> simp [tL1, tL2, tB, A3, C3, tbr, Pi.single_apply] <;> field_simp <;> ring)
  · (simp only [src, gen3_tbr]; funext i; fin_cases i <;> simp [tL1, tL2, tB, A3, C3, tbr, Pi.single_apply] <;> field_simp <;> ring)
  · (simp only [src, gen3_tom]; simp [tL1, tL2, tB, A3, C3, tom, Pi.single_apply] <;> field_simp <;> ring)
  · (simp only [src, gen3_tom]; simp [tL1, tL2, tB, A3, C3, tom, Pi.single_apply] <;> field_simp <;> ring)
  · (simp only [src, gen3_tom]; simp [tL1, tL2, tB, A3, C3, tom, Pi.single_apply] <;> field_simp <;> ring)

theorem c_f (p0 q0 m n t : ℂ) (hm : m ≠ 0) (hn : n ≠ 0) (h1 : m + n ≠ 0) (h2 : n - m ≠ 0)
    (h : IsOmegaLie (tbr (src p0 q0 m n t ((1 + p0 * ((m * q0 - p0 * t + t * (-p0 * n / m)) / n) + q0 * (-p0 * n / m)) / (m + n)) ((m * q0 - p0 * t + t * (-p0 * n / m)) / n) (-p0 * n / m)).1) (tom (src p0 q0 m n t ((1 + p0 * ((m * q0 - p0 * t + t * (-p0 * n / m)) / n) + q0 * (-p0 * n / m)) / (m + n)) ((m * q0 - p0 * t + t * (-p0 * n / m)) / n) (-p0 * n / m)).2)) :
    Iso3 (src p0 q0 m n t ((1 + p0 * ((m * q0 - p0 * t + t * (-p0 * n / m)) / n) + q0 * (-p0 * n / m)) / (m + n)) ((m * q0 - p0 * t + t * (-p0 * n / m)) / n) (-p0 * n / m)) (C3 (n / m)) := by
  refine cols3 _ _ h ![1 / m, 0, 0] ![p0 / m, 1, 0] ![(1 + n / m) * ((p0 * t / (n - m) + q0) / n), (1 + n / m) * (t / (n - m)), 1 + n / m] ((m + n) / m ^ 2) ?_ (by simp [hm, h1]) ?_ ?_ ?_ ?_ ?_ ?_
  · (simp <;> field_simp <;> ring)
  · (simp only [src, gen3_tbr]; funext i; fin_cases i <;> simp [tL1, tL2, tB, A3, C3, tbr, Pi.single_apply] <;> field_simp <;> ring)
  · (simp only [src, gen3_tbr]; funext i; fin_cases i <;> simp [tL1, tL2, tB, A3, C3, tbr, Pi.single_apply] <;> field_simp <;> ring)
  · (simp only [src, gen3_tbr]; funext i; fin_cases i <;> simp [tL1, tL2, tB, A3, C3, tbr, Pi.single_apply] <;> field_simp <;> ring)
  · (simp only [src, gen3_tom]; simp [tL1, tL2, tB, A3, C3, tom, Pi.single_apply] <;> field_simp <;> ring)
  · (simp only [src, gen3_tom]; simp [tL1, tL2, tB, A3, C3, tom, Pi.single_apply] <;> field_simp <;> ring)
  · (simp only [src, gen3_tom]; simp [tL1, tL2, tB, A3, C3, tom, Pi.single_apply] <;> field_simp <;> ring)

theorem c_g1 (p0 m t s1 : ℂ) (hm : m ≠ 0)
    (h : IsOmegaLie (tbr (src p0 (p0 * t / m) m 0 t ((1 + p0 * s1) / m) s1 0).1) (tom (src p0 (p0 * t / m) m 0 t ((1 + p0 * s1) / m) s1 0).2)) :
    Iso3 (src p0 (p0 * t / m) m 0 t ((1 + p0 * s1) / m) s1 0) tL2 := by
  refine cols3 _ _ h ![-s1 / m, t / m, -1] ![1 / m, 0, 0] ![p0 / m, 1, 0] (-1 / m) ?_ (by simp [hm]) ?_ ?_ ?_ ?_ ?_ ?_
  · (simp <;> field_simp <;> ring)
  · (simp only [src, gen3_tbr]; funext i; fin_cases i <;> simp [tL1, tL2, tB, A3, C3, tbr, Pi.single_apply] <;> field_simp <;> ring)
  · (simp only [src, gen3_tbr]; funext i; fin_cases i <;> simp [tL1, tL2, tB, A3, C3, tbr, Pi.single_apply] <;> field_simp <;> ring)
  · (simp only [src, gen3_tbr]; funext i; fin_cases i <;> simp [tL1, tL2, tB, A3, C3, tbr, Pi.single_apply] <;> field_simp <;> ring)
  · (simp only [src, gen3_tom]; simp [tL1, tL2, tB, A3, C3, tom, Pi.single_apply] <;> field_simp <;> ring)
  · (simp only [src, gen3_tom]; simp [tL1, tL2, tB, A3, C3, tom, Pi.single_apply] <;> field_simp <;> ring)
  · (simp only [src, gen3_tom]; simp [tL1, tL2, tB, A3, C3, tom, Pi.single_apply] <;> field_simp <;> ring)

theorem c_g2 (q0 n t s2 : ℂ) (hn : n ≠ 0)
    (h : IsOmegaLie (tbr (src 0 q0 0 n t ((1 + q0 * s2) / n) (t * s2 / n) s2).1) (tom (src 0 q0 0 n t ((1 + q0 * s2) / n) (t * s2 / n) s2).2)) :
    Iso3 (src 0 q0 0 n t ((1 + q0 * s2) / n) (t * s2 / n) s2) tL2 := by
  refine cols3 _ _ h ![-s2 / n, 1, 0] ![1 / n, 0, 0] ![q0 / n, t / n, 1] (-1 / n) ?_ (by simp [hn]) ?_ ?_ ?_ ?_ ?_ ?_
  · (simp <;> field_simp <;> ring)
  · (simp only [src, gen3_tbr]; funext i; fin_cases i <;> simp [tL1, tL2, tB, A3, C3, tbr, Pi.single_apply] <;> field_simp <;> ring)
  · (simp only [src, gen3_tbr]; funext i; fin_cases i <;> simp [tL1, tL2, tB, A3, C3, tbr, Pi.single_apply] <;> field_simp <;> ring)
  · (simp only [src, gen3_tbr]; funext i; fin_cases i <;> simp [tL1, tL2, tB, A3, C3, tbr, Pi.single_apply] <;> field_simp <;> ring)
  · (simp only [src, gen3_tom]; simp [tL1, tL2, tB, A3, C3, tom, Pi.single_apply] <;> field_simp <;> ring)
  · (simp only [src, gen3_tom]; simp [tL1, tL2, tB, A3, C3, tom, Pi.single_apply] <;> field_simp <;> ring)
  · (simp only [src, gen3_tom]; simp [tL1, tL2, tB, A3, C3, tom, Pi.single_apply] <;> field_simp <;> ring)

end OMA.P_arxiv_2211_09026_c2

-- part q15
namespace OMA.P_arxiv_2211_09026_c2

theorem src_eqs (p0 q0 m n t s0 s1 s2 : ℂ)
    (h : IsOmegaLie (tbr (src p0 q0 m n t s0 s1 s2).1) (tom (src p0 q0 m n t s0 s1 s2).2)) :
    -p0 * s1 + m * s0 - q0 * s2 + n * s0 = 1 ∧ p0 * t - m * q0 - t * s2 + n * s1 = 0 ∧
      p0 * n + m * s2 = 0 := by
  have J := (oLjac h) (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1)
  have J0 := congrFun J 0
  have J1 := congrFun J 1
  have J2 := congrFun J 2
  simp [src, gen3_tbr, gen3_tom, Pi.single_apply] at J0 J1 J2
  refine ⟨?_, ?_, ?_⟩
  · first | linear_combination J0 | linear_combination -J0
  · first | linear_combination J1 | linear_combination -J1
  · first | linear_combination J2 | linear_combination -J2

theorem fin3 (p0 q0 m n t s0 s1 s2 : ℂ)
    (h : IsOmegaLie (tbr (src p0 q0 m n t s0 s1 s2).1) (tom (src p0 q0 m n t s0 s1 s2).2)) :
    ∃ t', IsTableModel 3 t' ∧ Iso3 (src p0 q0 m n t s0 s1 s2) t' := by
  obtain ⟨k1, k2, k3⟩ := src_eqs _ _ _ _ _ _ _ _ h
  by_cases hmn : m + n = 0
  · by_cases hm : m = 0
    · have hn : n = 0 := by linear_combination hmn - hm
      subst hm hn
      by_cases ht : t = 0
      · subst ht
        by_cases hp : p0 = 0
        · subst hp
          have hq : q0 ≠ 0 := by rintro rfl; norm_num at k1
          have e2 : s2 = -1 / q0 := by rw [eq_div_iff hq]; linear_combination -k1
          subst e2
          exact ⟨tL1, by simp [IsTableModel, dim3, tL1], c_a2 q0 s0 s1 hq h⟩
        · have e1 : s1 = -(1 + q0 * s2) / p0 := by rw [eq_div_iff hp]; linear_combination -k1
          subst e1
          exact ⟨tL1, by simp [IsTableModel, dim3, tL1], c_a1 p0 q0 s0 s2 hp h⟩
      · have e2 : s2 = p0 := mul_left_cancel₀ ht (by linear_combination -k2)
        subst e2
        have hp : s2 ≠ 0 := by rintro rfl; norm_num at k1
        have e1 : s1 = -q0 - 1 / s2 := by
          have := eq_div_of_mul_eq hp (show (-q0 - s1) * s2 = 1 by linear_combination k1)
          linear_combination -this
        subst e1
        exact ⟨A3 0, Or.inr (Or.inl ⟨0, rfl⟩), c_b s2 q0 t s0 hp ht h⟩
    · exfalso
      have e2 : s2 = p0 := mul_left_cancel₀ hm (by linear_combination k3 - p0 * hmn)
      subst e2
      have e1 : s1 = -q0 := mul_left_cancel₀ hm (by linear_combination -k2 + s1 * hmn)
      subst e1
      have : (1 : ℂ) = 0 := by linear_combination -k1 + s0 * hmn
      norm_num at this
  · by_cases hnm : m = n
    · subst hnm
      have hm : m ≠ 0 := by rintro rfl; simp at hmn
      have e2 : s2 = -p0 := mul_left_cancel₀ hm (by linear_combination k3)
      subst e2
      by_cases ht : t = 0
      · subst ht
        have e1 : s1 = q0 := mul_left_cancel₀ hm (by linear_combination k2)
        subst e1
        have e0 : s0 = 1 / (2 * m) := by
          rw [eq_div_iff (by simp [hm])]; linear_combination k1
        subst e0
        exact ⟨C3 1, Or.inr (Or.inr ⟨1, one_ne_zero, by norm_num, rfl⟩), c_d p0 s1 m hm h⟩
      · have e1 : s1 = q0 - 2 * p0 * t / m := by
          have := eq_div_of_mul_eq hm (show (q0 - s1) * m = 2 * p0 * t by linear_combination -k2)
          linear_combination -this
        subst e1
        have e0 : s0 = (1 + p0 * (q0 - 2 * p0 * t / m) - q0 * p0) / (2 * m) := by
          rw [eq_div_iff (by simp [hm])]; linear_combination k1
        subst e0
        obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (2 * t / m) (by norm_num : 0 < 2)
        have et : t = m * c ^ 2 / 2 := by rw [hc]; field_simp
        have hc0 : c ≠ 0 := by rintro rfl; apply ht; rw [et]; simp
        subst et
        exact ⟨tB, by simp [IsTableModel, dim3, tB], c_e p0 q0 m c hm hc0 h⟩
    · by_cases hm : m = 0
      · subst hm
        have hn : n ≠ 0 := by rintro rfl; simp at hmn
        have e : p0 = 0 := mul_left_cancel₀ hn (by linear_combination k3)
        subst e
        have e1 : s1 = t * s2 / n := by rw [eq_div_iff hn]; linear_combination k2
        subst e1
        have e0 : s0 = (1 + q0 * s2) / n := by rw [eq_div_iff hn]; linear_combination k1
        subst e0
        exact ⟨tL2, by simp [IsTableModel, dim3, tL2], c_g2 q0 n t s2 hn h⟩
      · by_cases hn : n = 0
        · subst hn
          have e2 : s2 = 0 := mul_left_cancel₀ hm (by linear_combination k3)
          subst e2
          have eq : q0 = p0 * t / m := by rw [eq_div_iff hm]; linear_combination -k2
          subst eq
          have e0 : s0 = (1 + p0 * s1) / m := by rw [eq_div_iff hm]; linear_combination k1
          subst e0
          exact ⟨tL2, by simp [IsTableModel, dim3, tL2], c_g1 p0 m t s1 hm h⟩
        · have e2 : s2 = -p0 * n / m := by rw [eq_div_iff hm]; linear_combination k3
          subst e2
          have e1 : s1 = (m * q0 - p0 * t + t * (-p0 * n / m)) / n := by
            rw [eq_div_iff hn]; linear_combination k2
          subst e1
          have e0 : s0 = (1 + p0 * ((m * q0 - p0 * t + t * (-p0 * n / m)) / n) +
              q0 * (-p0 * n / m)) / (m + n) := by
            rw [eq_div_iff hmn]; linear_combination k1
          subst e0
          have h2 : n - m ≠ 0 := sub_ne_zero.mpr (Ne.symm hnm)
          refine ⟨C3 (n / m), Or.inr (Or.inr ⟨n / m, div_ne_zero hn hm, ?_, rfl⟩),
            c_f p0 q0 m n t hm hn hmn h2 h⟩
          intro h'; apply hmn; field_simp at h'; linear_combination h'

end OMA.P_arxiv_2211_09026_c2

-- part q16
namespace OMA.P_arxiv_2211_09026_c2

def D3 (x y z : Fin 3 → ℂ) : ℂ :=
  x 0 * (y 1 * z 2 - y 2 * z 1) - y 0 * (x 1 * z 2 - x 2 * z 1) + z 0 * (x 1 * y 2 - x 2 * y 1)

def crd (x y z r : Fin 3 → ℂ) : Fin 3 → ℂ := ![D3 r y z, D3 x r z, D3 x y r]

theorem cramer (x y z r : Fin 3 → ℂ) (hd : D3 x y z = 1) :
    r = crd x y z r 0 • x + crd x y z r 1 • y + crd x y z r 2 • z := by
  funext i
  simp only [D3] at hd
  fin_cases i <;> simp [crd, D3] <;> (first | (linear_combination (-(r 0)) * hd) | (linear_combination (r 0) * hd) | (linear_combination (-(r 1)) * hd) | (linear_combination (r 1) * hd) | (linear_combination (-(r 2)) * hd) | (linear_combination (r 2) * hd))

/-- Change of basis with determinant one. -/
theorem chg3 (t : T3) (h : IsOmegaLie (tbr t.1) (tom t.2)) (x y z : Fin 3 → ℂ) (hd : D3 x y z = 1) :
    Iso3 t (gen3 (crd x y z (tbr t.1 x y)) (crd x y z (tbr t.1 x z)) (crd x y z (tbr t.1 y z))
      (tom t.2 x y) (tom t.2 x z) (tom t.2 y z)) := by
  refine cols3 _ _ h x y z 1 hd one_ne_zero ?_ ?_ ?_ ?_ ?_ ?_
  · rw [gen3_tbr]; simpa using cramer x y z _ hd
  · rw [gen3_tbr]; simpa using cramer x y z _ hd
  · rw [gen3_tbr]; simpa using cramer x y z _ hd
  all_goals rw [gen3_tom]; simp

theorem vec3 (v : Fin 3 → ℂ) : v = ![v 0, v 1, v 2] := by
  funext i; fin_cases i <;> rfl

theorem to_src (P Q S : Fin 3 → ℂ) (hP : P 2 = 0) :
    gen3 P Q S 0 0 1 = src (P 0) (Q 0) (P 1) (Q 2) (Q 1) (S 0) (S 1) (S 2) := by
  simp only [src]
  congr 1
  · rw [← hP]; exact vec3 P
  · exact vec3 Q
  · exact vec3 S

/-- Step 1: `ker ω = ⟨e₀⟩` and `ω(e₁, e₂) = 1`. -/
theorem step1 (P Q S : Fin 3 → ℂ) (a b c : ℂ) (h : IsOmegaLie (tbr (gen3 P Q S a b c).1) (tom (gen3 P Q S a b c).2))
    (h0 : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) : ∃ P' Q' S', Iso3 (gen3 P Q S a b c) (gen3 P' Q' S' 0 0 1) := by
  have key : ∀ y z : Fin 3 → ℂ, D3 ![c, -b, a] y z = 1 →
      ∃ P' Q' S', Iso3 (gen3 P Q S a b c) (gen3 P' Q' S' 0 0 1) := by
    intro y z hd
    have := chg3 _ h _ y z hd
    have e1 : tom (gen3 P Q S a b c).2 ![c, -b, a] y = 0 := by rw [gen3_tom]; simp; ring
    have e2 : tom (gen3 P Q S a b c).2 ![c, -b, a] z = 0 := by rw [gen3_tom]; simp; ring
    have e3 : tom (gen3 P Q S a b c).2 y z = 1 := by
      rw [gen3_tom]; rw [← hd]; simp [D3]; ring
    rw [e1, e2, e3] at this
    exact ⟨_, _, _, this⟩
  by_cases hc : c = 0
  · by_cases hb : b = 0
    · have ha : a ≠ 0 := fun ha => h0 ⟨ha, hb, hc⟩
      exact key ![1, 0, 0] ![0, 1 / a, 0] (by simp [D3]; field_simp)
    · exact key ![1, 0, 0] ![0, 0, 1 / b] (by simp [D3]; field_simp)
  · exact key ![0, 1, 0] ![0, 0, 1 / c] (by simp [D3]; field_simp)

/-- Step 2: make `[e₀, e₁]` lie in `⟨e₀, e₁⟩`. -/
theorem step2 (P Q S : Fin 3 → ℂ) (h : IsOmegaLie (tbr (gen3 P Q S 0 0 1).1) (tom (gen3 P Q S 0 0 1).2)) :
    ∃ p0 q0 m n t s0 s1 s2, Iso3 (gen3 P Q S 0 0 1) (src p0 q0 m n t s0 s1 s2) := by
  by_cases hP : P 2 = 0
  · rw [to_src P Q S hP]; exact ⟨_, _, _, _, _, _, _, _, iso_refl _ _⟩
  · obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq ((P 1 + Q 2) ^ 2 - 4 * (P 1 * Q 2 - Q 1 * P 2))
      (by norm_num : 0 < 2)
    set μ := (P 1 + Q 2 + d) / 2 with hμ
    have hroot : μ ^ 2 - (P 1 + Q 2) * μ + (P 1 * Q 2 - Q 1 * P 2) = 0 := by
      rw [hμ]; linear_combination hd / 4
    have := chg3 _ h ![1, 0, 0] ![0, μ - Q 2, P 2] ![0, -1 / P 2, 0] (by simp [D3]; field_simp)
    have e1 : tom (gen3 P Q S 0 0 1).2 ![1, 0, 0] ![0, μ - Q 2, P 2] = 0 := by rw [gen3_tom]; simp
    have e2 : tom (gen3 P Q S 0 0 1).2 ![1, 0, 0] ![0, -1 / P 2, 0] = 0 := by rw [gen3_tom]; simp
    have e3 : tom (gen3 P Q S 0 0 1).2 ![0, μ - Q 2, P 2] ![0, -1 / P 2, 0] = 1 := by
      rw [gen3_tom]; simp; field_simp
    rw [e1, e2, e3] at this
    have hP' : crd ![1, 0, 0] ![0, μ - Q 2, P 2] ![0, -1 / P 2, 0]
        (tbr (gen3 P Q S 0 0 1).1 ![1, 0, 0] ![0, μ - Q 2, P 2]) 2 = 0 := by
      simp only [crd, D3, gen3_tbr]; simp; linear_combination (P 2) * hroot
    rw [to_src _ _ _ hP'] at this
    exact ⟨_, _, _, _, _, _, _, _, this⟩

end OMA.P_arxiv_2211_09026_c2

-- part q17
namespace OMA.P_arxiv_2211_09026_c2

theorem dim3_complete {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (B : V → V → V) (ω : V → V → ℂ) (h : IsOmegaLie B ω) (hω : ω ≠ 0)
    (h3 : Module.finrank ℂ V = 3) : ∃ t, IsTableModel 3 t ∧ IsIso B ω (tbr t.1) (tom t.2) := by
  let f := Module.finBasisOfFinrankEq ℂ V h3
  let t0 := gen3 (f.equivFun (B (f 0) (f 1))) (f.equivFun (B (f 0) (f 2))) (f.equivFun (B (f 1) (f 2)))
    (ω (f 0) (f 1)) (ω (f 0) (f 2)) (ω (f 1) (f 2))
  have iso0 : IsIso B ω (tbr t0.1) (tom t0.2) := by
    refine iso_of_basis h f _ _ (fun i j => ?_) (fun i j => ?_)
    · fin_cases i <;> fin_cases j <;>
        simp [t0, gen3_tbr, (oLBB h), B_anti h (f 0) (f 1), B_anti h (f 0) (f 2), B_anti h (f 1) (f 2)]
    · fin_cases i <;> fin_cases j <;>
        simp [t0, gen3_tom, (oLww h), ω_anti h (f 0) (f 1), ω_anti h (f 0) (f 2), ω_anti h (f 1) (f 2)]
  have h0 : ¬ (ω (f 0) (f 1) = 0 ∧ ω (f 0) (f 2) = 0 ∧ ω (f 1) (f 2) = 0) := by
    rintro ⟨a0, b0, c0⟩
    apply hω
    have : ωL h = 0 := by
      refine f.ext fun i => f.ext fun j => ?_
      fin_cases i <;> fin_cases j <;>
        simp [ωL, a0, b0, c0, ω_anti h (f 0) (f 1), ω_anti h (f 0) (f 2), ω_anti h (f 1) (f 2),
          (oLww h)]
    funext x y; exact congrArg (fun F => F x y) this
  have hl0 := omegaLie_of_iso h iso0
  obtain ⟨P, Q, S, iso1⟩ := step1 _ _ _ _ _ _ hl0 h0
  have hl1 := omegaLie_of_iso hl0 iso1
  obtain ⟨p0, q0, m, n, t, s0, s1, s2, iso2⟩ := step2 P Q S hl1
  have hl2 := omegaLie_of_iso hl1 iso2
  obtain ⟨t', ht', iso3⟩ := fin3 _ _ _ _ _ _ _ _ hl2
  exact ⟨t', ht', iso_trans iso0 (iso_trans iso1 (iso_trans iso2 iso3))⟩

end OMA.P_arxiv_2211_09026_c2

-- part D4.lean
namespace OMA.P_arxiv_2211_09026_c2

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {B : V → V → V} {ω : V → V → ℂ}

-- The adjoint trace recovers the skew form on brackets in dimension four.
noncomputable def d4Tr (h : IsOmegaLie B ω) : V →ₗ[ℂ] ℂ :=
  (LinearMap.trace ℂ V).comp (BL h)

theorem d4_trace [FiniteDimensional ℂ V] (h : IsOmegaLie B ω) (h4 : Module.finrank ℂ V = 4) (x y : V) :
    d4Tr h (B x y) = 2 * ω x y := by
  have hj := h
  obtain ⟨_, _, _, _, _, _, jac⟩ := hj
  have eq : BL h (B x y) = BL h x * BL h y - BL h y * BL h x +
      ω x y • (1 : Module.End ℂ V) + (ωL h y).smulRight x - (ωL h x).smulRight y := by
    apply LinearMap.ext
    intro z
    change B (B x y) z = B x (B y z) - B y (B x z) +
      ω x y • z + ω y z • x - ω x z • y
    have j := jac x y z
    rw [B_anti h x (B y z), B_anti h x z, Bnl h, B_anti h y (B x z), ω_anti h x z] at j
    linear_combination (norm := module) j
  change LinearMap.trace ℂ V (BL h (B x y)) = _
  rw [eq, map_sub, map_add, map_add, map_sub, LinearMap.trace_mul_comm, map_smul,
    LinearMap.trace_one, h4, LinearMap.trace_smulRight, LinearMap.trace_smulRight]
  change _ + ω y x - ω x y = _
  rw [ω_anti h x y]
  norm_num
  ring

def d4D (B : V → V → V) (ω : V → V → ℂ) (x y z : V) : ℂ :=
  ω (B x y) z + ω (B z x) y + ω (B y z) x

-- Zusmanovich, Lemma 3.3, identity (6). The three cyclic steps cancel the nested brackets.
theorem d4_four (h : IsOmegaLie B ω) (x y z t : V) :
    ω z t • B x y + ω t y • B x z + ω y z • B x t +
      ω x t • B y z + ω z x • B y t + ω x y • B z t =
    d4D B ω t z y • x + d4D B ω z t x • y + d4D B ω y x t • z + d4D B ω x y z • t := by
  have hj := h
  obtain ⟨_, _, _, _, _, _, jac⟩ := hj
  have step (a b c d : V) :
      B (B (B c d) a) b - B (B (B c d) b) a - B (B (B a b) d) c -
        B (B (B c a) b) d - B (B (B b c) a) d =
      ω (B c d) a • b + ω b (B c d) • a + ω (B a b) c • d +
        ω d (B a b) • c + ω c d • B a b - ω c a • B b d - ω b c • B a d := by
    have p := jac a b (B c d)
    have q := jac (B a b) c d
    have r := congrArg (fun u => B u d) (jac a b c)
    rw [B_anti h (B c d) b, Bnl h] at p
    rw [B_anti h (B a b) (B c d), B_anti h (B a b) d, Bnl h] at q
    simp only [Bal h, Bsl h] at r
    linear_combination (norm := abel) p + q - r
  have p := step x y z t
  have q := step y t z x
  have r := step t x z y
  have s := congrArg (fun u => B u z) (jac x y t)
  simp only [Bal h, Bsl h] at s
  rw [ω_anti h (B z x) t, ω_anti h (B y t) x] at q
  rw [ω_anti h (B z y) x, ω_anti h (B t x) y] at r
  rw [ω_anti h (B z t) y, ω_anti h (B x y) t] at p
  simp only [d4D, B_anti h x y, B_anti h x z, B_anti h x t, B_anti h y z,
    B_anti h y t, B_anti h z t, ω_anti h x y, ω_anti h x z, ω_anti h x t,
    ω_anti h y z, ω_anti h y t, ω_anti h z t, Bnl h, Bnr h, ωnl h,
    add_smul, neg_smul, smul_neg, neg_neg] at p q r s ⊢
  linear_combination (norm := abel) p + q + r + s


variable [FiniteDimensional ℂ V]

theorem d4_trace_basis (h : IsOmegaLie B ω) (f : Module.Basis (Fin 4) ℂ V) (v : V) :
    d4Tr h v = f.coord 0 (B v (f 0)) + f.coord 1 (B v (f 1)) +
      f.coord 2 (B v (f 2)) + f.coord 3 (B v (f 3)) := by
  change LinearMap.trace ℂ V (BL h v) = _
  rw [LinearMap.trace_eq_matrix_trace ℂ f]
  simp [Matrix.trace, Fin.sum_univ_four, LinearMap.toMatrix_apply, BL, Module.Basis.coord_apply]

-- Two orthogonal symplectic pairs would give a vector p = [x,y] + [z,t]
-- whose adjoint trace is zero by (6) and four by the trace formula.
theorem d4_no_pair (h : IsOmegaLie B ω) (h4 : Module.finrank ℂ V = 4)
    (x y z t : V) (hxy : ω x y = 1) (hzt : ω z t = 1) (hxz : ω x z = 0)
    (hxt : ω x t = 0) (hyz : ω y z = 0) (hyt : ω y t = 0) : False := by
  have hj := h
  obtain ⟨_, _, _, _, bs, ws, _⟩ := hj
  have hyx := ω_anti h x y
  have hzx := ω_anti h x z
  have htx := ω_anti h x t
  have hzy := ω_anti h y z
  have hty := ω_anti h y t
  have htz := ω_anti h z t
  have hi : LinearIndependent ℂ (![x,y,z,t] : Fin 4 → V) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three] at hc
    have a (v : V) := congrArg (ω v) hc
    have w0 (v : V) : ω v 0 = 0 := (ωL h v).map_zero
    fin_cases i
    · simpa [ωar h, ωsr h, w0, ws, hyx, hxy, hyz, hyt] using a y
    · simpa [ωar h, ωsr h, w0, ws, hxy, hxz, hxt] using a x
    · simpa [ωar h, ωsr h, w0, ws, htx, hty, htz, hxt, hyt, hzt] using a t
    · simpa [ωar h, ωsr h, w0, ws, hzx, hzy, hxz, hyz, hzt] using a z
  let f := basisOfLinearIndependentOfCardEqFinrank hi (by simp [h4])
  have hf : ⇑f = ![x,y,z,t] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have fx : f 0 = x := congrFun hf 0
  have fy : f 1 = y := congrFun hf 1
  have fz : f 2 = z := congrFun hf 2
  have ft : f 3 = t := congrFun hf 3
  have cx : ωL h x = f.coord 1 := by
    apply f.ext
    intro i
    fin_cases i <;> simp only [Module.Basis.coord_apply, Module.Basis.repr_self] <;> simp [ωL, fx, fy, fz, ft, ws, hxy, hxz, hxt]
    all_goals try simp [← ft, ← fz, ← fy, ← fx, B_anti h (f 1) (f 2)]
  have cy : ωL h y = -f.coord 0 := by
    apply f.ext
    intro i
    fin_cases i <;> simp only [Module.Basis.coord_apply, Module.Basis.repr_self] <;> simp [ωL, fx, fy, fz, ft, ws, hyx, hxy, hyz, hyt]
    all_goals try simp [← ft, ← fz, ← fy, ← fx, B_anti h (f 1) (f 2)]
  have cz : ωL h z = f.coord 3 := by
    apply f.ext
    intro i
    fin_cases i <;> simp only [Module.Basis.coord_apply, Module.Basis.repr_self] <;> simp [ωL, fx, fy, fz, ft, ws, hzx, hzy, hxz, hyz, hzt]
    all_goals try simp [← ft, ← fz, ← fy, ← fx, B_anti h (f 1) (f 2)]
  have ct : ωL h t = -f.coord 2 := by
    apply f.ext
    intro i
    fin_cases i <;> simp only [Module.Basis.coord_apply, Module.Basis.repr_self] <;> simp [ωL, fx, fy, fz, ft, ws, htx, hty, htz, hxt, hyt, hzt]
    all_goals try simp [← ft, ← fz, ← fy, ← fx, B_anti h (f 1) (f 2)]
  have p := d4_four h x y z t
  rw [hxy, hzt, hty, hyt, hyz, hxt, hzx, hxz] at p
  simp only [one_smul, neg_zero, zero_smul, add_zero, d4D] at p
  have q (i : Fin 4) := congrArg (f.coord i) p
  have q0 := q 0
  have q1 := q 1
  have q2 := q 2
  have q3 := q 3
  simp [Module.Basis.coord_apply, ← fx, ← fy, ← fz, ← ft] at q0 q1 q2 q3
  simp only [fx, fy, fz, ft] at q0 q1 q2 q3
  have w1 (u : V) : ω u x = -f.coord 1 u := by rw [ω_anti h x u]; rw [show ω x u = f.coord 1 u from DFunLike.congr_fun cx u]
  have w2 (u : V) : ω u y = f.coord 0 u := by rw [ω_anti h y u]; simpa [ωL] using congrArg Neg.neg (DFunLike.congr_fun cy u)
  have w3 (u : V) : ω u z = -f.coord 3 u := by rw [ω_anti h z u]; rw [show ω z u = f.coord 3 u from DFunLike.congr_fun cz u]
  have w4 (u : V) : ω u t = f.coord 2 u := by rw [ω_anti h t u]; simpa [ωL] using congrArg Neg.neg (DFunLike.congr_fun ct u)
  simp only [w1, w2, w3, w4, B_anti h z t, B_anti h x y, B_anti h x z,
    B_anti h x t, B_anti h y z, B_anti h y t, map_neg] at q0 q1 q2 q3
  simp only [Module.Basis.coord_apply] at q0 q1 q2 q3
  have tr (v : V) := d4_trace_basis h f v
  simp only [fx, fy, fz, ft] at tr
  have a : d4Tr h x = 2 * f.coord 1 (B x y + B z t) := by
    rw [tr, bs, map_zero, map_add]
    simp only [Module.Basis.coord_apply]
    linear_combination -q1
  have b : d4Tr h y = -2 * f.coord 0 (B x y + B z t) := by
    rw [tr, bs, map_zero, B_anti h x y, map_neg, map_add]
    simp only [Module.Basis.coord_apply]
    linear_combination q0
  have c : d4Tr h z = 2 * f.coord 3 (B x y + B z t) := by
    rw [tr, bs, map_zero, B_anti h x z, B_anti h y z, map_neg, map_neg, map_add]
    simp only [Module.Basis.coord_apply]
    linear_combination -q3
  have d : d4Tr h t = -2 * f.coord 2 (B x y + B z t) := by
    rw [tr, bs, map_zero, B_anti h x t, B_anti h y t, B_anti h z t, map_neg, map_neg,
      map_neg, map_add]
    simp only [Module.Basis.coord_apply]
    linear_combination q2
  have u := congrArg (d4Tr h) (f.sum_repr (B x y + B z t))
  rw [Fin.sum_univ_four] at u
  simp only [map_add, map_smul, smul_eq_mul, fx, fy, fz, ft, a, b, c, d,
    Module.Basis.coord_apply] at u
  rw [d4_trace h h4, d4_trace h h4, hxy, hzt] at u
  simp only [Finsupp.add_apply] at u
  have bad : (0 : ℂ) = 4 := by linear_combination u
  norm_num at bad

theorem d4_rank (h : IsOmegaLie B ω) (h4 : Module.finrank ℂ V = 4)
    (x y : V) (hxy : ω x y = 1) (z t : V) :
    ω z t = ω x z * ω y t - ω x t * ω y z := by
  have hj := h
  obtain ⟨_, _, _, _, _, ws, _⟩ := hj
  let p := z + ω y z • x + (-ω x z) • y
  let q := t + ω y t • x + (-ω x t) • y
  have hx : ω x p = 0 := by simp [p, ωar h, ωsr h, ωnr h, ws, hxy]
  have hy : ω y p = 0 := by simp [p, ωar h, ωsr h, ωnr h, ws, ω_anti h x y, hxy]
  have hx' : ω x q = 0 := by simp [q, ωar h, ωsr h, ωnr h, ws, hxy]
  have hy' : ω y q = 0 := by simp [q, ωar h, ωsr h, ωnr h, ws, ω_anti h x y, hxy]
  have he : ω p q = 0 := by
    by_contra hn
    refine d4_no_pair h h4 x y p ((ω p q)⁻¹ • q) hxy ?_ hx ?_ hy ?_
    · rw [ωsr h, inv_mul_cancel₀ hn]
    · rw [ωsr h, hx', mul_zero]
    · rw [ωsr h, hy', mul_zero]
  simp only [p, q, ωal h, ωar h, ωsl h, ωsr h, ws, ω_anti h x y, ω_anti h x z,
    ω_anti h y z, hxy] at he
  linear_combination he

def D4Plane (B : V → V → V) (ω : V → V → ℂ) : Prop :=
  ∃ l : V →ₗ[ℂ] ℂ, l ≠ 0 ∧ (∀ x y, l x = 0 → l y = 0 → l (B x y) = 0) ∧
    ∃ x y, l x = 0 ∧ l y = 0 ∧ ω x y ≠ 0

theorem d4_eigen_plane (h : IsOmegaLie B ω) (h4 : Module.finrank ℂ V = 4)
    (x : V) (hx : x ≠ 0) (l : V →ₗ[ℂ] ℂ) (hl : l ≠ 0) (k : ℂ)
    (h0 : l x = 0) (he : ∀ v, l (B x v) = k * l v) (hk : 2 * k ≠ d4Tr h x) :
    ∀ y z, l y = 0 → l z = 0 → l (B y z) = 0 := by
  intro y z hy hz
  by_contra hc
  obtain ⟨t, ht⟩ := LinearMap.surjective hl 1
  have hj := h
  obtain ⟨_, _, _, _, bs, _, jac⟩ := hj
  have hi : LinearIndependent ℂ (![x,y,z,t] : Fin 4 → V) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc' i
    simp [Fin.sum_univ_four] at hc'
    have p := congrArg l hc'
    simp [h0, hy, hz, ht] at p
    rw [p, zero_smul, add_zero] at hc'
    have q := congrArg (fun u => l (B u z)) hc'
    have r := congrArg (fun u => l (B y u)) hc'
    have z0 : B 0 z = 0 := by rw [← zero_smul ℂ x, Bsl h, zero_smul, zero_smul]
    have y0 : B y 0 = 0 := (BL h y).map_zero
    simp [Bal h, Bsl h, he, hz, bs, z0, hc] at q
    simp [Bar h, Bsr h, B_anti h x y, he, hy, bs, y0, hc] at r
    rw [q, r, zero_smul, zero_smul, add_zero, add_zero] at hc'
    have a := (smul_eq_zero.mp hc').resolve_right hx
    fin_cases i <;> simp [a, q, r, p]
  let f := basisOfLinearIndependentOfCardEqFinrank hi (by simp [h4])
  have hf : ⇑f = ![x,y,z,t] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have fx : f 0 = x := congrFun hf 0
  have fy : f 1 = y := congrFun hf 1
  have fz : f 2 = z := congrFun hf 2
  have ft : f 3 = t := congrFun hf 3
  have c3 : l = f.coord 3 := by
    apply f.ext
    intro i
    fin_cases i <;> simp only [Module.Basis.coord_apply, Module.Basis.repr_self] <;> simp [ fx, fy, fz, ft, h0, hy, hz, ht]
    all_goals try simp [← ft, ← fz, ← fy, ← fx, B_anti h (f 1) (f 2)]
  have c1 : (l.comp (BL h z)) = (-l (B y z)) • f.coord 1 + l (B z t) • f.coord 3 := by
    apply f.ext
    intro i
    fin_cases i <;> simp only [Module.Basis.coord_apply, Module.Basis.repr_self] <;> simp [ BL, fx, fy, fz, ft, B_anti h x z,
      B_anti h y z, he, hz, bs]
    all_goals try simp [← ft, ← fz, ← fy, ← fx, B_anti h (f 1) (f 2)]
  have c2 : (l.comp (BL h y)) = l (B y z) • f.coord 2 + l (B y t) • f.coord 3 := by
    apply f.ext
    intro i
    fin_cases i <;> simp only [Module.Basis.coord_apply, Module.Basis.repr_self] <;> simp [ BL, fx, fy, fz, ft, B_anti h x y, he, hy, bs]
    all_goals try simp [← ft, ← fz, ← fy, ← fx, B_anti h (f 1) (f 2)]
  have q := DFunLike.congr_fun c1 (B x y)
  have r := DFunLike.congr_fun c2 (B x z)
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    show ∀ a b, BL h a b = B a b from fun _ _ => rfl, ← c3, he, hy, hz, mul_zero, add_zero] at q r
  have p := congrArg l (jac x y z)
  rw [B_anti h z (B x y), B_anti h x (B y z), B_anti h x z, Bnl h,
    B_anti h y (B x z)] at p
  simp only [map_add, map_neg, map_smul, smul_eq_mul, q, r, he, hy, hz, h0, mul_zero, add_zero] at p
  apply hk
  rw [d4_trace_basis h f, fx, fy, fz, ft, bs, map_zero, zero_add, ← c3, he, ht, mul_one]
  apply mul_right_cancel₀ hc
  linear_combination -p

-- Without a nontrivial hyperplane, every nonresonant left eigenform on the
-- annihilator of x is proportional to ω(x, ·). The three roots sum to the trace.
theorem d4_spectrum (h : IsOmegaLie B ω) (h4 : Module.finrank ℂ V = 4)
    (hn : ¬ D4Plane B ω) (x y : V) (hxy : ω x y ≠ 0) (hx : d4Tr h x ≠ 0) :
    (∀ z, ω x (B x z) * ω x y = ω x (B x y) * ω x z) ∧
      (ω x (B x y) = 0 ∨ 4 * ω x (B x y) = d4Tr h x * ω x y ∨
        3 * ω x (B x y) = d4Tr h x * ω x y) := by
  have hj := h
  obtain ⟨_, _, _, _, bs, ws, _⟩ := hj
  have hx0 : x ≠ 0 := by intro he; rw [he, map_zero] at hx; exact hx rfl
  let ev := Module.Dual.eval ℂ V x
  have hv : ev ≠ 0 := by
    intro he
    apply hxy
    have a := DFunLike.congr_fun he (ωL h y)
    change ω y x = 0 at a
    rw [ω_anti h x y] at a
    exact neg_eq_zero.mp a
  let P := LinearMap.ker ev
  have hP : Module.finrank ℂ P = 3 := by
    have r := Module.Dual.finrank_ker_add_one_of_ne_zero hv
    rw [Subspace.dual_finrank_eq, h4] at r
    exact Nat.add_right_cancel r
  let A := Module.Dual.transpose (BL h x)
  have hA : ∀ l, A l ∈ P := by
    intro l
    change l (B x x) = 0
    rw [bs, map_zero]
  let F : Module.End ℂ P := A.restrict (fun l _ => hA l)
  have tr : LinearMap.trace ℂ P F = d4Tr h x := by
    unfold F
    rw [LinearMap.trace_restrict_eq_of_forall_mem P A hA]
    exact LinearMap.trace_transpose' (BL h x)
  have hs := IsAlgClosed.splits F.charpoly
  have hc : F.charpoly.roots.card = 3 := by rw [← hs.natDegree_eq_card_roots, LinearMap.charpoly_natDegree, hP]
  have ht : LinearMap.trace ℂ P F = F.charpoly.roots.sum := Module.End.trace_eq_sum_roots_charpoly_of_splits hs
  rw [tr] at ht
  have step (k : ℂ) (hk : k ∈ F.charpoly.roots) (hk' : 2 * k ≠ d4Tr h x) :
      ∀ z, ω x (B x z) = k * ω x z := by
    have he : F.HasEigenvalue k := (F.hasEigenvalue_iff_isRoot_charpoly k).mpr
      ((Polynomial.mem_roots F.charpoly_monic.ne_zero).mp hk)
    obtain ⟨l, hl, hl'⟩ := he.exists_hasEigenvector
    have eq : ∀ v, l.val (B x v) = k * l.val v := by
      have e := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hl)
      exact fun v => DFunLike.congr_fun e v
    have hne : l.val ≠ 0 := fun e => hl' (Subtype.ext e)
    have h0 : l.val x = 0 := l.property
    have cl := d4_eigen_plane h h4 x hx0 l.val hne k h0 eq hk'
    have isot (z : V) (hz : l.val z = 0) : ω x z = 0 := by
      by_contra he'
      exact hn ⟨l.val, hne, cl, x, z, h0, hz, he'⟩
    obtain ⟨v, hv'⟩ := LinearMap.surjective hne 1
    have prop (z : V) : ω x z = l.val z * ω x v := by
      have r := isot (z - l.val z • v) (by simp [hv'])
      rw [sub_eq_add_neg, ωar h, ωnr h, ωsr h] at r
      linear_combination r
    intro z
    rw [prop, prop z, eq]
    ring
  obtain ⟨a,b,c,roots⟩ := Multiset.card_eq_three.mp hc
  rw [roots] at ht
  rw [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_pair] at ht
  have ea : 2 * a = d4Tr h x ∨ ∀ z, ω x (B x z) = a * ω x z :=
    or_iff_not_imp_left.mpr (step a (by simp [roots]))
  have eb : 2 * b = d4Tr h x ∨ ∀ z, ω x (B x z) = b * ω x z :=
    or_iff_not_imp_left.mpr (step b (by simp [roots]))
  have ec : 2 * c = d4Tr h x ∨ ∀ z, ω x (B x z) = c * ω x z :=
    or_iff_not_imp_left.mpr (step c (by simp [roots]))
  constructor
  · rcases ea with ha | ha
    · rcases eb with hb | hb
      · rcases ec with hc' | hc'
        · exfalso
          apply hx
          linear_combination -2 * ht - ha - hb - hc'
        · intro z
          rw [hc', hc' y]
          ring
      · intro z
        rw [hb, hb y]
        ring
    · intro z
      rw [ha, ha y]
      ring
  · rcases ea with ha | ha <;> rcases eb with hb | hb <;> rcases ec with hc' | hc'
    · exfalso
      apply hx
      linear_combination -2 * ht - ha - hb - hc'
    · left
      rw [hc' y]
      linear_combination -ω x y * ht - (ω x y / 2) * ha - (ω x y / 2) * hb
    · left
      rw [hb y]
      linear_combination -ω x y * ht - (ω x y / 2) * ha - (ω x y / 2) * hc'
    · right
      left
      linear_combination -2 * ω x y * ht - ω x y * ha + 2 * hb y + 2 * hc' y
    · left
      rw [ha y]
      linear_combination -ω x y * ht - (ω x y / 2) * hb - (ω x y / 2) * hc'
    · right
      left
      linear_combination -2 * ω x y * ht - ω x y * hb + 2 * ha y + 2 * hc' y
    · right
      left
      linear_combination -2 * ω x y * ht - ω x y * hc' + 2 * ha y + 2 * hb y
    · right
      right
      linear_combination -ω x y * ht + ha y + hb y + hc' y

def D4Rad (ω : V → V → ℂ) (r : V) : Prop := ∀ v, ω r v = 0

theorem d4_rad_scalar (h : IsOmegaLie B ω) (h4 : Module.finrank ℂ V = 4)
    (ht : d4Tr h ≠ 0) (hn : ¬ D4Plane B ω) (r : V) (hr : D4Rad ω r) (x y : V) :
    ω (B r x) y = (d4Tr h r / 4) * ω x y := by
  have hj := h
  obtain ⟨_, _, _, _, _, _, jac⟩ := hj
  have eq (v : V) (hv : d4Tr h v ≠ 0) : ω v (B v r) = 0 := by
    by_cases he : ∃ w, ω v w ≠ 0
    · obtain ⟨w, hw⟩ := he
      have q := (d4_spectrum h h4 hn v w hw hv).1 r
      rw [ω_anti h r v, hr v, neg_zero, mul_zero] at q
      exact (mul_eq_zero.mp q).resolve_right hw
    · exact not_not.mp (fun hx => he ⟨_, hx⟩)
  have all (v : V) : ω v (B v r) = 0 := by
    by_cases hv : d4Tr h v = 0
    · obtain ⟨u, hu⟩ := LinearMap.surjective ht 1
      have p := eq (v + u) (by simp [hv, hu])
      have q := eq (v + -u) (by simp [hv, hu])
      have s := eq u (by simp [hu])
      simp only [Bal h, Bnl h, ωal h, ωar h, ωnl h, ωnr h, neg_neg] at p q
      linear_combination (p + q) / 2 - s
    · exact eq v hv
  have p := all (x + y)
  simp only [Bal h, ωal h, ωar h, all, zero_add, add_zero] at p
  unfold D4Rad at hr
  have q := congrArg (d4Tr h) (jac r x y)
  simp only [map_add, map_smul, smul_eq_mul, d4_trace h h4, hr, ω_anti h r y,
    ω_anti h r (B x y), B_anti h r y, ωnl h, zero_mul, neg_zero, add_zero, zero_add] at q
  rw [B_anti h r x, B_anti h r y, ωnr h, ωnr h, ω_anti h (B r y) x, ω_anti h (B r x) y] at p
  linear_combination q / 4 + p / 2

theorem d4_rad_pair (h : IsOmegaLie B ω) (h4 : Module.finrank ℂ V = 4)
    (ht : d4Tr h ≠ 0) (hn : ¬ D4Plane B ω) (a b : V) (hab : ω a b = 1)
    (u v : V) (hu : D4Rad ω u) (hv : D4Rad ω v) :
    B u v = (d4Tr h u / 2) • v - (d4Tr h v / 2) • u := by
  have p := d4_four h a b u v
  have a1 := d4_rad_scalar h h4 ht hn u hu a b
  have a2 := d4_rad_scalar h h4 ht hn u hu b a
  have b1 := d4_rad_scalar h h4 ht hn v hv a b
  have b2 := d4_rad_scalar h h4 ht hn v hv b a
  simp only [hab, ω_anti h a b, mul_one, mul_neg] at a1 a2 b1 b2
  unfold D4Rad at hu hv
  simp only [hab, hu, hv, ω_anti h u a, ω_anti h v a, ω_anti h u b, ω_anti h v b,
    neg_zero, one_smul, zero_smul, add_zero, zero_add, d4D, ω_anti h u (B a b),
    ω_anti h v (B a b), ω_anti h a (B u v), ω_anti h b (B u v),
    d4_rad_scalar h h4 ht hn u hu v a, d4_rad_scalar h h4 ht hn u hu v b,
    B_anti h u a, B_anti h u b, B_anti h v a, B_anti h v b,
    ωnl h, a1, a2, b1, b2, neg_neg, zero_mul] at p
  simp only [ω_anti h u (B v b), ω_anti h v (B u b), ω_anti h v (B u a),
    ω_anti h u (B v a), ω_anti h v (B b a), B_anti h u v, ωnl h,
    d4_rad_scalar h h4 ht hn u hu v b, d4_rad_scalar h h4 ht hn u hu v a,
    hu, hv, neg_zero, zero_mul, zero_add, add_zero, zero_smul] at p
  rw [ω_anti h (B u v) a, d4_rad_scalar h h4 ht hn u hu v a, hv, mul_zero, neg_zero] at p
  linear_combination (norm := module) p

theorem d4_rad_center (h : IsOmegaLie B ω) (h4 : Module.finrank ℂ V = 4)
    (ht : d4Tr h ≠ 0) (hn : ¬ D4Plane B ω) (a b : V) (hab : ω a b = 1)
    (u : V) (hu : D4Rad ω u) (tu : d4Tr h u = 2)
    (d : V) (hd : D4Rad ω d) (td : d4Tr h d = 0)
    (x : V) (e : V) (he : D4Rad ω e) (te : d4Tr h e = 0)
    (hx : B u x = (1/2 : ℂ) • x + e) : B d x = 0 := by
  have hj := h
  obtain ⟨_, _, _, _, _, _, jac⟩ := hj
  have hdx : D4Rad ω (B d x) := by
    intro y
    rw [d4_rad_scalar h h4 ht hn d hd, td, zero_div, zero_mul]
  have tdx : d4Tr h (B d x) = 0 := by rw [d4_trace h h4, hd, mul_zero]
  have p := jac u d x
  rw [d4_rad_pair h h4 ht hn a b hab u d hu hd, tu, td, B_anti h u (B d x),
    d4_rad_pair h h4 ht hn a b hab u (B d x) hu hdx, tu, tdx, B_anti h u x,
    hx, Bnl h, Bal h, Bsl h, d4_rad_pair h h4 ht hn a b hab e d he hd, te, td,
    B_anti h d x, hu, hd, ω_anti h u x, hu] at p
  norm_num at p
  exact p

theorem d4_rad_shift (h : IsOmegaLie B ω) (h4 : Module.finrank ℂ V = 4)
    (ht : d4Tr h ≠ 0) (hn : ¬ D4Plane B ω) (x y r : V) (hxy : ω x y = 1)
    (tx : d4Tr h x = 0) (hr : D4Rad ω r) (tr : d4Tr h r = 1) :
    ω x (B x y) = 0 := by
  have hp : ω (x + r) y = 1 := by rw [ωal h, hr, hxy, add_zero]
  have hm : ω (x + -r) y = 1 := by rw [ωal h, ωnl h, hr, hxy, neg_zero, add_zero]
  have p := (d4_spectrum h h4 hn (x + r) y (by rw [hp]; norm_num) (by simp [tx,tr])).2
  have q := (d4_spectrum h h4 hn (x + -r) y (by rw [hm]; norm_num) (by simp [tx,tr])).2
  have k := d4_rad_scalar h h4 ht hn r hr y x
  rw [ω_anti h x y, hxy, tr] at k
  unfold D4Rad at hr
  simp only [hp, hm, map_add, map_neg, tx, tr, zero_add, mul_one, Bal h, Bnl h,
    ωal h, ωar h, ωnl h, ωnr h, hr, ω_anti h (B r y) x, k, neg_zero, add_zero] at p q
  rcases p with p | p | p <;> rcases q with q | q | q
  · linear_combination (p + q) / 2
  · exact False.elim (one_ne_zero (show (1 : ℂ) = 0 by linear_combination 4 * p - q))
  · exact False.elim (one_ne_zero (show (1 : ℂ) = 0 by linear_combination 6 * p - 2 * q))
  · exact False.elim (one_ne_zero (show (1 : ℂ) = 0 by linear_combination p - 4 * q))
  · linear_combination (p + q) / 8
  · exact False.elim (one_ne_zero (show (1 : ℂ) = 0 by linear_combination 4 * q - 3 * p))
  · exact False.elim (one_ne_zero (show (1 : ℂ) = 0 by linear_combination 2 * p - 6 * q))
  · exact False.elim (one_ne_zero (show (1 : ℂ) = 0 by linear_combination 3 * q - 4 * p))
  · linear_combination (p + q) / 6

theorem d4_plane_from (h : IsOmegaLie B ω) (h4 : Module.finrank ℂ V = 4)
    (a b u : V) (hab : ω a b = 1) (hu : D4Rad ω u) (tu : d4Tr h u = 2)
    (p : B a b = u) (q : B u a = (1/2 : ℂ) • a) (r : B u b = (1/2 : ℂ) • b) :
    D4Plane B ω := by
  have hj := h
  obtain ⟨_, _, _, _, bs, ws, _⟩ := hj
  unfold D4Rad at hu
  let f : Fin 3 → V := ![a,b,u]
  let S := Submodule.span ℂ (Set.range f)
  have hi : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    simp [Fin.sum_univ_three, f] at hc
    have cx := congrArg (fun v => ω v b) hc
    have cy := congrArg (fun v => ω v a) hc
    have z (v : V) : ω 0 v = 0 := by rw [← zero_smul ℂ a, ωsl h, zero_mul]
    simp [ωal h, ωsl h, z, hab, ws, hu] at cx
    simp [ωal h, ωsl h, z, ω_anti h a b, hab, ws, hu] at cy
    have cz := congrArg (d4Tr h) hc
    simp [cx, cy, tu] at cz
    fin_cases i <;> simp [cx, cy, cz]
  have hs : Module.finrank ℂ S = 3 := by unfold S; rw [finrank_span_eq_card hi]; simp
  obtain ⟨l, hl, hp⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
    (Submodule.lt_top_of_finrank_lt_finrank (s := S) (by omega)) inferInstance
  have le : S ≤ LinearMap.ker l := by
    intro x hx
    have m := Submodule.mem_map_of_mem (f := l) hx
    rw [hp, Submodule.mem_bot] at m
    exact m
  have eq : S = LinearMap.ker l := by
    apply Submodule.eq_of_le_of_finrank_eq le
    have n := Module.Dual.finrank_ker_add_one_of_ne_zero hl
    omega
  have fa : a ∈ S := Submodule.subset_span ⟨0,rfl⟩
  have fb : b ∈ S := Submodule.subset_span ⟨1,rfl⟩
  have fu : u ∈ S := Submodule.subset_span ⟨2,rfl⟩
  refine ⟨l, hl, ?_, a, b, le fa, le fb, by rw [hab]; norm_num⟩
  intro x y hx hy
  have ax : x ∈ S := eq.symm ▸ (show x ∈ LinearMap.ker l from hx)
  have ay : y ∈ S := eq.symm ▸ (show y ∈ LinearMap.ker l from hy)
  apply le
  refine Submodule.span_induction₂ (p := fun v w _ _ => B v w ∈ S) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ax ay
  · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    fin_cases i <;> fin_cases j <;>
      simp [f, B_anti h a b, B_anti h u a, B_anti h u b, p, q, r, bs, fa, fb, fu,
        Submodule.smul_mem, Submodule.neg_mem]
  · intro w _
    rw [← zero_smul ℂ a, Bsl h, zero_smul]
    exact S.zero_mem
  · intro v _
    rw [← zero_smul ℂ a, Bsr h, zero_smul]
    exact S.zero_mem
  · intros
    rw [Bal h]
    exact S.add_mem ‹_› ‹_›
  · intros
    rw [Bar h]
    exact S.add_mem ‹_› ‹_›
  · intros
    rw [Bsl h]
    exact S.smul_mem _ ‹_›
  · intros
    rw [Bsr h]
    exact S.smul_mem _ ‹_›

-- The two cases distinguish whether the trace kills the radical.
-- In the second case of the proof, varying x by the vector representing the
-- trace produces incompatible eigenvalues. In the first, the radical supplies
-- the third vector of the required subalgebra.
theorem d4_plane (h : IsOmegaLie B ω) (hω : ω ≠ 0) (h4 : Module.finrank ℂ V = 4) :
    D4Plane B ω := by
  by_contra hn
  have hj := h
  obtain ⟨_, _, _, _, bs, ws, _⟩ := hj
  obtain ⟨a₀,b₀,hab₀⟩ : ∃ x y, ω x y ≠ 0 := by
    by_contra he
    apply hω
    funext x y
    exact not_not.mp (fun hx => he ⟨x,y,hx⟩)
  let a := (ω a₀ b₀)⁻¹ • a₀
  let b := b₀
  have hab : ω a b = 1 := by rw [ωsl h, inv_mul_cancel₀ hab₀]
  have ht : d4Tr h ≠ 0 := by
    intro ht'
    have p := d4_trace h h4 a b
    rw [ht', LinearMap.zero_apply, hab] at p
    norm_num at p
  by_cases hr : ∃ r, D4Rad ω r ∧ d4Tr h r ≠ 0
  · obtain ⟨r, hr, tr⟩ := hr
    let s := (d4Tr h r)⁻¹ • r
    have hs : D4Rad ω s := by intro v; rw [ωsl h, hr, mul_zero]
    have ts : d4Tr h s = 1 := by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ tr]
    let x := a + (-d4Tr h a) • s
    let y := b + (-d4Tr h b) • s
    have tx : d4Tr h x = 0 := by simp [x,ts]
    have ty : d4Tr h y = 0 := by simp [y,ts]
    unfold D4Rad at hs
    have hxy : ω x y = 1 := by
      simp [x, y, ωal h, ωar h, ωsl h, ωsr h, ωnl h, ωnr h, hs, ω_anti h s a, hab]
    let u := B x y
    have tu : d4Tr h u = 2 := by rw [d4_trace h h4, hxy, mul_one]
    have hu : D4Rad ω u := by
      have p := d4_rad_shift h h4 ht hn x y s hxy tx hs ts
      have q := d4_rad_shift h h4 ht hn y (-x) s (by rw [ωnr h, ω_anti h x y, hxy, neg_neg]) ty hs ts
      rw [Bnr h, B_anti h x y, neg_neg] at q
      intro v
      rw [d4_rank h h4 x y hxy, show ω x u = 0 from p, show ω y u = 0 from q,
        zero_mul, mul_zero, sub_zero]
    let d := B u x + (-1/2 : ℂ) • x
    let e := B u y + (-1/2 : ℂ) • y
    have hd : D4Rad ω d := by
      intro v
      rw [ωal h, ωsl h, d4_rad_scalar h h4 ht hn u hu, tu]
      ring
    have he : D4Rad ω e := by
      intro v
      rw [ωal h, ωsl h, d4_rad_scalar h h4 ht hn u hu, tu]
      ring
    unfold D4Rad at hu hd he
    have td : d4Tr h d = 0 := by simp [d, d4_trace h h4, hu, tx]
    have te : d4Tr h e = 0 := by simp [e, d4_trace h h4, hu, ty]
    have bx : B u x = (1/2 : ℂ) • x + d := by unfold d; module
    have by' : B u y = (1/2 : ℂ) • y + e := by unfold e; module
    have dx := d4_rad_center h h4 ht hn x y hxy u hu tu d hd td x d hd td bx
    have dy := d4_rad_center h h4 ht hn x y hxy u hu tu d hd td y e he te by'
    have ex := d4_rad_center h h4 ht hn x y hxy u hu tu e he te x d hd td bx
    have de := d4_rad_pair h h4 ht hn x y hxy d e hd he
    have ud := d4_rad_pair h h4 ht hn x y hxy u d hu hd
    have ue := d4_rad_pair h h4 ht hn x y hxy u e hu he
    norm_num [tu,td,te] at de ud ue
    apply hn
    refine d4_plane_from h h4 (x + (-2 : ℂ) • d) (y + (-2 : ℂ) • e) u ?_ hu tu ?_ ?_ ?_
    · simp [ωal h, ωar h, ωsl h, ωsr h, ωnl h, ωnr h, hd, he, ω_anti h e x, hxy]
    · simp only [Bal h, Bar h, Bsl h, Bsr h, dy, de, B_anti h e x, ex, smul_zero, add_zero, neg_zero, u]
    · rw [Bar h, Bsr h, bx, ud]
      module
    · rw [Bar h, Bsr h, by', ue]
      module
  · have rep (v : V) : d4Tr h v = d4Tr h a * ω v b - d4Tr h b * ω v a := by
      let w := v + ω b v • a + (-ω a v) • b
      have hw : D4Rad ω w := by
        intro z
        rw [d4_rank h h4 a b hab]
        simp [w, ωar h, ωsr h, ωnr h, ws, hab, ω_anti h a b]
      have tw : d4Tr h w = 0 := not_not.mp fun hp => hr ⟨w, hw, hp⟩
      simp only [w, map_add, map_smul, smul_eq_mul, ω_anti h v b, ω_anti h v a] at tw
      linear_combination tw
    let t := d4Tr h b • a + (-d4Tr h a) • b
    have tt (v : V) : ω t v = d4Tr h v := by
      unfold t
      rw [rep v]
      simp only [ωal h, ωsl h, ωnl h, ω_anti h b v, ω_anti h a v]
      ring
    obtain ⟨x,tx⟩ := LinearMap.surjective ht 1
    have xt : ω x t = -1 := by rw [ω_anti h t x, tt, tx]
    have tt' : d4Tr h t = 0 := by rw [← tt, ws]
    have p := (d4_spectrum h h4 hn x t (by rw [xt]; norm_num) (by rw [tx]; norm_num)).2
    have q := (d4_spectrum h h4 hn (x+t) t
      (by rw [ωal h, ws, xt]; norm_num) (by rw [map_add, tx, tt']; norm_num)).2
    simp only [map_add, tx, tt', add_zero, ωal h, ws, xt, Bal h, bs, tt, d4_trace h h4] at p q
    rcases p with p | p | p <;> rcases q with q | q | q <;>
      exfalso <;> have bad : (1 : ℂ) = 0 := by
        first | linear_combination (p - q) / 2 | linear_combination (4 * p - q) / 7 |
          linear_combination (3 * p - q) / 5 | linear_combination (p - 4 * q) / 9 |
          linear_combination (p - q) / 8 | linear_combination (3 * p - 4 * q) / 23 |
          linear_combination (p - 3 * q) / 7 | linear_combination (4 * p - 3 * q) / 25 |
          linear_combination (p - q) / 6
    all_goals exact one_ne_zero bad


abbrev D4Table (n : ℕ) :=
  List (Fin n × Fin n × (Fin n → ℂ)) × List (Fin n × Fin n × ℂ)

def D4Fits (B : V → V → V) (ω : V → V → ℂ) (f : Module.Basis (Fin 4) ℂ V)
    (t : D4Table 3) : Prop :=
  ∀ i j : Fin 3, B (f i.castSucc) (f j.castSucc) =
    ∑ k : Fin 3, tbr t.1 (Pi.single i 1) (Pi.single j 1) k • f k.castSucc ∧
    ω (f i.castSucc) (f j.castSucc) = tom t.2 (Pi.single i 1) (Pi.single j 1)

def D4Goal (B : V → V → V) (ω : V → V → ℂ) : Prop :=
  ∃ t, IsTableModel 4 t ∧ IsIso B ω (tbr t.1) (tom t.2)

theorem d4_extend (h : IsOmegaLie B ω) (hω : ω ≠ 0) (h4 : Module.finrank ℂ V = 4)
    : ∃ f : Module.Basis (Fin 4) ℂ V, ∃ t, IsTableModel 3 t ∧ D4Fits B ω f t := by
  obtain ⟨l,hl,cl,x,y,hx,hy,hn⟩ := d4_plane h hω h4
  let S := LinearMap.ker l
  have hs : Module.finrank ℂ S = 3 := by
    have r := Module.Dual.finrank_ker_add_one_of_ne_zero hl
    rw [h4] at r
    exact Nat.add_right_cancel r
  let b : S → S → S := fun x y => ⟨B x.val y.val, cl _ _ x.property y.property⟩
  let w : S → S → ℂ := fun x y => ω x.val y.val
  have hj := h
  obtain ⟨_, _, _, _, bs, ws, jac⟩ := hj
  have alg : IsOmegaLie b w := by
    refine ⟨fun x => ⟨fun a c => Subtype.ext (Bar h _ _ _), fun s a => Subtype.ext (Bsr h _ _ _)⟩,
      fun y => ⟨fun a c => Subtype.ext (Bal h _ _ _), fun s a => Subtype.ext (Bsl h _ _ _)⟩,
      fun x => ⟨fun a c => ωar h _ _ _, fun s a => ωsr h _ _ _⟩,
      fun y => ⟨fun a c => ωal h _ _ _, fun s a => ωsl h _ _ _⟩,
      fun x => Subtype.ext (bs _), fun x => ws _, fun x y z => Subtype.ext (jac _ _ _)⟩
  have hw : w ≠ 0 := fun e => hn (congrFun (congrFun e ⟨x,hx⟩) ⟨y,hy⟩)
  obtain ⟨t,ht,E,he⟩ := dim3_complete b w alg hw hs
  let g := (Pi.basisFun ℂ (Fin 3)).map E.symm
  obtain ⟨v,hv⟩ := LinearMap.surjective hl 1
  let a : Fin 4 → V := Fin.snoc (fun i => (g i).val) v
  have hi : LinearIndependent ℂ a := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    rw [Fin.sum_univ_castSucc] at hc
    simp only [a, Fin.snoc_castSucc, Fin.snoc_last] at hc
    have hlast := congrArg l hc
    have h0 (j : Fin 3) : l (g j).val = 0 := (g j).property
    simp [map_sum, h0, hv] at hlast
    change c (Fin.last 3) = 0 at hlast
    rw [hlast, zero_smul, add_zero] at hc
    have p : ∑ j : Fin 3, c j.castSucc • g j = 0 := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_zero] using hc
    have all := Fintype.linearIndependent_iff.mp g.linearIndependent _ p
    exact Fin.lastCases hlast (fun j => all j) i
  let f := basisOfLinearIndependentOfCardEqFinrank hi (by simp [h4])
  have hf : ⇑f = a := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have ff (i : Fin 3) : f i.castSucc = (g i).val := by rw [hf]; simp [a]
  have gg (i : Fin 3) : E (g i) = Pi.single i 1 := by simp [g]
  refine ⟨f,t,ht,fun i j => ?_⟩
  simp only [ff]
  obtain ⟨p,q⟩ := he (g i) (g j)
  rw [gg, gg] at p q
  refine ⟨?_,q.symm⟩
  rw [← p]
  have eq : ∑ k : Fin 3, (E (b (g i) (g j))) k • g k = b (g i) (g j) := by
    apply E.injective
    simp only [map_sum, map_smul, gg]
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  exact (congrArg Subtype.val eq).symm.trans (by simp [Submodule.coe_sum])

def D4Vec (x y z e : V) (a b c d : ℂ) : V := a • x + b • y + c • z + d • e

theorem d4_vector (f : Module.Basis (Fin 4) ℂ V) (v : V) :
    ∃ a b c d, v = D4Vec (f 0) (f 1) (f 2) (f 3) a b c d := by
  refine ⟨f.repr v 0, f.repr v 1, f.repr v 2, f.repr v 3, ?_⟩
  unfold D4Vec
  rw [← Fin.sum_univ_four (fun i => f.repr v i • f i)]
  exact (f.sum_repr v).symm

theorem d4_vanish (f : Module.Basis (Fin 4) ℂ V) (a b c d : ℂ)
    (he : D4Vec (f 0) (f 1) (f 2) (f 3) a b c d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have p (i : Fin 4) := congrArg (f.coord i) he
  exact ⟨by simpa [D4Vec, Module.Basis.coord_apply] using p 0,
    by simpa [D4Vec, Module.Basis.coord_apply] using p 1,
    by simpa [D4Vec, Module.Basis.coord_apply] using p 2,
    by simpa [D4Vec, Module.Basis.coord_apply] using p 3⟩

-- Three Jacobi identities with the fourth basis vector give twelve coefficients.
-- The remaining theorems solve these systems and change the basis to the tables.
theorem d4_eqs (h : IsOmegaLie B ω) (f : Module.Basis (Fin 4) ℂ V)
    (x y z e : V) (fx : f 0 = x) (fy : f 1 = y) (fz : f 2 = z) (fe : f 3 = e)
    (A B₁ C D E F G H I a b c d u v w i j k l m p q r P Q R : ℂ)
    (xy : B x y = A • x + B₁ • y + C • z)
    (xz : B x z = D • x + E • y + F • z)
    (yz : B y z = G • x + H • y + I • z)
    (wx : ω x y = P) (wy : ω x z = Q) (wz : ω y z = R)
    (ex : B e x = D4Vec x y z e a b c d)
    (ey : B e y = D4Vec x y z e u v w i)
    (ez : B e z = D4Vec x y z e j k l m)
    (ox : ω e x = p) (oy : ω e y = q) (oz : ω e z = r) :
    -A * a - B₁ * u - C * j + d * u - i * a + v * A + w * D + a * A - c * G + q = 0 ∧
    -A * b - B₁ * v - C * k + d * v - i * b + v * B₁ + w * E + a * B₁ - c * H - p = 0 ∧
    -A * c - B₁ * w - C * l + d * w - i * c + v * C + w * F + a * C - c * I = 0 ∧
    -A * d - B₁ * i - C * m + d * i - i * d - P = 0 ∧
    -D * a - E * u - F * j + d * j - m * a + k * A + l * D + a * D + b * G + r = 0 ∧
    -D * b - E * v - F * k + d * k - m * b + k * B₁ + l * E + a * E + b * H = 0 ∧
    -D * c - E * w - F * l + d * l - m * c + k * C + l * F + a * F + b * I - p = 0 ∧
    -D * d - E * i - F * m + d * m - m * d - Q = 0 ∧
    -G * a - H * u - I * j + i * j - m * u - j * A + l * G + u * D + v * G = 0 ∧
    -G * b - H * v - I * k + i * k - m * v - j * B₁ + l * H + u * E + v * H + r = 0 ∧
    -G * c - H * w - I * l + i * l - m * w - j * C + l * I + u * F + v * I - q = 0 ∧
    -G * d - H * i - I * m + i * m - m * i - R = 0 := by
  have hj := h
  obtain ⟨_, _, _, _, bs, _, jac⟩ := hj
  have hxy := jac x y e
  have hxz := jac x z e
  have hyz := jac y z e
  simp only [B_anti h e x, B_anti h e y, B_anti h e z, B_anti h x y, B_anti h x z,
    B_anti h y z, ω_anti h e x, ω_anti h e y, ω_anti h e z, Bnl h, Bnr h, Bal h,
    Bsl h, Bar h, Bsr h, xy, xz, yz, bs, ex, ey, ez, wx, wy, wz, ox, oy, oz, D4Vec, neg_smul,
    smul_neg, smul_add, smul_smul, smul_zero] at hxy hxz hyz
  have p0 := d4_vanish f
    (-A * a - B₁ * u - C * j + d * u - i * a + v * A + w * D + a * A - c * G + q)
    (-A * b - B₁ * v - C * k + d * v - i * b + v * B₁ + w * E + a * B₁ - c * H - p)
    (-A * c - B₁ * w - C * l + d * w - i * c + v * C + w * F + a * C - c * I)
    (-A * d - B₁ * i - C * m + d * i - i * d - P) (by
      rw [fx,fy,fz,fe]
      unfold D4Vec
      linear_combination (norm := module) hxy)
  have p1 := d4_vanish f
    (-D * a - E * u - F * j + d * j - m * a + k * A + l * D + a * D + b * G + r)
    (-D * b - E * v - F * k + d * k - m * b + k * B₁ + l * E + a * E + b * H)
    (-D * c - E * w - F * l + d * l - m * c + k * C + l * F + a * F + b * I - p)
    (-D * d - E * i - F * m + d * m - m * d - Q) (by
      rw [fx,fy,fz,fe]
      unfold D4Vec
      linear_combination (norm := module) hxz)
  have p2 := d4_vanish f
    (-G * a - H * u - I * j + i * j - m * u - j * A + l * G + u * D + v * G)
    (-G * b - H * v - I * k + i * k - m * v - j * B₁ + l * H + u * E + v * H + r)
    (-G * c - H * w - I * l + i * l - m * w - j * C + l * I + u * F + v * I - q)
    (-G * d - H * i - I * m + i * m - m * i - R) (by
      rw [fx,fy,fz,fe]
      unfold D4Vec
      linear_combination (norm := module) hyz)
  obtain ⟨a₁,a₂,a₃,a₄⟩ := p0
  obtain ⟨b₁,b₂,b₃,b₄⟩ := p1
  obtain ⟨c₁,c₂,c₃,c₄⟩ := p2
  exact ⟨a₁,a₂,a₃,a₄,b₁,b₂,b₃,b₄,c₁,c₂,c₃,c₄⟩


def D4Frame (B : V → V → V) (ω : V → V → ℂ) (g : Fin 4 → V) (t : D4Table 4) : Prop :=
  ∀ i j, B (g i) (g j) =
    ∑ k, tbr t.1 (Pi.single i 1) (Pi.single j 1) k • g k ∧
    ω (g i) (g j) = tom t.2 (Pi.single i 1) (Pi.single j 1)

theorem d4_finish (h : IsOmegaLie B ω) (h4 : Module.finrank ℂ V = 4)
    (g : Fin 4 → V) (hi : LinearIndependent ℂ g)
    (t : D4Table 4) (ht : IsTableModel 4 t) (hg : D4Frame B ω g t) : D4Goal B ω := by
  let f := basisOfLinearIndependentOfCardEqFinrank hi (by simp [h4])
  have hf : ⇑f = g := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  refine ⟨t, ht, iso_of_basis h f _ _ ?_ ?_⟩
  · intro i j
    rw [hf, (hg i j).1, ← hf, map_sum]
    ext k
    simp [Finset.sum_apply, Finsupp.single_eq_pi_single, Pi.single_apply]
  · intro i j
    rw [hf]
    exact (hg i j).2

theorem d4_change (f : Module.Basis (Fin 4) ℂ V) (a b c d u v w : ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    LinearIndependent ℂ (![a • f 0,b • f 1,c • f 2,D4Vec (f 0) (f 1) (f 2) (f 3) u v w d] :
      Fin 4 → V) := by
  rw [Fintype.linearIndependent_iff]
  intro k hk i
  simp [Fin.sum_univ_four, D4Vec, smul_add, smul_smul] at hk
  obtain ⟨h0,h1,h2,h3⟩ := d4_vanish f (k 0*a+k 3*u) (k 1*b+k 3*v) (k 2*c+k 3*w)
    (k 3*d) (by unfold D4Vec; linear_combination (norm := module) hk)
  have z := (mul_eq_zero.mp h3).resolve_right hd
  simp [z,ha,hb,hc] at h0 h1 h2
  fin_cases i <;> simp [h0,h1,h2,z]

def D4Matches (B : V → V → V) (ω : V → V → ℂ) (x y z e : V) (t : D4Table 4) : Prop :=
  ∀ i j : Fin 4, i < j → B (![x,y,z,e] i) (![x,y,z,e] j) =
    ∑ k, tbr t.1 (Pi.single i 1) (Pi.single j 1) k • (![x,y,z,e] k) ∧
    ω (![x,y,z,e] i) (![x,y,z,e] j) = tom t.2 (Pi.single i 1) (Pi.single j 1)

theorem d4_frame (h : IsOmegaLie B ω) (x y z e : V) (t : D4Table 4)
    (ht : IsTableModel 4 t) (hf : D4Matches B ω x y z e t) :
    D4Frame B ω ![x,y,z,e] t := by
  have hj := h
  obtain ⟨_, _, _, _, bs, ws, _⟩ := hj
  have th := (tables 4 t ht).1
  have tj := th
  obtain ⟨_, _, _, _, ts, tw, _⟩ := tj
  intro i j
  rcases lt_trichotomy i j with hij | hij | hij
  · exact hf i j hij
  · subst j
    simp [bs, ws, ts, tw]
  · obtain ⟨a,b⟩ := hf j i hij
    rw [B_anti h (![x,y,z,e] j) (![x,y,z,e] i), ω_anti h (![x,y,z,e] j) (![x,y,z,e] i), a, b,
      B_anti th (Pi.single j 1) (Pi.single i 1), ω_anti th (Pi.single j 1) (Pi.single i 1)]
    simp [neg_smul, Finset.sum_neg_distrib]

set_option maxHeartbeats 1200000 in
theorem d4_L1_table (h : IsOmegaLie B ω) (x y z e : V)
    (b c d u w : ℂ)
    (xy : B x y = y) (xz : B x z = 0) (yz : B y z = z)
    (wx : ω x y = 1) (wy : ω x z = 0) (wz : ω y z = 0)
    (ex : B e x = b • y + c • z + d • e)
    (ey : B e y = u • x + w • z - e) (ez : B e z = 0)
    (ox : ω e x = b) (oy : ω e y = 0) (oz : ω e z = 0)
    (hc : d * c = 0) (hu : (d-1) * u = 0) (hw : (d-1) * w = 0)
    (hi : LinearIndependent ℂ (![x,y,z,e] : Fin 4 → V))
    (h4 : Module.finrank ℂ V = 4) : D4Goal B ω := by
  have go (s t : ℂ) (hs : s ≠ 0) (ht : t ≠ 0) (M : D4Table 4)
      (hM : IsTableModel 4 M) (hm : D4Matches B ω x y (t • z) (s • e) M) : D4Goal B ω := by
    refine d4_finish h h4 _ ?_ M hM (d4_frame h x y (t • z) (s • e) M hM hm)
    rw [Fintype.linearIndependent_iff]
    intro k hk i
    simp [Fin.sum_univ_four, smul_smul] at hk
    have p := Fintype.linearIndependent_iff.mp hi ![k 0,k 1,k 2*t,k 3*s]
      (by simpa [Fin.sum_univ_four] using hk)
    have i0 := p 0
    have i1 := p 1
    have i2 := p 2
    have i3 := p 3
    simp [hs,ht] at i0 i1 i2 i3
    fin_cases i <;> simp [i0,i1,i2,i3]
  have m (s t : ℂ) (ht : t ≠ 0) :
      B (s • e) x = (s*b) • y + (s*c/t) • (t • z) + d • (s • e) ∧
      B (s • e) y = (s*u) • x + (s*w/t) • (t • z) - s • e := by
    constructor
    · rw [Bsl h, ex]
      rw [smul_smul (s*c/t), div_mul_cancel₀ _ ht]
      module
    · rw [Bsl h, ey, smul_smul (s*w/t), div_mul_cancel₀ _ ht]
      module

  have pick (s t : ℂ) (hs : s ≠ 0) (ht : t ≠ 0) (M : D4Table 4)
      (hM : IsTableModel 4 M)
      (hf : ∀ i j : Fin 4, i < j →
        (∑ k, tbr M.1 (Pi.single i 1) (Pi.single j 1) k • (![x,y,t • z,s • e] k)) =
          ![![0,y,0,-((s*b) • y + (s*c/t) • (t • z) + d • (s • e))],
            ![0,0,t • z,-((s*u) • x + (s*w/t) • (t • z) - s • e)],
            ![0,0,0,0],![0,0,0,0]] i j ∧
        tom M.2 (Pi.single i 1) (Pi.single j 1) =
          ![![0,1,0,-(s*b)],![0,0,0,0],![0,0,0,0],![0,0,0,0]] i j) : D4Goal B ω := by
    apply go s t hs ht M hM
    intro i j hij
    obtain ⟨a,b'⟩ := hf i j hij
    rw [a,b']
    have r1 := (m s t ht).1
    have r2 := (m s t ht).2
    fin_cases i <;> fin_cases j <;> try contradiction
    all_goals simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    all_goals try rw [B_anti h (s • e) x,r1]
    all_goals try rw [B_anti h (s • e) y,r2]
    all_goals try rw [B_anti h y (s • e)]
    all_goals simp [B_anti h e x,B_anti h e y,B_anti h e z,ω_anti h e x,ω_anti h e y,ω_anti h e z,
      Bsl h,Bsr h,ωsl h,ωsr h,xy,xz,yz,wx,wy,wz,ex,ey,ez,ox,oy,oz, r1, r2]
    all_goals try rw [smul_smul (s*w/t), div_mul_cancel₀ _ ht]
    all_goals try rw [smul_smul (s*c/t), div_mul_cancel₀ _ ht]
    all_goals try module
  by_cases hd : d = 0
  · subst d
    have hu' : u = 0 := by simpa using hu
    have hw' : w = 0 := by simpa using hw
    subst u w
    by_cases hb : b = 0
    · rw [hb] at ox
      subst b
      by_cases hc' : c = 0
      · subst c
        apply pick (1) (1) one_ne_zero one_ne_zero dim4[0] (by simp [IsTableModel,dim4])
        intro i j hij
        fin_cases i <;> fin_cases j <;> try contradiction
        all_goals simp [dim4,E4,F4,G4,H4,l1,tbr,tom,Fin.sum_univ_four,Pi.single_apply]
        all_goals try module
      · apply pick (1) (c) one_ne_zero (by simp [hc']) dim4[1] (by simp [IsTableModel,dim4])
        intro i j hij
        fin_cases i <;> fin_cases j <;> try contradiction
        all_goals simp [dim4,E4,F4,G4,H4,l1,tbr,tom,Fin.sum_univ_four,Pi.single_apply,hc']
        all_goals try module
    · by_cases hc' : c = 0
      · subst c
        apply pick (b⁻¹) (1) (by simp [hb]) one_ne_zero dim4[2] (by simp [IsTableModel,dim4])
        intro i j hij
        fin_cases i <;> fin_cases j <;> try contradiction
        all_goals simp [dim4,E4,F4,G4,H4,l1,tbr,tom,Fin.sum_univ_four,Pi.single_apply,hb]
        all_goals try module
      · apply pick (b⁻¹) (b⁻¹*c) (by simp [hb,hc']) (by simp [hb,hc']) dim4[3] (by simp [IsTableModel,dim4])
        intro i j hij
        fin_cases i <;> fin_cases j <;> try contradiction
        all_goals simp [dim4,E4,F4,G4,H4,l1,tbr,tom,Fin.sum_univ_four,Pi.single_apply,hb,hc']
        all_goals try module
  · have hc' := (mul_eq_zero.mp hc).resolve_left hd
    subst c
    by_cases hd₁ : d = 1
    · subst d
      by_cases hu' : u = 0
      · subst u
        by_cases hb : b = 0
        · rw [hb] at ox
          subst b
          by_cases hw' : w = 0
          · subst w
            apply pick (1) (1) one_ne_zero one_ne_zero dim4[4] (by simp [IsTableModel,dim4])
            intro i j hij
            fin_cases i <;> fin_cases j <;> try contradiction
            all_goals simp [dim4,E4,F4,G4,H4,l1,tbr,tom,Fin.sum_univ_four,Pi.single_apply]
            all_goals try module
          · apply pick (1) (w) one_ne_zero (by simp [hw']) dim4[6] (by simp [IsTableModel,dim4])
            intro i j hij
            fin_cases i <;> fin_cases j <;> try contradiction
            all_goals simp [dim4,E4,F4,G4,H4,l1,tbr,tom,Fin.sum_univ_four,Pi.single_apply,hw']
            all_goals try module
        · by_cases hw' : w = 0
          · subst w
            apply pick (b⁻¹) (1) (by simp [hb]) one_ne_zero dim4[5] (by simp [IsTableModel,dim4])
            intro i j hij
            fin_cases i <;> fin_cases j <;> try contradiction
            all_goals simp [dim4,E4,F4,G4,H4,l1,tbr,tom,Fin.sum_univ_four,Pi.single_apply,hb]
            all_goals try module
          · apply pick (b⁻¹) (b⁻¹*w) (by simp [hb,hw']) (by simp [hb,hw']) dim4[7] (by simp [IsTableModel,dim4])
            intro i j hij
            fin_cases i <;> fin_cases j <;> try contradiction
            all_goals simp [dim4,E4,F4,G4,H4,l1,tbr,tom,Fin.sum_univ_four,Pi.single_apply,hb,hw']
            all_goals try module
      · by_cases hw' : w = 0
        · subst w
          apply pick (u⁻¹) (1) (by simp [hu']) one_ne_zero (G4 (u⁻¹*b)) (by exact Or.inr (Or.inr (Or.inl ⟨_,Or.inl rfl⟩)))
          intro i j hij
          fin_cases i <;> fin_cases j <;> try contradiction
          all_goals simp [dim4,E4,F4,G4,H4,l1,tbr,tom,Fin.sum_univ_four,Pi.single_apply,hu']
          all_goals try module
        · apply pick (u⁻¹) (u⁻¹*w) (by simp [hu',hw']) (by simp [hu',hw']) (H4 (u⁻¹*b)) (by exact Or.inr (Or.inr (Or.inl ⟨_,Or.inr (Or.inl rfl)⟩)))
          intro i j hij
          fin_cases i <;> fin_cases j <;> try contradiction
          all_goals simp [dim4,E4,F4,G4,H4,l1,tbr,tom,Fin.sum_univ_four,Pi.single_apply,hu',hw']
          all_goals try module
    · have hu' := (mul_eq_zero.mp hu).resolve_left (sub_ne_zero.mpr hd₁)
      have hw' := (mul_eq_zero.mp hw).resolve_left (sub_ne_zero.mpr hd₁)
      subst u w
      by_cases hb : b = 0
      · rw [hb] at ox
        subst b
        apply pick (1) (1) one_ne_zero one_ne_zero (E4 d) (by exact Or.inr (Or.inl ⟨d,hd,hd₁,Or.inl rfl⟩))
        intro i j hij
        fin_cases i <;> fin_cases j <;> try contradiction
        all_goals simp [dim4,E4,F4,G4,H4,l1,tbr,tom,Fin.sum_univ_four,Pi.single_apply]
        all_goals try module
      · apply pick (b⁻¹) (1) (by simp [hb]) one_ne_zero (F4 d) (by exact Or.inr (Or.inl ⟨d,hd,hd₁,Or.inr rfl⟩))
        intro i j hij
        fin_cases i <;> fin_cases j <;> try contradiction
        all_goals simp [dim4,E4,F4,G4,H4,l1,tbr,tom,Fin.sum_univ_four,Pi.single_apply,hb]
        all_goals try module

theorem d4_L1 (h : IsOmegaLie B ω) (f : Module.Basis (Fin 4) ℂ V)
    (hf : D4Fits B ω f (dim3[0])) : D4Goal B ω := by
  let x := f 0
  let y := f 1
  let z := f 2
  let e := f 3
  have xy : B x y = y ∧ ω x y = 1 := by
    simpa [x,y,dim3,tbr,tom,Fin.sum_univ_three,Pi.single_apply] using hf 0 1
  have xz : B x z = 0 ∧ ω x z = 0 := by
    simpa [x,z,dim3,tbr,tom,Fin.sum_univ_three,Pi.single_apply] using hf 0 2
  have yz : B y z = z ∧ ω y z = 0 := by
    simpa [y,z,dim3,tbr,tom,Fin.sum_univ_three,Pi.single_apply] using hf 1 2
  obtain ⟨a,b,c,d,ex⟩ := d4_vector f (B e x)
  obtain ⟨u,v,w,i,ey⟩ := d4_vector f (B e y)
  obtain ⟨j,k,l,m,ez⟩ := d4_vector f (B e z)
  let p := ω e x
  let q := ω e y
  let r := ω e z
  have eqs := d4_eqs h f x y z e rfl rfl rfl rfl 0 1 0 0 0 0 0 0 1 a b c d u v w i j k l m p q r 1 0 0
    (by simp [xy]) (by simp [xz]) (by simp [yz]) xy.2 xz.2 yz.2 ex ey ez rfl rfl rfl
  obtain ⟨a₁,a₂,a₃,a₄,b₁,b₂,b₃,b₄,c₁,c₂,c₃,c₄⟩ := eqs
  have ii : i = -1 := by linear_combination -a₄
  have mm : m = 0 := by linear_combination -c₄
  subst i m
  have jj : j = 0 := by linear_combination -c₁ / 2
  subst j
  have rr : r = 0 := by linear_combination b₁
  have kk : k = 0 := by linear_combination (-c₂ + rr) / 2
  subst k
  have qq : q = v-l := by linear_combination -c₃
  have pp : p = b+d*l := by linear_combination -b₃
  have aa : a = d*(l-v) := by linear_combination a₂ - b₃
  have uu : (d-1)*(u+l-v) = 0 := by linear_combination a₁ + c₃ - a₂ + b₃
  have ww : (d-1)*w = 0 := by linear_combination a₃
  let g := if d = 0 then 0 else c/d
  have dc : d * (c-d*g) = 0 := by
    by_cases hd : d = 0
    · rw [hd,zero_mul]
    · simp [g,hd,mul_div_cancel₀]
  let E := D4Vec x y z e (l-v) (-l) g 1
  have hj := h
  obtain ⟨_, _, _, _, bs, ws, _⟩ := hj
  have h4 : Module.finrank ℂ V = 4 := by rw [Module.finrank_eq_card_basis f]; simp
  have hi : LinearIndependent ℂ (![x,y,z,E] : Fin 4 → V) := by
    simpa [x,y,z,e,E] using d4_change f 1 1 1 1 (l-v) (-l) g
      one_ne_zero one_ne_zero one_ne_zero one_ne_zero
  refine d4_L1_table h x y z E (b+(1+d)*l) (c-d*g) d (u+l-v) w
    xy.1 xz.1 yz.1 xy.2 xz.2 yz.2 ?_ ?_ ?_ ?_ ?_ ?_ dc uu ww hi h4
  · simp only [E,D4Vec,Bal h,Bsl h,B_anti h x y,B_anti h x z,bs,xy.1,xz.1,ex,aa]
    module
  · simp only [E,D4Vec,Bal h,Bsl h,B_anti h y z,bs,xy.1,yz.1,ey]
    module
  · simp only [E,D4Vec,Bal h,Bsl h,bs,xz.1,yz.1,ez]
    module
  · simp only [E,D4Vec,ωal h,ωsl h,ω_anti h x y,ω_anti h x z,ws,xy.2,xz.2,
      show ω e x = p from rfl,pp]
    ring
  · simp only [E,D4Vec,ωal h,ωsl h,ω_anti h y z,ws,xy.2,yz.2, show ω e y = q from rfl,qq]
    ring
  · simp [E,D4Vec,ωal h,ωsl h,ωnl h,ws,xz.2,yz.2, show ω e z = r from rfl,rr]

theorem d4_L2_table (h : IsOmegaLie B ω) (x y z e : V)
    (c d : ℂ)
    (xy : B x y = 0) (xz : B x z = y) (yz : B y z = z)
    (wx : ω x y = 0) (wy : ω x z = 1) (wz : ω y z = 0)
    (ex : B e x = c • z + d • e)
    (ey : B e y = -e) (ez : B e z = 0)
    (ox : ω e x = 0) (oy : ω e y = 0) (oz : ω e z = 0)
    (hi : LinearIndependent ℂ (![x,y,z,e] : Fin 4 → V))
    (h4 : Module.finrank ℂ V = 4) : D4Goal B ω := by
  have go (s t : ℂ) (hs : s ≠ 0) (ht : t ≠ 0) (M : D4Table 4)
      (hM : IsTableModel 4 M)
      (hf : ∀ i j : Fin 4, i < j →
        (∑ k, tbr M.1 (Pi.single i 1) (Pi.single j 1) k • (![s • x,y,s⁻¹ • z,t • e] k)) =
          ![![0,0,y,-((t*s^2*c) • (s⁻¹ • z) + (s*d) • (t • e))],
            ![0,0,s⁻¹ • z,t • e],![0,0,0,0],![0,0,0,0]] i j ∧
        tom M.2 (Pi.single i 1) (Pi.single j 1) =
          ![![0,0,1,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]] i j) : D4Goal B ω := by
    refine d4_finish h h4 _ ?_ M hM (d4_frame h (s • x) y (s⁻¹ • z) (t • e) M hM ?_)
    · rw [Fintype.linearIndependent_iff]
      intro k hk i
      simp [Fin.sum_univ_four, smul_smul] at hk
      have p := Fintype.linearIndependent_iff.mp hi ![k 0*s,k 1,k 2*s⁻¹,k 3*t]
        (by simpa [Fin.sum_univ_four] using hk)
      have i0 := p 0
      have i1 := p 1
      have i2 := p 2
      have i3 := p 3
      simp [hs,ht] at i0 i1 i2 i3
      fin_cases i <;> simp [i0,i1,i2,i3]
    · intro i j hij
      obtain ⟨a,b⟩ := hf i j hij
      rw [a,b]
      fin_cases i <;> fin_cases j <;> try contradiction
      all_goals simp [B_anti h e x,B_anti h e y,B_anti h e z,ω_anti h e x,ω_anti h e y,
        ω_anti h e z,Bsl h,Bsr h,ωsl h,ωsr h,xy,xz,yz,wx,wy,wz,ex,ey,ez,ox,oy,oz,
        smul_add,smul_smul,hs]
      all_goals try module
      all_goals try field_simp
      all_goals try rw [smul_smul (s*w/t), div_mul_cancel₀ _ ht]
    all_goals try rw [smul_smul (s*c/t), div_mul_cancel₀ _ ht]
    all_goals try module
  by_cases hd : d = 0
  · subst d
    by_cases hc : c = 0
    · subst c
      apply go 1 1 one_ne_zero one_ne_zero dim4[8] (by simp [IsTableModel,dim4])
      intro i j hij
      fin_cases i <;> fin_cases j <;> try contradiction
      all_goals simp [dim4,l2,tbr,tom,Fin.sum_univ_four,Pi.single_apply]
    · apply go 1 c⁻¹ one_ne_zero (inv_ne_zero hc) dim4[9] (by simp [IsTableModel,dim4])
      intro i j hij
      fin_cases i <;> fin_cases j <;> try contradiction
      all_goals simp [dim4,l2,tbr,tom,Fin.sum_univ_four,Pi.single_apply,hc]
  · by_cases hc : c = 0
    · subst c
      apply go d⁻¹ 1 (inv_ne_zero hd) one_ne_zero dim4[10] (by simp [IsTableModel,dim4])
      intro i j hij
      fin_cases i <;> fin_cases j <;> try contradiction
      all_goals simp [dim4,l2,tbr,tom,Fin.sum_univ_four,Pi.single_apply,hd]
    · apply go d⁻¹ ((d⁻¹)^2*c)⁻¹ (inv_ne_zero hd) (by simp [hd,hc]) dim4[11]
        (by simp [IsTableModel,dim4])
      intro i j hij
      fin_cases i <;> fin_cases j <;> try contradiction
      all_goals simp [dim4,l2,tbr,tom,Fin.sum_univ_four,Pi.single_apply,hd,hc,mul_assoc]
      all_goals try abel

theorem d4_L2 (h : IsOmegaLie B ω) (f : Module.Basis (Fin 4) ℂ V)
    (hf : D4Fits B ω f (dim3[1])) : D4Goal B ω := by
  let x := f 0
  let y := f 1
  let z := f 2
  let e := f 3
  have xy : B x y = 0 ∧ ω x y = 0 := by
    simpa [x,y,dim3,tbr,tom,Fin.sum_univ_three,Pi.single_apply] using hf 0 1
  have xz : B x z = y ∧ ω x z = 1 := by
    simpa [x,z,y,dim3,tbr,tom,Fin.sum_univ_three,Pi.single_apply] using hf 0 2
  have yz : B y z = z ∧ ω y z = 0 := by
    simpa [y,z,dim3,tbr,tom,Fin.sum_univ_three,Pi.single_apply] using hf 1 2
  obtain ⟨a,b,c,d,ex⟩ := d4_vector f (B e x)
  obtain ⟨u,v,w,i,ey⟩ := d4_vector f (B e y)
  obtain ⟨j,k,l,m,ez⟩ := d4_vector f (B e z)
  let p := ω e x
  let q := ω e y
  let r := ω e z
  have eqs := d4_eqs h f x y z e rfl rfl rfl rfl 0 0 0 0 1 0 0 0 1 a b c d u v w i j k l m p q r 0 1 0
    (by simp [xy]) (by simp [xz]) (by simp [yz]) xy.2 xz.2 yz.2 ex ey ez rfl rfl rfl
  obtain ⟨a₁,a₂,a₃,a₄,b₁,b₂,b₃,b₄,c₁,c₂,c₃,c₄⟩ := eqs
  have ii : i = -1 := by linear_combination -b₄
  have mm : m = 0 := by linear_combination -c₄
  subst i m
  have jj : j = 0 := by linear_combination -c₁ / 2
  subst j
  have rr : r = u := by linear_combination b₁
  have h4 : Module.finrank ℂ V = 4 := by rw [Module.finrank_eq_card_basis f]; simp
  have qq : q = 0 := by
    rw [show q = ω e y from rfl, d4_rank h h4 x z xz.2,xy.2,ω_anti h y z,yz.2]
    ring
  have aa : a = -d*u := by linear_combination a₁ - qq
  have kk : k = u := by linear_combination -c₂ / 2 + rr / 2
  have vv : v = l := by linear_combination c₃ + qq
  have ww : w = 0 := by linear_combination (a₂ - b₃ - d * (vv)) / 2
  have pp : p = b+d*l := by linear_combination -b₃ - ww
  let E := D4Vec x y z e (-u) (-l) (b+d*l) 1
  have hj := h
  obtain ⟨_, _, _, _, bs, ws, _⟩ := hj
  have hi : LinearIndependent ℂ (![x,y,z,E] : Fin 4 → V) := by
    simpa [x,y,z,e,E] using d4_change f 1 1 1 1 (-u) (-l) (b+d*l)
      one_ne_zero one_ne_zero one_ne_zero one_ne_zero
  refine d4_L2_table h x y z E (c-d*(b+d*l)) d xy.1 xz.1 yz.1 xy.2 xz.2 yz.2 ?_ ?_ ?_ ?_ ?_ ?_ hi h4
  · simp only [E,D4Vec,Bal h,Bsl h,B_anti h x y,B_anti h x z,bs,xy.1,xz.1,ex,aa]
    module
  · simp only [E,D4Vec,Bal h,Bsl h,B_anti h y z,bs,xy.1,yz.1,ey,vv,ww]
    module
  · simp only [E,D4Vec,Bal h,Bsl h,bs,xz.1,yz.1,ez,kk]
    module
  · simp only [E,D4Vec,ωal h,ωsl h,ω_anti h x y,ω_anti h x z,ws,xy.2,xz.2,
      show ω e x = p from rfl,pp]
    ring
  · simp [E,D4Vec,ωal h,ωsl h,ωnl h,ω_anti h y z,ws,xy.2,yz.2, show ω e y = q from rfl,qq]
  · simp [E,D4Vec,ωal h,ωsl h,ωnl h,ws,xz.2,yz.2, show ω e z = r from rfl,rr]

theorem d4_B (h : IsOmegaLie B ω) (f : Module.Basis (Fin 4) ℂ V)
    (hf : D4Fits B ω f (dim3[2])) : D4Goal B ω := by
  let x := f 0
  let y := f 1
  let z := f 2
  let e := f 3
  have xy : B x y = (1) • y ∧ ω x y = 0 := by
    simpa [x,y,z,dim3,A3,C3,tbr,tom,Fin.sum_univ_three,Pi.single_apply] using hf 0 1
  have xz : B x z = (1) • y + (1) • z ∧ ω x z = 0 := by
    simpa [x,y,z,dim3,A3,C3,tbr,tom,Fin.sum_univ_three,Pi.single_apply] using hf 0 2
  have yz : B y z = (1) • x ∧ ω y z = 2 := by
    simpa [x,y,z,dim3,A3,C3,tbr,tom,Fin.sum_univ_three,Pi.single_apply] using hf 1 2
  obtain ⟨a,b,c,d,ex⟩ := d4_vector f (B e x)
  obtain ⟨u,v,w,i,ey⟩ := d4_vector f (B e y)
  obtain ⟨j,k,l,m,ez⟩ := d4_vector f (B e z)
  let p := ω e x
  let q := ω e y
  let r := ω e z
  have eqs := d4_eqs h f x y z e rfl rfl rfl rfl (0) (1) (0) (0) (1) (1) (1) (0) (0)
    a b c d u v w i j k l m p q r (0) (0) (2)
    (by simp [xy]) (by simp [xz]) (by simp [yz]) xy.2 xz.2 yz.2 ex ey ez rfl rfl rfl
  obtain ⟨a₁,a₂,a₃,a₄,b₁,b₂,b₃,b₄,c₁,c₂,c₃,c₄⟩ := eqs
  have ii : i = 0 := by linear_combination -a₄
  have mm : m = 0 := by linear_combination -b₄ - ii
  have dd : d = -2 := by linear_combination -c₄
  simp only [ii,mm,dd] at a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃
  have ww : w = 0 := by linear_combination -a₃ / 2
  simp only [ww] at a₁ a₂ b₁ b₂ b₃ c₁ c₂ c₃
  have cc : c = -u := by linear_combination -a₁ / 2 - c₃ / 2
  have qq : q = 2*u := by linear_combination a₁ + cc
  have ll : l = a-v := by linear_combination c₁
  have kk : k = a-v := by linear_combination -b₂ / 2 + ll / 2
  have aa : a = 2*v := by linear_combination (a₂ - b₃) / 2 - ll
  have pp : p = 0 := by linear_combination -a₂ + aa
  have bb : b = j+u := by linear_combination (b₁ - c₂) / 2
  have rr : r = 2*j := by linear_combination c₂ + bb

  let E := D4Vec x y z e (-v) (-j) u 1
  have hj := h
  obtain ⟨_, _, _, _, bs, ws, _⟩ := hj
  have h4 : Module.finrank ℂ V = 4 := by rw [Module.finrank_eq_card_basis f]; simp
  have hi : LinearIndependent ℂ (![x,y,z,E] : Fin 4 → V) := by
    simpa [x,y,z,e,E] using d4_change f 1 1 1 1 (-v) (-j) u
      one_ne_zero one_ne_zero one_ne_zero one_ne_zero
  have hm : IsTableModel 4 (dim4[12]) := by simp [IsTableModel,dim4]
  refine d4_finish h h4 _ hi _ hm (d4_frame h x y z E _ hm ?_)
  intro n m' hnm
  fin_cases n <;> fin_cases m' <;> try contradiction
  all_goals simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  all_goals simp [dim4,A4,C4,tbr,tom,Fin.sum_univ_four,Pi.single_apply,xy.1,xy.2,xz.1,xz.2,
    yz.1,yz.2,B_anti h E x,B_anti h E y,B_anti h E z,ω_anti h E x,ω_anti h E y,ω_anti h E z,
    E, D4Vec, Bal h, Bar h, Bsl h, Bsr h, Bnl h, Bnr h, ωal h, ωar h, ωsl h, ωsr h, ωnl h, ωnr h, bs, ws, B_anti h x y, B_anti h x z, B_anti h y z,
    ω_anti h x y, ω_anti h x z, ω_anti h y z, ω_anti h e x, ω_anti h e y, ω_anti h e z, B_anti h e x, B_anti h e y, B_anti h e z,
    ex, ey, ez, show ω e x = p from rfl,
    show ω e y = q from rfl, show ω e z = r from rfl, aa,bb,cc,dd,ww,ii,kk,ll,mm,pp,qq,rr]
  all_goals try constructor
  all_goals try simp only [← x, ← y, ← z]
  all_goals try module
  all_goals try ring

theorem d4_C (h : IsOmegaLie B ω) (f : Module.Basis (Fin 4) ℂ V) (s : ℂ) (hs : s ≠ 0) (hs₁ : s ≠ -1)
    (hf : D4Fits B ω f (C3 s)) : D4Goal B ω := by
  let x := f 0
  let y := f 1
  let z := f 2
  let e := f 3
  have xy : B x y = (1) • y ∧ ω x y = 0 := by
    simpa [x,y,z,dim3,A3,C3,tbr,tom,Fin.sum_univ_three,Pi.single_apply] using hf 0 1
  have xz : B x z = (s) • z ∧ ω x z = 0 := by
    simpa [x,y,z,dim3,A3,C3,tbr,tom,Fin.sum_univ_three,Pi.single_apply] using hf 0 2
  have yz : B y z = (1) • x ∧ ω y z = 1+s := by
    simpa [x,y,z,dim3,A3,C3,tbr,tom,Fin.sum_univ_three,Pi.single_apply] using hf 1 2
  obtain ⟨a,b,c,d,ex⟩ := d4_vector f (B e x)
  obtain ⟨u,v,w,i,ey⟩ := d4_vector f (B e y)
  obtain ⟨j,k,l,m,ez⟩ := d4_vector f (B e z)
  let p := ω e x
  let q := ω e y
  let r := ω e z
  have eqs := d4_eqs h f x y z e rfl rfl rfl rfl (0) (1) (0) (0) (0) (s) (1) (0) (0)
    a b c d u v w i j k l m p q r (0) (0) (1+s)
    (by simp [xy]) (by simp [xz]) (by simp [yz]) xy.2 xz.2 yz.2 ex ey ez rfl rfl rfl
  obtain ⟨a₁,a₂,a₃,a₄,b₁,b₂,b₃,b₄,c₁,c₂,c₃,c₄⟩ := eqs
  have ii : i = 0 := by linear_combination -a₄
  have mm : m = 0 := by
    apply mul_left_cancel₀ hs
    linear_combination -b₄
  have dd : d = -(1+s) := by linear_combination -c₄
  simp only [ii,mm,dd] at a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃
  have ww : w = 0 := by linear_combination -a₃ / 2
  simp only [ww] at a₁ a₂ b₁ b₂ b₃ c₁ c₂ c₃
  have cc : c = -u := by linear_combination -a₁ / 2 - c₃ / 2
  have qq : q = (1+s)*u := by linear_combination a₁ + cc
  have ll : l = a-v := by linear_combination c₁
  have kk : k = 0 := by
    apply mul_left_cancel₀ hs
    linear_combination -b₂ / 2
  have aa : a = (1+s)*v := by linear_combination (a₂ - b₃) / 2 - ((1+s)/2) * ll
  have pp : p = 0 := by linear_combination -a₂ + aa
  have bb : b = s*j := by linear_combination (b₁ - c₂) / 2
  have rr : r = (1+s)*j := by linear_combination c₂ + bb

  let E := D4Vec x y z e (-v) (-j) u 1
  have hj := h
  obtain ⟨_, _, _, _, bs, ws, _⟩ := hj
  have h4 : Module.finrank ℂ V = 4 := by rw [Module.finrank_eq_card_basis f]; simp
  have hi : LinearIndependent ℂ (![x,y,z,E] : Fin 4 → V) := by
    simpa [x,y,z,e,E] using d4_change f 1 1 1 1 (-v) (-j) u
      one_ne_zero one_ne_zero one_ne_zero one_ne_zero
  have hm : IsTableModel 4 (C4 s) := by exact Or.inr (Or.inr (Or.inr ⟨s,hs,hs₁,rfl⟩))
  refine d4_finish h h4 _ hi _ hm (d4_frame h x y z E _ hm ?_)
  intro n m' hnm
  fin_cases n <;> fin_cases m' <;> try contradiction
  all_goals simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  all_goals simp [dim4,A4,C4,tbr,tom,Fin.sum_univ_four,Pi.single_apply,xy.1,xy.2,xz.1,xz.2,
    yz.1,yz.2,B_anti h E x,B_anti h E y,B_anti h E z,ω_anti h E x,ω_anti h E y,ω_anti h E z,
    E, D4Vec, Bal h, Bar h, Bsl h, Bsr h, Bnl h, Bnr h, ωal h, ωar h, ωsl h, ωsr h, ωnl h, ωnr h, bs, ws, B_anti h x y, B_anti h x z, B_anti h y z,
    ω_anti h x y, ω_anti h x z, ω_anti h y z, ω_anti h e x, ω_anti h e y, ω_anti h e z, B_anti h e x, B_anti h e y, B_anti h e z,
    ex, ey, ez, show ω e x = p from rfl,
    show ω e y = q from rfl, show ω e z = r from rfl, aa,bb,cc,dd,ww,ii,kk,ll,mm,pp,qq,rr]
  all_goals try constructor
  all_goals try simp only [← x, ← y, ← z]
  all_goals try module
  all_goals try ring

theorem d4_A (h : IsOmegaLie B ω) (f : Module.Basis (Fin 4) ℂ V) (s : ℂ)
    (hf : D4Fits B ω f (A3 s)) : D4Goal B ω := by
  let x := f 0
  let y := f 1
  let z := f 2
  let e := f 3
  have xy : B x y = (1) • x ∧ ω x y = 0 := by
    simpa [x,y,z,dim3,A3,C3,tbr,tom,Fin.sum_univ_three,Pi.single_apply] using hf 0 1
  have xz : B x z = (1) • x + (1) • y ∧ ω x z = 0 := by
    simpa [x,y,z,dim3,A3,C3,tbr,tom,Fin.sum_univ_three,Pi.single_apply] using hf 0 2
  have yz : B y z = (s) • x + (1) • z ∧ ω y z = -1 := by
    simpa [x,y,z,dim3,A3,C3,tbr,tom,Fin.sum_univ_three,Pi.single_apply] using hf 1 2
  obtain ⟨a,b,c,d,ex⟩ := d4_vector f (B e x)
  obtain ⟨u,v,w,i,ey⟩ := d4_vector f (B e y)
  obtain ⟨j,k,l,m,ez⟩ := d4_vector f (B e z)
  let p := ω e x
  let q := ω e y
  let r := ω e z
  have eqs := d4_eqs h f x y z e rfl rfl rfl rfl (1) (0) (0) (1) (1) (0) (s) (0) (1)
    a b c d u v w i j k l m p q r (0) (0) (-1)
    (by simp [xy]) (by simp [xz]) (by simp [yz]) xy.2 xz.2 yz.2 ex ey ez rfl rfl rfl
  obtain ⟨a₁,a₂,a₃,a₄,b₁,b₂,b₃,b₄,c₁,c₂,c₃,c₄⟩ := eqs
  have dd : d = 0 := by linear_combination -a₄
  have ii : i = 0 := by linear_combination -b₄ - dd
  have mm : m = 1 := by linear_combination -c₄ - s * dd
  simp only [dd,ii,mm] at a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃
  have cc : c = 0 := by linear_combination -a₃ / 2
  simp only [cc] at a₁ a₂ b₁ b₂ b₃ c₁ c₂ c₃
  have ww : w = b := by linear_combination (a₂ - b₃) / 2
  have pp : p = 0 := by linear_combination -a₂ + ww
  have vv : v = 0 := by linear_combination (a₁ + c₃) / 2
  have qq : q = -b := by linear_combination a₁ - vv - ww
  have ll : l = 2*b-a := by linear_combination b₂ + vv
  have jj : j = (b-a)*s := by linear_combination -c₁ / 2 + s * (ll + vv) / 2
  have kk : k = a-b-b*s+u := by linear_combination (b₁ - c₂ - ll - vv) / 2
  have rr : r = a-b := by linear_combination c₂ + kk + vv

  let E := D4Vec x y z e (b*s-u) (a-b) b 1
  have hj := h
  obtain ⟨_, _, _, _, bs, ws, _⟩ := hj
  have h4 : Module.finrank ℂ V = 4 := by rw [Module.finrank_eq_card_basis f]; simp
  have hi : LinearIndependent ℂ (![x,y,z,E] : Fin 4 → V) := by
    simpa [x,y,z,e,E] using d4_change f 1 1 1 1 (b*s-u) (a-b) b
      one_ne_zero one_ne_zero one_ne_zero one_ne_zero
  have hm : IsTableModel 4 (A4 s) := by exact Or.inr (Or.inr (Or.inl ⟨s,Or.inr (Or.inr rfl)⟩))
  refine d4_finish h h4 _ hi _ hm (d4_frame h x y z E _ hm ?_)
  intro n m' hnm
  fin_cases n <;> fin_cases m' <;> try contradiction
  all_goals simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  all_goals simp [dim4,A4,C4,tbr,tom,Fin.sum_univ_four,Pi.single_apply,xy.1,xy.2,xz.1,xz.2,
    yz.1,yz.2,B_anti h E x,B_anti h E y,B_anti h E z,ω_anti h E x,ω_anti h E y,ω_anti h E z,
    E, D4Vec, Bal h, Bar h, Bsl h, Bsr h, Bnl h, Bnr h, ωal h, ωar h, ωsl h, ωsr h, ωnl h, ωnr h, bs, ws, B_anti h x y, B_anti h x z, B_anti h y z,
    ω_anti h x y, ω_anti h x z, ω_anti h y z, ω_anti h e x, ω_anti h e y, ω_anti h e z, B_anti h e x, B_anti h e y, B_anti h e z,
    ex, ey, ez, show ω e x = p from rfl,
    show ω e y = q from rfl, show ω e z = r from rfl, cc,dd,vv,ww,ii,jj,kk,ll,mm,pp,qq,rr]
  all_goals module

-- The dimension-three hypothesis is supplied by the companion theorem at assembly.
theorem dim4_complete {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (B : V → V → V) (ω : V → V → ℂ) (h : IsOmegaLie B ω) (hω : ω ≠ 0)
    (h4 : Module.finrank ℂ V = 4) :
    ∃ t, IsTableModel 4 t ∧ IsIso B ω (tbr t.1) (tom t.2) := by
  obtain ⟨f,t,ht,hf⟩ := d4_extend h hω h4
  rcases ht with ht | ⟨s,rfl⟩ | ⟨s,hs,hs₁,rfl⟩
  · have cases : t = dim3[0] ∨ t = dim3[1] ∨ t = dim3[2] := by simpa [dim3] using ht
    rcases cases with rfl | rfl | rfl
    · exact d4_L1 h f hf
    · exact d4_L2 h f hf
    · exact d4_B h f hf
  · exact d4_A h f s hf
  · exact d4_C h f s hs hs₁ hf

end OMA.P_arxiv_2211_09026_c2

-- part q18
namespace OMA.P_arxiv_2211_09026_c2

abbrev T4 := List (Fin 4 × Fin 4 × (Fin 4 → ℂ)) × List (Fin 4 × Fin 4 × ℂ)
abbrev Iso4 (t t' : T4) := IsIso (tbr t.1) (tom t.2) (tbr t'.1) (tom t'.2)

theorem bridge (t t' : T4) (h : Iso4 t t') : ∃ c : Fin 4 → Fin 4 → ℂ,
    (Matrix.of fun i j => c j i).det ≠ 0 ∧
    (∀ i j, tbr t'.1 (c i) (c j) = ∑ k, tbr t.1 (Pi.single i 1) (Pi.single j 1) k • c k) ∧
    (∀ i j, tom t'.2 (c i) (c j) = tom t.2 (Pi.single i 1) (Pi.single j 1)) ∧
    (∀ v : Fin 4 → ℂ, (∀ w, tom t.2 v w = 0) → ∀ w, tom t'.2 (∑ j, v j • c j) w = 0) ∧
    (∀ j, ∑ i, tbr t'.1 (c j) (Pi.single i 1) i = ∑ i, tbr t.1 (Pi.single j 1) (Pi.single i 1) i) ∧
    (∀ a b, ∑ i, tbr t'.1 (c a) (tbr t'.1 (c b) (Pi.single i 1)) i =
      ∑ i, tbr t.1 (Pi.single a 1) (tbr t.1 (Pi.single b 1) (Pi.single i 1)) i) := by
  obtain ⟨e, he⟩ := h
  have hv : ∀ v : Fin 4 → ℂ, e v = ∑ j, v j • e (Pi.single j 1) := by
    intro v
    conv_lhs => rw [show v = ∑ j, v j • Pi.single j 1 by
      funext r; simp [Finset.sum_apply, Pi.single_apply]]
    simp [map_sum, map_smul]
  have hconj : ∀ u, tbrL t'.1 (e u) = e.toLinearMap ∘ₗ tbrL t.1 u ∘ₗ e.symm.toLinearMap := by
    intro u; refine LinearMap.ext fun w => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, tbrL_apply]
    rw [(he u (e.symm w)).1, LinearEquiv.apply_symm_apply]
  have tconj : ∀ X : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ),
      LinearMap.trace ℂ _ (e.toLinearMap ∘ₗ X ∘ₗ e.symm.toLinearMap) = LinearMap.trace ℂ _ X := by
    intro X
    rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc]
    simp
  refine ⟨fun j => e (Pi.single j 1), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (Matrix.of fun i j => e (Pi.single j 1) i) = LinearMap.toMatrix' e.toLinearMap := by
      ext i j; simp [LinearMap.toMatrix'_apply]
    rw [this, LinearMap.det_toMatrix']
    exact (LinearEquiv.isUnit_det' e).ne_zero
  · intro i j; rw [← (he _ _).1, hv]
  · intro i j; exact (he _ _).2
  · intro v hv0 w
    rw [← hv, ← e.apply_symm_apply w, (he _ _).2, hv0]
  · intro j
    have := tconj (tbrL t.1 (Pi.single j 1))
    rw [← hconj, tr_eval, tr_eval] at this
    simpa [tbrL_apply] using this
  · intro a b
    have := tconj (tbrL t.1 (Pi.single a 1) ∘ₗ tbrL t.1 (Pi.single b 1))
    have e2 : e.toLinearMap ∘ₗ (tbrL t.1 (Pi.single a 1) ∘ₗ tbrL t.1 (Pi.single b 1)) ∘ₗ
        e.symm.toLinearMap = tbrL t'.1 (e (Pi.single a 1)) ∘ₗ tbrL t'.1 (e (Pi.single b 1)) := by
      rw [hconj, hconj]; refine LinearMap.ext fun w => ?_; simp
    rw [e2, tr_eval, tr_eval] at this
    simpa [tbrL_apply] using this

theorem det4 (c : Fin 4 → Fin 4 → ℂ) : (Matrix.of fun i j => c j i).det =
    c 0 0 * (c 1 1 * (c 2 2 * c 3 3 - c 3 2 * c 2 3) - c 2 1 * (c 1 2 * c 3 3 - c 3 2 * c 1 3) +
      c 3 1 * (c 1 2 * c 2 3 - c 2 2 * c 1 3)) -
    c 0 1 * (c 1 0 * (c 2 2 * c 3 3 - c 3 2 * c 2 3) - c 2 0 * (c 1 2 * c 3 3 - c 3 2 * c 1 3) +
      c 3 0 * (c 1 2 * c 2 3 - c 2 2 * c 1 3)) +
    c 0 2 * (c 1 0 * (c 2 1 * c 3 3 - c 3 1 * c 2 3) - c 2 0 * (c 1 1 * c 3 3 - c 3 1 * c 1 3) +
      c 3 0 * (c 1 1 * c 2 3 - c 2 1 * c 1 3)) -
    c 0 3 * (c 1 0 * (c 2 1 * c 3 2 - c 3 1 * c 2 2) - c 2 0 * (c 1 1 * c 3 2 - c 3 1 * c 1 2) +
      c 3 0 * (c 1 1 * c 2 2 - c 2 1 * c 1 2)) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, Matrix.submatrix]
  ring

end OMA.P_arxiv_2211_09026_c2

-- part q19
namespace OMA.P_arxiv_2211_09026_c2

def tL12 : T4 := (l1 ++ [(3, 0, ![0, 0, 1, 0]), (3, 1, ![0, 0, 0, -1])], [(0, 1, 1)])
def tL17 : T4 := (l1 ++ [(3, 0, ![0, 0, 0, 1]), (3, 1, ![0, 0, 1, -1])], [(0, 1, 1)])
def tL18 : T4 := (l1 ++ [(3, 0, ![0, 1, 0, 1]), (3, 1, ![0, 0, 1, -1])], [(0, 1, 1), (3, 0, 1)])
def tL21 : T4 := (l2, [(0, 2, 1)])
def tL22 : T4 := (l2 ++ [(3, 0, ![0, 0, 1, 0])], [(0, 2, 1)])
def tL23 : T4 := (l2 ++ [(3, 0, ![0, 0, 0, 1])], [(0, 2, 1)])
def tBt : T4 := ([(0, 1, ![0, 1, 0, 0]), (0, 2, ![0, 1, 1, 0]), (1, 2, ![1, 0, 0, 0]),
     (3, 0, ![0, 0, 0, -2])], [(1, 2, 2)])

theorem irr4_eq : irr4 = [tL12, tL17, tL18, tL21, tL22, tL23, tBt] := rfl

end OMA.P_arxiv_2211_09026_c2

-- part q20
namespace OMA.P_arxiv_2211_09026_c2

theorem S_E_L12 (a : ℂ) (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E1 : p0*p5 - p1*p4 - p5 = 0)
    (E15 : p1*p6 - p2*p5 - p6 = 0)
    (E20 : p1*p7 - p3*p5 - p7 = 0)
    (E28 : a + p0 + 2*p4 - 1 = 0)
    (E29 : p1 + 2*p5 - 2 = 0)
    (E33 : p2 = 0)
    (E35 : p3 = 0)
    (E36 : p1 = 0)
    (E40 : -a^2 + p0^2 + 2*p4^2 - 1 = 0) :
    -a^2/2 = 0 := by
  have hs : p2 = 0 := by linear_combination (1) * E33
  subst p2
  have hs : p3 = 0 := by linear_combination (1) * E35
  subst p3
  have hs : p1 = 0 := by linear_combination (1) * E36
  subst p1
  have hs : p6 = 0 := by linear_combination (-1) * E15
  subst p6
  have hs : p7 = 0 := by linear_combination (-1) * E20
  subst p7
  have hs : p5 = 1 := by linear_combination (1/2) * E29
  subst p5
  have hs : p0 = 1 := by linear_combination (1) * E1
  subst p0
  have hs : p4 = -a/2 := by linear_combination (1/2) * E28
  subst p4
  linear_combination (1) * E40

theorem N_E_L12 (a : ℂ) (h : Iso4 (E4 a) tL12) : -a^2/2 = 0 := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_E_L12 a (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 1) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 1, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) (-1) * congrFun (hb 0 1) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hq 0 0)

theorem S_E_L17 (a : ℂ) (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E15 : p1*p6 - p2*p5 - p6 = 0)
    (E16 : p10*p5 - p10 + p13*p6 - p14*p5 - p6*p9 = 0)
    (E20 : p1*p7 - p3*p5 - p7 = 0)
    (E21 : p11*p5 - p11 + p13*p7 - p15*p5 - p7*p9 = 0)
    (E29 : 2*p5 - 2 = 0)
    (E33 : p2 = 0)
    (E35 : p3 = 0)
    (E36 : p1 = 0) :
    False := by
  have hs : p2 = 0 := by linear_combination (1) * E33
  subst p2
  have hs : p3 = 0 := by linear_combination (1) * E35
  subst p3
  have hs : p1 = 0 := by linear_combination (1) * E36
  subst p1
  have hs : p6 = 0 := by linear_combination (-1) * E15
  subst p6
  have hs : p7 = 0 := by linear_combination (-1) * E20
  subst p7
  have hs : p5 = 1 := by linear_combination (1/2) * E29
  subst p5
  have hs : p14 = 0 := by linear_combination (-1) * E16
  subst p14
  have hs : p15 = 0 := by linear_combination (-1) * E21
  subst p15
  exact hdet (by linear_combination 0)

theorem N_E_L17 (a : ℂ) (h : Iso4 (E4 a) tL17) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_E_L17 a (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 1, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) (-1) * congrFun (hb 0 1) 0)

theorem S_E_L18 (a : ℂ) (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E15 : -p1*p14 + p1*p6 + p13*p2 - p2*p5 - p6 = 0)
    (E20 : -p1*p15 + p1*p7 + p13*p3 - p3*p5 - p7 = 0)
    (E32 : p14 - p6 = 0)
    (E33 : p2 = 0)
    (E35 : p15 - p7 = 0)
    (E36 : p3 = 0)
    (E38 : p1 = 0) :
    False := by
  have hs : p2 = 0 := by linear_combination (1) * E33
  subst p2
  have hs : p3 = 0 := by linear_combination (1) * E36
  subst p3
  have hs : p1 = 0 := by linear_combination (1) * E38
  subst p1
  have hs : p6 = 0 := by linear_combination (-1) * E15
  subst p6
  have hs : p7 = 0 := by linear_combination (-1) * E20
  subst p7
  have hs : p14 = 0 := by linear_combination (1) * E32
  subst p14
  have hs : p15 = 0 := by linear_combination (1) * E35
  subst p15
  exact hdet (by linear_combination 0)

theorem N_E_L18 (a : ℂ) (h : Iso4 (E4 a) tL18) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_E_L18 a (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 1, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 0 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 1, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 0 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) (-1) * congrFun (hb 0 1) 0)

theorem S_E_L21 (a : ℂ) (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E15 : p1*p10 - p2*p9 - p6 = 0)
    (E20 : p1*p11 - p3*p9 - p7 = 0)
    (E32 : -p10 = 0)
    (E33 : p2 = 0)
    (E34 : -p11 = 0)
    (E35 : p3 = 0)
    (E36 : p1 = 0) :
    False := by
  have hs : p2 = 0 := by linear_combination (1) * E33
  subst p2
  have hs : p3 = 0 := by linear_combination (1) * E35
  subst p3
  have hs : p1 = 0 := by linear_combination (1) * E36
  subst p1
  have hs : p6 = 0 := by linear_combination (-1) * E15
  subst p6
  have hs : p7 = 0 := by linear_combination (-1) * E20
  subst p7
  have hs : p10 = 0 := by linear_combination (-1) * E32
  subst p10
  have hs : p11 = 0 := by linear_combination (-1) * E34
  subst p11
  exact hdet (by linear_combination 0)

theorem N_E_L21 (a : ℂ) (h : Iso4 (E4 a) tL21) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_E_L21 a (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 1, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 0 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 1, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 0 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) (-1) * congrFun (hb 0 1) 0)

theorem S_E_L22 (a : ℂ) (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E15 : p1*p10 - p2*p9 - p6 = 0)
    (E20 : p1*p11 - p3*p9 - p7 = 0)
    (E32 : -p10 = 0)
    (E33 : p2 = 0)
    (E34 : -p11 = 0)
    (E35 : p3 = 0)
    (E36 : p1 = 0) :
    False := by
  have hs : p2 = 0 := by linear_combination (1) * E33
  subst p2
  have hs : p3 = 0 := by linear_combination (1) * E35
  subst p3
  have hs : p1 = 0 := by linear_combination (1) * E36
  subst p1
  have hs : p6 = 0 := by linear_combination (-1) * E15
  subst p6
  have hs : p7 = 0 := by linear_combination (-1) * E20
  subst p7
  have hs : p10 = 0 := by linear_combination (-1) * E32
  subst p10
  have hs : p11 = 0 := by linear_combination (-1) * E34
  subst p11
  exact hdet (by linear_combination 0)

theorem N_E_L22 (a : ℂ) (h : Iso4 (E4 a) tL22) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_E_L22 a (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 1, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 0 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 1, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 0 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) (-1) * congrFun (hb 0 1) 0)

theorem S_E_L23 (a : ℂ) (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E15 : p1*p10 - p2*p9 - p6 = 0)
    (E20 : p1*p11 - p3*p9 - p7 = 0)
    (E32 : -p10 = 0)
    (E33 : p2 = 0)
    (E34 : -p11 = 0)
    (E35 : p3 = 0)
    (E36 : p1 = 0) :
    False := by
  have hs : p2 = 0 := by linear_combination (1) * E33
  subst p2
  have hs : p3 = 0 := by linear_combination (1) * E35
  subst p3
  have hs : p1 = 0 := by linear_combination (1) * E36
  subst p1
  have hs : p6 = 0 := by linear_combination (-1) * E15
  subst p6
  have hs : p7 = 0 := by linear_combination (-1) * E20
  subst p7
  have hs : p10 = 0 := by linear_combination (-1) * E32
  subst p10
  have hs : p11 = 0 := by linear_combination (-1) * E34
  subst p11
  exact hdet (by linear_combination 0)

theorem N_E_L23 (a : ℂ) (h : Iso4 (E4 a) tL23) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_E_L23 a (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 1, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 0 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 1, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 0 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) (-1) * congrFun (hb 0 1) 0)

theorem S_E_Bt (a : ℂ) (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E32 : 4*p2 = 0)
    (E33 : 4*p3 = 0)
    (E34 : -2*p10 = 0)
    (E35 : 2*p6 = 0)
    (E36 : -2*p11 = 0)
    (E37 : 2*p7 = 0) :
    False := by
  have hs : p2 = 0 := by linear_combination (1/4) * E32
  subst p2
  have hs : p3 = 0 := by linear_combination (1/4) * E33
  subst p3
  have hs : p6 = 0 := by linear_combination (1/2) * E35
  subst p6
  have hs : p7 = 0 := by linear_combination (1/2) * E37
  subst p7
  have hs : p10 = 0 := by linear_combination (-1/2) * E34
  subst p10
  have hs : p11 = 0 := by linear_combination (-1/2) * E36
  subst p11
  exact hdet (by linear_combination 0)

theorem N_E_Bt (a : ℂ) (h : Iso4 (E4 a) tBt) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_E_Bt a (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 1, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 1, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))

theorem S_E_A0 (a : ℂ) (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E16 : p1*p10 - p2*p9 - p6 = 0)
    (E21 : p1*p11 - p3*p9 - p7 = 0)
    (E31 : -2*p9 - 2 = 0)
    (E34 : p10 = 0)
    (E35 : -p6 = 0)
    (E36 : p11 = 0)
    (E37 : -p7 = 0) :
    False := by
  have hs : p10 = 0 := by linear_combination (1) * E34
  subst p10
  have hs : p6 = 0 := by linear_combination (-1) * E35
  subst p6
  have hs : p11 = 0 := by linear_combination (1) * E36
  subst p11
  have hs : p7 = 0 := by linear_combination (-1) * E37
  subst p7
  have hs : p9 = -1 := by linear_combination (-1/2) * E31
  subst p9
  have hs : p2 = 0 := by linear_combination (1) * E16
  subst p2
  have hs : p3 = 0 := by linear_combination (1) * E21
  subst p3
  exact hdet (by linear_combination 0)

theorem N_E_A0 (a : ℂ) (h : Iso4 (E4 a) (A4 0)) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_E_A0 a (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 1, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 1, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))

theorem S_L12_L17 (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E9 : p2 = 0)
    (E15 : p1*p6 - p2*p5 - p6 = 0)
    (E16 : p10*p5 - p10 + p13*p6 - p14*p5 - p6*p9 = 0)
    (E20 : p1*p7 - p3*p5 - p7 = 0)
    (E21 : p11*p5 - p11 + p13*p7 - p15*p5 - p7*p9 = 0)
    (E28 : 2*p4 - 1 = 0)
    (E29 : 2*p5 - 2 = 0)
    (E35 : p3 = 0)
    (E36 : p1 = 0) :
    False := by
  have hs : p2 = 0 := by linear_combination (1) * E9
  subst p2
  have hs : p3 = 0 := by linear_combination (1) * E35
  subst p3
  have hs : p1 = 0 := by linear_combination (1) * E36
  subst p1
  have hs : p6 = 0 := by linear_combination (-1) * E15
  subst p6
  have hs : p7 = 0 := by linear_combination (-1) * E20
  subst p7
  have hs : p4 = 1/2 := by linear_combination (1/2) * E28
  subst p4
  have hs : p5 = 1 := by linear_combination (1/2) * E29
  subst p5
  have hs : p14 = 0 := by linear_combination (-1) * E16
  subst p14
  have hs : p15 = 0 := by linear_combination (-1) * E21
  subst p15
  exact hdet (by linear_combination 0)

theorem N_L12_L17 (h : Iso4 tL12 tL17) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_L12_L17  (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) (-1) * congrFun (hb 0 1) 0)

theorem S_L12_L18 (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E9 : p2 = 0)
    (E15 : -p1*p14 + p1*p6 + p13*p2 - p2*p5 - p6 = 0)
    (E20 : -p1*p15 + p1*p7 + p13*p3 - p3*p5 - p7 = 0)
    (E32 : p14 - p6 = 0)
    (E35 : p15 - p7 = 0)
    (E36 : p3 = 0)
    (E38 : p1 = 0) :
    False := by
  have hs : p2 = 0 := by linear_combination (1) * E9
  subst p2
  have hs : p3 = 0 := by linear_combination (1) * E36
  subst p3
  have hs : p1 = 0 := by linear_combination (1) * E38
  subst p1
  have hs : p6 = 0 := by linear_combination (-1) * E15
  subst p6
  have hs : p7 = 0 := by linear_combination (-1) * E20
  subst p7
  have hs : p14 = 0 := by linear_combination (1) * E32
  subst p14
  have hs : p15 = 0 := by linear_combination (1) * E35
  subst p15
  exact hdet (by linear_combination 0)

theorem N_L12_L18 (h : Iso4 tL12 tL18) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_L12_L18  (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 1, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 0 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 0 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) (-1) * congrFun (hb 0 1) 0)

theorem S_L12_L21 (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E9 : p2 = 0)
    (E15 : p1*p10 - p2*p9 - p6 = 0)
    (E20 : p1*p11 - p3*p9 - p7 = 0)
    (E32 : -p10 = 0)
    (E34 : -p11 = 0)
    (E35 : p3 = 0)
    (E36 : p1 = 0) :
    False := by
  have hs : p2 = 0 := by linear_combination (1) * E9
  subst p2
  have hs : p3 = 0 := by linear_combination (1) * E35
  subst p3
  have hs : p1 = 0 := by linear_combination (1) * E36
  subst p1
  have hs : p6 = 0 := by linear_combination (-1) * E15
  subst p6
  have hs : p7 = 0 := by linear_combination (-1) * E20
  subst p7
  have hs : p10 = 0 := by linear_combination (-1) * E32
  subst p10
  have hs : p11 = 0 := by linear_combination (-1) * E34
  subst p11
  exact hdet (by linear_combination 0)

theorem N_L12_L21 (h : Iso4 tL12 tL21) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_L12_L21  (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 1, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 0 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 0 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) (-1) * congrFun (hb 0 1) 0)

theorem S_L12_L22 (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E9 : p2 = 0)
    (E15 : p1*p10 - p2*p9 - p6 = 0)
    (E20 : p1*p11 - p3*p9 - p7 = 0)
    (E32 : -p10 = 0)
    (E34 : -p11 = 0)
    (E35 : p3 = 0)
    (E36 : p1 = 0) :
    False := by
  have hs : p2 = 0 := by linear_combination (1) * E9
  subst p2
  have hs : p3 = 0 := by linear_combination (1) * E35
  subst p3
  have hs : p1 = 0 := by linear_combination (1) * E36
  subst p1
  have hs : p6 = 0 := by linear_combination (-1) * E15
  subst p6
  have hs : p7 = 0 := by linear_combination (-1) * E20
  subst p7
  have hs : p10 = 0 := by linear_combination (-1) * E32
  subst p10
  have hs : p11 = 0 := by linear_combination (-1) * E34
  subst p11
  exact hdet (by linear_combination 0)

theorem N_L12_L22 (h : Iso4 tL12 tL22) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_L12_L22  (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 1, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 0 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 0 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) (-1) * congrFun (hb 0 1) 0)

theorem S_L12_L23 (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E9 : p2 = 0)
    (E15 : p1*p10 - p2*p9 - p6 = 0)
    (E20 : p1*p11 - p3*p9 - p7 = 0)
    (E32 : -p10 = 0)
    (E34 : -p11 = 0)
    (E35 : p3 = 0)
    (E36 : p1 = 0) :
    False := by
  have hs : p2 = 0 := by linear_combination (1) * E9
  subst p2
  have hs : p3 = 0 := by linear_combination (1) * E35
  subst p3
  have hs : p1 = 0 := by linear_combination (1) * E36
  subst p1
  have hs : p6 = 0 := by linear_combination (-1) * E15
  subst p6
  have hs : p7 = 0 := by linear_combination (-1) * E20
  subst p7
  have hs : p10 = 0 := by linear_combination (-1) * E32
  subst p10
  have hs : p11 = 0 := by linear_combination (-1) * E34
  subst p11
  exact hdet (by linear_combination 0)

theorem N_L12_L23 (h : Iso4 tL12 tL23) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_L12_L23  (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 1, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 0 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 0 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) (-1) * congrFun (hb 0 1) 0)

theorem S_L12_Bt (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E32 : 4*p2 = 0)
    (E33 : 4*p3 = 0)
    (E34 : -2*p10 = 0)
    (E35 : 2*p6 = 0)
    (E36 : -2*p11 = 0)
    (E37 : 2*p7 = 0) :
    False := by
  have hs : p2 = 0 := by linear_combination (1/4) * E32
  subst p2
  have hs : p3 = 0 := by linear_combination (1/4) * E33
  subst p3
  have hs : p6 = 0 := by linear_combination (1/2) * E35
  subst p6
  have hs : p7 = 0 := by linear_combination (1/2) * E37
  subst p7
  have hs : p10 = 0 := by linear_combination (-1/2) * E34
  subst p10
  have hs : p11 = 0 := by linear_combination (-1/2) * E36
  subst p11
  exact hdet (by linear_combination 0)

theorem N_L12_Bt (h : Iso4 tL12 tBt) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_L12_Bt  (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 1, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 1, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))

theorem S_L12_A0 (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E30 : -2*p8 - 1 = 0)
    (E34 : p10 = 0)
    (E35 : -p6 = 0)
    (E36 : p11 = 0)
    (E37 : -p7 = 0)
    (E40 : -2*p0*p10 + p10*p4 + 2*p10*p8 - 2*p2*p8 + 2*p4*p6 + p6*p8 = 0)
    (E41 : -2*p0*p11 + p11*p4 + 2*p11*p8 - 2*p3*p8 + 2*p4*p7 + p7*p8 = 0) :
    False := by
  have hs : p10 = 0 := by linear_combination (1) * E34
  subst p10
  have hs : p6 = 0 := by linear_combination (-1) * E35
  subst p6
  have hs : p11 = 0 := by linear_combination (1) * E36
  subst p11
  have hs : p7 = 0 := by linear_combination (-1) * E37
  subst p7
  have hs : p8 = -1/2 := by linear_combination (-1/2) * E30
  subst p8
  have hs : p2 = 0 := by linear_combination (1) * E40
  subst p2
  have hs : p3 = 0 := by linear_combination (1) * E41
  subst p3
  exact hdet (by linear_combination 0)

theorem N_L12_A0 (h : Iso4 tL12 (A4 0)) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_L12_A0  (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 1, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 1, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hq 0 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hq 0 3)

theorem S_L17_L18 (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E9 : p3 = 0)
    (E15 : -p1*p14 + p1*p6 + p13*p2 - p2*p5 - p6 = 0)
    (E19 : p2 - p3 = 0)
    (E20 : -p1*p15 + p1*p7 + p13*p3 - p3*p5 + p6 - p7 = 0)
    (E32 : p14 - p6 = 0)
    (E35 : p15 - p7 = 0)
    (E38 : p1 = 0) :
    False := by
  have hs : p3 = 0 := by linear_combination (1) * E9
  subst p3
  have hs : p2 = 0 := by linear_combination (1) * E19
  subst p2
  have hs : p1 = 0 := by linear_combination (1) * E38
  subst p1
  have hs : p6 = 0 := by linear_combination (-1) * E15
  subst p6
  have hs : p7 = 0 := by linear_combination (-1) * E20
  subst p7
  have hs : p14 = 0 := by linear_combination (1) * E32
  subst p14
  have hs : p15 = 0 := by linear_combination (1) * E35
  subst p15
  exact hdet (by linear_combination 0)

theorem N_L17_L18 (h : Iso4 tL17 tL18) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_L17_L18  (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 1, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 0 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 0 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) (-1) * congrFun (hb 0 1) 0)

theorem S_L17_L21 (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E9 : p3 = 0)
    (E11 : p11*p4 + p11 - p7*p8 = 0)
    (E12 : -p12*p7 + p15*p4 + p15 = 0)
    (E15 : p1*p10 - p2*p9 - p6 = 0)
    (E19 : p2 - p3 = 0)
    (E20 : p1*p11 - p3*p9 + p6 - p7 = 0)
    (E28 : 2*p4 = 0)
    (E36 : p1 = 0) :
    False := by
  have hs : p3 = 0 := by linear_combination (1) * E9
  subst p3
  have hs : p2 = 0 := by linear_combination (1) * E19
  subst p2
  have hs : p1 = 0 := by linear_combination (1) * E36
  subst p1
  have hs : p6 = 0 := by linear_combination (-1) * E15
  subst p6
  have hs : p7 = 0 := by linear_combination (-1) * E20
  subst p7
  have hs : p4 = 0 := by linear_combination (1/2) * E28
  subst p4
  have hs : p11 = 0 := by linear_combination (1) * E11
  subst p11
  have hs : p15 = 0 := by linear_combination (1) * E12
  subst p15
  exact hdet (by linear_combination 0)

theorem N_L17_L21 (h : Iso4 tL17 tL21) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_L17_L21  (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) (-1) * congrFun (hb 0 1) 0)

theorem S_L17_L22 (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E9 : p3 = 0)
    (E11 : -p0*p15 + p11*p4 + p11 + p12*p3 - p7*p8 = 0)
    (E12 : -p12*p7 + p15*p4 + p15 = 0)
    (E15 : p1*p10 - p2*p9 - p6 = 0)
    (E19 : p2 - p3 = 0)
    (E20 : p1*p11 - p3*p9 + p6 - p7 = 0)
    (E28 : 2*p4 = 0)
    (E36 : p1 = 0) :
    False := by
  have hs : p3 = 0 := by linear_combination (1) * E9
  subst p3
  have hs : p2 = 0 := by linear_combination (1) * E19
  subst p2
  have hs : p1 = 0 := by linear_combination (1) * E36
  subst p1
  have hs : p6 = 0 := by linear_combination (-1) * E15
  subst p6
  have hs : p7 = 0 := by linear_combination (-1) * E20
  subst p7
  have hs : p4 = 0 := by linear_combination (1/2) * E28
  subst p4
  have hs : p15 = 0 := by linear_combination (1) * E12
  subst p15
  have hs : p11 = 0 := by linear_combination (1) * E11
  subst p11
  exact hdet (by linear_combination 0)

theorem N_L17_L22 (h : Iso4 tL17 tL22) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_L17_L22  (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) (-1) * congrFun (hb 0 1) 0)

theorem S_L17_L23 (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E9 : p3 = 0)
    (E15 : p1*p10 - p2*p9 - p6 = 0)
    (E19 : p2 - p3 = 0)
    (E20 : p1*p11 - p3*p9 + p6 - p7 = 0)
    (E32 : -p10 = 0)
    (E34 : -p11 = 0)
    (E36 : p1 = 0) :
    False := by
  have hs : p3 = 0 := by linear_combination (1) * E9
  subst p3
  have hs : p2 = 0 := by linear_combination (1) * E19
  subst p2
  have hs : p1 = 0 := by linear_combination (1) * E36
  subst p1
  have hs : p6 = 0 := by linear_combination (-1) * E15
  subst p6
  have hs : p7 = 0 := by linear_combination (-1) * E20
  subst p7
  have hs : p10 = 0 := by linear_combination (-1) * E32
  subst p10
  have hs : p11 = 0 := by linear_combination (-1) * E34
  subst p11
  exact hdet (by linear_combination 0)

theorem N_L17_L23 (h : Iso4 tL17 tL23) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_L17_L23  (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 1, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 0 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 0 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) (-1) * congrFun (hb 0 1) 0)

theorem S_L17_Bt (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E11 : p0*p11 + p0*p7 - p3*p4 - p3*p8 + p7 = 0)
    (E12 : p0*p11 + p11 - p3*p8 = 0)
    (E13 : 2*p0*p15 - 2*p12*p3 + p15 = 0)
    (E21 : p1*p11 + p1*p7 - p3*p5 - p3*p9 + p6 - p7 = 0)
    (E30 : 4*p0 = 0)
    (E32 : 4*p2 = 0)
    (E33 : 4*p3 = 0) :
    False := by
  have hs : p0 = 0 := by linear_combination (1/4) * E30
  subst p0
  have hs : p2 = 0 := by linear_combination (1/4) * E32
  subst p2
  have hs : p3 = 0 := by linear_combination (1/4) * E33
  subst p3
  have hs : p7 = 0 := by linear_combination (1) * E11
  subst p7
  have hs : p11 = 0 := by linear_combination (1) * E12
  subst p11
  have hs : p6 = 0 := by linear_combination (1) * E21
  subst p6
  have hs : p15 = 0 := by linear_combination (1) * E13
  subst p15
  exact hdet (by linear_combination 0)

theorem N_L17_Bt (h : Iso4 tL17 tBt) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_L17_Bt  (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 3)

theorem S_L17_A0 (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E13 : p11*p12 - p15*p8 + p15 = 0)
    (E23 : p11*p13 + p14 - p15*p9 - p15 = 0)
    (E30 : -2*p8 = 0)
    (E34 : p10 = 0)
    (E35 : -p6 = 0)
    (E36 : p11 = 0)
    (E37 : -p7 = 0) :
    False := by
  have hs : p10 = 0 := by linear_combination (1) * E34
  subst p10
  have hs : p6 = 0 := by linear_combination (-1) * E35
  subst p6
  have hs : p11 = 0 := by linear_combination (1) * E36
  subst p11
  have hs : p7 = 0 := by linear_combination (-1) * E37
  subst p7
  have hs : p8 = 0 := by linear_combination (-1/2) * E30
  subst p8
  have hs : p15 = 0 := by linear_combination (1) * E13
  subst p15
  have hs : p14 = 0 := by linear_combination (1) * E23
  subst p14
  exact hdet (by linear_combination 0)

theorem N_L17_A0 (h : Iso4 tL17 (A4 0)) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_L17_A0  (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 1, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 1, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))

theorem S_L18_L21 (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E9 : p1 + p3 = 0)
    (E11 : p11*p4 + p11 - p7*p8 + p9 = 0)
    (E15 : p1*p10 - p2*p9 - p6 = 0)
    (E20 : p1*p11 - p3*p9 + p6 - p7 = 0)
    (E22 : -p13*p7 + p14 + p15*p5 - p15 = 0)
    (E28 : 2*p4 = 0)
    (E29 : 2*p5 - 2 = 0)
    (E32 : -p10 = 0)
    (E33 : p2 = 0)
    (E36 : p1 = 0) :
    False := by
  have hs : p2 = 0 := by linear_combination (1) * E33
  subst p2
  have hs : p1 = 0 := by linear_combination (1) * E36
  subst p1
  have hs : p3 = 0 := by linear_combination (1) * E9
  subst p3
  have hs : p6 = 0 := by linear_combination (-1) * E15
  subst p6
  have hs : p7 = 0 := by linear_combination (-1) * E20
  subst p7
  have hs : p4 = 0 := by linear_combination (1/2) * E28
  subst p4
  have hs : p10 = 0 := by linear_combination (-1) * E32
  subst p10
  have hs : p9 = -p11 := by linear_combination (1) * E11
  subst p9
  have hs : p5 = 1 := by linear_combination (1/2) * E29
  subst p5
  have hs : p14 = 0 := by linear_combination (1) * E22
  subst p14
  exact hdet (by linear_combination 0)

theorem N_L18_L21 (h : Iso4 tL18 tL21) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_L18_L21  (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 1, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 0 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 1, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) (-1) * congrFun (hb 0 1) 0)

theorem S_L18_L22 (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E9 : p1 + p3 = 0)
    (E15 : p1*p10 - p2*p9 - p6 = 0)
    (E20 : p1*p11 - p3*p9 + p6 - p7 = 0)
    (E22 : -p13*p7 + p14 + p15*p5 - p15 = 0)
    (E28 : 2*p4 = 0)
    (E29 : 2*p5 - 2 = 0)
    (E32 : -p10 = 0)
    (E33 : p2 = 0)
    (E36 : p1 = 0) :
    False := by
  have hs : p2 = 0 := by linear_combination (1) * E33
  subst p2
  have hs : p1 = 0 := by linear_combination (1) * E36
  subst p1
  have hs : p3 = 0 := by linear_combination (1) * E9
  subst p3
  have hs : p6 = 0 := by linear_combination (-1) * E15
  subst p6
  have hs : p7 = 0 := by linear_combination (-1) * E20
  subst p7
  have hs : p4 = 0 := by linear_combination (1/2) * E28
  subst p4
  have hs : p10 = 0 := by linear_combination (-1) * E32
  subst p10
  have hs : p5 = 1 := by linear_combination (1/2) * E29
  subst p5
  have hs : p14 = 0 := by linear_combination (1) * E22
  subst p14
  exact hdet (by linear_combination 0)

theorem N_L18_L22 (h : Iso4 tL18 tL22) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_L18_L22  (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 1, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 0 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 1, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) (-1) * congrFun (hb 0 1) 0)

theorem S_L18_L23 (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E9 : p1 + p3 = 0)
    (E15 : p1*p10 - p2*p9 - p6 = 0)
    (E20 : p1*p11 - p3*p9 + p6 - p7 = 0)
    (E22 : -p1*p15 + p13*p3 - p13*p7 + p14 + p15*p5 - p15 = 0)
    (E29 : -p1 + 2*p5 - 2 = 0)
    (E32 : -p10 = 0)
    (E33 : p2 = 0)
    (E36 : p1 = 0) :
    False := by
  have hs : p2 = 0 := by linear_combination (1) * E33
  subst p2
  have hs : p1 = 0 := by linear_combination (1) * E36
  subst p1
  have hs : p3 = 0 := by linear_combination (1) * E9
  subst p3
  have hs : p6 = 0 := by linear_combination (-1) * E15
  subst p6
  have hs : p7 = 0 := by linear_combination (-1) * E20
  subst p7
  have hs : p10 = 0 := by linear_combination (-1) * E32
  subst p10
  have hs : p5 = 1 := by linear_combination (1/2) * E29
  subst p5
  have hs : p14 = 0 := by linear_combination (1) * E22
  subst p14
  exact hdet (by linear_combination 0)

theorem N_L18_L23 (h : Iso4 tL18 tL23) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_L18_L23  (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 1, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 0 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 1, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) (-1) * congrFun (hb 0 1) 0)

theorem S_L18_Bt (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E11 : p0*p11 + p0*p7 - p3*p4 - p3*p8 + p5 + p7 = 0)
    (E12 : p0*p11 + p11 - p3*p8 + p9 = 0)
    (E23 : 2*p1*p15 - 2*p13*p3 + p14 - p15 = 0)
    (E30 : 4*p0 = 0)
    (E31 : 4*p1 - 2 = 0)
    (E32 : 4*p2 = 0)
    (E33 : 4*p3 = 0)
    (E34 : -2*p10 = 0)
    (E35 : 2*p6 = 0) :
    False := by
  have hs : p0 = 0 := by linear_combination (1/4) * E30
  subst p0
  have hs : p2 = 0 := by linear_combination (1/4) * E32
  subst p2
  have hs : p3 = 0 := by linear_combination (1/4) * E33
  subst p3
  have hs : p6 = 0 := by linear_combination (1/2) * E35
  subst p6
  have hs : p10 = 0 := by linear_combination (-1/2) * E34
  subst p10
  have hs : p5 = -p7 := by linear_combination (1) * E11
  subst p5
  have hs : p9 = -p11 := by linear_combination (1) * E12
  subst p9
  have hs : p1 = 1/2 := by linear_combination (1/4) * E31
  subst p1
  have hs : p14 = 0 := by linear_combination (1) * E23
  subst p14
  exact hdet (by linear_combination 0)

theorem N_L18_Bt (h : Iso4 tL18 tBt) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_L18_Bt  (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 1, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 1, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))

theorem S_L18_A0 (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E14 : -p11*p4 + p7*p8 + 1 = 0)
    (E30 : -2*p8 = 0)
    (E33 : -2*p11 = 0)
    (E34 : p10 = 0)
    (E35 : -p6 = 0) :
    False := by
  have hs : p10 = 0 := by linear_combination (1) * E34
  subst p10
  have hs : p6 = 0 := by linear_combination (-1) * E35
  subst p6
  have hs : p8 = 0 := by linear_combination (-1/2) * E30
  subst p8
  have hs : p11 = 0 := by linear_combination (-1/2) * E33
  subst p11
  have hc : (1 : ℂ) = 0 := by linear_combination (1) * E14
  norm_num at hc

theorem N_L18_A0 (h : Iso4 tL18 (A4 0)) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_L18_A0  (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hw 0 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 1, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 1, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))

theorem S_L21_L22 (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E1 : -p0*p13 + p1*p12 + p4*p9 - p5*p8 = 0)
    (E2 : -p12*p5 + p13*p4 = 0)
    (E5 : p0*p10 - p2*p8 - p5 = 0)
    (E6 : -p0*p14 + p10*p4 + p12*p2 - p6*p8 - p9 = 0)
    (E7 : -p12*p6 - p13 + p14*p4 = 0)
    (E10 : -p0*p15 + p11*p4 + p12*p3 - p7*p8 = 0)
    (E14 : p1*p10 - p2*p9 - p6 = 0)
    (E19 : p1*p11 - p3*p9 - p7 = 0)
    (E27 : 2*p4 = 0)
    (E28 : 2*p5 - 2 = 0)
    (E31 : -p9 = 0)
    (E32 : p1 = 0)
    (E33 : -p11 = 0)
    (E34 : p3 = 0)
    (E36 : p2 = 0) :
    False := by
  have hs : p1 = 0 := by linear_combination (1) * E32
  subst p1
  have hs : p3 = 0 := by linear_combination (1) * E34
  subst p3
  have hs : p2 = 0 := by linear_combination (1) * E36
  subst p2
  have hs : p6 = 0 := by linear_combination (-1) * E14
  subst p6
  have hs : p7 = 0 := by linear_combination (-1) * E19
  subst p7
  have hs : p9 = 0 := by linear_combination (-1) * E31
  subst p9
  have hs : p4 = 0 := by linear_combination (1/2) * E27
  subst p4
  have hs : p13 = 0 := by linear_combination (-1) * E7
  subst p13
  have hs : p11 = 0 := by linear_combination (-1) * E33
  subst p11
  have hs : p5 = 1 := by linear_combination (1/2) * E28
  subst p5
  have hs : p8 = 0 := by linear_combination (-1) * E1
  subst p8
  have hs : p12 = 0 := by linear_combination (-1) * E2
  subst p12
  have nz0 : p0 ≠ 0 := by
    intro h0; have hc : (1 : ℂ) = 0 := by linear_combination (-1) * E5 + (p10) * h0
    norm_num at hc
  have nz1 : p10 ≠ 0 := by
    intro h0; have hc : (1 : ℂ) = 0 := by linear_combination (-1) * E5 + (p0) * h0
    norm_num at hc
  have hz : p14 = 0 := by
    by_contra hne; have hm : p0*p14 = 0 := by linear_combination (-1) * E6
    simp [hne, nz0] at hm
  subst p14
  have hz : p15 = 0 := by
    by_contra hne; have hm : p0*p15 = 0 := by linear_combination (-1) * E10
    simp [hne, nz0] at hm
  subst p15
  exact hdet (by linear_combination 0)

theorem N_L21_L22 (h : Iso4 tL21 tL22) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_L21_L22  (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 1) 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 1) 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 2) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 2) 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 2) 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 1, 0, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 0 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 1, 0, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 0 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) (-1) * congrFun (hb 1 2) 0)

theorem S_L21_L23 (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E1 : p4*p9 - p5*p8 = 0)
    (E2 : -p0*p13 + p1*p12 - p12*p5 + p13*p4 = 0)
    (E5 : p0*p10 - p2*p8 - p5 = 0)
    (E7 : -p0*p14 + p12*p2 - p12*p6 - p13 + p14*p4 = 0)
    (E11 : -p0*p15 + p12*p3 - p12*p7 + p15*p4 = 0)
    (E14 : p1*p10 - p2*p9 - p6 = 0)
    (E19 : p1*p11 - p3*p9 - p7 = 0)
    (E27 : -p0 + 2*p4 = 0)
    (E28 : -p1 + 2*p5 - 2 = 0)
    (E31 : -p9 = 0)
    (E32 : p1 = 0)
    (E33 : -p11 = 0)
    (E34 : p3 = 0)
    (E36 : p2 = 0) :
    False := by
  have hs : p1 = 0 := by linear_combination (1) * E32
  subst p1
  have hs : p3 = 0 := by linear_combination (1) * E34
  subst p3
  have hs : p2 = 0 := by linear_combination (1) * E36
  subst p2
  have hs : p6 = 0 := by linear_combination (-1) * E14
  subst p6
  have hs : p7 = 0 := by linear_combination (-1) * E19
  subst p7
  have hs : p9 = 0 := by linear_combination (-1) * E31
  subst p9
  have hs : p11 = 0 := by linear_combination (-1) * E33
  subst p11
  have hs : p5 = 1 := by linear_combination (1/2) * E28
  subst p5
  have hs : p8 = 0 := by linear_combination (-1) * E1
  subst p8
  have hs : p0 = 2*p4 := by linear_combination (-1) * E27
  subst p0
  have hs : p12 = -p13*p4 := by linear_combination (-1) * E2
  subst p12
  have hs : p13 = -p14*p4 := by linear_combination (-1) * E7
  subst p13
  have nz0 : p4 ≠ 0 := by
    intro h0; have hc : (1 : ℂ) = 0 := by linear_combination (-1) * E5 + (2*p10) * h0
    norm_num at hc
  have nz1 : p10 ≠ 0 := by
    intro h0; have hc : (1 : ℂ) = 0 := by linear_combination (-1) * E5 + (2*p4) * h0
    norm_num at hc
  have hz : p15 = 0 := by
    by_contra hne; have hm : p15*p4 = 0 := by linear_combination (-1) * E11
    simp [hne, nz0] at hm
  subst p15
  exact hdet (by linear_combination 0)

theorem N_L21_L23 (h : Iso4 tL21 tL23) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_L21_L23  (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 1) 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 1) 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 2) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 2) 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 1, 0, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 0 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 1, 0, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 0 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) (-1) * congrFun (hb 1 2) 0)

theorem S_L21_Bt (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E6 : p0*p10 + p0*p6 - p2*p4 - p2*p8 - p5 = 0)
    (E7 : p0*p10 - p2*p8 - p9 = 0)
    (E8 : 2*p0*p14 - 2*p12*p2 - p13 = 0)
    (E20 : p11*p5 - p3 - p7*p9 = 0)
    (E30 : 4*p0 = 0)
    (E31 : 4*p1 - 2 = 0)
    (E32 : 4*p2 = 0)
    (E36 : -2*p11 = 0)
    (E37 : 2*p7 = 0)
    (E42 : 6*p1^2 + 2*p9^2 - 2 = 0) :
    False := by
  have hs : p0 = 0 := by linear_combination (1/4) * E30
  subst p0
  have hs : p2 = 0 := by linear_combination (1/4) * E32
  subst p2
  have hs : p5 = 0 := by linear_combination (-1) * E6
  subst p5
  have hs : p9 = 0 := by linear_combination (-1) * E7
  subst p9
  have hs : p3 = 0 := by linear_combination (-1) * E20
  subst p3
  have hs : p13 = 0 := by linear_combination (-1) * E8
  subst p13
  have hs : p7 = 0 := by linear_combination (1/2) * E37
  subst p7
  have hs : p11 = 0 := by linear_combination (-1/2) * E36
  subst p11
  have hs : p1 = 1/2 := by linear_combination (1/4) * E31
  subst p1
  have hc : (-1/2 : ℂ) = 0 := by linear_combination (1) * E42
  norm_num at hc

theorem N_L21_Bt (h : Iso4 tL21 tBt) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_L21_Bt  (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 2) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 2) 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 2) 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hq 1 1)

theorem S_L21_A0 (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E31 : -2*p9 - 2 = 0)
    (E34 : p9 = 0) :
    False := by
  have hs : p9 = 0 := by linear_combination (1) * E34
  subst p9
  have hc : (-2 : ℂ) = 0 := by linear_combination (1) * E31
  norm_num at hc

theorem N_L21_A0 (h : Iso4 tL21 (A4 0)) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_L21_A0  (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 1, 0, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))

theorem S_L22_L23 (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E9 : p2 = 0)
    (E11 : p10 + p11*p4 - p7*p8 = 0)
    (E15 : p1*p10 - p2*p9 - p6 = 0)
    (E20 : p1*p11 - p3*p9 - p7 = 0)
    (E32 : -p9 = 0)
    (E33 : p1 = 0)
    (E34 : -p11 = 0)
    (E35 : p3 = 0) :
    False := by
  have hs : p2 = 0 := by linear_combination (1) * E9
  subst p2
  have hs : p1 = 0 := by linear_combination (1) * E33
  subst p1
  have hs : p3 = 0 := by linear_combination (1) * E35
  subst p3
  have hs : p6 = 0 := by linear_combination (-1) * E15
  subst p6
  have hs : p7 = 0 := by linear_combination (-1) * E20
  subst p7
  have hs : p9 = 0 := by linear_combination (-1) * E32
  subst p9
  have hs : p11 = 0 := by linear_combination (-1) * E34
  subst p11
  have hs : p10 = 0 := by linear_combination (1) * E11
  subst p10
  exact hdet (by linear_combination 0)

theorem N_L22_L23 (h : Iso4 tL22 tL23) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_L22_L23  (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 1, 0, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 0 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 1, 0, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 0 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))

theorem S_L22_Bt (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E6 : p0*p10 + p0*p6 - p2*p4 - p2*p8 - p5 = 0)
    (E7 : p0*p10 - p2*p8 - p9 = 0)
    (E9 : 2*p10*p4 - 2*p6*p8 - 1 = 0)
    (E11 : p0*p11 + p0*p7 - p3*p4 - p3*p8 + p6 = 0)
    (E12 : p0*p11 + p10 - p3*p8 = 0)
    (E20 : p11*p5 - p3 - p7*p9 = 0)
    (E30 : 4*p0 = 0)
    (E32 : 4*p2 = 0) :
    False := by
  have hs : p0 = 0 := by linear_combination (1/4) * E30
  subst p0
  have hs : p2 = 0 := by linear_combination (1/4) * E32
  subst p2
  have hs : p5 = 0 := by linear_combination (-1) * E6
  subst p5
  have hs : p9 = 0 := by linear_combination (-1) * E7
  subst p9
  have hs : p3 = 0 := by linear_combination (-1) * E20
  subst p3
  have hs : p6 = 0 := by linear_combination (1) * E11
  subst p6
  have hs : p10 = 0 := by linear_combination (1) * E12
  subst p10
  have hc : (-1 : ℂ) = 0 := by linear_combination (1) * E9
  norm_num at hc

theorem N_L22_Bt (h : Iso4 tL22 tBt) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_L22_Bt  (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 2) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 2) 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hw 0 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 2)

theorem S_L22_A0 (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E31 : -2*p9 - 2 = 0)
    (E34 : p9 = 0) :
    False := by
  have hs : p9 = 0 := by linear_combination (1) * E34
  subst p9
  have hc : (-2 : ℂ) = 0 := by linear_combination (1) * E31
  norm_num at hc

theorem N_L22_A0 (h : Iso4 tL22 (A4 0)) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_L22_A0  (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 1, 0, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))

theorem S_L23_Bt (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E13 : 2*p0*p15 - 2*p12*p3 + p15 = 0)
    (E30 : 4*p0 + 1 = 0)
    (E32 : 4*p2 = 0)
    (E33 : 4*p3 = 0)
    (E34 : -2*p9 = 0)
    (E35 : 2*p5 = 0)
    (E36 : -2*p11 = 0)
    (E37 : 2*p7 = 0) :
    False := by
  have hs : p2 = 0 := by linear_combination (1/4) * E32
  subst p2
  have hs : p3 = 0 := by linear_combination (1/4) * E33
  subst p3
  have hs : p5 = 0 := by linear_combination (1/2) * E35
  subst p5
  have hs : p7 = 0 := by linear_combination (1/2) * E37
  subst p7
  have hs : p9 = 0 := by linear_combination (-1/2) * E34
  subst p9
  have hs : p11 = 0 := by linear_combination (-1/2) * E36
  subst p11
  have hs : p0 = -1/4 := by linear_combination (1/4) * E30
  subst p0
  have hs : p15 = 0 := by linear_combination (2) * E13
  subst p15
  exact hdet (by linear_combination 0)

theorem N_L23_Bt (h : Iso4 tL23 tBt) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_L23_Bt  (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 1, 0, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 1, 0, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))

theorem S_L23_A0 (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E31 : -2*p9 - 2 = 0)
    (E34 : p9 = 0) :
    False := by
  have hs : p9 = 0 := by linear_combination (1) * E34
  subst p9
  have hc : (-2 : ℂ) = 0 := by linear_combination (1) * E31
  norm_num at hc

theorem N_L23_A0 (h : Iso4 tL23 (A4 0)) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_L23_A0  (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 1, 0, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))

theorem S_Bt_A0 (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E30 : -2*p8 - 4 = 0)
    (E34 : p8 = 0) :
    False := by
  have hs : p8 = 0 := by linear_combination (1) * E34
  subst p8
  have hc : (-4 : ℂ) = 0 := by linear_combination (1) * E30
  norm_num at hc

theorem N_Bt_A0 (h : Iso4 tBt (A4 0)) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_Bt_A0  (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![1, 0, 0, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))

theorem S_E0_L12 (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E1 : p0*p5 - p1*p4 - p5 = 0)
    (E6 : -p0*p14 + p10*p4 + p12*p2 - p6*p8 = 0)
    (E10 : -p0*p15 + p11*p4 + p12*p3 - p7*p8 = 0)
    (E14 : p1*p6 - p2*p5 - p6 = 0)
    (E19 : p1*p7 - p3*p5 - p7 = 0)
    (E28 : p1 + 2*p5 - 2 = 0)
    (E32 : p2 = 0)
    (E34 : p3 = 0)
    (E35 : p1 = 0)
    (E39 : p0*p1 + 2*p4*p5 = 0) :
    False := by
  have hs : p2 = 0 := by linear_combination (1) * E32
  subst p2
  have hs : p3 = 0 := by linear_combination (1) * E34
  subst p3
  have hs : p1 = 0 := by linear_combination (1) * E35
  subst p1
  have hs : p6 = 0 := by linear_combination (-1) * E14
  subst p6
  have hs : p7 = 0 := by linear_combination (-1) * E19
  subst p7
  have hs : p5 = 1 := by linear_combination (1/2) * E28
  subst p5
  have hs : p4 = 0 := by linear_combination (1/2) * E39
  subst p4
  have hs : p0 = 1 := by linear_combination (1) * E1
  subst p0
  have hs : p14 = 0 := by linear_combination (-1) * E6
  subst p14
  have hs : p15 = 0 := by linear_combination (-1) * E10
  subst p15
  exact hdet (by linear_combination 0)

theorem N_E0_L12 (h : Iso4 (E4 0) tL12) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_E0_L12  (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 1) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 2) 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 1, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) (-1) * congrFun (hb 0 1) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hq 0 1)

theorem S_E_C (a : ℂ) (b : ℂ) (u : ℂ) (hinv : (b + 1) * u = 1) (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E0 : -p1 + p4*p9 - p5*p8 = 0)
    (E15 : p10*p5 - p2 - p6*p9 = 0)
    (E20 : p11*p5 - p3 - p7*p9 = 0)
    (E34 : -b*p10 - p10 = 0)
    (E35 : b*p6 + p6 = 0)
    (E36 : -b*p11 - p11 = 0)
    (E37 : b*p7 + p7 = 0) :
    False := by
  have hs : p1 = p4*p9 - p5*p8 := by linear_combination (-1) * E0
  subst p1
  have hs : p2 = p10*p5 - p6*p9 := by linear_combination (-1) * E15
  subst p2
  have hs : p3 = p11*p5 - p7*p9 := by linear_combination (-1) * E20
  subst p3
  have hs : p6 = 0 := by linear_combination (u) * E35 + (-p6) * hinv
  subst p6
  have hs : p7 = 0 := by linear_combination (u) * E37 + (-p7) * hinv
  subst p7
  have hs : p10 = 0 := by linear_combination (-u) * E34 + (-p10) * hinv
  subst p10
  have hs : p11 = 0 := by linear_combination (-u) * E36 + (-p11) * hinv
  subst p11
  exact hdet (by linear_combination 0)

theorem N_E_C (a : ℂ) (b : ℂ) (hf : (b + 1) ≠ 0) (h : Iso4 (E4 a) (C4 b)) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_E_C a b _ (mul_inv_cancel₀ hf) (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 1) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 1, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 1, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))

theorem S_L12_C (b : ℂ) (u : ℂ) (hinv : (b + 1) * u = 1) (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E0 : -p1 + p4*p9 - p5*p8 = 0)
    (E10 : p11*p4 + p2 - p7*p8 = 0)
    (E11 : p0*p7 - p3*p4 + p6 = 0)
    (E12 : b*p0*p11 - b*p3*p8 + p10 = 0)
    (E13 : b*p0*p15 - b*p12*p3 + p0*p15 - p12*p3 + p14 = 0)
    (E20 : p11*p5 - p3 - p7*p9 = 0)
    (E36 : -b*p11 - p11 = 0)
    (E37 : b*p7 + p7 = 0) :
    False := by
  have hs : p6 = -p0*p7 + p3*p4 := by linear_combination (1) * E11
  subst p6
  have hs : p1 = p4*p9 - p5*p8 := by linear_combination (-1) * E0
  subst p1
  have hs : p2 = -p11*p4 + p7*p8 := by linear_combination (1) * E10
  subst p2
  have hs : p3 = p11*p5 - p7*p9 := by linear_combination (-1) * E20
  subst p3
  have hs : p10 = -b*p0*p11 + b*p11*p5*p8 - b*p7*p8*p9 := by linear_combination (1) * E12
  subst p10
  have hs : p14 = -b*p0*p15 + b*p11*p12*p5 - b*p12*p7*p9 - p0*p15 + p11*p12*p5 - p12*p7*p9 := by linear_combination (1) * E13
  subst p14
  have hs : p7 = 0 := by linear_combination (u) * E37 + (-p7) * hinv
  subst p7
  have hs : p11 = 0 := by linear_combination (-u) * E36 + (-p11) * hinv
  subst p11
  exact hdet (by linear_combination 0)

theorem N_L12_C (b : ℂ) (hf : (b + 1) ≠ 0) (h : Iso4 tL12 (C4 b)) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_L12_C b _ (mul_inv_cancel₀ hf) (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 1) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))

theorem S_L17_C (b : ℂ) (u : ℂ) (hinv : (b + 1) * u = 1) (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E0 : -p1 + p4*p9 - p5*p8 = 0)
    (E10 : p11*p4 + p3 - p7*p8 = 0)
    (E15 : p10*p5 - p2 - p6*p9 = 0)
    (E21 : p1*p7 - p3*p5 + p6 - p7 = 0)
    (E22 : b*p1*p11 - b*p3*p9 + p10 - p11 = 0)
    (E23 : b*p1*p15 - b*p13*p3 + p1*p15 - p13*p3 + p14 - p15 = 0)
    (E36 : -b*p11 - p11 = 0)
    (E37 : b*p7 + p7 = 0) :
    False := by
  have hs : p1 = p4*p9 - p5*p8 := by linear_combination (-1) * E0
  subst p1
  have hs : p3 = -p11*p4 + p7*p8 := by linear_combination (1) * E10
  subst p3
  have hs : p2 = p10*p5 - p6*p9 := by linear_combination (-1) * E15
  subst p2
  have hs : p6 = -p11*p4*p5 - p4*p7*p9 + 2*p5*p7*p8 + p7 := by linear_combination (1) * E21
  subst p6
  have hs : p10 = -2*b*p11*p4*p9 + b*p11*p5*p8 + b*p7*p8*p9 + p11 := by linear_combination (1) * E22
  subst p10
  have hs : p14 = -b*p11*p13*p4 + b*p13*p7*p8 - b*p15*p4*p9 + b*p15*p5*p8 - p11*p13*p4 + p13*p7*p8 - p15*p4*p9 + p15*p5*p8 + p15 := by linear_combination (1) * E23
  subst p14
  have hs : p7 = 0 := by linear_combination (u) * E37 + (-p7) * hinv
  subst p7
  have hs : p11 = 0 := by linear_combination (-u) * E36 + (-p11) * hinv
  subst p11
  exact hdet (by linear_combination 0)

theorem N_L17_C (b : ℂ) (hf : (b + 1) ≠ 0) (h : Iso4 tL17 (C4 b)) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_L17_C b _ (mul_inv_cancel₀ hf) (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 1) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))

theorem S_L22_C (b : ℂ) (u : ℂ) (hinv : (b + 1) * u = 1) (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E5 : -p1 + p10*p4 - p6*p8 = 0)
    (E6 : p0*p6 - p2*p4 - p5 = 0)
    (E7 : b*p0*p10 - b*p2*p8 - p9 = 0)
    (E8 : b*p0*p14 - b*p12*p2 + p0*p14 - p12*p2 - p13 = 0)
    (E10 : p11*p4 + p2 - p7*p8 = 0)
    (E11 : p0*p7 - p3*p4 + p6 = 0)
    (E12 : b*p0*p11 - b*p3*p8 + p10 = 0)
    (E13 : b*p0*p15 - b*p12*p3 + p0*p15 - p12*p3 + p14 = 0)
    (E20 : p11*p5 - p3 - p7*p9 = 0)
    (E36 : -b*p11 - p11 = 0)
    (E37 : b*p7 + p7 = 0) :
    False := by
  have hs : p5 = p0*p6 - p2*p4 := by linear_combination (-1) * E6
  subst p5
  have hs : p6 = -p0*p7 + p3*p4 := by linear_combination (1) * E11
  subst p6
  have hs : p2 = -p11*p4 + p7*p8 := by linear_combination (1) * E10
  subst p2
  have hs : p10 = -b*p0*p11 + b*p3*p8 := by linear_combination (1) * E12
  subst p10
  have hs : p14 = -b*p0*p15 + b*p12*p3 - p0*p15 + p12*p3 := by linear_combination (1) * E13
  subst p14
  have hs : p1 = -b*p0*p11*p4 + b*p3*p4*p8 + p0*p7*p8 - p3*p4*p8 := by linear_combination (-1) * E5
  subst p1
  have hs : p9 = -b^2*p0^2*p11 + b^2*p0*p3*p8 + b*p11*p4*p8 - b*p7*p8^2 := by linear_combination (-1) * E7
  subst p9
  have hs : p13 = -b^2*p0^2*p15 + b^2*p0*p12*p3 - 2*b*p0^2*p15 + 2*b*p0*p12*p3 + b*p11*p12*p4 - b*p12*p7*p8 - p0^2*p15 + p0*p12*p3 + p11*p12*p4 - p12*p7*p8 := by linear_combination (-1) * E8
  subst p13
  have hs : p7 = 0 := by linear_combination (u) * E37 + (-p7) * hinv
  subst p7
  have hs : p11 = 0 := by linear_combination (-u) * E36 + (-p11) * hinv
  subst p11
  have hs : p3 = 0 := by linear_combination (-1) * E20
  subst p3
  exact hdet (by linear_combination 0)

theorem N_L22_C (b : ℂ) (hf : (b + 1) ≠ 0) (h : Iso4 tL22 (C4 b)) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_L22_C b _ (mul_inv_cancel₀ hf) (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 2) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 2) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 2) 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 2) 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))

theorem S_L23_C (b : ℂ) (u : ℂ) (hinv : (b + 1) * u = 1) (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E5 : -p1 + p10*p4 - p6*p8 = 0)
    (E6 : p0*p6 - p2*p4 - p5 = 0)
    (E7 : b*p0*p10 - b*p2*p8 - p9 = 0)
    (E8 : b*p0*p14 - b*p12*p2 + p0*p14 - p12*p2 - p13 = 0)
    (E10 : p11*p4 + p3 - p7*p8 = 0)
    (E13 : b*p0*p15 - b*p12*p3 + p0*p15 - p12*p3 + p15 = 0)
    (E30 : 2*b*p0 + 2*p0 + 1 = 0)
    (E32 : 2*b*p2 + 2*p2 = 0)
    (E36 : -b*p11 - p11 = 0)
    (E37 : b*p7 + p7 = 0) :
    False := by
  have hs : p5 = p0*p6 - p2*p4 := by linear_combination (-1) * E6
  subst p5
  have hs : p3 = -p11*p4 + p7*p8 := by linear_combination (1) * E10
  subst p3
  have hs : p1 = p10*p4 - p6*p8 := by linear_combination (-1) * E5
  subst p1
  have hs : p9 = b*p0*p10 - b*p2*p8 := by linear_combination (-1) * E7
  subst p9
  have hs : p13 = b*p0*p14 - b*p12*p2 + p0*p14 - p12*p2 := by linear_combination (-1) * E8
  subst p13
  have hs : p7 = 0 := by linear_combination (u) * E37 + (-p7) * hinv
  subst p7
  have hs : p11 = 0 := by linear_combination (-u) * E36 + (-p11) * hinv
  subst p11
  have hs : p2 = 0 := by linear_combination (u/2) * E32 + (-p2) * hinv
  subst p2
  have hs : p0 = -u/2 := by linear_combination (u/2) * E30 + (-p0) * hinv
  subst p0
  have hs : p15 = 0 := by linear_combination (2) * E13 + (p15) * hinv
  subst p15
  exact hdet (by linear_combination 0)

theorem N_L23_C (b : ℂ) (hf : (b + 1) ≠ 0) (h : Iso4 tL23 (C4 b)) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_L23_C b _ (mul_inv_cancel₀ hf) (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 2) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 2) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 2) 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 2) 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))

theorem S_A0_C (b : ℂ) (u : ℂ) (hinv : (b + 1) * u = 1) (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E0 : -p0 + p4*p9 - p5*p8 = 0)
    (E5 : -p0 - p1 + p10*p4 - p6*p8 = 0)
    (E8 : b*p0*p14 - b*p12*p2 + p0*p14 - p12*p2 - p12 - p13 = 0)
    (E15 : p10*p5 - p2 - p6*p9 = 0)
    (E25 : -p10*p7 + p11*p6 + p3 = 0)
    (E34 : -b*p8 - p8 = 0)
    (E35 : b*p4 + p4 = 0)
    (E37 : b*p7 + p7 = 0)
    (E40 : 2*b^2*p0*p2 + 2*b*p0*p2 - b*p10*p4 - b*p6*p8 + 2*p0*p2 + p10*p4 + p6*p8 + 2 = 0) :
    False := by
  have hs : p0 = p4*p9 - p5*p8 := by linear_combination (-1) * E0
  subst p0
  have hs : p2 = p10*p5 - p6*p9 := by linear_combination (-1) * E15
  subst p2
  have hs : p3 = p10*p7 - p11*p6 := by linear_combination (1) * E25
  subst p3
  have hs : p1 = p10*p4 - p4*p9 + p5*p8 - p6*p8 := by linear_combination (-1) * E5
  subst p1
  have hs : p13 = -b*p10*p12*p5 + b*p12*p6*p9 + b*p14*p4*p9 - b*p14*p5*p8 - p10*p12*p5 + p12*p6*p9 - p12 + p14*p4*p9 - p14*p5*p8 := by linear_combination (-1) * E8
  subst p13
  have hs : p4 = 0 := by linear_combination (u) * E35 + (-p4) * hinv
  subst p4
  have hs : p7 = 0 := by linear_combination (u) * E37 + (-p7) * hinv
  subst p7
  have hs : p8 = 0 := by linear_combination (-u) * E34 + (-p8) * hinv
  subst p8
  have hc : (2 : ℂ) = 0 := by linear_combination (1) * E40
  norm_num at hc

theorem N_A0_C (b : ℂ) (hf : (b + 1) ≠ 0) (h : Iso4 (A4 0) (C4 b)) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_A0_C b _ (mul_inv_cancel₀ hf) (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 1) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 2) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 2) 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 2 3) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![1, 0, 0, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![1, 0, 0, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hq 0 2)

theorem S_C_L18 (a : ℂ) (u : ℂ) (hinv : (a) * u = 1) (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E1 : -p0*p13 + p0*p5 + p1*p12 - p1*p4 - p5 = 0)
    (E16 : -p1*p14 + p1*p6 + p13*p2 - p2*p5 - p4 = 0)
    (E17 : p10*p5 + p13*p6 - p14*p5 - p6*p9 - p8 = 0)
    (E30 : 2*p6 = 0)
    (E31 : 2*p7 = 0)
    (E32 : p12 - p4 = 0)
    (E33 : p0 = 0)
    (E35 : p15 - p7 = 0)
    (E36 : p3 = 0)
    (E38 : p1 = 0)
    (E39 : a*p2 = 0) :
    False := by
  have hs : p0 = 0 := by linear_combination (1) * E33
  subst p0
  have hs : p3 = 0 := by linear_combination (1) * E36
  subst p3
  have hs : p1 = 0 := by linear_combination (1) * E38
  subst p1
  have hs : p5 = 0 := by linear_combination (-1) * E1
  subst p5
  have hs : p6 = 0 := by linear_combination (1/2) * E30
  subst p6
  have hs : p8 = 0 := by linear_combination (-1) * E17
  subst p8
  have hs : p7 = 0 := by linear_combination (1/2) * E31
  subst p7
  have hs : p15 = 0 := by linear_combination (1) * E35
  subst p15
  have hs : p4 = p12 := by linear_combination (-1) * E32
  subst p4
  have hs : p12 = p13*p2 := by linear_combination (-1) * E16
  subst p12
  have hs : p2 = 0 := by linear_combination (u) * E39 + (-p2) * hinv
  subst p2
  exact hdet (by linear_combination 0)

theorem N_C_L18 (a : ℂ) (hf : (a) ≠ 0) (h : Iso4 (C4 a) tL18) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_C_L18 a _ (mul_inv_cancel₀ hf) (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 1) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![1, 0, 0, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 0 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![1, 0, 0, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 0 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) (-1) * congrFun (hb 0 1) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) (-1) * congrFun (hb 0 2) 0)

theorem S_C_L21 (a : ℂ) (u : ℂ) (hinv : (a) * u = 1) (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E1 : p0*p9 - p1*p8 - p5 = 0)
    (E16 : p1*p10 - p2*p9 - p4 = 0)
    (E18 : -p12 - p13*p6 + p14*p5 = 0)
    (E30 : 2*p6 = 0)
    (E31 : 2*p7 = 0)
    (E32 : -p8 = 0)
    (E33 : p0 = 0)
    (E34 : -p11 = 0)
    (E35 : p3 = 0)
    (E36 : p1 = 0)
    (E37 : a*p2 = 0) :
    False := by
  have hs : p0 = 0 := by linear_combination (1) * E33
  subst p0
  have hs : p3 = 0 := by linear_combination (1) * E35
  subst p3
  have hs : p1 = 0 := by linear_combination (1) * E36
  subst p1
  have hs : p5 = 0 := by linear_combination (-1) * E1
  subst p5
  have hs : p8 = 0 := by linear_combination (-1) * E32
  subst p8
  have hs : p6 = 0 := by linear_combination (1/2) * E30
  subst p6
  have hs : p12 = 0 := by linear_combination (-1) * E18
  subst p12
  have hs : p7 = 0 := by linear_combination (1/2) * E31
  subst p7
  have hs : p11 = 0 := by linear_combination (-1) * E34
  subst p11
  have hs : p4 = -p2*p9 := by linear_combination (-1) * E16
  subst p4
  have hs : p2 = 0 := by linear_combination (u) * E37 + (-p2) * hinv
  subst p2
  exact hdet (by linear_combination 0)

theorem N_C_L21 (a : ℂ) (hf : (a) ≠ 0) (h : Iso4 (C4 a) tL21) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_C_L21 a _ (mul_inv_cancel₀ hf) (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 1) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![1, 0, 0, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 0 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![1, 0, 0, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 0 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) (-1) * congrFun (hb 0 1) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) (-1) * congrFun (hb 0 2) 0)

theorem S_C_Bt (a : ℂ) (u : ℂ) (hinv : (a + 1) * u = 1) (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E16 : p1*p10 + p1*p6 - p2*p5 - p2*p9 - p4 = 0)
    (E17 : p1*p10 - p2*p9 - p8 = 0)
    (E18 : 2*p1*p14 - p12 - 2*p13*p2 = 0)
    (E30 : -2*a + 4*p0 - 2 = 0)
    (E31 : 4*p1 = 0)
    (E32 : 4*p2 = 0)
    (E33 : 4*p3 = 0)
    (E36 : -2*p11 = 0)
    (E37 : 2*p7 = 0)
    (E38 : -2*a^2 - 2*a + 6*p0^2 + 2*p8^2 - 2 = 0) :
    -a^2/2 + a - 1/2 = 0 := by
  have hs : p1 = 0 := by linear_combination (1/4) * E31
  subst p1
  have hs : p2 = 0 := by linear_combination (1/4) * E32
  subst p2
  have hs : p4 = 0 := by linear_combination (-1) * E16
  subst p4
  have hs : p8 = 0 := by linear_combination (-1) * E17
  subst p8
  have hs : p12 = 0 := by linear_combination (-1) * E18
  subst p12
  have hs : p3 = 0 := by linear_combination (1/4) * E33
  subst p3
  have hs : p7 = 0 := by linear_combination (1/2) * E37
  subst p7
  have hs : p11 = 0 := by linear_combination (-1/2) * E36
  subst p11
  have hs : p0 = a/2 + 1/2 := by linear_combination (1/4) * E30
  subst p0
  linear_combination (1) * E38

theorem N_C_Bt (a : ℂ) (hf : (a + 1) ≠ 0) (h : Iso4 (C4 a) tBt) : -a^2/2 + a - 1/2 = 0 := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_C_Bt a _ (mul_inv_cancel₀ hf) (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hq 0 0)

theorem S_C1_Bt (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E1 : p0*p5 + p0*p9 - p1*p4 - p1*p8 - p5 = 0)
    (E3 : 2*p0*p13 - 2*p1*p12 - p13 = 0)
    (E6 : p0*p10 + p0*p6 - p2*p4 - p2*p8 - p6 = 0)
    (E16 : p1*p10 + p1*p6 - p2*p5 - p2*p9 - p4 = 0)
    (E17 : p1*p10 - p2*p9 - p8 = 0)
    (E18 : 2*p1*p14 - p12 - 2*p13*p2 = 0)
    (E30 : 4*p0 - 4 = 0)
    (E31 : 4*p1 = 0)
    (E32 : 4*p2 = 0)
    (E33 : 4*p3 = 0)
    (E36 : -2*p11 = 0)
    (E37 : 2*p7 = 0) :
    False := by
  have hs : p1 = 0 := by linear_combination (1/4) * E31
  subst p1
  have hs : p2 = 0 := by linear_combination (1/4) * E32
  subst p2
  have hs : p4 = 0 := by linear_combination (-1) * E16
  subst p4
  have hs : p8 = 0 := by linear_combination (-1) * E17
  subst p8
  have hs : p12 = 0 := by linear_combination (-1) * E18
  subst p12
  have hs : p3 = 0 := by linear_combination (1/4) * E33
  subst p3
  have hs : p7 = 0 := by linear_combination (1/2) * E37
  subst p7
  have hs : p11 = 0 := by linear_combination (-1/2) * E36
  subst p11
  have hs : p0 = 1 := by linear_combination (1/4) * E30
  subst p0
  have hs : p9 = 0 := by linear_combination (1) * E1
  subst p9
  have hs : p13 = 0 := by linear_combination (1) * E3
  subst p13
  have hs : p10 = 0 := by linear_combination (1) * E6
  subst p10
  exact hdet (by linear_combination 0)

theorem N_C1_Bt (h : Iso4 (C4 1) tBt) : False := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_C1_Bt  (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 1) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 1) 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 2) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))

theorem S_E_E (a : ℂ) (b : ℂ) (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E1 : p0*p5 - p1*p4 - p5 = 0)
    (E15 : p1*p6 - p2*p5 - p6 = 0)
    (E20 : p1*p7 - p3*p5 - p7 = 0)
    (E28 : a - b*p0 + p0 + 2*p4 - 1 = 0)
    (E29 : -b*p1 + p1 + 2*p5 - 2 = 0)
    (E33 : p2 = 0)
    (E35 : p3 = 0)
    (E36 : p1 = 0)
    (E40 : -a^2 + b^2*p0^2 - 2*b*p0*p4 + p0^2 + 2*p4^2 - 1 = 0) :
    -a^2/2 + b^2/2 = 0 := by
  have hs : p2 = 0 := by linear_combination (1) * E33
  subst p2
  have hs : p3 = 0 := by linear_combination (1) * E35
  subst p3
  have hs : p1 = 0 := by linear_combination (1) * E36
  subst p1
  have hs : p6 = 0 := by linear_combination (-1) * E15
  subst p6
  have hs : p7 = 0 := by linear_combination (-1) * E20
  subst p7
  have hs : p5 = 1 := by linear_combination (1/2) * E29
  subst p5
  have hs : p0 = 1 := by linear_combination (1) * E1
  subst p0
  have hs : p4 = -a/2 + b/2 := by linear_combination (1/2) * E28
  subst p4
  linear_combination (1) * E40

theorem N_E_E (a : ℂ) (b : ℂ) (h : Iso4 (E4 a) (E4 b)) : -a^2/2 + b^2/2 = 0 := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_E_E a b (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 1) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 1, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) (-1) * congrFun (hb 0 1) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hq 0 0)

end OMA.P_arxiv_2211_09026_c2

-- part q21
namespace OMA.P_arxiv_2211_09026_c2

theorem S_C_C (a : ℂ) (b : ℂ) (u : ℂ) (hinv : (b + 1) * u = 1) (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℂ)
    (hdet : -p0*p10*p13*p7 + p0*p10*p15*p5 + p0*p11*p13*p6 - p0*p11*p14*p5 + p0*p14*p7*p9 - p0*p15*p6*p9 + p1*p10*p12*p7 - p1*p10*p15*p4 - p1*p11*p12*p6 + p1*p11*p14*p4 - p1*p14*p7*p8 + p1*p15*p6*p8 - p10*p12*p3*p5 + p10*p13*p3*p4 + p11*p12*p2*p5 - p11*p13*p2*p4 - p12*p2*p7*p9 + p12*p3*p6*p9 + p13*p2*p7*p8 - p13*p3*p6*p8 - p14*p3*p4*p9 + p14*p3*p5*p8 + p15*p2*p4*p9 - p15*p2*p5*p8 ≠ 0)
    (E0 : -p1 + p4*p9 - p5*p8 = 0)
    (E1 : p0*p5 - p1*p4 - p5 = 0)
    (E2 : b*p0*p9 - b*p1*p8 - p9 = 0)
    (E3 : b*p0*p13 - b*p1*p12 + p0*p13 - p1*p12 - p13 = 0)
    (E4 : b*p4*p9 - b*p5*p8 + p4*p9 - p5*p8 = 0)
    (E5 : -a*p2 + p10*p4 - p6*p8 = 0)
    (E6 : -a*p6 + p0*p6 - p2*p4 = 0)
    (E7 : -a*p10 + b*p0*p10 - b*p2*p8 = 0)
    (E8 : -a*p14 + b*p0*p14 - b*p12*p2 + p0*p14 - p12*p2 = 0)
    (E9 : b*p10*p4 - b*p6*p8 + p10*p4 - p6*p8 = 0)
    (E10 : -a*p3 + p11*p4 - p3 - p7*p8 = 0)
    (E11 : -a*p7 + p0*p7 - p3*p4 - p7 = 0)
    (E12 : -a*p11 + b*p0*p11 - b*p3*p8 - p11 = 0)
    (E13 : -a*p15 + b*p0*p15 - b*p12*p3 + p0*p15 - p12*p3 - p15 = 0)
    (E14 : b*p11*p4 - b*p7*p8 + p11*p4 - p7*p8 = 0)
    (E15 : -p0 + p10*p5 - p6*p9 = 0)
    (E16 : p1*p6 - p2*p5 - p4 = 0)
    (E17 : b*p1*p10 - b*p2*p9 - p8 = 0)
    (E18 : b*p1*p14 - b*p13*p2 + p1*p14 - p12 - p13*p2 = 0)
    (E19 : -a + b*p10*p5 - b*p6*p9 + p10*p5 - p6*p9 - 1 = 0)
    (E20 : p11*p5 - p7*p9 = 0)
    (E21 : p1*p7 - p3*p5 = 0)
    (E22 : b*p1*p11 - b*p3*p9 = 0)
    (E23 : b*p1*p15 - b*p13*p3 + p1*p15 - p13*p3 = 0)
    (E24 : b*p11*p5 - b*p7*p9 + p11*p5 - p7*p9 = 0)
    (E25 : -p10*p7 + p11*p6 = 0)
    (E26 : p2*p7 - p3*p6 = 0)
    (E27 : -b*p10*p3 + b*p11*p2 = 0)
    (E28 : -b*p14*p3 + b*p15*p2 - p14*p3 + p15*p2 = 0)
    (E29 : -b*p10*p7 + b*p11*p6 - p10*p7 + p11*p6 = 0)
    (E30 : -2*a + 2*b*p0 + 2*p0 - 2 = 0)
    (E31 : 2*b*p1 + 2*p1 = 0)
    (E32 : 2*b*p2 + 2*p2 = 0)
    (E33 : 2*b*p3 + 2*p3 = 0)
    (E34 : -b*p8 - p8 = 0)
    (E35 : b*p4 + p4 = 0)
    (E36 : -b*p11 - p11 = 0)
    (E37 : b*p7 + p7 = 0)
    (E38 : -2*a^2 - 2*a + 2*b^2*p0^2 + 2*b*p0^2 - 2*b*p4*p8 + 2*p0^2 + 2*p4*p8 - 2 = 0)
    (E39 : 2*b^2*p0*p1 + 2*b*p0*p1 - b*p4*p9 - b*p5*p8 + 2*p0*p1 + p4*p9 + p5*p8 = 0)
    (E40 : 2*b^2*p0*p2 + 2*b*p0*p2 - b*p10*p4 - b*p6*p8 + 2*p0*p2 + p10*p4 + p6*p8 = 0)
    (E41 : 2*b^2*p0*p3 + 2*b*p0*p3 - b*p11*p4 - b*p7*p8 + 2*p0*p3 + p11*p4 + p7*p8 = 0)
    (E42 : 2*b^2*p1^2 + 2*b*p1^2 - 2*b*p5*p9 + 2*p1^2 + 2*p5*p9 = 0)
    (E43 : a + 2*b^2*p1*p2 + 2*b*p1*p2 - b*p10*p5 - b*p6*p9 + 2*p1*p2 + p10*p5 + p6*p9 - 1 = 0)
    (E44 : 2*b^2*p1*p3 + 2*b*p1*p3 - b*p11*p5 - b*p7*p9 + 2*p1*p3 + p11*p5 + p7*p9 = 0)
    (E45 : 2*b^2*p2^2 - 2*b*p10*p6 + 2*b*p2^2 + 2*p10*p6 + 2*p2^2 = 0)
    (E46 : 2*b^2*p2*p3 - b*p10*p7 - b*p11*p6 + 2*b*p2*p3 + p10*p7 + p11*p6 + 2*p2*p3 = 0)
    (E47 : 2*b^2*p3^2 - 2*b*p11*p7 + 2*b*p3^2 + 2*p11*p7 + 2*p3^2 = 0) :
    b = a ∨ b = a⁻¹ := by
  have hs : p4 = p1*p6 - p2*p5 := by linear_combination (-1) * E16
  subst p4
  have hs : p0 = p10*p5 - p6*p9 := by linear_combination (-1) * E15
  subst p0
  have hs : p8 = b*p1*p10 - b*p2*p9 := by linear_combination (-1) * E17
  subst p8
  have hs : p12 = b*p1*p14 - b*p13*p2 + p1*p14 - p13*p2 := by linear_combination (-1) * E18
  subst p12
  have hs : p7 = 0 := by linear_combination (u) * E37 + (-p7) * hinv
  subst p7
  have hs : p11 = 0 := by linear_combination (-u) * E36 + (-p11) * hinv
  subst p11
  have hs : p1 = 0 := by linear_combination (u/2) * E31 + (-p1) * hinv
  subst p1
  have hs : p2 = 0 := by linear_combination (u/2) * E32 + (-p2) * hinv
  subst p2
  have hs : p3 = 0 := by linear_combination (u/2) * E33 + (-p3) * hinv
  subst p3
  have F1 : p5*(p10*p5 - p6*p9 - 1) = 0 := by linear_combination (1) * E1
  have F2 : p9*(b*p10*p5 - b*p6*p9 - 1) = 0 := by linear_combination (1) * E2
  have F3 : p13*(b*p10*p5 - b*p6*p9 + p10*p5 - p6*p9 - 1) = 0 := by linear_combination (1) * E3
  have F6 : p6*(-a + p10*p5 - p6*p9) = 0 := by linear_combination (1) * E6
  have F7 : p10*(-a + b*p10*p5 - b*p6*p9) = 0 := by linear_combination (1) * E7
  have F8 : p14*(-a + b*p10*p5 - b*p6*p9 + p10*p5 - p6*p9) = 0 := by linear_combination (1) * E8
  have F13 : p15*(-a + b*p10*p5 - b*p6*p9 + p10*p5 - p6*p9 - 1) = 0 := by linear_combination (1) * E13
  have F19 : -a + b*p10*p5 - b*p6*p9 + p10*p5 - p6*p9 - 1 = 0 := by linear_combination (1) * E19
  have F30 : 2*(-a + b*p10*p5 - b*p6*p9 + p10*p5 - p6*p9 - 1) = 0 := by linear_combination (1) * E30
  have F38 : 2*(-a^2 - a + b^2*p10^2*p5^2 - 2*b^2*p10*p5*p6*p9 + b^2*p6^2*p9^2 + b*p10^2*p5^2 - 2*b*p10*p5*p6*p9 + b*p6^2*p9^2 + p10^2*p5^2 - 2*p10*p5*p6*p9 + p6^2*p9^2 - 1) = 0 := by linear_combination (1) * E38
  have F42 : -2*p5*p9*(b - 1) = 0 := by linear_combination (1) * E42
  have F43 : a - b*p10*p5 - b*p6*p9 + p10*p5 + p6*p9 - 1 = 0 := by linear_combination (1) * E43
  have F45 : -2*p10*p6*(b - 1) = 0 := by linear_combination (1) * E45
  have hD : p15*(p10*p5 - p6*p9)^2 ≠ 0 := fun h0 => hdet (by linear_combination (1) * h0)
  have hD0 : p10*p5 - p6*p9 ≠ 0 := fun h => hD (by rw [h]; ring)
  by_cases hb1 : b = 1
  · subst hb1; left
    have hD1 : p10*p5 - p6*p9 = 1 := by
      by_contra hne
      have h5 : p5 = 0 := by
        rcases mul_eq_zero.mp F1 with h | h
        · exact h
        · exact absurd (by linear_combination h) hne
      have h9 : p9 = 0 := by
        rcases mul_eq_zero.mp F2 with h | h
        · exact h
        · exact absurd (by linear_combination h) hne
      exact hD0 (by rw [h5, h9]; ring)
    linear_combination F19 - 2 * hD1
  · have hb1' : b - 1 ≠ 0 := sub_ne_zero.mpr hb1
    have h59 : p5 * p9 = 0 := by
      have h' : (p5 * p9) * (-2 * (b - 1)) = 0 := by linear_combination F42
      rcases mul_eq_zero.mp h' with h'' | h''
      · exact h''
      · exact absurd (by linear_combination -h'' / 2) hb1'
    have h106 : p10 * p6 = 0 := by
      have h' : (p10 * p6) * (-2 * (b - 1)) = 0 := by linear_combination F45
      rcases mul_eq_zero.mp h' with h'' | h''
      · exact h''
      · exact absurd (by linear_combination -h'' / 2) hb1'
    by_cases h5 : p5 = 0
    · right
      have h6 : p6 ≠ 0 := fun h => hD0 (by rw [h, h5]; ring)
      have h9 : p9 ≠ 0 := fun h => hD0 (by rw [h, h5]; ring)
      have h10 : p10 = 0 := (mul_eq_zero.mp h106).resolve_right h6
      have e2 : b * (p10*p5 - p6*p9) = 1 := by
        have := (mul_eq_zero.mp F2).resolve_left h9; linear_combination this
      have e6 : p10*p5 - p6*p9 = a := by
        have := (mul_eq_zero.mp F6).resolve_left h6; linear_combination this
      rw [e6] at e2; exact eq_inv_of_mul_eq_one_left e2
    · left
      have h9 : p9 = 0 := (mul_eq_zero.mp h59).resolve_left h5
      have e1 : p10*p5 - p6*p9 = 1 := by
        have := (mul_eq_zero.mp F1).resolve_left h5; linear_combination this
      have h10 : p10 ≠ 0 := fun h => hD0 (by rw [h, h9]; ring)
      have e7 := (mul_eq_zero.mp F7).resolve_left h10
      linear_combination e7 - b * e1

theorem N_C_C (a : ℂ) (b : ℂ) (hf : (b + 1) ≠ 0) (h : Iso4 (C4 a) (C4 b)) : b = a ∨ b = a⁻¹ := by
  obtain ⟨c, hdet, hb, hw, hk, hl, hq⟩ := bridge _ _ h
  exact S_C_C a b _ (mul_inv_cancel₀ hf) (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by intro h0; apply hdet; rw [det4]; linear_combination h0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 1) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 1) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 1) 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 1) 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hw 0 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 2) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 2) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 2) 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 2) 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hw 0 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 0 3) 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hw 0 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 2) 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hw 1 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 1 3) 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hw 1 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 2 3) 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 2 3) 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 2 3) 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) congrFun (hb 2 3) 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hw 2 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hl 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![1, 0, 0, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![1, 0, 0, 0] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 1 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hk ![0, 0, 0, 1] (by intro w; simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tom] <;> ring1) (Pi.single 2 1))
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hq 0 0)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hq 0 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hq 0 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hq 0 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hq 1 1)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hq 1 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hq 1 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hq 2 2)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hq 2 3)
    (by linear_combination (norm := (simp [E4, C4, A4, l1, l2, tL12, tL17, tL18, tL21, tL22, tL23, tBt, tbr, tom, Fin.sum_univ_four, Pi.single_apply, -mul_eq_zero] <;> ring1)) hq 3 3)

end OMA.P_arxiv_2211_09026_c2

-- part q22
namespace OMA.P_arxiv_2211_09026_c2

set_option maxHeartbeats 8000000 in
theorem r_E (α : ℂ) : Iso4 (E4 α) (E4 (-α)) := by
  refine iso_mat _ _ _ _ (d4_E4 α).1
    (Matrix.of ![![1, α, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0]])ᵀ ?_ ?_ ?_
  · (simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ] <;> (try field_simp) <;> ring_nf <;> simp_all)
  · simp only [E4]; (intro i j; fin_cases i <;> fin_cases j <;> (try funext k) <;> (try fin_cases k) <;> simp [tbr, tom, l1, l2, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, Pi.single_apply] <;> (try field_simp) <;> (try ring_nf) <;> (try simp_all))
  · simp only [E4]; (intro i j; fin_cases i <;> fin_cases j <;> (try funext k) <;> (try fin_cases k) <;> simp [tbr, tom, l1, l2, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, Pi.single_apply] <;> (try field_simp) <;> (try ring_nf) <;> (try simp_all))

set_option maxHeartbeats 8000000 in
theorem r_C (α : ℂ) (h0 : α ≠ 0) (h1 : α ≠ -1) : Iso4 (C4 α) (C4 α⁻¹) := by
  refine iso_mat _ _ _ _ (d4_C4 α h1).1
    (Matrix.of ![![α⁻¹, 0, 0, 0], ![0, 0, 1, 0], ![0, -α⁻¹, 0, 0], ![0, 0, 0, 1]])ᵀ ?_ ?_ ?_
  · (simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ] <;> (try field_simp) <;> ring_nf <;> simp_all)
  · simp only [C4]; (intro i j; fin_cases i <;> fin_cases j <;> (try funext k) <;> (try fin_cases k) <;> simp [tbr, tom, l1, l2, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, Pi.single_apply] <;> (try field_simp) <;> (try ring_nf) <;> (try simp_all))
  · simp only [C4]; (intro i j; fin_cases i <;> fin_cases j <;> (try funext k) <;> (try fin_cases k) <;> simp [tbr, tom, l1, l2, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, Pi.single_apply] <;> (try field_simp) <;> (try ring_nf) <;> (try simp_all))


theorem classes4 (t t' : T4) (ht : IsIrr 4 t) (ht' : IsIrr 4 t') :
    Iso4 t t' ↔ SameIrr 4 t t' := by
  simp only [IsIrr, irr4_eq, List.mem_cons, List.not_mem_nil, or_false] at ht ht'
  constructor
  · intro h
    simp only [SameIrr]
    rcases ht with ⟨α, rfl⟩ | (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | ⟨α, hα0, hα1, rfl⟩
    · rcases ht' with ⟨β, rfl⟩ | (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | ⟨β, hβ0, hβ1, rfl⟩
      · have hE := N_E_E α β h
        have hm : (β - α) * (β + α) = 0 := by linear_combination 2 * hE
        rcases mul_eq_zero.mp hm with h1 | h1
        · obtain rfl : β = α := by linear_combination h1
          exact Or.inl rfl
        · obtain rfl : β = -α := by linear_combination h1
          exact Or.inr (Or.inl ⟨α, rfl, rfl⟩)
      · exfalso
        have hE := N_E_L12 α h
        obtain rfl : α = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linear_combination -2 * hE)
        exact N_E0_L12 h
      · exfalso
        exact N_E_L17 α h
      · exfalso
        exact N_E_L18 α h
      · exfalso
        exact N_E_L21 α h
      · exfalso
        exact N_E_L22 α h
      · exfalso
        exact N_E_L23 α h
      · exfalso
        exact N_E_Bt α h
      · exfalso
        exact N_E_A0 α h
      · exfalso
        exact N_E_C α β (by intro h'; apply hβ1; linear_combination h') h
    · rcases ht' with ⟨β, rfl⟩ | (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | ⟨β, hβ0, hβ1, rfl⟩
      · exfalso
        have hE := N_E_L12 β (iso_symm h)
        obtain rfl : β = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linear_combination -2 * hE)
        exact N_E0_L12 (iso_symm h)
      · exact Or.inl rfl
      · exfalso
        exact N_L12_L17 h
      · exfalso
        exact N_L12_L18 h
      · exfalso
        exact N_L12_L21 h
      · exfalso
        exact N_L12_L22 h
      · exfalso
        exact N_L12_L23 h
      · exfalso
        exact N_L12_Bt h
      · exfalso
        exact N_L12_A0 h
      · exfalso
        exact N_L12_C β (by intro h'; apply hβ1; linear_combination h') h
    · rcases ht' with ⟨β, rfl⟩ | (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | ⟨β, hβ0, hβ1, rfl⟩
      · exfalso
        exact N_E_L17 β (iso_symm h)
      · exfalso
        exact N_L12_L17 (iso_symm h)
      · exact Or.inl rfl
      · exfalso
        exact N_L17_L18 h
      · exfalso
        exact N_L17_L21 h
      · exfalso
        exact N_L17_L22 h
      · exfalso
        exact N_L17_L23 h
      · exfalso
        exact N_L17_Bt h
      · exfalso
        exact N_L17_A0 h
      · exfalso
        exact N_L17_C β (by intro h'; apply hβ1; linear_combination h') h
    · rcases ht' with ⟨β, rfl⟩ | (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | ⟨β, hβ0, hβ1, rfl⟩
      · exfalso
        exact N_E_L18 β (iso_symm h)
      · exfalso
        exact N_L12_L18 (iso_symm h)
      · exfalso
        exact N_L17_L18 (iso_symm h)
      · exact Or.inl rfl
      · exfalso
        exact N_L18_L21 h
      · exfalso
        exact N_L18_L22 h
      · exfalso
        exact N_L18_L23 h
      · exfalso
        exact N_L18_Bt h
      · exfalso
        exact N_L18_A0 h
      · exfalso
        exact N_C_L18 β hβ0 (iso_symm h)
    · rcases ht' with ⟨β, rfl⟩ | (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | ⟨β, hβ0, hβ1, rfl⟩
      · exfalso
        exact N_E_L21 β (iso_symm h)
      · exfalso
        exact N_L12_L21 (iso_symm h)
      · exfalso
        exact N_L17_L21 (iso_symm h)
      · exfalso
        exact N_L18_L21 (iso_symm h)
      · exact Or.inl rfl
      · exfalso
        exact N_L21_L22 h
      · exfalso
        exact N_L21_L23 h
      · exfalso
        exact N_L21_Bt h
      · exfalso
        exact N_L21_A0 h
      · exfalso
        exact N_C_L21 β hβ0 (iso_symm h)
    · rcases ht' with ⟨β, rfl⟩ | (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | ⟨β, hβ0, hβ1, rfl⟩
      · exfalso
        exact N_E_L22 β (iso_symm h)
      · exfalso
        exact N_L12_L22 (iso_symm h)
      · exfalso
        exact N_L17_L22 (iso_symm h)
      · exfalso
        exact N_L18_L22 (iso_symm h)
      · exfalso
        exact N_L21_L22 (iso_symm h)
      · exact Or.inl rfl
      · exfalso
        exact N_L22_L23 h
      · exfalso
        exact N_L22_Bt h
      · exfalso
        exact N_L22_A0 h
      · exfalso
        exact N_L22_C β (by intro h'; apply hβ1; linear_combination h') h
    · rcases ht' with ⟨β, rfl⟩ | (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | ⟨β, hβ0, hβ1, rfl⟩
      · exfalso
        exact N_E_L23 β (iso_symm h)
      · exfalso
        exact N_L12_L23 (iso_symm h)
      · exfalso
        exact N_L17_L23 (iso_symm h)
      · exfalso
        exact N_L18_L23 (iso_symm h)
      · exfalso
        exact N_L21_L23 (iso_symm h)
      · exfalso
        exact N_L22_L23 (iso_symm h)
      · exact Or.inl rfl
      · exfalso
        exact N_L23_Bt h
      · exfalso
        exact N_L23_A0 h
      · exfalso
        exact N_L23_C β (by intro h'; apply hβ1; linear_combination h') h
    · rcases ht' with ⟨β, rfl⟩ | (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | ⟨β, hβ0, hβ1, rfl⟩
      · exfalso
        exact N_E_Bt β (iso_symm h)
      · exfalso
        exact N_L12_Bt (iso_symm h)
      · exfalso
        exact N_L17_Bt (iso_symm h)
      · exfalso
        exact N_L18_Bt (iso_symm h)
      · exfalso
        exact N_L21_Bt (iso_symm h)
      · exfalso
        exact N_L22_Bt (iso_symm h)
      · exfalso
        exact N_L23_Bt (iso_symm h)
      · exact Or.inl rfl
      · exfalso
        exact N_Bt_A0 h
      · exfalso
        have hE := N_C_Bt β (by intro h'; apply hβ1; linear_combination h') (iso_symm h)
        have hq : (β - 1) ^ 2 = 0 := by linear_combination -2 * hE
        obtain rfl : β = 1 := by linear_combination (pow_eq_zero_iff two_ne_zero |>.mp hq)
        exact N_C1_Bt (iso_symm h)
    · rcases ht' with ⟨β, rfl⟩ | (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | ⟨β, hβ0, hβ1, rfl⟩
      · exfalso
        exact N_E_A0 β (iso_symm h)
      · exfalso
        exact N_L12_A0 (iso_symm h)
      · exfalso
        exact N_L17_A0 (iso_symm h)
      · exfalso
        exact N_L18_A0 (iso_symm h)
      · exfalso
        exact N_L21_A0 (iso_symm h)
      · exfalso
        exact N_L22_A0 (iso_symm h)
      · exfalso
        exact N_L23_A0 (iso_symm h)
      · exfalso
        exact N_Bt_A0 (iso_symm h)
      · exact Or.inl rfl
      · exfalso
        exact N_A0_C β (by intro h'; apply hβ1; linear_combination h') h
    · rcases ht' with ⟨β, rfl⟩ | (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | ⟨β, hβ0, hβ1, rfl⟩
      · exfalso
        exact N_E_C β α (by intro h'; apply hα1; linear_combination h') (iso_symm h)
      · exfalso
        exact N_L12_C α (by intro h'; apply hα1; linear_combination h') (iso_symm h)
      · exfalso
        exact N_L17_C α (by intro h'; apply hα1; linear_combination h') (iso_symm h)
      · exfalso
        exact N_C_L18 α hα0 h
      · exfalso
        exact N_C_L21 α hα0 h
      · exfalso
        exact N_L22_C α (by intro h'; apply hα1; linear_combination h') (iso_symm h)
      · exfalso
        exact N_L23_C α (by intro h'; apply hα1; linear_combination h') (iso_symm h)
      · exfalso
        have hE := N_C_Bt α (by intro h'; apply hα1; linear_combination h') h
        have hq : (α - 1) ^ 2 = 0 := by linear_combination -2 * hE
        obtain rfl : α = 1 := by linear_combination (pow_eq_zero_iff two_ne_zero |>.mp hq)
        exact N_C1_Bt h
      · exfalso
        exact N_A0_C α (by intro h'; apply hα1; linear_combination h') (iso_symm h)
      · rcases N_C_C α β (by intro h'; apply hβ1; linear_combination h') h with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨α, rfl, rfl⟩)
  · intro hs
    simp only [SameIrr] at hs
    rcases hs with rfl | ⟨γ, rfl, rfl⟩ | ⟨γ, rfl, rfl⟩
    · exact iso_refl _ _
    · exact r_E γ
    · by_cases hγ : γ = 0
      · subst hγ; simp only [_root_.inv_zero]; exact iso_refl _ _
      · by_cases hγ1 : γ = -1
        · subst hγ1; norm_num; exact iso_refl _ _
        · exact r_C γ hγ hγ1

end OMA.P_arxiv_2211_09026_c2

-- part q23
namespace OMA.P_arxiv_2211_09026_c2

theorem small_zero {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (B : V → V → V) (ω : V → V → ℂ) (h : IsOmegaLie B ω) (h1 : Module.finrank ℂ V ≤ 1) : ω = 0 := by
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp h1
  have h0 := h
  obtain ⟨_, _, _, _, _, hw, _⟩ := h0
  funext x y
  obtain ⟨a, rfl⟩ := hv x
  obtain ⟨b, rfl⟩ := hv y
  rw [ωsl h, ωsr h, hw]; simp

abbrev D4Prop : Prop := ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (B : V → V → V) (ω : V → V → ℂ), IsOmegaLie B ω → ω ≠ 0 → Module.finrank ℂ V = 4 →
    ∃ t, IsTableModel 4 t ∧ IsIso B ω (tbr t.1) (tom t.2)

abbrev D5Prop : Prop := ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (B : V → V → V) (ω : V → V → ℂ), IsOmegaLie B ω → ω ≠ 0 → 5 ≤ Module.finrank ℂ V →
    (∃ m B', Module.finrank ℂ V = m + 2 ∧ IsModel2 m B' ∧ IsIso B ω B' om2) ∨
    ∃ m B', Module.finrank ℂ V = m + 3 ∧ IsModel3 m B' ∧ IsIso B ω B' om3

theorem complete_of (d4 : D4Prop) (d5 : D5Prop) :
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (B : V → V → V)
      (ω : V → V → ℂ), IsOmegaLie B ω → ω ≠ 0 →
      (∃ t, IsTableModel (Module.finrank ℂ V) t ∧ IsIso B ω (tbr t.1) (tom t.2)) ∨
      (5 ≤ Module.finrank ℂ V ∧
        ((∃ m B', Module.finrank ℂ V = m + 2 ∧ IsModel2 m B' ∧ IsIso B ω B' om2) ∨
         ∃ m B', Module.finrank ℂ V = m + 3 ∧ IsModel3 m B' ∧ IsIso B ω B' om3)) := by
  intro V _ _ _ B ω h hω
  rcases Nat.lt_or_ge (Module.finrank ℂ V) 5 with hl | hg
  · left
    interval_cases hr : Module.finrank ℂ V
    · exact absurd (small_zero B ω h (by omega)) hω
    · exact absurd (small_zero B ω h (by omega)) hω
    · exact dim2_complete B ω h hω hr
    · exact dim3_complete B ω h hω hr
    · exact d4 V B ω h hω hr
  · exact Or.inr ⟨hg, d5 V B ω h hω hg⟩

theorem classes : ∀ n t t', IsIrr n t → IsIrr n t' →
    (IsIso (tbr t.1) (tom t.2) (tbr t'.1) (tom t'.2) ↔ SameIrr n t t') := by
  intro n t t' ht ht'
  match n, t, t', ht, ht' with
  | 2, t, t', ht, ht' => exact classes2 t t' ht ht'
  | 3, t, t', ht, ht' => exact classes3 t t' ht ht'
  | 4, t, t', ht, ht' => exact classes4 t t' ht ht'
  | 0, _, _, ht, _ => exact ht.elim
  | 1, _, _, ht, _ => exact ht.elim
  | n + 5, _, _, ht, _ => exact ht.elim

theorem assembled (d4 : D4Prop) (d5 : D5Prop) :
    (∀ n t, IsTableModel n t → IsOmegaLie (tbr t.1) (tom t.2) ∧ tom t.2 ≠ 0) ∧
    (∀ m B, IsModel2 m B → IsOmegaLie B om2 ∧ (om2 : E2 m → E2 m → ℂ) ≠ 0) ∧
    (∀ m B, IsModel3 m B → IsOmegaLie B om3 ∧ (om3 : E3 m → E3 m → ℂ) ≠ 0) ∧
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (B : V → V → V)
      (ω : V → V → ℂ), IsOmegaLie B ω → ω ≠ 0 →
      (∃ t, IsTableModel (Module.finrank ℂ V) t ∧ IsIso B ω (tbr t.1) (tom t.2)) ∨
      (5 ≤ Module.finrank ℂ V ∧
        ((∃ m B', Module.finrank ℂ V = m + 2 ∧ IsModel2 m B' ∧ IsIso B ω B' om2) ∨
         ∃ m B', Module.finrank ℂ V = m + 3 ∧ IsModel3 m B' ∧ IsIso B ω B' om3))) ∧
    (∀ n t, IsTableModel n t → ∃ t', IsIrr n t' ∧ IsIso (tbr t.1) (tom t.2) (tbr t'.1) (tom t'.2)) ∧
    ∀ n t t', IsIrr n t → IsIrr n t' →
      (IsIso (tbr t.1) (tom t.2) (tbr t'.1) (tom t'.2) ↔ SameIrr n t t') :=
  ⟨tables, models2, models3, complete_of d4 d5, reduce, classes⟩

end OMA.P_arxiv_2211_09026_c2

-- part final.lean
open OMA.P_arxiv_2211_09026_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2211_09026_c2.main :=
  assembled (fun _ _ _ _ B ω h hω h4 => dim4_complete B ω h hω h4)
    (fun _ _ _ _ B ω h hω h5 => dim5_complete B ω h hω h5)
