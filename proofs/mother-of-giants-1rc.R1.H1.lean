import OMAReductions.R_mother_of_giants_1rc_R1
import Mathlib

-- Credit: @bigdegenenergy
namespace OMA.P_mother_of_giants_1rc_R1_H1

open OMA.S_mother_of_giants_1rc

abbrev f (o : Option Cfg) : Option Cfg := o.bind step

lemma f_add (a b : ℕ) (x : Option Cfg) : f^[a + b] x = f^[b] (f^[a] x) := by
  rw [Nat.add_comm, Function.iterate_add_apply]

lemma rep_snoc : ∀ (k : ℕ) (s : Symbol) (xs : List Symbol),
    List.replicate k s ++ s :: xs = List.replicate (k + 1) s ++ xs
  | 0, _, _ => rfl
  | k + 1, s, xs => by
    simp only [List.replicate_succ, List.cons_append]
    exact congrArg (s :: ·) (rep_snoc k s xs)

def alt10 : ℕ → List Symbol
  | 0 => []
  | j + 1 => .s1 :: .s0 :: alt10 j

def alt01 : ℕ → List Symbol
  | 0 => []
  | j + 1 => .s0 :: .s1 :: alt01 j

lemma alt01_snoc : ∀ (k : ℕ) (r : List Symbol),
    alt01 k ++ (.s0 :: .s1 :: r) = alt01 (k + 1) ++ r
  | 0, _ => rfl
  | k + 1, r => by
    simp only [alt01, List.cons_append]
    exact congrArg (.s0 :: ·) (congrArg (.s1 :: ·) (alt01_snoc k r))

lemma cons_s1_alt01 : ∀ (k : ℕ) (r : List Symbol),
    .s1 :: (alt01 k ++ r) = alt10 k ++ (.s1 :: r)
  | 0, _ => rfl
  | k + 1, r => by
    simp only [alt01, alt10, List.cons_append]
    exact congrArg (.s1 :: ·) (congrArg (.s0 :: ·) (cons_s1_alt01 k r))

lemma sweep_D : ∀ (k : ℕ) (l r : List Symbol),
    f^[k] (some ⟨.D, l, .s0, List.replicate k .s0 ++ r⟩) =
      some ⟨.D, List.replicate k .s1 ++ l, .s0, r⟩
  | 0, _, _ => rfl
  | k + 1, l, r => by
    rw [Function.iterate_succ_apply]
    change f^[k] (some ⟨.D, .s1 :: l, .s0, List.replicate k .s0 ++ r⟩) = _
    rw [sweep_D k (.s1 :: l) r, rep_snoc k .s1 l]

lemma sweep_B : ∀ (k : ℕ) (l r : List Symbol),
    f^[k] (some ⟨.B, List.replicate k .s1 ++ l, .s1, r⟩) =
      some ⟨.B, l, .s1, List.replicate k .s0 ++ r⟩
  | 0, _, _ => rfl
  | k + 1, l, r => by
    rw [Function.iterate_succ_apply]
    change f^[k] (some ⟨.B, List.replicate k .s1 ++ l, .s1, .s0 :: r⟩) = _
    rw [sweep_B k l (.s0 :: r), rep_snoc k .s0 r]

lemma sweep_C : ∀ (k : ℕ) (l r : List Symbol),
    f^[k] (some ⟨.C, List.replicate k .s1 ++ l, .s1, r⟩) =
      some ⟨.C, l, .s1, List.replicate k .s1 ++ r⟩
  | 0, _, _ => rfl
  | k + 1, l, r => by
    rw [Function.iterate_succ_apply]
    change f^[k] (some ⟨.C, List.replicate k .s1 ++ l, .s1, .s1 :: r⟩) = _
    rw [sweep_C k l (.s1 :: r), rep_snoc k .s1 r]

lemma sweep_AE : ∀ (k : ℕ) (l r : List Symbol),
    f^[2 * k] (some ⟨.A, List.replicate (2 * k) .s1 ++ l, .s1, r⟩) =
      some ⟨.A, l, .s1, alt01 k ++ r⟩
  | 0, _, _ => rfl
  | k + 1, l, r => by
    rw [show 2 * (k + 1) = 2 * k + 2 by omega,
      Function.iterate_succ_apply, Function.iterate_succ_apply]
    change f^[2 * k] (some ⟨.A, List.replicate (2 * k) .s1 ++ l, .s1, .s0 :: .s1 :: r⟩) = _
    rw [sweep_AE k l (.s0 :: .s1 :: r), alt01_snoc k r]

lemma reset_m1 (n z : ℕ) :
    ∃ k > 0, ∃ z' : ℕ,
      f^[k] (some ⟨.D, [], .s0, List.replicate n .s0 ++ [.s1] ++ List.replicate z .s0⟩) =
        some ⟨.D, [], .s0, List.replicate 1 .s0 ++ List.replicate (n + 3) .s1 ++ List.replicate z' .s0⟩ := by
  let z' := if z ≤ 1 then 1 else z - 1
  refine ⟨2 * n + 8, by omega, z', ?_⟩
  rw [List.append_assoc, show 2 * n + 8 = n + (4 + ((n + 2) + 2)) by omega, f_add, sweep_D]
  simp only [List.append_nil, List.singleton_append]
  rw [f_add]
  have h4 : ∃ zMid : ℕ, zMid + 1 = z' ∧
      f^[4] (some ⟨.D, List.replicate n .s1, .s0, .s1 :: List.replicate z .s0⟩) =
        some ⟨.C, List.replicate (n + 2) .s1 ++ [], .s1, .s0 :: List.replicate zMid .s0⟩ := by
    cases z with
    | zero =>
      refine ⟨0, rfl, ?_⟩
      simp only [List.append_nil]
      rfl
    | succ z0 =>
      cases z0 with
      | zero =>
        refine ⟨0, rfl, ?_⟩
        simp only [List.append_nil]
        rfl
      | succ z1 =>
        refine ⟨z1, rfl, ?_⟩
        simp only [List.append_nil]
        rfl
  obtain ⟨zMid, hzMid, h4eq⟩ := h4
  rw [h4eq, f_add, sweep_C]
  change f^[2] (some ⟨.C, [], .s1, List.replicate (n + 2) .s1 ++ (.s0 :: List.replicate zMid .s0)⟩) = _
  have h2 : f^[2] (some ⟨.C, [], .s1, List.replicate (n + 2) .s1 ++ (.s0 :: List.replicate zMid .s0)⟩) =
      some ⟨.D, [], .s0, .s0 :: .s1 :: (List.replicate (n + 2) .s1 ++ List.replicate (zMid + 1) .s0)⟩ := rfl
  rw [h2, hzMid]
  rfl

lemma consume2 (a j : ℕ) (T : List Symbol) :
    f^[2 * a + 9] (some ⟨.D, [], .s0, List.replicate a .s0 ++ (alt10 (j + 2) ++ T)⟩) =
      some ⟨.D, [], .s0, List.replicate (a + 7) .s0 ++ (alt10 j ++ T)⟩ := by
  rw [show 2 * a + 9 = a + (3 + ((a + 3) + 3)) by omega, f_add, sweep_D]
  simp only [List.append_nil]
  rw [f_add]
  have h3 : f^[3] (some ⟨.D, List.replicate a .s1, .s0, alt10 (j + 2) ++ T⟩) =
      some ⟨.B, List.replicate (a + 3) .s1 ++ [], .s1, .s0 :: (alt10 j ++ T)⟩ := by
    simp only [alt10, List.cons_append, List.append_nil]
    rfl
  rw [h3, f_add, sweep_B, rep_snoc (a + 3) .s0 (alt10 j ++ T)]
  change some (Cfg.mk .D [] .s0 (.s0 :: .s0 :: .s0 :: (List.replicate (a + 4) .s0 ++ (alt10 j ++ T)))) = _
  rw [show .s0 :: .s0 :: .s0 :: (List.replicate (a + 4) Symbol.s0 ++ (alt10 j ++ T)) =
    List.replicate (a + 7) .s0 ++ (alt10 j ++ T) by
    rw [show a + 7 = (a + 4) + 3 by omega]; rfl]

lemma consume2_iter : ∀ (p a rem : ℕ) (T : List Symbol),
    ∃ k, p ≤ k ∧
      f^[k] (some ⟨.D, [], .s0, List.replicate a .s0 ++ (alt10 (2 * p + rem) ++ T)⟩) =
        some ⟨.D, [], .s0, List.replicate (a + 7 * p) .s0 ++ (alt10 rem ++ T)⟩
  | 0, a, rem, T => ⟨0, le_rfl, by simp⟩
  | p + 1, a, rem, T => by
    obtain ⟨k, hk, ih⟩ := consume2_iter p (a + 7) rem T
    refine ⟨(2 * a + 9) + k, by omega, ?_⟩
    rw [f_add, show 2 * (p + 1) + rem = (2 * p + rem) + 2 by omega, consume2, ih,
      show a + 7 + 7 * p = a + 7 * (p + 1) by omega]

lemma consume1 (a : ℕ) (R : List Symbol) :
    f^[2 * a + 9] (some ⟨.D, [], .s0, List.replicate a .s0 ++ (alt10 1 ++ (.s1 :: R))⟩) =
      some ⟨.D, [], .s0, List.replicate (a + 6) .s0 ++ R⟩ := by
  rw [show 2 * a + 9 = a + (3 + ((a + 3) + 3)) by omega, f_add, sweep_D]
  simp only [List.append_nil]
  rw [f_add]
  have h3 : f^[3] (some ⟨.D, List.replicate a .s1, .s0, alt10 1 ++ (.s1 :: R)⟩) =
      some ⟨.B, List.replicate (a + 3) .s1 ++ [], .s1, R⟩ := by
    simp only [alt10, List.cons_append, List.nil_append, List.append_nil]
    rfl
  rw [h3, f_add, sweep_B]
  change some (Cfg.mk .D [] .s0 (.s0 :: .s0 :: .s0 :: (List.replicate (a + 3) .s0 ++ R))) = _
  rw [show .s0 :: .s0 :: .s0 :: (List.replicate (a + 3) Symbol.s0 ++ R) =
    List.replicate (a + 6) .s0 ++ R by
    rw [show a + 6 = (a + 3) + 3 by omega]; rfl]

lemma start_odd (q : ℕ) (R : List Symbol) :
    f^[4 * q + 11] (some ⟨.D, [], .s0, List.replicate (2 * q + 1) .s0 ++ (.s1 :: .s1 :: R)⟩) =
      some ⟨.D, [], .s0, List.replicate 1 .s0 ++ (alt10 (q + 2) ++ (.s1 :: R))⟩ := by
  rw [show 4 * q + 11 = (2 * q + 1) + (2 + (2 * (q + 1) + 6)) by omega, f_add, sweep_D]
  simp only [List.append_nil]
  rw [f_add]
  have h2 : f^[2] (some ⟨.D, List.replicate (2 * q + 1) .s1, .s0, .s1 :: .s1 :: R⟩) =
      some ⟨.A, List.replicate (2 * (q + 1)) .s1 ++ [.s1], .s1, R⟩ := by
    have hrep : Symbol.s1 :: .s1 :: List.replicate (2 * q + 1) .s1 =
        List.replicate (2 * (q + 1)) .s1 ++ [.s1] := by
      rw [rep_snoc (2 * (q + 1)) .s1 [], List.append_nil,
        show 2 * (q + 1) + 1 = (2 * q + 1) + 2 by omega]
      rfl
    change some (Cfg.mk .A (.s1 :: .s1 :: List.replicate (2 * q + 1) .s1) .s1 R) = _
    rw [hrep]
  rw [h2, f_add, sweep_AE]
  change some (Cfg.mk .D [] .s0 (.s0 :: .s1 :: .s0 :: (.s1 :: (alt01 (q + 1) ++ R)))) = _
  rw [cons_s1_alt01 (q + 1) R]
  rfl

lemma start_even (q : ℕ) (R : List Symbol) :
    f^[4 * q + 20] (some ⟨.D, [], .s0, List.replicate (2 * q) .s0 ++ (.s1 :: .s1 :: R)⟩) =
      some ⟨.D, [], .s0, List.replicate 1 .s0 ++ (alt10 (q + 3) ++ (.s1 :: R))⟩ := by
  rw [show 4 * q + 20 = (2 * q) + (2 + (2 * (q + 1) + 16)) by omega, f_add, sweep_D]
  simp only [List.append_nil]
  rw [f_add]
  have h2 : f^[2] (some ⟨.D, List.replicate (2 * q) .s1, .s0, .s1 :: .s1 :: R⟩) =
      some ⟨.A, List.replicate (2 * (q + 1)) .s1 ++ [], .s1, R⟩ := by
    simp only [List.append_nil]
    rw [show 2 * (q + 1) = 2 * q + 2 by omega]
    rfl
  rw [h2, f_add, sweep_AE]
  change f^[16] (some ⟨.A, [], .s1, .s0 :: .s1 :: (alt01 q ++ R)⟩) = _
  have h16 : ∀ X : List Symbol,
      f^[16] (some ⟨.A, [], .s1, .s0 :: .s1 :: X⟩) =
        some ⟨.D, [], .s0, .s0 :: .s1 :: .s0 :: .s1 :: .s0 :: .s1 :: .s0 :: (.s1 :: X)⟩ :=
    fun _ => rfl
  rw [h16 (alt01 q ++ R), cons_s1_alt01 q R]
  rfl

theorem sound : OMA.R_mother_of_giants_1rc_R1.H1 := by
  intro n m z hm
  cases m with
  | zero => omega
  | succ m1 =>
    cases m1 with
    | zero =>
      exact reset_m1 n z
    | succ m0 =>
      let R : List Symbol := List.replicate m0 .s1 ++ List.replicate z .s0
      have hstart : List.replicate n Symbol.s0 ++ List.replicate (m0 + 2) .s1 ++ List.replicate z .s0 =
          List.replicate n .s0 ++ (.s1 :: .s1 :: R) := by
        simp only [R, List.append_assoc]
        rfl
      rw [hstart]
      let k0 := n / 4
      have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rcases hmod with hr | hr | hr | hr
      · have hn : n = 2 * (2 * k0) := by omega
        obtain ⟨kc, hkc, hc⟩ := consume2_iter (k0 + 1) 1 1 (.s1 :: R)
        refine ⟨(4 * (2 * k0) + 20) + (kc + (2 * (1 + 7 * (k0 + 1)) + 9)), by omega, z, ?_⟩
        rw [hn, f_add, f_add, start_even (2 * k0) R,
          show 2 * k0 + 3 = 2 * (k0 + 1) + 1 by omega, hc, consume1]
        simp [show (2 * (2 * k0)) % 4 = 0 by omega, show 2 * (2 * k0) / 4 = k0 by omega,
          show 1 + 7 * (k0 + 1) + 6 = 7 * k0 + 14 by omega, R, List.append_assoc]
      · have hn : n = 2 * (2 * k0) + 1 := by omega
        obtain ⟨kc, hkc, hc⟩ := consume2_iter (k0 + 1) 1 0 (.s1 :: R)
        refine ⟨(4 * (2 * k0) + 11) + kc, by omega, z, ?_⟩
        rw [hn, f_add, start_odd (2 * k0) R,
          show 2 * k0 + 2 = 2 * (k0 + 1) + 0 by omega, hc]
        simp [alt10, show (2 * (2 * k0) + 1) % 4 = 1 by omega, show (2 * (2 * k0) + 1) / 4 = k0 by omega,
          show 1 + 7 * (k0 + 1) = 7 * k0 + 8 by omega, R, List.replicate_succ, List.append_assoc]
      · have hn : n = 2 * (2 * k0 + 1) := by omega
        obtain ⟨kc, hkc, hc⟩ := consume2_iter (k0 + 2) 1 0 (.s1 :: R)
        refine ⟨(4 * (2 * k0 + 1) + 20) + kc, by omega, z, ?_⟩
        rw [hn, f_add, start_even (2 * k0 + 1) R,
          show 2 * k0 + 1 + 3 = 2 * (k0 + 2) + 0 by omega, hc]
        simp [alt10, show 2 * (2 * k0 + 1) % 4 = 2 by omega, show 2 * (2 * k0 + 1) / 4 = k0 by omega,
          show 1 + 7 * (k0 + 2) = 7 * k0 + 15 by omega, R, List.replicate_succ, List.append_assoc]
      · have hn : n = 2 * (2 * k0 + 1) + 1 := by omega
        obtain ⟨kc, hkc, hc⟩ := consume2_iter (k0 + 1) 1 1 (.s1 :: R)
        refine ⟨(4 * (2 * k0 + 1) + 11) + (kc + (2 * (1 + 7 * (k0 + 1)) + 9)), by omega, z, ?_⟩
        rw [hn, f_add, f_add, start_odd (2 * k0 + 1) R,
          show 2 * k0 + 1 + 2 = 2 * (k0 + 1) + 1 by omega, hc, consume1]
        simp [show (2 * (2 * k0 + 1) + 1) % 4 = 3 by omega, show (2 * (2 * k0 + 1) + 1) / 4 = k0 by omega,
          show 1 + 7 * (k0 + 1) + 6 = 7 * k0 + 14 by omega, R, List.append_assoc]

end OMA.P_mother_of_giants_1rc_R1_H1

theorem OMA.solution : OMA.R_mother_of_giants_1rc_R1.H1 :=
  OMA.P_mother_of_giants_1rc_R1_H1.sound
