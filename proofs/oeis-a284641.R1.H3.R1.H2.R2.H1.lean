import OMAReductions.R_oeis_a284641_R1_H3_R1_H2_R2
import Mathlib

/-
# A high interval covered with eight triangular squares

Credit: @retiredrats
Source: https://oeis.org/A284641
The bitset method and the testBit induction come from @perturbedmuffin.
-- Credit: @perturbedmuffin
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e7db7ec1226dd53090e3b410d392b3333c903d2d/proofs/oeis-a284641.R1.H2.lean (via LTS Wiki)

Each layer may now have its own index interval and truncation.
The first five terms use indices 0..79 with total at most 9,500,000.
For the final three use 20..98, 45..119 and 75..142. This avoids
retaining a full 110-million-bit accumulator at every layer.
-/
namespace HighTriangularWindow

open OMA.R_oeis_a284641_R1

def g (k : ℕ) := k^2*(k+1)^2/4

def marked (Z s : ℕ) : Prop :=
  ∀ m : ℕ, Z.testBit m = true →
    ∃ b : Fin s → ℕ, (∀ i, ∃ k : ℕ, b i = k^2*(k+1)^2/4) ∧ ∑ i, b i = m

def mask (u : ℕ) := (1 <<< (u+1))-1

def layer (Z lo : ℕ) : ℕ → ℕ :=
  Nat.rec 0 (fun j prev => prev ||| (Z <<< g (lo+j)))

theorem layer_sound {Z s : ℕ} (h : marked Z s) (lo size : ℕ) :
    marked (layer Z lo size) (s+1) := by
  induction size with
  | zero =>
    intro m bit
    change (0:ℕ).testBit m = true at bit
    simp at bit
  | succ n ih =>
    intro m bit
    change (layer Z lo n ||| (Z <<< g (lo+n))).testBit m = true at bit
    rw [Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_iff] at bit
    rcases bit with keep|⟨le,old⟩
    · exact ih m keep
    · have step := add_one (lo+n) (h _ old)
      unfold g at le step
      rw [Nat.sub_add_cancel le] at step
      exact step

theorem trim {Z s : ℕ} (h : marked Z s) (cap : ℕ) : marked (Z &&& mask cap) s := by
  intro m bit
  rw [Nat.testBit_land,Bool.and_eq_true] at bit
  exact h m bit.1

def seed : ℕ → ℕ :=
  Nat.rec 1 (fun _ prev => layer prev 0 80 &&& mask 9500000)

theorem seed_sound (s : ℕ) : marked (seed s) s := by
  induction s with
  | zero =>
    intro m bit
    change ((2:ℕ)^0).testBit m = true at bit
    rw [Nat.testBit_two_pow,decide_eq_true_iff] at bit
    exact ⟨fun _ => 0, fun i => i.elim0, by simp [← bit]⟩
  | succ s ih => exact trim (layer_sound ih 0 80) _

def six := layer (seed 5) 20 79 &&& mask 24000000
def seven := layer six 45 75 &&& mask 52000000
def eight := layer seven 75 68
def window := mask 80000000 <<< 30000000

set_option maxRecDepth 8000 in
theorem six_ok : marked six 6 := by
  unfold six
  exact trim (layer_sound (seed_sound 5) 20 79) 24000000

set_option maxRecDepth 8000 in
theorem seven_ok : marked seven 7 := by
  unfold seven
  exact trim (layer_sound six_ok 45 75) 52000000

set_option maxRecDepth 8000 in
theorem sound : marked eight 8 := by
  unfold eight
  exact layer_sound seven_ok 75 68

theorem band (s t n : ℕ) (lo : s ≤ n) (hi : n ≤ s+t) :
    (mask t <<< s).testBit n = true := by
  unfold mask
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_iff,
    Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_iff]
  omega

theorem in_window {n : ℕ} (lo : 30000000 ≤ n) (hi : n ≤ 110000000) :
    window.testBit n = true := band 30000000 80000000 n lo hi

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full : eight &&& window = window := by decide +kernel

end HighTriangularWindow

open HighTriangularWindow

theorem OMA.solution : OMA.R_oeis_a284641_R1_H3_R1_H2_R2.H1 := by
  intro n lo hi
  have b : (eight &&& window).testBit n = true :=
    (congrArg (fun z => Nat.testBit z n) full).trans (in_window lo hi)
  rw [Nat.testBit_land,Bool.and_eq_true] at b
  exact sound n b.1
