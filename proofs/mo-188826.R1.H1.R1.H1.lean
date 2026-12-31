import OMAReductions.R_mo_188826_R1_H1_R1
import Mathlib
open List

-- Credit: @pankajarm
-- odd-branch certificate at https://github.com/lefttosolve2/open-math-agents/pull/295350.
-- Here we compare at half the exponent and reduce the other side modulo four.
namespace EvenHalf

def checkIndex (t : ℕ) : Bool :=
  let n := 2*t
  let p := 2*n*(n+1)+1
  decide (((1 : ℕ) <<< t) % p ≠ (2*n+1)^(t%4) % p ∨ t = 145 ∨ t = 215 ∨ t = 16320)

def block (b : ℕ) : Bool :=
  (range 2500).all fun j => checkIndex (2500*b+j+1)

theorem ckd1 (ν0 : _) (h : block ν0 = true := by decide +kernel) :
    block ν0 = true := h

set_option maxRecDepth 7000 in
section
def ok0 := ckd1 0

def ok1 := ckd1 1

def ok2 := ckd1 2

def ok3 := ckd1 3

def ok4 := ckd1 4

def ok5 := ckd1 5

def ok6 := ckd1 6

def ok7 := ckd1 7

def ok8 := ckd1 8

def ok9 := ckd1 9

def ok10 := ckd1 10

def ok11 := ckd1 11

def ok12 := ckd1 12

def ok13 := ckd1 13

def ok14 := ckd1 14

def ok15 := ckd1 15

def ok16 := ckd1 16

def ok17 := ckd1 17

def ok18 := ckd1 18

def ok19 := ckd1 19

def ok20 := ckd1 20

def ok21 := ckd1 21

def ok22 := ckd1 22

def ok23 := ckd1 23

def ok24 := ckd1 24

def ok25 := ckd1 25

def ok26 := ckd1 26

def ok27 := ckd1 27

def ok28 := ckd1 28

def ok29 := ckd1 29

def ok30 := ckd1 30

def ok31 := ckd1 31

def ok32 := ckd1 32

def ok33 := ckd1 33

def ok34 := ckd1 34

def ok35 := ckd1 35

def ok36 := ckd1 36

def ok37 := ckd1 37

def ok38 := ckd1 38

def ok39 := ckd1 39
end

theorem allBlocks (b : Fin 40) : block b = true := by
  fin_cases b
  exacts [ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, ok12, ok13, ok14, ok15, ok16, ok17, ok18, ok19, ok20, ok21, ok22, ok23, ok24, ok25, ok26, ok27, ok28, ok29, ok30, ok31, ok32, ok33, ok34, ok35, ok36, ok37, ok38, ok39]

end EvenHalf

open EvenHalf

theorem OMA.solution : OMA.R_mo_188826_R1_H1_R1.H1 := by
  intro t ht hmax n p h
  have hp : (p : ZMod p) = 0 := ZMod.natCast_self p
  have hrel : 2 * (n : ZMod p) * (n+1) + 1 = 0 := by
    unfold p at hp
    push_cast at hp
    exact hp
  have hi : (2 * (n : ZMod p) + 1)^2 = -1 := by linear_combination 2 * hrel
  have fourth : (2 * (n : ZMod p) + 1)^4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hi]
    ring
  have hz : 2^t ≡ (2*n+1)^(t%4) [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff ..).1
    push_cast
    rw [h]
    conv_lhs => rw [← Nat.mod_add_div t 4, pow_add, pow_mul, fourth, one_pow, mul_one]
  let b := (t-1)/2500
  have hb : b < 40 := by unfold b; omega
  have hc := allBlocks ⟨b,hb⟩
  rw [block, all_eq_true] at hc
  have he := hc ((t-1)%2500) (mem_range.2 (by omega))
  change checkIndex (2500*b+(t-1)%2500+1) = true at he
  rw [show 2500*b+(t-1)%2500+1 = t by unfold b; omega, checkIndex] at he
  rw [Nat.shiftLeft_eq, one_mul, decide_eq_true_eq] at he
  exact he.resolve_left (not_not.2 hz)
