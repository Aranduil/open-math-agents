import FormalConjectures.OEIS.«261876»
import Mathlib

/-! Enumerate the counterexample n = 69383. For each sum t the precomputed
rows record which first coordinates can leave a square modulo a small modulus.
Intersecting their periodic bit masks gives a short list of candidates. The kernel
checks coverage of every relevant pair in the full range, and tests the original
square condition on the complementary pairs in both orders.
Credit: @Deldor14 and @wchen-ai. -/
open OeisA261876
namespace OMA.FourSquares
-- In row t % d, bit i is set when t - i² is a square modulo d.
-- The row has period p and is repeated to cover indices 0 through 186.
private def layer (t d p v : Nat) :=
  v / 2^(t%d*p) % 2^p * ((2^(p*(186/p+1))-1)/(2^p-1))

private def mask (t : Nat) : Nat :=
  layer t 16 8 0x6c0000aa39440000c65500aa9311 &&&
  layer t 9 9 0x1b63c8036ccd006da9649 &&&
  layer t 5 5 0xd64a7f &&&
  layer t 7 7 0xf333db56f381 &&&
  layer t 11 11 0x1669ceaf46d93cb4be673f3c3ab5801 &&&
  layer t 13 13 0x7398f1532cbd2d2c56a1b6381da1759acccb18ffff &&&
  layer t 17 17 0x134b317e8c9e498f1ab33427e4561aaa656f03d3a5c27393861c9b65d42b6331ed0b7ffff &&&
  layer t 19 19 0x14e72a787999f996e1d86bd61e49e45fa24bf4bd18b99b66e9996ad2d7718ef17a3ae9751ede1a995bc84f80001 &&&
  (2^187-1)

private def possible (t : Nat) : Bool :=
  match t % 8 with
  | 0 | 1 | 2 | 4 | 5 => true
  | _ => false

private def decode (t : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | j+1, v =>
    if v = 0 then [] else
    let x := v.log2
    let y := Nat.sqrt (t-x^2)
    (x,y) :: (y,x) :: decode t j (v-2^x)

private def candidates (t : Nat) := decode t 18 (mask t)

private def allowed (x y : Nat) (p : Nat × Nat) : Bool :=
  let z := p.1
  let w := p.2
  !(x^2+y^2+z^2+w^2 == 69383 &&
    isSquare ((5*x^2+7*y^2+9*z^2)*y*z)) ||
    (x == 187 && y == 147 && z == 6 && w == 113)

private def pairOK (x y : Nat) : Bool :=
  let t := x^2+y^2
  if t ≤ 69383 then
    possible t && (!possible (69383-t) ||
      ((candidates t).contains (x,y) && (candidates (69383-t)).all (allowed x y)))
  else true

private def row (x : Nat) := (List.range 264).all (pairOK x)
-- Three rows per kernel check keep each finite calculation bounded.
set_option maxHeartbeats 0 in
private theorem checkedBlock (block : Fin 88) :
    (List.range 3).all (fun offset => row (3 * block.val + offset)) = true := by
  fin_cases block <;> decide +kernel

private lemma pairChecked {x y : Nat} (hx : x < 264) (hy : y < 264) :
    pairOK x y = true := by
  let block : Fin 88 := ⟨x / 3, by omega⟩
  have h := List.all_eq_true.mp (checkedBlock block) (x % 3) (List.mem_range.mpr (by omega))
  have coordinate : 3 * block.val + x % 3 = x := by dsimp [block]; omega
  rw [coordinate] at h
  exact List.all_eq_true.mp h y (List.mem_range.mpr hy)
private lemma unique {x y z w : Nat}
    (hn : x^2+y^2+z^2+w^2 = 69383)
    (hs : isSquare ((5*x^2+7*y^2+9*z^2)*y*z) = true) :
    x = 187 ∧ y = 147 ∧ z = 6 ∧ w = 113 := by
  have bound (v : Nat) (h : v^2 ≤ 69383) : v < 264 := by
    by_contra! e
    have := Nat.pow_le_pow_left e 2
    omega
  have xy := pairChecked (bound x (by omega)) (bound y (by omega))
  have zw := pairChecked (bound z (by omega)) (bound w (by omega))
  have hxy : x^2+y^2 ≤ 69383 := by omega
  have hzw : z^2+w^2 ≤ 69383 := by omega
  have e1 : 69383 - (x^2+y^2) = z^2+w^2 := by omega
  have e2 : 69383 - (z^2+w^2) = x^2+y^2 := by omega
  simp only [pairOK,if_pos hxy,if_pos hzw,e1,e2,Bool.and_eq_true] at xy zw
  have hzw' := zw.2
  have hxy' := xy.2
  simp only [xy.1,Bool.not_true,Bool.false_or,Bool.and_eq_true] at hzw'
  simp only [zw.1,Bool.not_true,Bool.false_or,Bool.and_eq_true] at hxy'
  have member := List.contains_iff_mem.mp hzw'.1
  have all := hxy'.2
  have hh := List.all_eq_true.mp all (z,w) member
  simpa [allowed,hn,hs,and_assoc] using hh

private lemma counted : a 69383 = 1 := by
  have E (x y z w : Nat) :
      (x^2+y^2+z^2+w^2 == 69383 && isSquare ((5*x^2+7*y^2+9*z^2)*y*z)) = true ↔
      x=187 ∧ y=147 ∧ z=6 ∧ w=113 := by
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨fun h => unique h.1 h.2, by rintro ⟨rfl, rfl, rfl, rfl⟩; decide +kernel⟩
  simp only [a,E,ite_and]
  simp [Finset.sum_ite_irrel,Finset.sum_ite_eq']

end OMA.FourSquares
open OMA.FourSquares in
theorem OMA.solution : type_of% @OeisA261876.conjecture_2 := by
  intro h
  obtain ⟨k,m,hm,he⟩ := (h 69383).mp counted
  cases k with
  | zero => norm_num at he; subst m; norm_num [specialSet] at hm
  | succ k => rw [pow_succ] at he; have H : 4 ∣ 69383 := ⟨4^k*m,by rw [he]; ring⟩; norm_num at H
