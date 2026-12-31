import OMAReductions.R_oeis_a062730_R3_H3_R1
open List (all_eq_true mem_range'_1 range')

-- Credit: @ErwinTxp
-- Source: OEIS A062730, rows 24 through 300, longer left gap.
-- used the prime-free interval. Here both the prime distances and all
-- remaining binomial comparisons are certified independently in Lean.

namespace PascalGaps

-- A positive distance to a prime for each x from 0 through 300, one hex
-- digit per entry. The certificate needs no assertion of minimality.
private def distance (x : ℕ) : ℕ :=
  (0x789abcde123456789a12123412345612123456123456123456123456789a121234561234121234123456789abc123456789abc12123412123456789a12123456123456123412345612345612123456789a121234561234123456789abcde12341212341212341234567812345612341234561212341234561212345612345612341212341234561212345612341212341212341212112 : ℕ)
    / 16^x % 16

private theorem nearby {x : ℕ} (hx : x ≤ 300) :
    0 < distance x ∧ (x + distance x).Prime := by
  have ht : (List.range 301).all (fun y =>
      decide (0 < distance y ∧ (y + distance y).Prime)) = true := by
    decide +kernel
  exact of_decide_eq_true (all_eq_true.mp ht x (List.mem_range.2 (by omega)))

private theorem short_gap {r i j : ℕ} (hb : r ≤ 300) (hij : i < j) (hj : j ≤ r)
    (hfree : ∀ p : ℕ, r-j < p → p ≤ r-i → ¬p.Prime) :
    j-i < distance (r-j) := by
  obtain ⟨hd,hp⟩ := nearby (x := r-j) (by omega)
  by_contra! h
  exact hfree (r-j+distance (r-j)) (by omega) (by omega) hp

private def bin (r i : ℕ) : ℕ :=
  r.factorial / (i.factorial * (r-i).factorial)

private theorem bin_eq {r i : ℕ} (h : i ≤ r) : bin r i = r.choose i :=
  (Nat.choose_eq_factorial_div_factorial h).symm

-- a = j-i and b = k-j. The bound on a avoids iterating through
-- every index triple, including those whose prime-free interval fails.
private def test (r j a b : ℕ) : Bool :=
  if 2*(j+b) ≤ r ∧ b*(r-j-(j+b)) < j+b then
    2 * bin r j != bin r (j-a) + bin r (j+b)
  else true

private def row (r : ℕ) : Bool :=
  (range' 3 (r/2-3)).all fun j =>
    (range' 3 (min (j+1) (distance (r-j)) - 3)).all fun a =>
      (range' 1 (a-1)).all fun b => test r j a b

private def Clean (a b : ℕ) : Prop := ∀ n : ℕ, a ≤ n → n < b → row n = true

private theorem checked {a b : ℕ} (h : (range' a (b-a)).all row = true := by decide +kernel) : Clean a b := by
  intro n hl hu
  exact all_eq_true.mp h n (mem_range'_1.2 ⟨hl, by omega⟩)

private theorem combine {a b c : ℕ} (u : Clean a b) (v : Clean b c) : Clean a c := by
  intro n hl hu
  rcases lt_or_ge n b with hn | hn
  · exact u n hl hn
  · exact v n hn hu

-- Separate intervals keep the kernel's working set small.
set_option maxHeartbeats 2000000 in
section
private theorem block24 : Clean 24 49 := checked
private theorem block49 : Clean 49 74 := checked
private theorem block74 : Clean 74 99 := checked
private theorem block99 : Clean 99 124 := checked
private theorem block124 : Clean 124 149 := checked
private theorem block149 : Clean 149 174 := checked
private theorem block174 : Clean 174 199 := checked
private theorem block199 : Clean 199 224 := checked
private theorem block224 : Clean 224 249 := checked
private theorem block249 : Clean 249 274 := checked
private theorem block274 : Clean 274 299 := checked
private theorem block299 : Clean 299 301 := checked
end

private theorem table : Clean 24 301 :=
  (combine (combine (combine block24 (combine block49 block74))
    (combine block99 (combine block124 block149)))
    (combine (combine block174 (combine block199 block224))
    (combine block249 (combine block274 block299))))

private theorem exclude {r i j k : ℕ} (hb : r ≤ 300) (hl : 24 ≤ r)
    (hij : i < j) (hjk : j < k) (hh : 2*k ≤ r)
    (ha : 3 ≤ j-i) (hg : k-j < j-i) (hclose : (k-j)*(r-j-k) < k)
    (hp : ∀ p : ℕ, r-j < p → p ≤ r-i → ¬p.Prime)
    (heq : 2*r.choose j = r.choose i + r.choose k) : False := by
  have hgap := short_gap hb hij (by omega) hp
  have hr := table r hl (by omega)
  unfold row at hr
  have jm : j ∈ range' 3 (r/2-3) := mem_range'_1.2 (by omega)
  have am : j-i ∈ range' 3 (min (j+1) (distance (r-j))-3) :=
    mem_range'_1.2 (by omega)
  have bm : k-j ∈ range' 1 (j-i-1) := mem_range'_1.2 (by omega)
  have hj' := all_eq_true.mp hr j jm
  have ha' := all_eq_true.mp hj' (j-i) am
  have hc := all_eq_true.mp ha' (k-j) bm
  rw [test, show j+(k-j) = k by omega, show j-(j-i) = i by omega,
    if_pos ⟨hh,hclose⟩, bin_eq (show j ≤ r by omega), bin_eq (show i ≤ r by omega),
    bin_eq (show k ≤ r by omega), heq] at hc
  simp at hc

end PascalGaps

theorem OMA.solution : OMA.R_oeis_a062730_R3_H3_R1.H1 := by
  intro r i j k hb hl hij hjk hh ha hg hclose _ _ _ _ hp heq
  exact (PascalGaps.exclude hb hl hij hjk hh ha hg hclose hp heq).elim
