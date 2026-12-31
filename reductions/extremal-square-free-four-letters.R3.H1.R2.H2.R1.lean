import OMAReductions.R_extremal_square_free_four_letters_R3_H1_R2

-- Credit: @mikkolaaks0
-- Credit: @longvvy
-- Source: proofs/extremal-square-free-four-letters.R3.H2.R1.H1.lean
-- Source: reductions/extremal-square-free-four-letters.R3.H1.R2.lean
-- Building on R3 by @djinyus and the first-loss cut by @czm111111.

/-!
# Rigidity at the first missing letter

The length of the three-letter region is unbounded in the question.
If the two holes cannot be found, we prove the entire word at the cut
has to look like 30201020, up to renaming symbols. The 1 sits at b.
We then prove that the gap just before the cut cannot be double.
This leaves only two prefix counts with a fixed eight-letter boundary.

The leftward test adapts @longvvy's certificate method from the other
branch. Here a repeat at distance two is allowed. Instead of stopping
there, we explore those cases too and certify that only the exact
five-letter suffix 02010 survives. The last symbol is constrained by
the first-loss assumption. Both searches are checked by the kernel.
-/

namespace OMA.R_extremal_square_free_four_letters_R3_H1_R2_H2_R1

open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R3
  (no_equal_shift common_block adjacent_diff neighbors capacity final_slot)
open OMA.R_extremal_square_free_four_letters_R3_H1_R2 (mark short_end)
open Finset

/- The fixed word beginning at r is 30201020 up to a renaming of letters.
The marking boundary is its fifth position, even though the last three
letters can be part of a witness. We remove the final gap of the prefix
as well. If that gap is empty, the shorter prefix must have surplus two. -/
open Classical in
def H1 : Prop :=
  ∀ w : List (Fin 4), SquareFree w → ∀ a r : ℕ,
    1 ≤ a → a+2 < r → r+8 ≤ w.length →
    w[r+1]? = w[r+3]? → w[r+1]? = w[r+5]? →
    w[r+6]? = w[r+2]? → w[r+7]? = w[r+1]? →
    (∀ i, r < i → i ≤ r+5 → w[i]? ≠ w[r]?) →
    let C := fun g : ℕ => ((univ : Finset (Fin 4)).filter (fun c =>
      ∃ s A B t : List (Fin 4), B ≠ [] ∧ g = (s ++ A).length ∧
        (s ++ A ++ B ++ A).length ≤ r+4 ∧ w = s ++ A ++ B ++ A ++ c :: B ++ t)).card
    0 < C a → C (a+1) = 2 → C (r-1) = 0 →
    (∑ i ∈ Ico (a+1) (r-1), C i) + (a+1) ≠ r+1

/- With a mark at r−1 the shorter prefix would instead have surplus one. -/
open Classical in
def H2 : Prop :=
  ∀ w : List (Fin 4), SquareFree w → ∀ a r : ℕ,
    1 ≤ a → a+2 < r → r+8 ≤ w.length →
    w[r+1]? = w[r+3]? → w[r+1]? = w[r+5]? →
    w[r+6]? = w[r+2]? → w[r+7]? = w[r+1]? →
    (∀ i, r < i → i ≤ r+5 → w[i]? ≠ w[r]?) →
    let C := fun g : ℕ => ((univ : Finset (Fin 4)).filter (fun c =>
      ∃ s A B t : List (Fin 4), B ≠ [] ∧ g = (s ++ A).length ∧
        (s ++ A ++ B ++ A).length ≤ r+4 ∧ w = s ++ A ++ B ++ A ++ c :: B ++ t)).card
    0 < C a → C (a+1) = 2 → C (r-1) = 1 →
    (∑ i ∈ Ico (a+1) (r-1), C i) + (a+1) ≠ r

/-- Read the two copies pointwise. If the first A covered a-1,
its mate would put the missing letter strictly before the charge. -/
theorem blocks {w : List (Fin 4)} {a b : ℕ} {z c : Fin 4} {g : ℕ} (ha : 1 ≤ a)
    (mark : w[a-1]? = some z)
    (absent : ∀ i, a ≤ i → i ≤ b → w[i]? ≠ some z) (ag : a ≤ g)
    (hc : ∃ s A B t : List (Fin 4), B ≠ [] ∧ g = (s ++ A).length ∧
        (s ++ A ++ B ++ A).length ≤ b ∧ w = s ++ A ++ B ++ A ++ c :: B ++ t) :
    ∃ j k l : ℕ, 0 < l ∧ j = g+l+k ∧ j ≤ b ∧ k ≤ g-a ∧ w[j]? = some c ∧
      (∀ u < k, w[g-1-u]? = w[j-1-u]?) ∧ (∀ u < l, w[g+u]? = w[j+1+u]?) := by
  obtain ⟨s,A,B,t,hB,eg,hp,e⟩ := hc
  let j := (s ++ A ++ B ++ A).length
  have hj : j = g+B.length+A.length := by simp only [j,eg,List.length_append]
  have hl := List.length_pos_iff.mpr hB
  have left (u : ℕ) (hu : u < A.length) : w[g-1-u]? = w[j-1-u]? := by
    apply common_block (s:=s) (u:=s++A++B) (X:=A)
      (t:=B ++ A ++ c::B ++ t) (v:=c::B ++ t)
    all_goals first | (simp [e,List.append_assoc]; done) |
      (simp only [j,eg,List.length_append]; omega)
  have hk : A.length ≤ g-a := by
    by_contra! big
    have h := left (g-a) big
    rw [show g-1-(g-a) = a-1 by omega,mark] at h
    change j ≤ b at hp
    exact absent (j-1-(g-a)) (by omega) (by omega) h.symm
  refine ⟨j,A.length,B.length,hl,hj,hp,hk,?_,left,?_⟩
  · rw [e,List.append_assoc _ (c::B) t,List.getElem?_append_right (le_refl j)]
    change ((c :: B) ++ t)[j-j]? = some c
    simp
  · intro u hu
    apply common_block (s:=s++A) (u:=s++A++B++A++[c]) (X:=B)
      (t:=A ++ c::B ++ t) (v:=t)
    all_goals first | (simp [e,List.append_assoc]; done) | (simp [j,eg] <;> omega)

/- A ternary suffix with a double at its start and no early holes.
Check the gaps backwards to determine its length and its repeated symbol.
The search needs the missing letter to remain absent through b+1. -/
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 8192 in
theorem ternary {v : ℕ → ℕ} {a b : ℕ}
    (wide : a+3 ≤ b) (small : ∀ i, a ≤ i → i ≤ b → v i < 3)
    (free : ∀ i p, 0 < p → i+2*p ≤ b+2 → (∀ u < p, v (i+u) = v (i+p+u)) → False)
    (supply : ∀ g h, a ≤ g → g+3 ≤ b → (g = a ∨ h+1 = g) →
      ∃ j k l : ℕ, 0 < l ∧ j = g+l+k ∧ j ≤ b ∧ k ≤ g-a ∧ v j ≠ v h ∧
        (∀ u < k, v (g-1-u) = v (j-1-u)) ∧ (∀ u < l, v (g+u) = v (j+1+u)))
    (x : v (b-1) = 0) (y : v b = 1) (last : v (b+1) = 0 ∨ v (b+1) = 2) :
    b = a+3 ∧ v a = v (a+2) ∧ v a = v (a+4) := by
  by_contra ne
  let readAt (xs : List ℕ) (i : ℕ) := xs[i]?.getD 0
  let every (p : ℕ → Bool) (n : ℕ) := (List.range n).all p
  have every_iff {p : ℕ → Bool} {n : ℕ} :
      every p n = true ↔ ∀ i < n, p i = true := by
    simp [every, List.all_eq_true]
  /- Queries 0 and 1 ask for an initial charge avoiding the second or
  third letter, respectively. Query i+1 for i > 0 asks for a charge at i
  avoiding the preceding letter. The first two queries are available only
  when the whole interval is visible. -/
  let gap (q : ℕ) := q - 1
  let avoid (q : ℕ) := if q < 2 then q + 1 else q - 2

  /- Check a condition on every possible pair (j, |B|), where j is the
  position of c. We try j = i+s+1 and |A| = k. Compare just the visible
  portions of both repeated blocks. -/
  let audit (xs : List ℕ) (full : Bool) (q : ℕ) (test : ℕ → ℕ → Bool) : Bool :=
    let n := xs.length
    let i := gap q
    (full || decide (2 ≤ q)) && decide (i+5 ≤ n) &&
    every (fun s =>
      let j := i+s+1
      !(readAt xs (j+1) == readAt xs i && readAt xs j != readAt xs (avoid q)) ||
      every (fun k =>
        let l := s+1-k
        !((!full || decide (k ≤ i)) &&
          every (fun u => readAt xs (i-1-u) == readAt xs (j-1-u)) (min k i) &&
          every (fun u => readAt xs (i+u) == readAt xs (j+1+u)) (min l (n-(j+1)))) ||
        test j l) (s+1)) (n-i-2)

  /- All matches cover the same exterior position and agree on whether
  its letter is r. -/
  let forces (xs : List ℕ) (full : Bool) (q t r : ℕ) (e : Bool) : Bool :=
    audit xs full q fun j l =>
      let u := xs.length+t-(j+1)
      decide (u < l) && ((readAt xs (gap q+u) == r) == e)
  -- None denotes the terminal shape. A single query denotes no match,
  -- a pair of queries denotes conflicting requirements on an exterior letter.
  let Reason := Option (ℕ × Option (ℕ × ℕ × ℕ))
  let reject (xs : List ℕ) (full : Bool) (r : Reason) : Bool :=
    match r with
    | none => full && (decide (xs.length < 5) ||
        (decide (xs.length = 5) && readAt xs 0 == readAt xs 2 &&
          readAt xs 0 == readAt xs 4))
    | some (q, none) => audit xs full q (fun _ _ => false)
    | some (q, some (q',t,c)) => forces xs full q t c true && forces xs full q' t c false
  let Fits (d : ℕ) (xs : List ℕ) :=
    d + xs.length = b+2 ∧ ∀ i < xs.length, readAt xs i = v (d+i)
  have audit_sound {d : ℕ} {xs : List ℕ} {full : Bool} {q : ℕ}
      (fit : Fits d xs) (ad : a ≤ d)
      (start : full = true → d = a) {test : ℕ → ℕ → Bool}
      (ok : audit xs full q test = true) :
      ∃ j l, test j l = true ∧ j+1 < xs.length ∧ gap q+l ≤ j ∧
        ∀ u < l, v (d+(gap q+u)) = v (d+(j+1+u)) := by
    simp only [audit, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨hq,hi⟩,casesJ⟩ := ok
    have len := fit.1
    have hh : avoid q < xs.length := by
      unfold avoid
      unfold gap at hi
      split <;> omega
    have choice : d+gap q = a ∨ d+avoid q+1 = d+gap q := by
      by_cases lt : q < 2
      · have e := start (hq.resolve_right (by omega))
        left
        unfold gap
        omega
      · right
        unfold avoid gap
        rw [if_neg lt]
        omega
    obtain ⟨p,k,l,hl,hp,pb,hk,ne,left,right⟩ :=
      supply (d+gap q) (d+avoid q) (by omega) (by omega) choice
    let s := l+k-1
    let j := gap q+s+1
    have pj : p = d+j := by unfold j s; omega
    have jb : j+1 < xs.length := by omega
    have gi : j = gap q+s+1 := rfl
    have ls : l = s+1-k := by unfold s; omega
    have js := every_iff.mp casesJ s (by omega)
    have first : (readAt xs (j+1) == readAt xs (gap q) &&
        readAt xs j != readAt xs (avoid q)) = true := by
      rw [fit.2 _ jb,fit.2 _ (by omega),fit.2 _ (by omega),fit.2 _ hh]
      simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
      rw [← Nat.add_assoc,← pj]
      exact ⟨(right 0 hl).symm,ne⟩
    rw [first,Bool.not_true,Bool.false_or] at js
    have ks := every_iff.mp js k (by omega)
    have seen : (!full || decide (k ≤ gap q)) = true := by
      cases full
      · rfl
      · have := start rfl
        simp only [Bool.not_true,Bool.false_or,decide_eq_true_eq]
        omega
    have al : every (fun u => readAt xs (gap q-1-u) == readAt xs (j-1-u))
        (min k (gap q)) = true := by
      apply every_iff.mpr
      intro u hu
      rw [fit.2 _ (by omega),fit.2 _ (by omega),beq_iff_eq,
        show d+(gap q-1-u) = d+gap q-1-u by omega,
        show d+(j-1-u) = p-1-u by omega]
      exact left u (by omega)
    have br : every (fun u => readAt xs (gap q+u) == readAt xs (j+1+u))
        (min (s+1-k) (xs.length-(j+1))) = true := by
      apply every_iff.mpr
      intro u hu
      rw [fit.2 _ (by omega),fit.2 _ (by omega),beq_iff_eq,
        show d+(gap q+u) = d+gap q+u by omega,
        show d+(j+1+u) = p+1+u by omega]
      exact right u (by omega)
    rw [seen,al,br] at ks
    refine ⟨j,l,?_,jb,by omega,?_⟩
    · rw [ls]
      exact ks
    · intro u hu
      rw [show d+(gap q+u) = d+gap q+u by omega,show d+(j+1+u) = p+1+u by omega]
      exact right u hu


  have forces_sound {d : ℕ} {xs : List ℕ} {full : Bool} {q : ℕ}
      (fit : Fits d xs) (ad : a ≤ d)
      (start : full = true → d = a) {t r : ℕ} {e : Bool}
      (ok : forces xs full q t r e = true) :
      (v (d+(xs.length+t)) == r) = e := by
    unfold forces at ok
    obtain ⟨j,l,test,hj,gl,right⟩ := audit_sound (q := q) (test := fun j l =>
      let u := xs.length+t-(j+1)
      decide (u < l) && ((readAt xs (gap q+u) == r) == e)) fit ad start ok
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at test
    let u := xs.length+t-(j+1)
    have hu : u < l := test.1
    have same := right u hu
    rw [show j+1+u = xs.length+t by unfold u; omega] at same
    rw [← same,← fit.2 _ (by omega)]
    exact test.2
  have reject_sound {d : ℕ} {xs : List ℕ} {full : Bool}
      (fit : Fits d xs) (ad : a ≤ d) (start : full = true → d = a) {reason : Reason}
      (ok : reject xs full reason = true) : False := by
    rcases reason with _|⟨q,_|⟨q',t,r⟩⟩
    · simp only [reject,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
      have da := start ok.1
      have len := fit.1
      obtain ⟨⟨n,e⟩,f⟩ := ok.2.resolve_left (by omega)
      rw [fit.2 _ (by omega),fit.2 _ (by omega)] at e
      rw [fit.2 _ (by omega),fit.2 _ (by omega)] at f
      rw [da] at e f
      exact ne ⟨by omega,e,f⟩
    · change audit xs full q (fun _ _ => false) = true at ok
      obtain ⟨_,_,h,_⟩ := audit_sound (q := q) (test := fun _ _ => false) fit ad start ok
      contradiction
    · change (forces xs full q t r true && forces xs full q' t r false) = true at ok
      rw [Bool.and_eq_true] at ok
      have h := forces_sound fit ad start ok.1
      have k := forces_sound fit ad start ok.2
      rw [h] at k
      contradiction
  -- A certificate is a Boolean test with a proof that a positive result
  -- excludes every realization of the tested suffix. Higher-order trees
  -- are evaluated once on Boolean functions and once on certified tests.
  let OK (f : List ℕ → Bool) := ∀ {d : ℕ} {xs : List ℕ},
    Fits d xs → a ≤ d → d ≤ b → f xs = true → False
  let sq (p : ℕ) (xs : List ℕ) := decide (0 < p) && decide (2*p ≤ xs.length) &&
    every (fun i => readAt xs i == readAt xs (p+i)) p
  let dead (r : Reason) (xs : List ℕ) := reject xs false r
  let br (r : Reason) (f g h : List ℕ → Bool) (xs : List ℕ) :=
    reject xs true r && f (0::xs) && g (1::xs) && h (2::xs)
  let Node := {f : List ℕ → Bool // OK f}
  let sqOK (p : ℕ) : Node := ⟨sq p, by
    intro d xs fit _ _ ok
    simp only [sq,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨hp,le⟩,h⟩ := ok
    have := fit.1
    apply free d p hp (by omega)
    intro i hi
    have eq := every_iff.mp h i hi
    rw [beq_iff_eq,fit.2 _ (by omega),fit.2 _ (by omega),← Nat.add_assoc] at eq
    exact eq⟩
  let deadOK (r : Reason) : Node := ⟨dead r, by
    intro d xs fit ad _ ok
    exact reject_sound fit ad (full := false) (reason := r) (by simp) ok⟩
  let brOK (r : Reason) (f g h : Node) : Node := ⟨br r f.val g.val h.val, by
    intro d xs fit ad db ok
    simp only [br,Bool.and_eq_true] at ok
    obtain ⟨⟨⟨halt,cx⟩,cy⟩,cz⟩ := ok
    have gt : a < d := by
      by_contra! le
      exact reject_sound fit ad (fun _ => by omega) halt
    have step : Fits (d-1) (v (d-1)::xs) := by
      constructor
      · rw [List.length_cons]
        have := fit.1
        omega
      · intro i hi
        cases i with
        | zero => rfl
        | succ i =>
          rw [List.length_cons] at hi
          change readAt xs i = _
          rw [fit.2 i (by omega),show d-1+(i+1) = d+i by omega]
    have hlt := small (d-1) (by omega) (by omega)
    interval_cases v (d-1)
    · exact f.property step (by omega) (by omega) cx
    · exact g.property step (by omega) (by omega) cy
    · exact h.property step (by omega) (by omega) cz⟩
  let cert010 {T : Type} (s : ℕ → T) (d : Reason → T) (j : Reason → T → T → T → T) : T :=
      (j none (s 1) (s 2)
      (j none (j none (s 1) (j (some (0,none)) (d (some (2,none))) (s 1)
      (j (some (0,none)) (d (some (2,none))) (j (some (0,none)) (j (some (0,none)) (s 1) (d (some (2,none)))
      (j (some (0,none)) (j (some (0,some (3,0,2))) (s 1) (j (some (1,some (4,0,2))) (j (some (0,some (5,0,2))) (s 1) (s 2)
      (j (some (0,none)) (s 4) (j (some (0,none)) (d (some (2,none))) (s 1)
      (j (some (0,none)) (j (some (1,none)) (s 1) (j (some (0,none)) (d (some (3,none))) (s 1)
      (j (some (1,none)) (s 3) (j (some (0,none)) (j (some (0,none)) (s 1) (j (some (0,none)) (s 2) (s 1)
      (j (some (0,none)) (j (some (1,none)) (s 1) (j (some (2,none)) (d (some (3,none))) (s 1)
      (s 3))
      (d (some (5,none)))) (s 4)
      (s 1)))
      (j (some (0,none)) (d (some (3,some (15,5,1)))) (j (some (1,none)) (s 3) (s 1)
      (j (some (0,none)) (d (some (4,none))) (s 2)
      (s 1)))
      (s 1))) (s 1)
      (s 2))
      (s 1)))
      (j (some (0,none)) (s 2) (j (some (0,none)) (j (some (0,none)) (s 1) (d (some (5,some (13,0,2))))
      (j (some (1,none)) (d (some (3,some (14,2,0)))) (s 3)
      (s 1))) (s 1)
      (s 4))
      (s 1))) (s 2)
      (s 1)))
      (s 1))) (s 1)
      (s 6))
      (s 2)) (j (some (1,none)) (s 3) (s 1)
      (j (some (0,none)) (j (some (1,none)) (s 1) (j (some (0,none)) (d (some (3,none))) (s 1)
      (j (some (1,none)) (s 3) (j (some (0,none)) (j (some (0,none)) (s 1) (j (some (0,none)) (s 2) (s 1)
      (j (some (0,none)) (j (some (1,none)) (s 1) (j (some (2,none)) (d (some (3,none))) (s 1)
      (s 3))
      (j (some (0,none)) (s 2) (j (some (0,none)) (j (some (0,none)) (s 1) (j (some (0,none)) (s 2) (s 1)
      (j (some (1,none)) (s 6) (j (some (0,none)) (j (some (0,none)) (s 1) (s 4)
      (d (some (7,none)))) (s 1)
      (s 2))
      (s 1)))
      (j (some (1,none)) (j (some (0,some (12,1,0))) (s 1) (j (some (0,none)) (j (some (2,none)) (s 1) (s 2)
      (j (some (0,none)) (s 4) (j (some (0,none)) (j (some (2,none)) (s 1) (d (some (6,none)))
      (s 3)) (s 1)
      (d (some (5,none))))
      (s 1))) (s 1)
      (j (some (0,none)) (j (some (1,none)) (s 1) (s 3)
      (j (some (0,none)) (s 2) (j (some (0,none)) (d (some (5,none))) (s 1)
      (j (some (0,none)) (j (some (6,none)) (s 1) (j (some (0,none)) (d (some (8,none))) (s 1)
      (j (some (1,none)) (s 3) (j (some (0,none)) (d (some (4,some (23,4,2)))) (s 1)
      (s 2))
      (s 1)))
      (s 4)) (s 2)
      (s 1)))
      (s 1))) (j (some (0,none)) (d (some (4,some (16,1,0)))) (s 1)
      (s 2))
      (s 1)))
      (s 2)) (s 3)
      (s 1))) (s 1)
      (j (some (0,none)) (j (some (3,none)) (s 1) (j (some (0,none)) (d (some (5,none))) (s 1)
      (j (some (1,none)) (s 3) (j (some (0,none)) (d (some (4,some (15,4,2)))) (s 1)
      (s 2))
      (s 1)))
      (s 4)) (s 2)
      (s 1)))
      (s 1))) (s 4)
      (s 1)))
      (j (some (1,none)) (d (some (3,some (6,0,1)))) (s 8)
      (s 1))) (s 1)
      (s 2))
      (s 1)))
      (j (some (0,none)) (s 2) (j (some (0,none)) (j (some (0,none)) (s 1) (j (some (0,none)) (s 2) (s 1)
      (j (some (0,none)) (j (some (1,none)) (s 1) (j (some (2,none)) (j (some (0,some (9,2,0))) (s 1) (s 2)
      (j (some (0,none)) (j (some (2,none)) (s 1) (j (some (3,none)) (s 4) (s 1)
      (j (some (0,none)) (j (some (1,none)) (s 1) (s 3)
      (d (some (6,none)))) (d (some (5,none)))
      (s 1)))
      (s 2)) (j (some (0,none)) (j (some (2,none)) (s 1) (j (some (0,none)) (s 2) (s 1)
      (d (some (4,none))))
      (s 3)) (s 1)
      (j (some (0,none)) (d (some (4,some (13,2,0)))) (s 2)
      (s 1)))
      (s 1))) (s 1)
      (s 3))
      (j (some (0,none)) (s 2) (j (some (1,none)) (s 6) (s 1)
      (j (some (0,none)) (j (some (6,none)) (s 1) (d (some (7,none)))
      (s 4)) (s 2)
      (s 1)))
      (s 1))) (j (some (0,none)) (d (some (3,none))) (s 1)
      (s 2))
      (s 1)))
      (j (some (1,none)) (d (some (3,some (6,0,1)))) (s 3)
      (s 1))) (s 1)
      (s 4))
      (s 1))) (s 2)
      (s 1)))
      (s 1))) (s 1)
      (s 2))
      (s 1)))
      (s 2)) (j (some (0,none)) (d (some (2,none))) (s 1)
      (j (some (0,none)) (j (some (1,none)) (s 1) (j (some (0,none)) (d (some (3,none))) (s 1)
      (j (some (1,none)) (s 3) (j (some (0,none)) (j (some (0,none)) (s 1) (j (some (0,none)) (s 2) (s 1)
      (j (some (0,none)) (j (some (1,none)) (s 1) (j (some (2,none)) (d (some (3,none))) (s 1)
      (s 3))
      (d (some (5,none)))) (s 4)
      (s 1)))
      (j (some (0,none)) (d (some (3,some (6,0,1)))) (j (some (1,none)) (s 3) (s 1)
      (j (some (0,none)) (d (some (4,none))) (s 2)
      (s 1)))
      (s 1))) (s 1)
      (s 2))
      (s 1)))
      (j (some (0,none)) (s 2) (j (some (0,none)) (j (some (0,none)) (s 1) (j (some (0,none)) (s 2) (s 1)
      (j (some (0,none)) (j (some (1,none)) (s 1) (j (some (2,none)) (j (some (0,some (9,2,0))) (s 1) (s 2)
      (j (some (1,none)) (j (some (0,some (2,1,0))) (s 1) (j (some (0,none)) (s 4) (s 1)
      (j (some (0,none)) (j (some (1,none)) (s 1) (s 3)
      (d (some (3,none)))) (d (some (5,some (14,2,0))))
      (s 1)))
      (s 2)) (j (some (0,none)) (j (some (1,some (2,0,1))) (s 1) (j (some (0,none)) (s 2) (s 1)
      (d (some (4,some (14,2,0)))))
      (s 3)) (s 1)
      (d (some (3,none))))
      (s 1))) (s 1)
      (s 3))
      (d (some (3,none)))) (d (some (2,none)))
      (s 1)))
      (d (some (2,some (5,0,1))))) (s 1)
      (s 4))
      (s 1))) (s 2)
      (s 1)))
      (s 1)))
  have valid010 : cert010 sq dead br [0,1,0] = true := by
    unfold cert010 br dead sq reject forces audit every readAt gap avoid Reason
    decide +kernel
  have check010 : OK (cert010 sq dead br) := (cert010 sqOK deadOK brOK).property
  let cert012 {T : Type} (s : ℕ → T) (d : Reason → T) (j : Reason → T → T → T → T) : T :=
      (j none (s 1) (j none (s 2) (s 1)
      (j (some (0,none)) (j (some (0,none)) (s 1) (d (some (2,none)))
      (j (some (0,some (3,0,0))) (s 2) (j (some (1,none)) (j (some (0,none)) (s 1) (d (some (3,none)))
      (j (some (1,none)) (j (some (0,none)) (s 1) (j (some (0,none)) (j (some (0,none)) (s 1) (s 2)
      (j (some (3,none)) (s 4) (j (some (1,none)) (j (some (2,none)) (s 1) (d (some (3,none)))
      (s 3)) (s 1)
      (d (some (5,none))))
      (s 1))) (s 1)
      (j (some (0,none)) (j (some (1,none)) (s 1) (s 3)
      (j (some (0,some (3,0,0))) (s 2) (j (some (1,none)) (j (some (2,none)) (s 1) (d (some (3,none)))
      (s 8)) (s 1)
      (j (some (0,none)) (j (some (0,none)) (s 1) (j (some (0,none)) (j (some (0,none)) (s 1) (s 2)
      (j (some (1,none)) (j (some (0,none)) (s 1) (j (some (0,none)) (s 4) (s 1)
      (j (some (0,none)) (j (some (1,none)) (s 1) (s 3)
      (j (some (0,some (3,0,0))) (s 2) (d (some (4,some (15,5,0))))
      (s 1))) (d (some (5,some (13,0,0))))
      (s 1)))
      (s 2)) (j (some (1,none)) (j (some (2,none)) (s 1) (j (some (0,some (12,0,0))) (s 2) (s 1)
      (j (some (0,some (1,0,0))) (j (some (0,none)) (s 1) (j (some (1,none)) (j (some (0,none)) (s 1) (s 2)
      (j (some (1,none)) (j (some (0,none)) (s 1) (j (some (0,none)) (s 4) (s 1)
      (j (some (0,none)) (j (some (1,none)) (s 1) (s 3)
      (j (some (0,some (3,0,0))) (s 2) (d (some (4,some (23,5,0))))
      (s 1))) (d (some (8,some (21,0,0))))
      (s 1)))
      (s 2)) (d (some (5,some (18,0,0))))
      (s 1))) (s 1)
      (s 3))
      (j (some (0,some (3,0,0))) (s 2) (d (some (4,some (16,2,1))))
      (s 1))) (j (some (0,some (2,0,1))) (j (some (0,none)) (s 1) (s 4)
      (j (some (1,none)) (d (some (5,some (17,0,0)))) (j (some (1,none)) (s 3) (s 1)
      (d (some (6,some (18,0,0)))))
      (s 1))) (s 1)
      (s 2))
      (s 1)))
      (s 3)) (s 1)
      (j (some (0,none)) (j (some (1,none)) (s 1) (s 6)
      (j (some (5,none)) (s 2) (j (some (6,none)) (d (some (7,none))) (s 1)
      (s 4))
      (s 1))) (s 2)
      (s 1)))
      (s 1))) (s 1)
      (j (some (2,none)) (s 3) (d (some (3,none)))
      (s 1)))
      (s 4)) (s 2)
      (s 1)))
      (s 1))) (d (some (3,none)))
      (s 1)))
      (s 2)) (s 3)
      (s 1))) (s 1)
      (d (some (2,some (5,0,0)))))
      (s 1))) (d (some (2,none)))
      (s 1)))
      (j none (j (some (0,none)) (s 1) (j (some (0,none)) (d (some (2,none))) (s 1)
      (j (some (0,none)) (j (some (1,none)) (s 1) (s 3)
      (j (some (0,some (3,0,0))) (s 2) (j (some (1,none)) (j (some (1,none)) (s 1) (d (some (3,none)))
      (j (some (2,none)) (j (some (3,none)) (s 1) (d (some (4,none)))
      (s 2)) (s 3)
      (s 1))) (s 1)
      (j (some (0,none)) (j (some (0,none)) (s 1) (j (some (0,none)) (d (some (5,some (8,0,0)))) (s 1)
      (j (some (2,none)) (s 3) (d (some (3,none)))
      (s 1)))
      (s 4)) (s 2)
      (s 1)))
      (s 1))) (d (some (3,none)))
      (s 1)))
      (s 2)) (j (some (1,none)) (s 3) (s 1)
      (j (some (0,none)) (j (some (0,none)) (s 1) (j (some (0,none)) (d (some (3,none))) (s 1)
      (j (some (2,none)) (s 3) (j (some (3,none)) (d (some (4,none))) (s 1)
      (s 2))
      (s 1)))
      (d (some (2,none)))) (s 2)
      (s 1)))
      (s 1)))
  have valid012 : cert012 sq dead br [0,1,2] = true := by
    unfold cert012 br dead sq reject forces audit every readAt gap avoid Reason
    decide +kernel
  have check012 : OK (cert012 sq dead br) := (cert012 sqOK deadOK brOK).property
  have fit : Fits (b-1) [0,1,v (b+1)] := by
    constructor
    · simp only [List.length_cons,List.length_nil]
      omega
    · intro i hi
      change i < 3 at hi
      interval_cases i
      · exact x.symm
      · change 1 = v (b-1+1)
        rw [show b-1+1 = b by omega,y]
      · change v (b+1) = v (b-1+2)
        rw [show b-1+2 = b+1 by omega]
  rcases last with h|h
  · rw [h] at fit
    exact check010 fit (by omega) (by omega) valid010
  · rw [h] at fit
    exact check012 fit (by omega) (by omega) valid012

open Classical in
set_option maxHeartbeats 1300000 in
theorem classified {w : List (Fin 4)} (sf : SquareFree w) {a b : ℕ}
    (ha : 1 ≤ a) (wide : a+3 ≤ b) (hb : b+2 ≤ w.length)
    (absent : ∀ i, a ≤ i → i ≤ b+1 → w[i]? ≠ w[a-1]?) :
    let C := fun g : ℕ => ((univ : Finset (Fin 4)).filter (fun c =>
      ∃ s A B t : List (Fin 4), B ≠ [] ∧ g = (s ++ A).length ∧
        (s ++ A ++ B ++ A).length ≤ b ∧ w = s ++ A ++ B ++ A ++ c :: B ++ t)).card
    (∀ i, a < i → i+3 ≤ b → 0 < C i) → C a = 2 →
    b = a+3 ∧ w[a]? = w[a+2]? ∧ w[a]? = w[a+4]? := by
  classical
  let D := fun g : ℕ => (univ : Finset (Fin 4)).filter (fun c =>
    ∃ s A B t : List (Fin 4), B ≠ [] ∧ g = (s ++ A).length ∧
      (s ++ A ++ B ++ A).length ≤ b ∧ w = s ++ A ++ B ++ A ++ c :: B ++ t)
  intro C active two
  change (D a).card = 2 at two
  let symb (i : ℕ) := w[i]?.getD 0
  have present {i : ℕ} (hi : i < w.length) : w[i]? = some (symb i) := by
    simp [symb,List.getElem?_eq_getElem hi]
  let z := symb (a-1)
  have markZ : w[a-1]? = some z := present (by omega)
  have gone (i : ℕ) (lo : a ≤ i) (hi : i ≤ b+1) : w[i]? ≠ some z := by
    rw [← markZ]
    exact absent i lo hi
  have diff (i : ℕ) (hi : i+2 ≤ w.length) : symb i ≠ symb (i+1) := by
    intro eq
    apply adjacent_diff sf i hi
    rw [present (by omega : i < w.length),present (by omega : i+1 < w.length),eq]
  have nz (i : ℕ) (ai : a ≤ i) (ib : i ≤ b+1) : symb i ≠ z := by
    intro eq
    exact gone i ai ib ((present (by omega : i < w.length)).trans (congrArg some eq))
  let x := symb (b-1)
  let y := symb b
  have xy : x ≠ y := by
    have h := diff (b-1) (by omega)
    rwa [show b-1+1 = b by omega] at h
  have xz : x ≠ z := nz _ (by omega) (by omega)
  have yz : y ≠ z := nz _ (by omega) (by omega)
  let f (c : Fin 4) : ℕ :=
    if c = x then 0 else if c = y then 1 else if c = z then 3 else 2
  have inj : Function.Injective f := by
    intro c d eq
    unfold f at eq
    split_ifs at eq <;> omega
  let v (i : ℕ) := f (symb i)
  have small (i : ℕ) (ai : a ≤ i) (ib : i ≤ b) : v i < 3 := by
    have := nz i ai (by omega)
    unfold v f
    split_ifs <;> omega
  have free (i p : ℕ) (hp : 0 < p) (hi : i+2*p ≤ b+2)
      (same : ∀ u < p, v (i+u) = v (i+p+u)) : False := by
    apply no_equal_shift sf i p hp (by omega)
    intro u hu
    rw [present (by omega : i+u < w.length),present (by omega : i+p+u < w.length),
      inj (same u hu)]
  have choose_charge {g h : ℕ} (ag : a ≤ g) (gb : g+3 ≤ b) (which : g = a ∨ h+1 = g) :
      ∃ c ∈ D g, c ≠ symb h := by
      rcases which with rfl|rfl
      · by_contra! hn
        have : (D g).card ≤ 1 :=
          Finset.card_le_one.mpr fun _ hx _ hy => (hn _ hx).trans (hn _ hy).symm
        omega
      · have pos : 0 < (D (h+1)).card := by
          rcases eq_or_lt_of_le ag with he|lt
          · rw [← he,two]
            decide
          · exact active _ lt gb
        obtain ⟨c,hc⟩ := Finset.card_pos.mp pos
        refine ⟨c,hc,?_⟩
        have prev := (neighbors sf (h+1) b (by omega) c (Finset.mem_filter.mp hc).2).1
        intro he
        exact prev ((present (by omega : h < w.length)).trans (congrArg some he.symm))
  have supply (g h : ℕ) (ag : a ≤ g) (gb : g+3 ≤ b) (which : g = a ∨ h+1 = g) :
      ∃ j k l : ℕ, 0 < l ∧ j = g+l+k ∧ j ≤ b ∧ k ≤ g-a ∧ v j ≠ v h ∧
        (∀ u < k, v (g-1-u) = v (j-1-u)) ∧ (∀ u < l, v (g+u) = v (j+1+u)) := by
    obtain ⟨c,hc,hne⟩ := choose_charge ag gb which
    obtain ⟨j,k,l,hl,hj,jb,hk,ec,left,right⟩ :=
      blocks (b := b) ha markZ (fun i ai ib => gone i ai (by omega)) ag (mem_filter.mp hc).2
    refine ⟨j,k,l,hl,hj,jb,hk,?_,?_,?_⟩
    · intro eq
      apply hne
      have e : symb j = c := congrArg (fun o => o.getD 0) ec
      exact e.symm.trans (inj eq)
    · intro u hu
      unfold v symb
      rw [left u hu]
    · intro u hu
      unfold v symb
      rw [right u hu]
  have xv : v (b-1) = 0 := by change f x = 0; simp [f]
  have yv : v b = 1 := by change f y = 1; simp [f,Ne.symm xy]
  have last : v (b+1) = 0 ∨ v (b+1) = 2 := by
    have hy : symb (b+1) ≠ y := (diff b hb).symm
    have hz := nz (b+1) (by omega) le_rfl
    simp only [v,f,if_neg hy,if_neg hz]
    split_ifs <;> simp
  obtain ⟨len,one,two'⟩ := ternary wide small free supply xv yv last
  rw [present (by omega : a < w.length),present (by omega : a+2 < w.length),
    present (by omega : a+4 < w.length)]
  exact ⟨len,congrArg some (inj one),congrArg some (inj two')⟩

-- A double cannot be supported by only one possible marking position.
private theorem findOtherMark (w : List (Fin 4)) (D : Finset (Fin 4))
    (two : D.card = 2) (j : ℕ) :
    ∃ c ∈ D, w[j]? ≠ some c := by
  by_contra! h
  have : D.card ≤ 1 := card_le_one.mpr fun x hx y hy =>
    Option.some.inj ((h x hx).symm.trans (h y hy))
  omega

private theorem forceContinuation {w : List (Fin 4)} {r : ℕ} (sf : SquareFree w)
    (hb : r+4+2 ≤ w.length)
    (gone : ∀ i, r < i → i ≤ r+4+1 → w[i]? ≠ w[r]?)
    (h13 : w[r+1]? = w[r+3]?)
    (D : Finset (Fin 4)) (two : D.card = 2)
    (witness : ∀ c ∈ D, ∃ s A B t : List (Fin 4), B ≠ [] ∧ r+1 = (s ++ A).length ∧
      (s ++ A ++ B ++ A).length ≤ r+4 ∧ w = s ++ A ++ B ++ A ++ c :: B ++ t) :
    r+8 ≤ w.length ∧ w[r+6]? = w[r+2]? ∧ w[r+7]? = w[r+1]? := by
  obtain ⟨c, hc, hne⟩ := findOtherMark w D two (r+2)
  have hz : w[r+1-1]? = some w[r] := by
    rw [Nat.add_sub_cancel]
    exact List.getElem?_eq_getElem (by omega)
  have absent (i : ℕ) (lo : r+1 ≤ i) (hi : i ≤ r+4) : w[i]? ≠ some w[r] := by
    rw [← hz, Nat.add_sub_cancel]
    exact gone i lo (by omega)
  obtain ⟨j,k,l,hl,hj,jb,hk,ec,_,right⟩ :=
    blocks (a := r+1) (by omega) hz absent le_rfl (witness c hc)
  have ej : j = r+4 := by
    rcases show j = r+2 ∨ j = r+3 ∨ j = r+4 by omega with h | h | h
    · exact (hne (h ▸ ec)).elim
    · rw [h] at right
      exact (adjacent_diff sf (r+3) (by omega) (h13.symm.trans (right 0 hl))).elim
    · exact h
  rw [ej] at right hj
  have h6 : w[r+6]? = w[r+2]? := (right 1 (by omega)).symm
  have h7 : w[r+7]? = w[r+1]? := (right 2 (by omega)).symm.trans h13.symm
  refine ⟨?_, h6, h7⟩
  by_contra! hshort
  rw [List.getElem?_eq_none (by omega : w.length ≤ r+7),
    List.getElem?_eq_getElem (by omega : r+1 < w.length)] at h7
  contradiction

-- A marked letter at r−1 with a mark at p = r+2 or r+4 would have
-- to copy the vanished symbol past the boundary of the first loss.
private theorem noLongMark {w : List (Fin 4)} {r : ℕ} (sf : SquareFree w)
    (hr : 2 ≤ r) (hb : r+8 ≤ w.length)
    (gone : ∀ i, r < i → i ≤ r+5 → w[i]? ≠ w[r]?)
    (h13 : w[r+1]? = w[r+3]?) (h6 : w[r+6]? = w[r+2]?)
    {s A B t : List (Fin 4)} {c : Fin 4} (g : r-1 = (s ++ A).length)
    (hw : w = s ++ A ++ B ++ A ++ c :: B ++ t)
    (eq : w[r-1]? = w[r+1]?)
    (pos : (s ++ A ++ B ++ A).length = r+2 ∨ (s ++ A ++ B ++ A).length = r+4) :
    False := by
  let p := (s ++ A ++ B ++ A).length
  change p = r+2 ∨ p = r+4 at pos
  have hp : p = r-1+B.length+A.length := by simp only [p, g, List.length_append]
  have hk : A.length = 0 := by
    by_contra! h
    have left : w[r-2]? = w[p-1]? := by
      apply common_block (s := s) (u := s++A++B) (X := A)
        (t := B ++ A ++ c::B ++ t) (v := c::B ++ t)
      all_goals first | (simp [hw, List.append_assoc]; done) |
        (simp only [List.length_append] at g ⊢; omega)
    apply adjacent_diff sf (r-2) (by omega)
    rw [show r-2+1 = r-1 by omega, left, eq]
    rcases pos with e | e
    · rw [show p-1 = r+1 by omega]
    · rw [show p-1 = r+3 by omega, h13]
  have right : w[r]? = w[p+2]? := by
    apply common_block (s := s++A) (u := s++A++B++A++[c]) (X := B)
      (t := A ++ c::B ++ t) (v := t)
    all_goals first | (simp [hw, List.append_assoc]; done) |
      (simp only [List.length_append, List.length_singleton] at g ⊢; omega)
  rcases pos with e | e
  · rw [e] at right
    exact gone (r+4) (by omega) (by omega) right.symm
  · rw [e] at right
    exact gone (r+2) (by omega) (by omega) (right.trans h6).symm

private theorem predecessorCap {w : List (Fin 4)} {r : ℕ} (sf : SquareFree w)
    (hr : 2 ≤ r) (hb : r+8 ≤ w.length)
    (gone : ∀ i, r < i → i ≤ r+5 → w[i]? ≠ w[r]?)
    (h13 : w[r+1]? = w[r+3]?) (h15 : w[r+1]? = w[r+5]?)
    (h6 : w[r+6]? = w[r+2]?) (D : Finset (Fin 4))
    (witness : ∀ c ∈ D, ∃ s A B t : List (Fin 4), B ≠ [] ∧ r-1 = (s ++ A).length ∧
      (s ++ A ++ B ++ A).length ≤ r+4 ∧ w = s ++ A ++ B ++ A ++ c :: B ++ t) :
    D.card ≤ 1 := by
  have unique (c : Fin 4) (hc : c ∈ D) :
      (if w[r-1]? = w[r+1]? then w[r]? else w[r+1]?) = some c := by
    obtain ⟨s,A,B,t,hB,g,up,hw⟩ := witness c hc
    let p := (s ++ A ++ B ++ A).length
    have ep : w[p]? = some c := by
      rw [hw, List.append_assoc _ (c::B) t, List.getElem?_append_right (le_refl p)]
      change ((c :: B) ++ t)[p-p]? = some c
      simp
    have right : w[r-1]? = w[p+1]? := by
      apply common_block (s := s++A) (u := s++A++B++A++[c]) (X := B)
        (t := A ++ c::B ++ t) (v := t)
      all_goals first | (simp [hw, List.append_assoc]; done) |
        (have h := List.length_pos_iff.mpr hB; simp [p,g] <;> omega)
    have lo : r-1 < p := by
      have h := List.length_pos_iff.mpr hB
      simp only [p, g, List.length_append]
      omega
    change p ≤ r+4 at up
    rcases show p = r ∨ p = r+1 ∨ p = r+2 ∨ p = r+3 ∨ p = r+4 by omega with
      e | e | e | e | e
    · rw [e] at right ep
      rwa [if_pos right]
    · rw [e] at right ep
      have ne : w[r-1]? ≠ w[r+1]? :=
        fun h => adjacent_diff sf (r+1) (by omega) (h.symm.trans right)
      rwa [if_neg ne]
    · rw [e] at right
      exact (noLongMark sf hr hb gone h13 h6 g hw (right.trans h13.symm) (.inl e)).elim
    · rw [e] at right ep
      have ne : w[r-1]? ≠ w[r+1]? :=
        fun h => adjacent_diff sf (r+3) (by omega) (h13.symm.trans (h.symm.trans right))
      rw [if_neg ne, h13, ep]
    · rw [e] at right
      exact (noLongMark sf hr hb gone h13 h6 g hw (right.trans h15.symm) (.inr e)).elim
  exact card_le_one.mpr fun x hx y hy => Option.some.inj ((unique x hx).symm.trans (unique y hy))

-- The two marks cannot be consecutive: both would be followed by the
-- same letter. Thus the starting double already guarantees width three.
private theorem doubleWidth {w : List (Fin 4)} {g b : ℕ} (sf : SquareFree w)
    (hb : b+2 ≤ w.length) (D : Finset (Fin 4)) (two : D.card = 2)
    (witness : ∀ c ∈ D, ∃ s A B t : List (Fin 4), B ≠ [] ∧ g = (s ++ A).length ∧
      (s ++ A ++ B ++ A).length ≤ b ∧ w = s ++ A ++ B ++ A ++ c :: B ++ t) :
    g+3 ≤ b := by
  obtain ⟨x,y,hxy,e⟩ := card_eq_two.mp two
  obtain ⟨i,li,ui,ei,fi⟩ := mark (witness x (by rw [e]; simp))
  obtain ⟨j,lj,uj,ej,fj⟩ := mark (witness y (by rw [e]; simp))
  have ne : i ≠ j := by
    rintro rfl
    exact hxy (Option.some.inj (ei.symm.trans ej))
  by_contra! h
  rcases show i+1 = j ∨ j+1 = i by omega with h | h
  · apply adjacent_diff sf (i+1) (by omega)
    rw [show i+1+1 = j+1 by omega]
    exact fi.symm.trans fj
  · apply adjacent_diff sf (j+1) (by omega)
    rw [show j+1+1 = i+1 by omega]
    exact fj.symm.trans fi

theorem main : H1 → H2 → OMA.R_extremal_square_free_four_letters_R3_H1_R2.H2 := by
  classical
  intro empty occupied w sf a b r ha ar rb hb
  let D := fun g : ℕ => (univ : Finset (Fin 4)).filter (fun c =>
    ∃ s A B t : List (Fin 4), B ≠ [] ∧ g = (s ++ A).length ∧
      (s ++ A ++ B ++ A).length ≤ b ∧ w = s ++ A ++ B ++ A ++ c :: B ++ t)
  let C := fun g : ℕ => (D g).card
  change 0 < C a → C (a+1) = 2 →
    (∀ z : Fin 4, ∃ i, r ≤ i ∧ i ≤ b+1 ∧ w[i]? = some z) →
    (∀ i, r < i → i ≤ b+1 → w[i]? ≠ w[r]?) →
    (∑ i ∈ Ico (a+1) (r+1), C i) + (a+1) = r+1 →
    C (r+1) = 2 → ∃ i j, r+2 ≤ i ∧ i < j ∧ j < b ∧ C i = 0 ∧ C j = 0
  intro pos first _ gone total two
  have later (i : ℕ) (hi : 0 < C i) : ∃ p, i < p ∧ p ≤ b ∧ w[i]? = w[p+1]? := by
    obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (D i).card from hi)
    obtain ⟨p,lp,up,_,ep⟩ := mark (mem_filter.mp hc).2
    exact ⟨p,lp,up,ep⟩
  have zero : C r = 0 := by
    by_contra! h
    obtain ⟨p,lp,up,ep⟩ := later r (by omega)
    exact gone (p+1) (by omega) (by omega) ep.symm
  have wide : r+1+3 ≤ b := doubleWidth (g := r+1) sf hb (D (r+1)) two
    (fun _ h => (mem_filter.mp h).2)
  have last := short_end (C := C) sf hb (fun k e => final_slot w k b e) later
  obtain ⟨cap, prev⟩ := last (b-1) (by omega) (by omega)
  have endHole : ∃ j, b-2 ≤ j ∧ j < b ∧ C j = 0 := by
    by_cases h : C (b-1) = 0
    · exact ⟨b-1, by omega, by omega, h⟩
    · exact ⟨b-1-1, by omega, by omega, prev (by omega)⟩
  by_contra bad
  have active (i : ℕ) (lo : r+1 < i) (hi : i+3 ≤ b) : 0 < C i := by
    obtain ⟨j,lj,uj,zj⟩ := endHole
    by_contra! hz
    exact bad ⟨i,j,lo,by omega,uj,by omega,zj⟩
  have absent (i : ℕ) (lo : r+1 ≤ i) (hi : i ≤ b+1) : w[i]? ≠ w[r+1-1]? := by
    rw [Nat.add_sub_cancel]
    exact gone i lo hi
  obtain ⟨eb,h13,h15⟩ := classified sf (by omega) wide hb absent active two
  have width : b = r+4 := eb
  subst b
  obtain ⟨hlen,h6,h7⟩ := forceContinuation sf hb gone h13 (D (r+1)) two
    (fun _ h => (mem_filter.mp h).2)
  have low : C (r-1) ≤ 1 := predecessorCap sf (by omega) hlen gone h13 h15 h6 (D (r-1))
    (fun _ h => (mem_filter.mp h).2)
  have room : a+2 < r := by
    by_contra! h
    rw [show r-1 = a+1 by omega] at low
    omega
  have cut := sum_Ico_consecutive C ar.le (show r ≤ r+1 by omega)
  rw [sum_eq_sum_Ico_succ_bot (Nat.lt_succ_self r) C, Ico_self, sum_empty, zero] at cut
  have surplus : (∑ i ∈ Ico (a+1) r, C i) + (a+1) = r+1 := by omega
  have trim := sum_Ico_consecutive C (show a+1 ≤ r-1 by omega) (show r-1 ≤ r by omega)
  rw [sum_eq_sum_Ico_succ_bot (show r-1 < r by omega) C,
    show r-1+1 = r by omega, Ico_self, sum_empty] at trim
  by_cases e : C (r-1) = 0
  · apply empty w sf a r ha room hlen h13 h15 h6 h7 gone pos first e
    change (∑ i ∈ Ico (a+1) (r-1), C i) + (a+1) = r+1
    omega
  · have one : C (r-1) = 1 := by omega
    apply occupied w sf a r ha room hlen h13 h15 h6 h7 gone pos first one
    change (∑ i ∈ Ico (a+1) (r-1), C i) + (a+1) = r
    omega

end OMA.R_extremal_square_free_four_letters_R3_H1_R2_H2_R1
