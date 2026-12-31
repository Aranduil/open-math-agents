import OMAReductions.R_oeis_a284025_R2_H1_R1_H3_R1_H2_R1
import Mathlib

/-!
# A finite propagation bound and a return condition for Rule 782

Reduction of oeis-a284025.R2.H1.R1.H3.R1.H2.R1.H2 (OEIS A284025).
Credit: @kuramai-dev

H1 is a finite question about a triangular sector with free external
inputs. The 80 prescribed sites need agree at just one time. At all 24
even offsets through 46, a particular nine-site pattern must be absent.
H2 asks that, on the actual one-seed orbit, the same 80 observations
agree at least once in every 12 consecutive trials spaced four ticks
apart, beginning at time 113. It does not prescribe a periodic exterior.

The parity convention is local to H1. Offset zero represents an odd
generation of the original automaton. Thus a gate updated at offset t+1
can use the old center from t-1 (offset 0 for the first update). At odd
offsets the nine observed cells repeat their preceding state.

The proof checks the initial interval up to generation 155 by bit packing.
A hit of the parent's seven-site word at an even generation would force
the nine-site pattern at the preceding generation. After the initial
interval, H2 always gives a starting time for H1.

Uses the cell definition by @clementtrecourt, the axis argument of
@erubboli in reductions/oeis-a284025.R2.lean, and checkerboard pairing
from @qu1r0ra and @thehalvo. The axis proof is adapted from our parent
PR #417834, based also on @Zihanbubu and @perturbedmuffin. Adaptations
under the Apache License 2.0.
-/

namespace OMA.R_oeis_a284025_R2_H1_R1_H3_R1_H2_R1_H2_R1
open OMA.S_oeis_a284025 (cell)
open OMA.R_oeis_a284025_R2 (reflectY grow)

/-- A 48-generation exclusion test on the reflected sector.
    Column x of watch selects y by bit. Row y of rows gives bit x. -/
def H1 : Prop :=
  let watch : Array ℕ := #[0,1,2,4,10,20,106,244,506,1012,2042,4092,7102,1364,682,340,170,84]
  let rows : Array ℕ := #[3,93525,168610,19088,169066,74388,95570,172076,38210,82476,143698,18442,181588,9442,186954,20884,131682,87188]
  ∀ s : ℕ → ℕ → ℕ → Bool,
    let z := fun t x y : ℕ => if y=0 ∧ 2≤x then false else s t (max x y) (min x y)
    (∀ x y : ℕ, x≤17 → y≤x → watch[x]!.testBit y = true → z 0 x y = rows[y]!.testBit x) →
    (∀ t : ℕ, t<46 → t%2=1 → z (t+1) 1 0 = (!z t 1 1)) →
    (∀ t x y : ℕ, t<46 → x≤17 → 1≤y → y≤x → (t+x+y)%2=0 →
       z (t+1) x y = (782 : ℕ).testBit ((z (t-1) x y).toNat +
         2*((z t (x+1) y).toNat + (z t (x-1) y).toNat +
            (z t x (y+1)).toNat + (z t x (y-1)).toNat))) →
    ∀ k : ℕ, k≤23 →
      let a := z (2*k)
      ¬ (a 4 1=true ∧ a 5 2=true ∧ a 6 1=false ∧ a 6 3=true ∧ a 7 2=true ∧
         a 7 4=true ∧ a 8 1=true ∧ a 8 3=true ∧ a 9 2=true)

/-- At least one simultaneous return per twelve candidates. -/
def H2 : Prop :=
  let watch : Array ℕ := #[0,1,2,4,10,20,106,244,506,1012,2042,4092,7102,1364,682,340,170,84]
  let rows : Array ℕ := #[3,93525,168610,19088,169066,74388,95570,172076,38210,82476,143698,18442,181588,9442,186954,20884,131682,87188]
  ∀ n : ℕ, ∃ j : ℕ, j<12 ∧ ∀ x y : ℕ, x≤17 → y≤x → watch[x]!.testBit y = true →
    cell 782 (113+4*(n+j)) x y = rows[y]!.testBit x

section
-- Source: reductions/oeis-a284025.R2.lean, as credited above.
private theorem swapCoordinates (t : ℕ) (x y : ℤ) :
    cell 782 t y x = cell 782 t x y := by
  induction t generalizing x y with
  | zero => simp [cell, and_comm]
  | succ t ih =>
    simp only [cell, ih y x, ih y (x + 1), ih y (x - 1),
      ih (y + 1) x, ih (y - 1) x]
    congr 1
    ring

private theorem axisNext (t : ℕ) (x : ℤ) :
    cell 782 (t + 1) x 0 =
      (782 : ℕ).testBit ((cell 782 t x 0).toNat +
        2 * ((cell 782 t (x + 1) 0).toNat + (cell 782 t (x - 1) 0).toNat +
          (cell 782 t x 1).toNat + (cell 782 t x 1).toNat)) := by
  simp only [cell, zero_add, zero_sub, reflectY]

private theorem originOn (t : ℕ) : cell 782 t 0 0 = true := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [axisNext, ih, zero_add, zero_sub, swapCoordinates t 0 (-1),
      reflectY, swapCoordinates t 1 0]
    cases h : cell 782 t 1 0 <;> decide

-- Checkerboard stuttering, adapted from the certificate of @qu1r0ra and @thehalvo.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fc5448a6f33f264e747649edb8d1a55b49331671/proofs/oeis-a284025.R1.H1.R1.H1.lean#L365-L394 (via LTS Wiki)
private theorem paired (t : ℕ) (i j : ℤ) (h : ((t : ℤ) - i - j) % 2 = 0) :
    cell 782 (t + 1) i j = cell 782 t i j := by
  let update := fun c e w n s : Bool =>
    (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))
  have evolve (t : ℕ) (i j : ℤ) :
      cell 782 (t + 1) i j = update (cell 782 t i j) (cell 782 t (i + 1) j)
        (cell 782 t (i - 1) j) (cell 782 t i (j + 1)) (cell 782 t i (j - 1)) := rfl
  have idempotent (c e w n s : Bool) : update (update c e w n s) e w n s = update c e w n s := by
    unfold update
    cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> decide +kernel
  have isolated (c : Bool) : update c false false false false = c := by cases c <;> rfl
  induction t generalizing i j with
  | zero =>
    have dead (x y : ℤ) (hp : (x + y) % 2 = 1) : cell 782 0 x y = false := by
      have hn : ¬(x = 0 ∧ y = 0) := by omega
      simp [cell, hn]
    rw [evolve, dead (i + 1) j (by omega), dead (i - 1) j (by omega),
      dead i (j + 1) (by omega), dead i (j - 1) (by omega), isolated]
  | succ t ih =>
    have he := ih (i + 1) j (by omega)
    have hw := ih (i - 1) j (by omega)
    have hn := ih i (j + 1) (by omega)
    have hs := ih i (j - 1) (by omega)
    rw [evolve (t + 1), he, hw, hn, hs, evolve t i j, idempotent]

-- Positions at time t are packed at stride 352, with vertical offset 176.
-- On t + |x| + |y| ≤ 170 the backward cone meets the initial bit only at
-- the origin. All shifts are nonnegative in this moving coordinate.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
private theorem initialWindow :
    (∀ k : ℕ, k<64 → cell 782 (29+2*k) 6 1 = true) ∧
    (∀ k : ℕ, 2 ≤ k → k+14 ≤ 29 → cell 782 29 k 0 = false) ∧
    cell 782 29 1 0 = true ∧ cell 782 29 1 1 = false ∧ cell 782 29 2 1 = true ∧
    cell 782 29 2 2 = false ∧ cell 782 29 3 1 = false := by
  let bit := fun (b : ℕ) (z : ℤ) => decide (0≤z) && b.testBit z.toNat
  let update := fun c e w n s : Bool =>
    (782 : ℕ).testBit (c.toNat + 2*(e.toNat+w.toNat+n.toNat+s.toNat))
  let step := fun b : ℕ =>
    let c := b <<< 352
    let e := b <<< 704
    let n := b <<< 351
    let s := b <<< 353
    let h := e ||| b
    let v := n ||| s
    let p := e &&& b
    let q := n &&& s
    ((c ||| h ||| v) ^^^ (p ||| q ||| (h &&& v))) ||| (p &&& q)
  let state := fun t : ℕ => Nat.rec (motive := fun _ => ℕ) (2^176) (fun _ b => step b) t
  let pos := fun (t : ℕ) (x y : ℤ) => 352*((t:ℤ)-x)+y+176
  have shift (b d : ℕ) (j : ℤ) : bit (b <<< d) j = bit b (j-d) := by
    by_cases h : (d : ℤ) ≤ j
    · simp only [bit, Nat.testBit_shiftLeft, decide_eq_true (show 0 ≤ j by omega),
        decide_eq_true (show j.toNat ≥ d by omega),
        decide_eq_true (show 0 ≤ j-(d:ℤ) by omega),
        show (j-(d:ℤ)).toNat = j.toNat-d by omega, Bool.true_and]
    · by_cases hn : 0 ≤ j
      · simp only [bit, Nat.testBit_shiftLeft, decide_eq_false (show ¬ (0 ≤ j - (d:ℤ)) by omega),
          decide_eq_false (show ¬ j.toNat ≥ d by omega), Bool.false_and, Bool.and_false]
      · simp only [bit, decide_eq_false hn, decide_eq_false (show ¬ (0 ≤ j - (d:ℤ)) by omega),
          Bool.false_and]
  have stepBit (b : ℕ) (j : ℤ) :
      bit (step b) j = update (bit (b <<< 352) j) (bit (b <<< 704) j)
       (bit b j) (bit (b <<< 351) j) (bit (b <<< 353) j) := by
    have truth : ∀ valid c e w n s : Bool,
        (valid && (((c || (e || w) || (n || s)) ^^
        ((e && w) || (n && s) || ((e || w) && (n || s)))) || ((e && w) && (n && s)))) =
        update (valid && c) (valid && e) (valid && w) (valid && n) (valid && s) := by
      unfold update
      decide +kernel
    simp only [step,bit,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or]
    exact truth _ _ _ _ _ _
  have correct (t : ℕ) (x y : ℤ) (h : t+x.natAbs+y.natAbs≤170) :
      bit (state t) (pos t x y) = cell 782 t x y := by
    induction t generalizing x y with
    | zero =>
      have q : pos 0 x y = 176 ↔ x=0 ∧ y=0 := by unfold pos; omega
      apply Bool.eq_iff_iff.mpr
      change bit (2^176) (pos 0 x y) = true ↔ _
      simp only [bit,cell,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_two_pow]
      rw [← q]
      omega
    | succ t ih =>
      let j := pos (t+1) x y
      have c : j - (↑(352:ℕ):ℤ) = pos t x y := by unfold j pos; omega
      have e : j - (↑(704:ℕ):ℤ) = pos t (x+1) y := by unfold j pos; omega
      have w : j = pos t (x-1) y := by unfold j pos; omega
      have n : j - (↑(351:ℕ):ℤ) = pos t x (y+1) := by unfold j pos; omega
      have s : j - (↑(353:ℕ):ℤ) = pos t x (y-1) := by unfold j pos; omega
      change bit (step (state t)) j = _
      rw [stepBit,shift,shift,shift,shift,c,e,n,s,w,
        ih x y (by omega),ih (x+1) y (by omega),ih (x-1) y (by omega),
        ih x (y+1) (by omega),ih x (y-1) (by omega)]
      rfl
  have initial : ∀ k : Fin 64, bit (state (29+2*k.val)) (pos (29+2*k.val) 6 1) = true := by
    unfold bit state pos step
    decide +kernel
  have gap : ∀ x : Fin 16, 2≤x.val → bit (state 29) (pos 29 x.val 0)=false := by
    unfold bit state pos step
    decide +kernel
  refine ⟨?_,?_,?_⟩
  · intro k l
    rw [← correct (29+2*k) 6 1 (by omega)]
    exact initial ⟨k,l⟩
  · intro x l u
    rw [← correct 29 x 0 (by omega)]
    exact gap ⟨x,by omega⟩ l
  · rw [← correct 29 1 0 (by decide),← correct 29 1 1 (by decide),
      ← correct 29 2 1 (by decide),← correct 29 2 2 (by decide),← correct 29 3 1 (by decide)]
    unfold bit state pos step
    decide +kernel

-- Restart the gap part of the proof of R2.signal at 29.
private theorem gapAt (k : ℕ) :
    (∀ x : ℕ, 2 ≤ x → x+14 ≤ 29+2*k+1 → cell 782 (29+2*k+1) x 0 = false) ∧
    (∀ x : ℕ, 2 ≤ x → x+14 ≤ 29+2*k+2 → cell 782 (29+2*k+2) x 0 = false) := by
  let F := fun c e w n s : Bool =>
    (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))
  have next (t : ℕ) (x y : ℤ) : cell 782 (t+1) x y =
      F (cell 782 t x y) (cell 782 t (x+1) y) (cell 782 t (x-1) y)
        (cell 782 t x (y+1)) (cell 782 t x (y-1)) := rfl
  let ok := fun a b s p q : Bool => b = !a ∧
    (a = true → s = true ∧ ¬(p = true ∧ q = true)) ∧ (a = false → s = !(p || q))
  have cert : ∀ a b s p q h j : Bool, ok a b s p q →
      let b' := F b s a s a
      let p' := F p h s h s
      let q' := F q j s h false
      let a' := F a false true b' b'
      let s' := F s q' b' p' false
      F false false a s s = false ∧ ok a' b' s' p' q' ∧ s.toNat = a.toNat + a'.toNat := by
    unfold ok F
    decide +kernel
  let inv := fun t : ℕ => (∀ k : ℕ, 2 ≤ k → k+14 ≤ t → cell 782 t k 0 = false) ∧
    ok (cell 782 t 1 0) (cell 782 t 1 1) (cell 782 t 2 1) (cell 782 t 2 2) (cell 782 t 3 1)
  have step (t : ℕ) (ht : 29 ≤ t) (odd : t%2 = 1) (old : inv t) :
      inv (t+2) ∧ (∀ x : ℕ, 2 ≤ x → x+14 ≤ t+1 → cell 782 (t+1) x 0 = false) := by
    have c2 : cell 782 t 2 0 = false := old.1 2 (by decide) (by omega)
    have c3 : cell 782 t 3 0 = false := old.1 3 (by decide) (by omega)
    have c := cert _ _ _ _ _ (cell 782 t 3 2) (cell 782 t 4 1) old.2
    have e2 : cell 782 (t+1) 2 0 = false := by
      rw [axisNext,show (2:ℤ)+1 = 3 by decide,show (2:ℤ)-1 = 1 by decide,c2,c3]
      exact c.1
    have o2 : cell 782 (t+2) 2 0 = false := (paired (t+1) 2 0 (by omega)).trans e2
    have h10 := paired t 1 0 (by omega)
    have h21 := paired t 2 1 (by omega)
    have h11 : cell 782 (t+1) 1 1 = F (cell 782 t 1 1) (cell 782 t 2 1) (cell 782 t 1 0)
        (cell 782 t 2 1) (cell 782 t 1 0) := by
      rw [next]; norm_num only; rw [swapCoordinates t 1 0,swapCoordinates t 2 1]
    have h22 : cell 782 (t+1) 2 2 = F (cell 782 t 2 2) (cell 782 t 3 2) (cell 782 t 2 1)
        (cell 782 t 3 2) (cell 782 t 2 1) := by
      rw [next]; norm_num only; rw [swapCoordinates t 2 1,swapCoordinates t 3 2]
    have h31 : cell 782 (t+1) 3 1 = F (cell 782 t 3 1) (cell 782 t 4 1) (cell 782 t 2 1)
        (cell 782 t 3 2) false := by rw [next]; norm_num only; rw [c3]
    refine ⟨⟨grow (t+1) (by omega) (grow t (by omega) old.1 e2) o2,?_⟩,grow t (by omega) old.1 e2⟩
    · rw [paired (t+1) 1 1 (by omega),paired (t+1) 2 2 (by omega),paired (t+1) 3 1 (by omega),
          next (t+1) 2 1,axisNext]
      norm_num only
      rw [h10,h21,h11,h22,h31,e2,originOn]
      exact c.2.1
  have init : inv 29 := by
    obtain ⟨_,gap,a,b,s,p,q⟩ := initialWindow
    refine ⟨gap, ?_⟩
    rw [a,b,s,p,q]; unfold ok; decide
  have all (j : ℕ) : inv (29+2*j) := by
    induction j with
    | zero => exact init
    | succ j ih =>
      rw [show 29+2*(j+1) = 29+2*j+2 by omega]
      exact (step (29+2*j) (by omega) (by omega) ih).1
  have h := step (29+2*k) (by omega) (by omega) (all k)
  exact ⟨h.2, h.1.1⟩


private theorem axis (t x : ℕ) (l : 29≤t) (a : 2≤x) (b : x+14≤t) :
    cell 782 t x 0 = false := by
  by_cases h : t=29
  · subst t; exact initialWindow.2.1 x a b
  rcases (show t=29+2*((t-30)/2)+1 ∨ t=29+2*((t-30)/2)+2 by omega) with u|u
  · exact (congrArg (fun j => cell 782 j x 0) u).trans ((gapAt _).1 x a (by omega))
  · exact (congrArg (fun j => cell 782 j x 0) u).trans ((gapAt _).2 x a (by omega))

-- A seven-site hit at t+1 forces all nine values at t.
private theorem beforeHit (t : ℕ) (lo : 29≤t) (odd : t%2=1) :
    let b := cell 782 (t+1)
    let a := cell 782 t
    (b 5 1=false ∧ b 7 1=false ∧ b 6 2=false ∧ b 8 2=true ∧ b 7 3=true ∧
     b 5 2=true ∧ b 8 3=true) →
    (a 4 1=true ∧ a 5 2=true ∧ a 6 1=false ∧ a 6 3=true ∧ a 7 2=true ∧
     a 7 4=true ∧ a 8 1=true ∧ a 8 3=true ∧ a 9 2=true) := by
  let update := fun c e w n s : Bool =>
    (782 : ℕ).testBit (c.toNat + 2*(e.toNat+w.toNat+n.toNat+s.toNat))
  let a := cell 782 t
  have v0 : a 5 0 = false := axis t 5 lo (by decide) (by omega)
  have c0 : a 7 0 = false := axis t 7 lo (by decide) (by omega)
  have hi : cell 782 (t+1) 5 2 = a 5 2 := paired t 5 2 (by omega)
  have hr : cell 782 (t+1) 8 3 = a 8 3 := paired t 8 3 (by omega)
  have core (v c d w z f i p x q s e r u : Bool)
      (hv : update v p f i false=false) (hc : update c e p q false=false)
      (hd : update d q i x p=false) (hw : update w u q r e=true)
      (hz : update z r x s q=true) (onI : i=true) (onR : r=true) :
      f=true ∧ i=true ∧ p=false ∧ x=true ∧ q=true ∧ s=true ∧ e=true ∧ r=true ∧ u=true := by
    subst i
    subst r
    have edge : ∀ y u q e : Bool, update y u q true e=true → u=q ∧ e=q := by
      unfold update
      decide +kernel
    have top : ∀ y x s q : Bool, update y true x s q=true → x=q ∧ s=q := by
      unfold update
      decide +kernel
    have inner : ∀ v c d f p q : Bool,
        update v p f true false=false →
        update c q p q false=false →
        update d q true q p=false →
        f=true ∧ p=false ∧ q=true := by
      unfold update
      decide +kernel
    obtain ⟨hu,he⟩ := edge _ _ _ _ hw
    obtain ⟨hx,hs⟩ := top _ _ _ _ hz
    rw [he] at hc
    rw [hx] at hd
    obtain ⟨hf,hp,hq⟩ := inner _ _ _ _ _ _ hv hc hd
    exact ⟨hf,rfl,hp,hx.trans hq,hq,hs.trans hq,he.trans hq,rfl,hu.trans hq⟩
  intro _ _
  rintro ⟨v,c,d,w,z,i,r⟩
  change update (a 5 1) (a 6 1) (a 4 1) (a 5 2) (a 5 0)=false at v
  change update (a 7 1) (a 8 1) (a 6 1) (a 7 2) (a 7 0)=false at c
  rw [v0] at v
  rw [c0] at c
  exact core (a 5 1) (a 7 1) (a 6 2) (a 8 2) (a 7 3)
      (a 4 1) (a 5 2) (a 6 1) (a 6 3) (a 7 2) (a 7 4) (a 8 1) (a 8 3) (a 9 2)
      v c d w z (hi.symm.trans i) (hr.symm.trans r)
end

set_option maxHeartbeats 4200000 in
theorem main : H1 → H2 → OMA.R_oeis_a284025_R2_H1_R1_H3_R1_H2_R1.H2 := by
  intro finite returns k
  let t := 29+2*k
  change ¬ (cell 782 (t+1) 5 1=false ∧ cell 782 (t+1) 7 1=false ∧ cell 782 (t+1) 6 2=false ∧
    cell 782 (t+1) 8 2=true ∧ cell 782 (t+1) 7 3=true ∧ cell 782 (t+1) 5 2=true ∧
    cell 782 (t+1) 8 3=true)
  intro bad
  have hit := beforeHit t (by unfold t; omega) (by unfold t; omega) bad
  by_cases small : k<64
  · exact Bool.noConfusion ((initialWindow.1 k small).symm.trans hit.2.2.1)
  -- This is the rightmost twelve-trial interval ending at or before t.
  let n := (t-157)/4
  obtain ⟨j,hj,bits⟩ := returns n
  let T := 113+4*(n+j)
  have low : 113≤T := by unfold T; omega
  have odd : T%2=1 := by unfold T; omega
  let m := (t-T)/2
  have range : m≤23 ∧ t=T+2*m := by unfold m T n t; omega
  let s := fun (u x y : ℕ) => cell 782 (T+u) x y
  let z := fun u x y : ℕ => if y=0 ∧ 2≤x then false else s u (max x y) (min x y)
  have readCell (u x y : ℕ) (l : x≤18) : z u x y = cell 782 (T+u) x y := by
    unfold z s
    split
    · rename_i h
      obtain ⟨rfl,e⟩ := h
      exact (axis _ x (by omega) e (by omega)).symm
    by_cases e : x≤y
    · rw [Nat.max_eq_right e,Nat.min_eq_left e]
      exact swapCoordinates _ _ _
    · rw [Nat.max_eq_left (by omega : y≤x),Nat.min_eq_right (by omega : y≤x)]
  let update := fun c e w a b : Bool =>
    (782 : ℕ).testBit (c.toNat + 2*(e.toNat+w.toNat+a.toNat+b.toNat))
  have side (u : ℕ) (_ : u<46) (_ : u%2=1) : z (u+1) 1 0 = (!z u 1 1) := by
    rw [readCell _ _ _ (by decide),readCell _ _ _ (by decide)]
    change update (cell 782 (T+u) 1 0) (cell 782 (T+u) 2 0) (cell 782 (T+u) 0 0)
      (cell 782 (T+u) 1 1) (cell 782 (T+u) 1 (-1)) = _
    have d : cell 782 (T+u) 2 0 = false := axis (T+u) 2 (by omega) (by decide) (by omega)
    rw [d,originOn,reflectY (T+u) 1 1]
    exact (show ∀ v w, update v false true w w = (!w) by unfold update; decide +kernel) _ _
  have gate (u x y : ℕ) (_ : u<46) (hx : x≤17) (hy : 1≤y) (le : y≤x)
      (par : (u+x+y)%2=0) :
      z (u+1) x y = update (z (u-1) x y) (z u (x+1) y) (z u (x-1) y)
        (z u x (y+1)) (z u x (y-1)) := by
    rw [readCell _ _ _ (by omega),readCell _ _ _ (by omega),
      readCell _ _ _ (by omega),readCell _ _ _ (by omega),
      readCell _ _ _ (by omega),readCell _ _ _ (by omega)]
    have old : cell 782 (T+u) x y = cell 782 (T+(u-1)) x y := by
      cases u with
      | zero => rfl
      | succ u => exact paired (T+u) x y (by omega)
    change update (cell 782 (T+u) x y) (cell 782 (T+u) (x+1:ℤ) y)
      (cell 782 (T+u) (x-1:ℤ) y) (cell 782 (T+u) x (y+1:ℤ))
      (cell 782 (T+u) x (y-1:ℤ)) = _
    rw [old,show (x:ℤ)+1=↑(x+1:ℕ) by omega,show (x:ℤ)-1=↑(x-1:ℕ) by omega,
      show (y:ℤ)+1=↑(y+1:ℕ) by omega,show (y:ℤ)-1=↑(y-1:ℕ) by omega]
  apply finite s (fun x y l a w => (readCell 0 x y (by omega)).trans (bits x y l a w))
    side gate m range.1
  change cell 782 t 4 1=true ∧ cell 782 t 5 2=true ∧ cell 782 t 6 1=false ∧
    cell 782 t 6 3=true ∧ cell 782 t 7 2=true ∧ cell 782 t 7 4=true ∧
    cell 782 t 8 1=true ∧ cell 782 t 8 3=true ∧ cell 782 t 9 2=true at hit
  rw [range.2] at hit
  exact hit

end OMA.R_oeis_a284025_R2_H1_R1_H3_R1_H2_R1_H2_R1
