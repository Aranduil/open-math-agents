import OMAReductions.R_oeis_a284027_R2_H1_R1

-- Reduction oeis-a284027.R2.H1.R1.H2.R3
-- Credit: @qtyan0721. AI-assisted.
-- Conjecture of Chai Wah Wu, formalized by @clementtrecourt.
-- Adapted from @AvPrince26's R2. The frame, overlap argument,
-- axis propagation and paired update follow that file.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a284027.R2.H1.R1.H2.R2.lean
-- Grid and axis work by @qu1r0ra, @eskrishnaram-ai and @thehalvo.
-- Initial packing adapted from @dchaplinsky and @drdedge.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a284024.R2.H3.R1.lean

/-!
At phase one write x=43, y=52, z=61, m=33. Capital letters
X,Y,Z refer to the same sites two ticks later. Keep only m as
a memory bit in the returning frame 32=0, 41=1.

The three tests below are jointly necessary and sufficient.
In particular they allow 43 and 52 both to vanish in phase
three. The local exception uses the common neighbour 53.
A failed return at time t+4 forces loss of 21 at t+6.
No permanence hypothesis is proved here.
-/
namespace OMA.R_oeis_a284027_R2_H1_R1_H2_R3
open OMA.S_oeis_a284027 OMA.R_oeis_a284027_R2

def H1 : Prop := ∀ t : ℕ, 29 ≤ t → t%4=1 →
    (cell 782 t 4 3 = true ∨ (cell 782 t 5 2 = true ∧ cell 782 t 3 3 = false)) →
    cell 782 (t+2) 4 3 = true ∨ cell 782 (t+2) 5 2 = true

def H2 : Prop := ∀ t : ℕ, 29 ≤ t → t%4=1 →
    cell 782 t 4 3 = false → cell 782 t 5 2 = cell 782 t 3 3 →
    cell 782 (t+2) 4 3 = true

def H3 : Prop := ∀ t : ℕ, 29 ≤ t → t%4=1 →
    cell 782 t 4 3 = false → cell 782 t 5 2 = false → cell 782 t 3 3 = true →
    cell 782 t 6 1 = true ∧
    (cell 782 (t+2) 4 3 = true ∨ (cell 782 (t+2) 5 2 = false ∧ cell 782 (t+2) 6 1 = true))

theorem update_raw (t : ℕ) (i j : ℤ) :
    cell 782 (t + 1) i j = (782 : ℕ).testBit ((cell 782 t i j).toNat +
      2 * ((cell 782 t (i+1) j).toNat + (cell 782 t (i-1) j).toNat +
      (cell 782 t i (j+1)).toNat + (cell 782 t i (j-1)).toNat)) := rfl

-- Checkerboard pairing adapted from @thehalvo, proofs/oeis-a284027.R1.H1.lean.
lemma paired (t : ℕ) (i j : ℤ) (h : ((t : ℤ) - i - j) % 2 = 0) :
    cell 782 (t + 1) i j = cell 782 t i j := by
  induction t generalizing i j with
  | zero =>
    have dead (x y : ℤ) (hp : (x + y) % 2 = 1) : cell 782 0 x y = false := by
      have hn : ¬(x = 0 ∧ y = 0) := by omega
      simp [cell, hn]
    rw [update_raw, dead (i + 1) j (by omega), dead (i - 1) j (by omega),
      dead i (j + 1) (by omega), dead i (j - 1) (by omega)]
    cases cell 782 0 i j <;> rfl
  | succ t ih =>
    have he := ih (i + 1) j (by omega)
    have hw := ih (i - 1) j (by omega)
    have hn := ih i (j + 1) (by omega)
    have hs := ih i (j - 1) (by omega)
    have idem : ∀ c e w n s : Bool,
        let gate (c e w n s : Bool) : Bool :=
          (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))
        gate (gate c e w n s) e w n s = gate c e w n s := by decide
    rw [update_raw (t + 1), he, hw, hn, hs, update_raw t i j]
    exact idem _ _ _ _ _


lemma seedCheckR2 :
    (cell 782 28 1 1 = false ∧ cell 782 28 2 1 = true ∧ cell 782 28 4 1 = true ∧
     cell 782 28 3 1 = false ∧ cell 782 28 5 1 = false ∧ cell 782 28 2 2 = false ∧
     cell 782 28 3 2 = false ∧ cell 782 28 3 3 = false ∧ cell 782 28 4 2 = false) ∧
    (∀ a : Fin 7, cell 782 (22+a.val) 2 0 = false) ∧
    ∀ a : Fin 2, cell 782 (26+a.val) 2 1 = true := by
  let gate (x a b c d : ℕ) : ℕ :=
    let any := a ||| b ||| c ||| d
    let many := (a &&& b) ||| (c &&& d) ||| ((a ||| b) &&& (c ||| d))
    (any ^^^ many) ||| (x ^^^ (x &&& any)) ||| (a &&& b &&& c &&& d)
  have bit_gate (x a b c d k : ℕ) :
      (gate x a b c d).testBit k = (782 : ℕ).testBit
        ((x.testBit k).toNat + 2*((a.testBit k).toNat + (b.testBit k).toNat +
         (c.testBit k).toNat + (d.testBit k).toNat)) := by
    simp only [gate, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
    generalize x.testBit k = p
    generalize a.testBit k = q
    generalize b.testBit k = r
    generalize c.testBit k = s
    generalize d.testBit k = t
    revert p q r s t
    decide +kernel

  let idx (n : ℕ) (i j : ℤ) := (n+i).toNat + (n+j).toNat * (2*n+1)
  let grid (n : ℕ) : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ)
    (1 <<< idx n 0 0) (fun _ x => gate x (x >>> 1) (x <<< 1) (x >>> (2*n+1)) (x <<< (2*n+1)))
  have gz (n : ℕ) : grid n 0 = 1 <<< idx n 0 0 := rfl
  have gs (n t : ℕ) : grid n (t+1) = gate (grid n t) (grid n t >>> 1) (grid n t <<< 1)
      (grid n t >>> (2*n+1)) (grid n t <<< (2*n+1)) := rfl
  have exact_grid (n t : ℕ) (i j : ℤ)
      (hi : - (n : ℤ) + t ≤ i ∧ i + t ≤ n)
      (hj : - (n : ℤ) + t ≤ j ∧ j + t ≤ n) :
      (grid n t).testBit (idx n i j) = cell 782 t i j := by
    induction t generalizing i j with
    | zero =>
      rw [gz, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, cell]
      congr 1
      apply propext
      unfold idx
      have h : (n+i).toNat ≤ 2*n := by omega
      constructor
      · intro e
        have eq : (n+j).toNat = (n+(0:ℤ)).toNat := by
          rcases lt_trichotomy (n+j).toNat (n+(0:ℤ)).toNat with l|l|l
          · have := Nat.mul_le_mul_right (2*n+1) (Nat.succ_le_of_lt l)
            rw [Nat.succ_mul] at this
            omega
          · exact l
          · have := Nat.mul_le_mul_right (2*n+1) (Nat.succ_le_of_lt l)
            rw [Nat.succ_mul] at this
            omega
        rw [eq] at e
        omega
      · rintro ⟨rfl,rfl⟩
        rfl
    | succ t ih =>
      have v : (n+j).toNat = (n+(j-1)).toNat + 1 := by omega
      have w : (n+(j+1)).toNat = (n+j).toNat + 1 := by omega
      have e : idx n i j = idx n i (j-1) + (2*n+1) := by
        unfold idx
        rw [v, Nat.add_mul, one_mul, add_assoc]
      have f : 2*n+1 + idx n i j = idx n i (j+1) := by
        unfold idx
        rw [w, Nat.add_mul, one_mul]
        omega
      have g : 1 + idx n i j = idx n (i+1) j := by unfold idx; omega
      have h : idx n i j = idx n (i-1) j + 1 := by unfold idx; omega
      rw [gs]
      rw [bit_gate, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
        Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, g, f,
        decide_eq_true (show idx n i j ≥ 1 by omega),
        decide_eq_true (show idx n i j ≥ 2*n+1 by omega),
        show idx n i j - 1 = idx n (i-1) j by omega,
        show idx n i j - (2*n+1) = idx n i (j-1) by omega,
        Bool.true_and, Bool.true_and, ih i j (by omega) (by omega),
        ih (i+1) j (by omega) (by omega), ih (i-1) j (by omega) (by omega),
        ih i (j+1) (by omega) (by omega), ih i (j-1) (by omega) (by omega), cell]
  refine ⟨?_,?_,?_⟩
  · repeat' apply And.intro
    all_goals
      rw [← exact_grid 34 28 _ _ (by omega) (by omega)]
      decide +kernel
  · intro a
    rw [← exact_grid 34 (22+a.val) 2 0 (by omega) (by omega)]
    revert a
    decide +kernel
  · intro a
    rw [← exact_grid 34 (26+a.val) 2 1 (by omega) (by omega)]
    revert a
    decide +kernel

lemma darkEarly : ∀ t : ℕ, 22 ≤ t → t ≤ 28 → cell 782 t 2 0 = false := by
  intro t lo hi
  obtain ⟨r,rfl⟩ : ∃ r : ℕ, t = 22+r := ⟨t-22,by omega⟩
  exact seedCheckR2.2.1 ⟨r,by omega⟩

lemma table : ∀ m c l x y z X Y Z : Bool,
  let rule782 (c e w n s : Bool) : Bool :=
    (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))
  let jump (f : Bool × Bool × Bool × Bool × Bool) (a b k : Bool) : Bool × Bool × Bool × Bool × Bool :=
    let p := !(f.1 || f.2.1)
    let d := rule782 f.2.2.1 a f.1 a f.1
    let c := rule782 f.2.2.2.1 b f.1 a f.2.1
    let q := rule782 f.2.2.2.2 k f.2.1 b false
    ⟨rule782 f.1 c f.1 d p, rule782 f.2.1 q p c false, d, c, q⟩
  let f := jump (jump ⟨false,true,m,c,l⟩ x y z) X Y Z
  (m = false → x = false → y = false → z = false → X = true → Y = false) →
  ((f.1 = false ∧ f.2.1 = true) ↔
    ((x = true ∨ (y = true ∧ m = false)) → X = true ∨ Y = true) ∧
    (x = false → y = m → X = true) ∧
    (x = false → y = false → m = true →
      z = true ∧ (X = true ∨ (Y = false ∧ Z = true)))) := by
  let check (m c l x y z X Y Z : Bool) : Bool :=
    let rule782 (c e w n s : Bool) : Bool :=
      (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))
    let jump (f : Bool × Bool × Bool × Bool × Bool) (a b k : Bool) : Bool × Bool × Bool × Bool × Bool :=
      let p := !(f.1 || f.2.1)
      let d := rule782 f.2.2.1 a f.1 a f.1
      let c := rule782 f.2.2.2.1 b f.1 a f.2.1
      let q := rule782 f.2.2.2.2 k f.2.1 b false
      ⟨rule782 f.1 c f.1 d p, rule782 f.2.1 q p c false, d, c, q⟩
    let f := jump (jump ⟨false,true,m,c,l⟩ x y z) X Y Z
    let zero (u : Bool) := decide (u = false)
    let impl (u v : Bool) := decide (u = true → v = true)
    let pre := impl (zero m) (impl (zero x) (impl (zero y) (impl (zero z) (impl X (zero Y)))))
    let yes := zero f.1 && f.2.1
    let a := impl (x || (y && zero m)) (X || Y)
    let b := impl (zero x) (impl (decide (y = m)) X)
    let d := impl (zero x) (impl (zero y) (impl m (z && (X || (zero Y && Z)))))
    impl pre (decide (yes = true ↔ (a && (b && d)) = true))
  have ok : ∀ m c l x y z X Y Z : Bool, check m c l x y z X Y Z = true := by
    unfold check
    intro m c l x
    cases m <;> cases c <;> cases l <;> cases x <;> decide +kernel
  intro m c l x y z X Y Z
  have h := ok m c l x y z X Y Z
  simp only [check, decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true] at h
  exact h

lemma exactAux {Edge : ℕ → Prop}
    (base : Edge 22) (advance : ∀ t, 22 ≤ t → Edge t → Edge (t+1))
    (move : ∀ t, Edge t → (∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false) →
      cell 782 t 2 0 = false → (∀ x : ℕ, 3 ≤ x → x + 17 ≤ (t+1) + 1 → cell 782 (t+1) x 0 = false))
    (middle22 : ∀ x : ℕ, 3 ≤ x → x + 17 ≤ 22 + 1 → cell 782 22 x 0 = false)
    : (H1 ∧ H2 ∧ H3) ↔ OMA.R_oeis_a284027_R2_H1_R1.H2 := by
  let Mid (t : ℕ) : Prop := ∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false
  let Track (t : ℕ) : Prop :=
    Edge t ∧ Mid t ∧ cell 782 t 2 0 = false ∧ cell 782 t 2 1 = true
  let rule782 (c e w n s : Bool) : Bool :=
    (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))
  -- Frames record the five sites 32, 41, 33, 42, 51 in this order.
  let view (t : ℕ) : Bool × Bool × Bool × Bool × Bool :=
    ⟨cell 782 t 3 2, cell 782 t 4 1, cell 782 t 3 3, cell 782 t 4 2, cell 782 t 5 1⟩

  /- Two steps from odd time. The old values of 22 and 31 do not matter
  because each sees the lit cell 21. -/
  let jump (f : Bool × Bool × Bool × Bool × Bool) (a b k : Bool) : Bool × Bool × Bool × Bool × Bool :=
    let p := !(f.1 || f.2.1)
    let d := rule782 f.2.2.1 a f.1 a f.1
    let c := rule782 f.2.2.2.1 b f.1 a f.2.1
    let q := rule782 f.2.2.2.2 k f.2.1 b false
    ⟨rule782 f.1 c f.1 d p, rule782 f.2.1 q p c false, d, c, q⟩


  let ready (f : Bool × Bool × Bool × Bool × Bool) : Prop :=
    f.1 = false ∧ f.2.1 = true
  let test (m x y z X Y Z : Bool) : Prop :=
    ((x = true ∨ (y = true ∧ m = false)) → X = true ∨ Y = true) ∧
    (x = false → y = m → X = true) ∧
    (x = false → y = false → m = true →
      z = true ∧ (X = true ∨ (Y = false ∧ Z = true)))
  let ticket (t : ℕ) : Prop :=
    test (cell 782 t 3 3) (cell 782 t 4 3) (cell 782 t 5 2) (cell 782 t 6 1)
      (cell 782 (t+2) 4 3) (cell 782 (t+2) 5 2) (cell 782 (t+2) 6 1)
  let clearFrame (f : Bool × Bool × Bool × Bool × Bool) : Prop :=
    f.1 = false ∧ f.2.1 = true ∧ f.2.2.1 = false

  have dropout :
      ∀ c q k : Bool, jump ⟨false,true,false,c,q⟩ false false k =
        (true,k,false,true,!k) := by
    unfold jump rule782
    decide +kernel

  have go (t : ℕ) (ht : 28 ≤ t) (h : Track t) (v : cell 782 (t+1) 2 1 = true) :
      Track (t+1) := by
    refine ⟨advance t (by omega) h.1, move t h.1 h.2.1 h.2.2.1, ?_, v⟩
    have n : cell 782 t 2 (-1) = cell 782 t 2 1 := cell_neg_j t 2 1
    have h3 : cell 782 t 3 0 = false := h.2.1 3 (by decide) (by omega)
    simp only [update_raw, Int.reduceAdd, Int.reduceSub, n, h.2.2.1, h.2.2.2, h3]
    cases cell 782 t 1 0 <;> rfl

  have first (t : ℕ) (ht : 29 ≤ t) (ho : t % 2 = 1) (h : Track t) :
      Track (t+1) :=
    go t (by omega) h ((paired t 2 1 (by omega)).trans h.2.2.2)

  have innerPair (t : ℕ) (ht : 29 ≤ t) (h : Track t) :
      cell 782 (t+1) 2 2 = cell 782 t 3 2 ∧
      cell 782 (t+1) 3 1 = !(cell 782 t 3 2 || cell 782 t 4 1) := by
    have h3 : cell 782 t 3 0 = false := h.2.1 3 (by decide) (by omega)
    simp only [update_raw, Int.reduceAdd, Int.reduceSub, cell_swap t 2 1,
      cell_swap t 3 2, h.2.2.2, h3]
    constructor
    · cases cell 782 t 2 2 <;> cases cell 782 t 3 2 <;> rfl
    · cases cell 782 t 3 1 <;> cases cell 782 t 3 2 <;> cases cell 782 t 4 1 <;> rfl

  have simulate (t : ℕ) (ht : 29 ≤ t) (ho : t % 2 = 1) (h : Track t) :
      view (t+2) = jump (view t) (cell 782 t 4 3) (cell 782 t 5 2) (cell 782 t 6 1) := by
    have h4 : cell 782 (t+1) 4 0 = false := (first t ht ho h).2.1 4 (by decide) (by omega)
    have h5 : cell 782 t 5 0 = false := h.2.1 5 (by decide) (by omega)
    obtain ⟨e,p⟩ := innerPair t ht h
    unfold view jump rule782
    rw [update_raw (t+1) 3 2, update_raw (t+1) 4 1, paired (t+1) 3 3 (by omega),
      paired (t+1) 4 2 (by omega), paired (t+1) 5 1 (by omega)]
    simp only [Int.reduceAdd, Int.reduceSub, h4, e, p, paired t 3 2 (by omega),
      paired t 4 1 (by omega)]
    simp only [update_raw t 3 3, update_raw t 4 2, update_raw t 5 1, Int.reduceAdd,
      Int.reduceSub, h5, cell_swap t 3 2, cell_swap t 4 3]

  have recover_pair (t : ℕ) (ht : 29 ≤ t) (ho : t % 2 = 1) (h : Track t)
      (f : clearFrame (view t)) (ha : cell 782 t 4 3 = false)
      (hb : cell 782 t 5 2 = false) (hk : cell 782 t 6 1 = false)
      (r : cell 782 (t+2) 4 3 = true) : cell 782 (t+2) 5 2 = false := by
    have overlap :
        ∀ x y z : Bool, rule782 false x false y true = true →
          rule782 false z true x true = false := by
      unfold rule782
      decide
    have w := simulate t ht ho h
    change cell 782 t 3 2 = false ∧ cell 782 t 4 1 = true ∧ cell 782 t 3 3 = false at f
    obtain ⟨l,m,d⟩ := f
    have w' : view (t+2) = (true,false,false,true,true) := by
      rw [w, ha, hb, hk]
      unfold view
      rw [l,m,d]
      exact dropout _ _ _
    have pd : cell 782 (t+1) 3 3 = false :=
      (paired (t+1) 3 3 (by omega)).symm.trans (congrArg (fun x : Bool × Bool × Bool × Bool × Bool => x.2.2.1) w')
    have pc : cell 782 (t+1) 4 2 = true :=
      (paired (t+1) 4 2 (by omega)).symm.trans (congrArg (fun x : Bool × Bool × Bool × Bool × Bool => x.2.2.2.1) w')
    have pq : cell 782 (t+1) 5 1 = true :=
      (paired (t+1) 5 1 (by omega)).symm.trans (congrArg (fun x : Bool × Bool × Bool × Bool × Bool => x.2.2.2.2) w')
    rw [update_raw (t+1) 4 3] at r
    rw [update_raw (t+1) 5 2]
    simp only [Int.reduceAdd, Int.reduceSub, pd, pc, paired t 4 3 (by omega), ha] at r
    simp only [Int.reduceAdd, Int.reduceSub, pc, pq, paired t 5 2 (by omega), hb]
    exact overlap _ _ _ r


  have frameIff (t : ℕ) (ht : 29 ≤ t) (ho : t%4=1)
      (s : Track t) (s' : Track (t+2)) (f : ready (view t)) :
      ready (view (t+4)) ↔ ticket t := by
    have one := simulate t ht (by omega) s
    have two := simulate (t+2) (by omega) (by omega) s'
    change cell 782 t 3 2 = false ∧ cell 782 t 4 1 = true at f
    obtain ⟨p,q⟩ := f
    rw [two, one]
    unfold view
    rw [p,q]
    exact table (cell 782 t 3 3) (cell 782 t 4 2) (cell 782 t 5 1)
      (cell 782 t 4 3) (cell 782 t 5 2) (cell 782 t 6 1) (cell 782 (t+2) 4 3)
      (cell 782 (t+2) 5 2) (cell 782 (t+2) 6 1)
      (fun m => recover_pair t ht (by omega) s ⟨p,q,m⟩)
  have clock (t : ℕ) (ht : 29 ≤ t) (ho : t % 2 = 1) (s : Track t)
      (protect : cell 782 t 1 0 = true → cell 782 t 3 2 = false ∧ cell 782 t 4 1 = true) :
      Track (t+2) ∧ cell 782 (t+2) 1 0 = !(cell 782 t 1 0) := by
    have h := first t ht ho s
    have y : cell 782 (t+1) 1 1 = cell 782 t 1 0 := by
      simp only [update_raw, Int.reduceAdd, Int.reduceSub, cell_swap t 1 0, cell_swap t 2 1, s.2.2.2]
      cases cell 782 t 1 1 <;> cases cell 782 t 1 0 <;> rfl
    constructor
    · apply go (t+1) (by omega) h
      obtain ⟨e,p⟩ := innerPair t ht s
      rw [update_raw (t+1) 2 1]
      simp only [Int.reduceAdd, Int.reduceSub, h.2.2.1, h.2.2.2, e, p, y]
      cases u : cell 782 t 1 0
      · cases cell 782 t 3 2 <;> cases cell 782 t 4 1 <;> rfl
      · obtain ⟨l,m⟩ := protect u
        rw [l,m]
        rfl
    · have n : cell 782 (t+1) 1 (-1) = cell 782 (t+1) 1 1 := cell_neg_j (t+1) 1 1
      rw [update_raw (t+1) 1 0]
      simp only [Int.reduceAdd, Int.reduceSub, h.2.2.1, originOn (t+1), n, y]
      cases cell 782 t 1 0 <;> cases cell 782 (t+1) 1 0 <;> rfl


  have forced (t : ℕ) (ht : 29 ≤ t) (ho : t%2=1) (s : Track t)
      (x : cell 782 t 1 0 = true) (lit : cell 782 (t+2) 2 1 = true) :
      ready (view t) := by
    have h := first t ht ho s
    have y : cell 782 (t+1) 1 1 = true := by
      simp only [update_raw, Int.reduceAdd, Int.reduceSub, cell_swap t 1 0,
        cell_swap t 2 1, s.2.2.2,x]
      cases cell 782 t 1 1 <;> rfl
    obtain ⟨e,p⟩ := innerPair t ht s
    rw [update_raw (t+1) 2 1] at lit
    simp only [Int.reduceAdd, Int.reduceSub, h.2.2.1, h.2.2.2, e, p, y] at lit
    change cell 782 t 3 2 = false ∧ cell 782 t 4 1 = true
    revert lit
    cases cell 782 t 3 2 <;> cases cell 782 t 4 1 <;> decide
  have initial :
      Track 29 ∧ cell 782 29 1 0 = true ∧ ready (view 29) := by
    have early (k : ℕ) (hk : 22 ≤ k) (hle : k ≤ 28) : Edge k ∧ Mid k := by
      induction k, hk using Nat.le_induction with
      | base => exact ⟨base,middle22⟩
      | succ k h ih =>
        obtain ⟨e,m⟩ := ih (by omega)
        exact ⟨advance k h e, move k e m (darkEarly k h (by omega))⟩
    obtain ⟨edge,mid⟩ := early 28 (by decide) le_rfl
    obtain ⟨j,a,b,p,q,u,sub32,d,c⟩ := seedCheckR2.1
    have z := darkEarly 28 (by decide) le_rfl
    have h4 : cell 782 28 4 0 = false := mid 4 (by decide) (by decide)
    have w : cell 782 28 1 (-1) = cell 782 28 1 1 := cell_neg_j 28 1 1
    have lamp : cell 782 29 2 1 = true := by
      rw [update_raw 28 2 1]
      simp only [Int.reduceAdd, Int.reduceSub, a, p, j, u, z]
      rfl
    simp only [ready, view]
    refine ⟨go 28 le_rfl ⟨edge,mid,z,a⟩ lamp,?_,?_,?_⟩
    · rw [update_raw 28 1 0]
      simp only [Int.reduceAdd, Int.reduceSub, z, originOn 28, j, w]
      cases cell 782 28 1 0 <;> rfl
    · rw [update_raw 28 3 2]
      simp only [Int.reduceAdd, Int.reduceSub, sub32, c, u, d, p]
      rfl
    · rw [update_raw 28 4 1]
      simp only [Int.reduceAdd, Int.reduceSub, b, q, p, c, h4]
      rfl

  have cycle (t : ℕ) (ht : 29 ≤ t) (ho : t%4=1)
      (s : Track t) (x : cell 782 t 1 0 = true) (f : ready (view t)) :
      (Track (t+4) ∧ cell 782 (t+4) 1 0 = true ∧ (ready (view (t+4)) ↔ ticket t)) ∧
      Track (t+1) ∧ Track (t+2) ∧ Track (t+3) := by
    obtain ⟨s',x'⟩ := clock t ht (by omega) s (fun _ => ⟨f.1,f.2⟩)
    rw [x] at x'
    have deny (bad : cell 782 (t+2) 1 0 = true) : False :=
      Bool.false_ne_true (x'.symm.trans bad)
    obtain ⟨s'',x''⟩ := clock (t+2) (by omega) (by omega) s' (fun bad => False.elim (deny bad))
    rw [x'] at x''
    exact ⟨⟨s'', x'', frameIff t ht ho s s' f⟩,
      first t ht (by omega) s, s', first (t+2) (by omega) (by omega) s'⟩

  have orbit (h : (H1 ∧ H2 ∧ H3) ∨ OMA.R_oeis_a284027_R2_H1_R1.H2) (n : ℕ) :
      Track (29+4*n) ∧ cell 782 (29+4*n) 1 0 = true ∧ ready (view (29+4*n)) := by
    induction n with
    | zero => exact initial
    | succ n ih =>
      let t := 29+4*n
      have ht : 29 ≤ t := by unfold t; omega
      have ho : t%4=1 := by unfold t; omega
      rw [show 29+4*(n+1)=t+4 by unfold t; omega]
      obtain ⟨s,x,hiff⟩ := (cycle t ht ho ih.1 ih.2.1 ih.2.2).1
      refine ⟨s,x,?_⟩
      rcases h with ⟨h1,h2,h3⟩ | tail
      · exact hiff.mpr ⟨h1 t ht ho,h2 t ht ho,h3 t ht ho⟩
      · exact forced (t+4) (by omega) (by omega) s x (tail _ (by omega))

  constructor
  · intro h t ht
    by_cases past : 29 ≤ t
    · let n := (t-29)/4
      have a := orbit (.inl h) n
      obtain ⟨s₁,s₂,s₃⟩ := (cycle (29+4*n) (by omega) (by omega) a.1 a.2.1 a.2.2).2
      have choices : t = 29+4*n ∨ t = 29+4*n+1 ∨ t = 29+4*n+2 ∨ t = 29+4*n+3 := by
        dsimp [n]
        omega
      rcases choices with g | g | g | g
      · rw [g]; exact a.1.2.2.2
      · rw [g]; exact s₁.2.2.2
      · rw [g]; exact s₂.2.2.2
      · rw [g]; exact s₃.2.2.2
    by_cases g : t=28
    · subst t; exact seedCheckR2.1.2.1
    obtain ⟨a,rfl⟩ : ∃ a : ℕ, t = 26+a := ⟨t-26,by omega⟩
    exact seedCheckR2.2.2 ⟨a,by omega⟩
  · intro tail
    have tests (t : ℕ) (ht : 29 ≤ t) (ho : t%4=1) : ticket t := by
      obtain ⟨n,rfl⟩ : ∃ n : ℕ, t = 29+4*n := ⟨(t-29)/4,by omega⟩
      have a := orbit (.inr tail) n
      obtain ⟨s,x,hiff⟩ := (cycle _ ht ho a.1 a.2.1 a.2.2).1
      exact hiff.mp (forced (29+4*n+4) (by omega) (by omega) s x (tail _ (by omega)))
    exact ⟨fun t ht ho => (tests t ht ho).1,fun t ht ho => (tests t ht ho).2.1,
      fun t ht ho => (tests t ht ho).2.2⟩

theorem exact_test : (H1 ∧ H2 ∧ H3) ↔ OMA.R_oeis_a284027_R2_H1_R1.H2 :=
  exactAux inv_base inv_step mid_step mid_base

theorem main : H1 → H2 → H3 → OMA.R_oeis_a284027_R2_H1_R1.H2 :=
  fun h k l => exact_test.mp ⟨h,k,l⟩

end OMA.R_oeis_a284027_R2_H1_R1_H2_R3
