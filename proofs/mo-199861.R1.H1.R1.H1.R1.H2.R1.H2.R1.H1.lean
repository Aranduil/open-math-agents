import OMAReductions.R_mo_199861_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Credit: @Aranduil
-- Source: https://mathoverflow.net/questions/199861

/-!
Test half-turn symmetry on the whole infinite cylinder by maintaining
two bit masks. The second mask is the board rotated by a half-turn.
The cell index is bijective, so equality of masks is equivalent to
symmetry at every cell. Each ant step toggles just one bit per mask.

The cell encoding and the simulation of the first mask are adapted from
the previous interval proof, with sources marked below. The second mask
replaces testing selected pairs of cells.
-/

open OMA.S_mo_199861

namespace CylinderTest

-- Credit: @PythonProgrammer77
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f1ef6d260398f7d9c58deab14404e5ff7c55943/proofs/mo-199861.R1.H1.R1.H1.R1.H2.R1.H1.lean#L18-L38 (via LTS Wiki)
abbrev Cell := ZMod 0 × ZMod 6

def zigzag : ℤ → ℕ
  | .ofNat n => 2*n
  | .negSucc n => 2*n+1

theorem zigzag_inj : Function.Injective zigzag := by
  intro x y
  cases x <;> cases y <;> simp [zigzag] <;> omega

def index (p : Cell) : ℕ := 6 * zigzag p.1 + p.2.val

theorem index_injective : Function.Injective index := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  change 6 * zigzag x + y.val = 6 * zigzag u + v.val at h
  have hy := ZMod.val_lt y
  have hv := ZMod.val_lt v
  have hz : zigzag x = zigzag u := by omega
  refine Prod.ext ?_ (ZMod.val_injective 6 (by change y.val = v.val; omega))
  change (x : ℤ) = (u : ℤ)
  exact zigzag_inj hz

theorem zigzag_onto : Function.Surjective zigzag := by
  intro n
  rcases Nat.mod_two_eq_zero_or_one n with h|h
  · exact ⟨.ofNat (n/2), by simp only [zigzag]; omega⟩
  · exact ⟨.negSucc (n/2), by simp only [zigzag]; omega⟩

theorem index_onto : Function.Surjective index := by
  intro i
  obtain ⟨x,hx⟩ := zigzag_onto (i / 6)
  refine ⟨(x, (i : ZMod 6)), ?_⟩
  change 6 * zigzag x + (i : ZMod 6).val = i
  rw [hx, ZMod.val_natCast, Nat.div_add_mod]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f1ef6d260398f7d9c58deab14404e5ff7c55943/proofs/mo-199861.R1.H1.R1.H1.R1.H2.R1.H1.lean#L40-L62 (via LTS Wiki)
structure State where
  bits : ℕ
  turned : ℕ
  pos : Cell
  dir : ℤ × ℤ

def board (s : State) : St 0 :=
  ⟨fun p => s.bits.testBit (index p), s.pos, s.dir⟩

def tick (c : Cell) (s : State) : State :=
  let i := index s.pos
  let d := if s.bits.testBit i then (-s.dir.2,s.dir.1) else (s.dir.2,-s.dir.1)
  ⟨s.bits ^^^ (2^i), s.turned ^^^ (2^index (c - s.pos)),
    s.pos + (show Cell from (Int.cast d.1, Int.cast d.2)), d⟩

theorem tick_ok (c : Cell) (s : State) : board (tick c s) = step (board s) := by
  unfold board tick step
  dsimp only
  congr 1
  funext q
  rw [Function.update_apply, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases h : q = s.pos
  · subst q; simp
  · simp [h, index_injective.ne (Ne.symm h)]

def Coherent (c : Cell) (s : State) : Prop :=
  ∀ q : Cell, s.turned.testBit (index q) = s.bits.testBit (index (c - q))

theorem tick_coherent {c : Cell} {s : State} (h : Coherent c s) :
    Coherent c (tick c s) := by
  intro q
  have he : c - s.pos = q ↔ s.pos = c - q := by
    constructor
    · rintro rfl
      rw [sub_sub_cancel]
    · intro heq
      rw [heq, sub_sub_cancel]
  simp only [tick, Nat.testBit_xor, Nat.testBit_two_pow, h q,
    index_injective.eq_iff, he]

def Symmetric (c : Cell) (s : St 0) : Prop :=
  ∀ q, s.black (c - q) = s.black q

theorem symmetric_iff {c : Cell} {s : State} (h : Coherent c s) :
    Symmetric c (board s) ↔ s.turned = s.bits := by
  constructor
  · intro hs
    apply Nat.eq_of_testBit_eq
    intro i
    obtain ⟨q,rfl⟩ := index_onto i
    exact (h q).trans (hs q)
  · intro he q
    exact (h q).symm.trans (congrArg (fun a : ℕ => a.testBit (index q)) he)

def test (c : Cell) : ℕ → State → Bool
  | 0, _ => true
  | n+1, s =>
    let u := tick c s
    (u.bits != u.turned) && test c n u

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f1ef6d260398f7d9c58deab14404e5ff7c55943/proofs/mo-199861.R1.H1.R1.H1.R1.H2.R1.H1.lean#L73-L93 (via LTS Wiki)
theorem test_iff (c : Cell) (n : ℕ) (s : State) (h : Coherent c s) :
    test c n s = true ↔ ∀ t : ℕ, 0 < t → t ≤ n → ¬ Symmetric c (step^[t] (board s)) := by
  induction n generalizing s with
  | zero => simp [test]; intro t ht hz; omega
  | succ n ih =>
    rw [test, Bool.and_eq_true]
    have hn := tick_coherent h
    rw [ih _ hn, bne_iff_ne, ne_comm, ne_eq, ← not_congr (symmetric_iff hn)]
    rw [tick_ok]
    constructor
    · rintro ⟨h1,hrest⟩ (_|t) ht hle
      · omega
      rw [Function.iterate_succ_apply]
      by_cases hz : t = 0
      · subst t; exact h1
      · exact hrest t (by omega) (by omega)
    · intro hall
      refine ⟨hall 1 (by omega) (by omega), ?_⟩
      intro t ht hle
      simpa only [Function.iterate_succ_apply] using hall (t + 1) (by omega) (by omega)

def start (d : ℤ × ℤ) : State := ⟨0,0,0,d⟩

theorem run {c : Cell} {d : ℤ × ℤ} {n : ℕ} (h : test c n (start d) = true)
    (t : ℕ) (ht : 0 < t) (hle : t ≤ n) : ¬ Symmetric c (st 0 d t) := by
  have hc : Coherent c (start d) := by simp [Coherent, start]
  have hb : board (start d) = (⟨fun _ => false, 0, d⟩ : St 0) := by simp [board, start]
  have hr := (test_iff c n _ hc).mp h t ht hle
  rw [hb] at hr
  exact hr

theorem horizontal (t : ℕ) (ht : 0 < t) (hle : t ≤ 1200) :
    ¬ Symmetric (-1,0) (st 0 (1,0) t) := by
  exact run (n := 1200) (by decide +kernel) t ht hle

end CylinderTest

theorem OMA.solution : OMA.R_mo_199861_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro t hlo hhi heq
  exact (CylinderTest.horizontal t (by omega) hhi heq).elim
