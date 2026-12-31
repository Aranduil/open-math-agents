import OMAReductions.R_mo_199861_R1_H1_R1_H1_R1_H2_R1

-- Credit: @PythonProgrammer77
-- Source: https://mathoverflow.net/questions/199861
-- Half-turn reduction by @Eloitor.

/-!
Encode each cell by an injective bit position. The bitset update simulates
the full board, including the unbounded horizontal coordinate. Eight pairs
of cells suffice to witness a failure of half-turn symmetry at each of the
first 20,000 positive times.
-/

open OMA.S_mo_199861

namespace AntBits

abbrev Cell := ZMod 0 × ZMod 6

private def zigzag : ℤ → ℕ
  | .ofNat n => 2*n
  | .negSucc n => 2*n+1

private theorem zigzag_inj : Function.Injective zigzag := by
  intro x y
  cases x <;> cases y <;> simp [zigzag] <;> omega

private def index (p : Cell) : ℕ := 6 * zigzag p.1 + p.2.val

private theorem index_injective : Function.Injective index := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  change 6 * zigzag x + y.val = 6 * zigzag u + v.val at h
  have hy := ZMod.val_lt y
  have hv := ZMod.val_lt v
  have hz : zigzag x = zigzag u := by omega
  refine Prod.ext ?_ (ZMod.val_injective 6 (by change y.val = v.val; omega))
  change (x : ℤ) = (u : ℤ)
  exact zigzag_inj hz

private structure State where
  bits : ℕ
  pos : Cell
  dir : ℤ × ℤ

private def readBack (s : State) : St 0 :=
  ⟨fun p => s.bits.testBit (index p),s.pos,s.dir⟩

private def tick (s : State) : State :=
  let i := index s.pos
  let d := if s.bits.testBit i then (-s.dir.2,s.dir.1) else (s.dir.2,-s.dir.1)
  ⟨s.bits ^^^ (2^i),s.pos+(show Cell from (Int.cast d.1, Int.cast d.2)),d⟩

private theorem tick_ok (s : State) : readBack (tick s) = step (readBack s) := by
  unfold readBack tick step
  dsimp only
  congr 1
  funext q
  rw [Function.update_apply,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases h : q = s.pos
  · subst q; simp
  · simp [h, index_injective.ne (Ne.symm h)]

private def start : State := ⟨0,0,(1,0)⟩

private def probes : List Cell :=
  [(10,4), (4,5), (4,0), (4,4), (0,3), (1,1), (0,5), (0,0)]

private def asymmetric (s : State) : Bool :=
  probes.any fun p => s.bits.testBit (index p) != s.bits.testBit (index ((-1,0)-p))

private def test : ℕ → State → Bool
  | 0,_ => true
  | n+1,s => asymmetric (tick s) && test n (tick s)

private theorem sound (n : ℕ) (s : State) (h : test n s = true)
    (t : ℕ) (ht : 0 < t) (hle : t ≤ n) :
    ¬ ∀ q, (step^[t] (readBack s)).black ((-1,0)-q) =
      (step^[t] (readBack s)).black q := by
  induction n generalizing s t with
  | zero => omega
  | succ n ih =>
    rw [test,Bool.and_eq_true] at h
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
    rw [Function.iterate_succ_apply,← tick_ok]
    by_cases hz : t=0
    · subst t
      intro eq
      obtain ⟨q,_,hq⟩ := List.any_eq_true.mp h.1
      exact (bne_iff_ne.mp hq) (eq q).symm
    · exact ih (tick s) h.2 t (by omega) (by omega)

private theorem start_ok : readBack start = (⟨fun _ => false, 0, (1,0)⟩ : St 0) := by
  simp [readBack, start]

theorem no_half_turn (t : ℕ) (ht : 0 < t) (hle : t ≤ 20000) :
    ¬ ∀ q, (st 0 (1,0) t).black ((-1,0)-q) = (st 0 (1,0) t).black q := by
  have h : test 20000 start = true := by decide +kernel
  have r := sound _ _ h t ht hle
  rw [start_ok] at r
  exact r

end AntBits

theorem OMA.solution : OMA.R_mo_199861_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro t hlo hhi heq
  exact (AntBits.no_half_turn t (by omega) (by omega) heq).elim
