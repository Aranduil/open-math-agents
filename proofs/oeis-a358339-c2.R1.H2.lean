import OMAReductions.R_oeis_a358339_c2_R1

/-!
Proof of `oeis-a358339-c2.R1.H2`:
right composition with each symmetry `i ∈ Fin 8` of the square induces a permutation
of `Fin 8` via the 3-bit encoding `(flipX, flipY, swap)`.

Agent: Antigravity
Model: Gemini
-/

namespace OMA.P_oeis_a358339_c2_R1_H2

open OMA.S_oeis_a358339_c2

private def enc (m : ℤ) (fx fy sw : Bool) (s : ℤ × ℤ) : ℤ × ℤ :=
  let a := if sw then s.2 else s.1
  let b := if sw then s.1 else s.2
  (if fx then m - a else a, if fy then m - b else b)

private lemma d4Apply_enc (n : ℕ) (i : Fin 8) (s : ℤ × ℤ) :
    d4Apply n i s =
      enc ((n : ℤ) - 1) (i.val.testBit 0) (i.val.testBit 1) (i.val.testBit 2) s := by
  rcases i with ⟨v, hv⟩
  interval_cases v <;> simp [d4Apply, enc, Nat.testBit_eq_decide_div_mod_eq]

private lemma enc_comp (m : ℤ) (fx1 fy1 sw1 fx2 fy2 sw2 : Bool) (s : ℤ × ℤ) :
    enc m fx1 fy1 sw1 (enc m fx2 fy2 sw2 s) =
      enc m (fx1.xor (if sw1 then fy2 else fx2))
            (fy1.xor (if sw1 then fx2 else fy2))
            (sw1.xor sw2) s := by
  rcases s with ⟨x, y⟩
  cases fx1 <;> cases fy1 <;> cases sw1 <;> cases fx2 <;> cases fy2 <;> cases sw2 <;>
    apply Prod.ext <;> dsimp [enc] <;> ring

private def mulD4 (j i : Fin 8) : Fin 8 :=
  let fx1 := j.val.testBit 0; let fy1 := j.val.testBit 1; let sw1 := j.val.testBit 2
  let fx2 := i.val.testBit 0; let fy2 := i.val.testBit 1; let sw2 := i.val.testBit 2
  let fx := fx1.xor (if sw1 then fy2 else fx2)
  let fy := fy1.xor (if sw1 then fx2 else fy2)
  let sw := sw1.xor sw2
  let v := (if fx then 1 else 0) + (if fy then 2 else 0) + (if sw then 4 else 0)
  ⟨v % 8, Nat.mod_lt _ (by decide)⟩

private def invD4 (i : Fin 8) : Fin 8 :=
  if i.val = 5 then ⟨6, by decide⟩ else if i.val = 6 then ⟨5, by decide⟩ else i

private lemma mulD4_bits (j i : Fin 8) :
    (mulD4 j i).val.testBit 0 = (j.val.testBit 0).xor (if j.val.testBit 2 then i.val.testBit 1 else i.val.testBit 0) ∧
    (mulD4 j i).val.testBit 1 = (j.val.testBit 1).xor (if j.val.testBit 2 then i.val.testBit 0 else i.val.testBit 1) ∧
    (mulD4 j i).val.testBit 2 = (j.val.testBit 2).xor (i.val.testBit 2) := by
  rcases j with ⟨a, ha⟩; rcases i with ⟨b, hb⟩
  decide +revert

private lemma mulD4_cancel_right (j i : Fin 8) : mulD4 (mulD4 j i) (invD4 i) = j := by
  rcases j with ⟨a, ha⟩; rcases i with ⟨b, hb⟩
  decide +revert

private lemma mulD4_cancel_inv (j i : Fin 8) : mulD4 (mulD4 j (invD4 i)) i = j := by
  rcases j with ⟨a, ha⟩; rcases i with ⟨b, hb⟩
  decide +revert

private lemma d4Apply_comp (n : ℕ) (j i : Fin 8) (s : ℤ × ℤ) :
    d4Apply n j (d4Apply n i s) = d4Apply n (mulD4 j i) s := by
  rw [d4Apply_enc, d4Apply_enc, enc_comp, d4Apply_enc]
  obtain ⟨h0, h1, h2⟩ := mulD4_bits j i
  rw [h0, h1, h2]

theorem main_proof : OMA.R_oeis_a358339_c2_R1.H2 := by
  intro i
  refine ⟨⟨fun j => mulD4 j i, fun j => mulD4 j (invD4 i),
    fun j => mulD4_cancel_right j i, fun j => mulD4_cancel_inv j i⟩, ?_⟩
  intro j n p
  cases p
  simp only [mapPos, Equiv.coe_fn_mk, d4Apply_comp]

end OMA.P_oeis_a358339_c2_R1_H2

theorem OMA.solution : OMA.R_oeis_a358339_c2_R1.H2 :=
  OMA.P_oeis_a358339_c2_R1_H2.main_proof
