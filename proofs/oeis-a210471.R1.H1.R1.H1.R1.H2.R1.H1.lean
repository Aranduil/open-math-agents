import OMAReductions.R_oeis_a210471_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Range

/-!
For m = 552, 554, ..., 1100, the initial value m + 1 always reaches a periodic point.
The preceding interval also uses cycles:
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a210471.R1.H1.R1.H1.R1.H1.lean

A positive return gives a finite prefix containing every future value, so no
table of maxima and no parity restriction on the final value are needed.
-/

private theorem returnBound (f : ℕ → ℕ) (x a p : ℕ) (hp : 0 < p)
    (h : f^[p] (f^[a] x) = f^[a] x) : ∃ B : ℕ, ∀ k : ℕ, f^[k] x ≤ B := by
  have per : Function.IsPeriodicPt f p (f^[a] x) := h
  let F := fun i : ℕ => f^[i] x
  refine ⟨(Finset.range (a + p)).sup F, fun k => ?_⟩
  by_cases hk : k < a
  · exact Finset.le_sup (f := F) (Finset.mem_range.mpr (show k < a + p by omega))
  · have modlt := Nat.mod_lt (k - a) hp
    have e : f^[k] x = f^[(k - a) % p + a] x := by
      calc
        _ = f^[k - a] (f^[a] x) := by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : a ≤ k)]
        _ = _ := by rw [Function.iterate_add_apply, per.iterate_mod_apply]
    rw [e]
    exact Finset.le_sup (f := F) (Finset.mem_range.mpr (by omega))

private def step (m u : ℕ) := if u % 2 = 0 then u / 2 else 3 * u + (4 * m + 1)

-- At offset 22*i, store the preperiod followed by the period minus one,
-- with 11 bits each and the latter in the low bits. All entries are checked.
private def code (i : ℕ) : ℕ := (0x1b0890002541631700056d00977002b481904e00ea1cb497002808c00ad3576324249371bc255441380688d0399da1d86cc409090585301b02f1ce20c039b3198388040250a0314208c80740ec7101f327d842006b0004988517b10653c25a7a9dc18c338655784bc5c0ef01a0e4002934ac7c84e9a30980d1559dd1a6128049e50ba20cc00bf2122656c8e418a39c0006716097c0e83b2ac57c363250540ac31036566310033b20147dc0f877002504178440022e80024b0e440c4417319e280128193a69b8ca02f000080cf30f07a1640006d0649dc1c08d05a92470456020345d70ef002e0c0003f024d206c88e23e1fc5c8da12c4e8008470247c4ef9c305c3c4001f37024d41a02f0c442c72b900fa44c1a8e61826380008b000381193551b41b8041ad0764cc0884d05c60c43a3f2086140712b1e429c023090226082b11908020cae18f1ad0d83f0b315083ccc9970382dc0007d0301a4300bb0020bc008511dc9441f1040a68005191b000655ef8d505e06cbc1411dc9cc838e928c1c03b2bf0726b8670c71a841c0080f3d83443ea830001bc00102090e44211770341a00002f0420acb388300228cb394b00008c5d8710020bcb508a03266c0a8270520d41586b0000fc0d83817653c9f8fb0340b8003380060bc0089f0640988e15d258534ac8b701442c0004113c7e81d82605a0c0008b31283e4000450004643b0ee0302cc3a1410062783794f53e63c000272704703386b1826906e05c39853c4f13a106d94730d507438c0001f0700842e8b30323d0128d60620cc060531bc41cad8610a638c0ea1b0504fc7f8d03765b4090151760dcef95a05e52c0f15b2ec82c1c0773d40bc003fa0160b8099291120ac8d041000410222830d6188170e70ce7a41081d150120141130e634c048760c8af40d82417a224051db080044bf9fd186ca88682501c23c001cf0c003c0da0f2d26301685b17e4143902506a2746985902e35c6d829136044630852ba0e8398b30023980714316e2cc558c705806c6902c0883ac168120581ac0090716815472923 >>> (22 * i)) % 4194304

private def entry (i : ℕ) := code i / 2048
private def period (i : ℕ) := code i % 2048 + 1
private def startAt (i : ℕ) := 552 + 2 * i

set_option maxRecDepth 50000 in
private theorem returns : ∀ j : Fin 275, let i := j.val
    let m := startAt i
    let y := (step m)^[entry i] (m + 1)
    (step m)^[period i] y = y := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a210471_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro m lo hi even _
  let j : Fin 275 := ⟨(m - 552) / 2, by omega⟩
  have eq : m = startAt j.val := by simp only [startAt, j]; omega
  have h : (step m)^[period j.val] ((step m)^[entry j.val] (m + 1)) =
      (step m)^[entry j.val] (m + 1) := by
    simpa only [← eq] using returns j
  obtain ⟨B, hb⟩ := returnBound (step m) (m + 1) (entry j.val) (period j.val)
    (Nat.succ_pos _) h
  exact ⟨B, fun k _ => hb k⟩
