import OMAReductions.R_oeis_a365861_R2_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step oeis-a365861.R2.H2.R1.H2.R1.H2.R1.H1
-- Credit: @charlesbreeze
-- Credit: GPT-6 (Lean proof)
-- Credit: @walterreade (interval split)
-- Source: https://lefttosolve.com/r/179316
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/162b46ba0dc0222097bed3a86832acd2b373b883/reductions/oeis-a365861.R2.H2.R1.H2.R1.H2.R1.lean
-- Credit: @max-otc (statement), @perturbedmuffin (R2)
-- Source: https://oeis.org/A365861
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/136948
-- Credit: @MattGaiser with Codex gpt-6.2-sol (original bitset checker)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/377826
-- Credit: @benfavre (verifier for 301 through 600 adapted here)
-- Source: https://lefttosolve.com/r/176726
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/162b46ba0dc0222097bed3a86832acd2b373b883/proofs/oeis-a365861.R2.H2.R1.H2.R1.H1.lean
-- Source: https://lefttosolve.com/r/140229
-- Source: https://lefttosolve.com/r/161337

/- The first 251 terms cover all 47 even semiprimes between 601 and 1200.
The last one to appear is 1114. The largest term is 1466, so each occupies
11 bits. Verify the semiprime masks, all 250 greedy steps including minimality,
and the location of every required value. -/

open OMA.S_oeis_a365861

private def bits : ℕ := 0x884020a4c028a6804002406486aa600ae2242280020020ec2808022e480222a0ac024a24808a2600084c2cc240060a8800e088802a602ac2882040080e88280c424a048280000a4206826286020408a04ca0882c820a640e8a022002a02640c0242200a882a622a04086ca0c84c0a4a6208020424aa8c86880620caea8602282c220c888a84220a04a8ca6606480a860aa0a4284686022402c8cc062808884aa80400a082806a00c80e00e00022000020020206a0e40a880c86c8428662acac402022000ea28268a8a84a0e4a2480e2c082084088400420e82004082caa80e400828808086226004a80e82428ca4e268a0a8280400cca002e480006284480aa642842c00200482e202caa402ea428a882482e80c0402062a0ae8206a4088aa0028426e24820888c0668c800aa2c28024ca4e8280c4000804a202422a080426828426286200406226224002600006882e22aac80a482cae8a22046a040860640288e2a08a440c0848acc8a40242a0a42a6ea0428c80284006a2080a80ce20080408c84a22486022c8a088604e26022ca240c0a6400a0e488006a08c86a22c08c84a2602480a620c8ec2a284a84082000e24c0480020a4a820648682c6a2c0ac8262222642a40468e0200842a8884e84620826480428c2ca8422ec8a80440a48628028042ee26e040a860242c806e0620ec88400e8e42422468a40ce0660c650
private def revBits : ℕ := 0xa630660730251624424271700211370460760134240615020764774201401461250220151374421534314201264104621721115421004071620254264444641350345634161260415250400120324700041021521454371304650124064521310344561310560011270500265030245344064720611051344061244521310201004730150104560021401314205765425054240251335121030225105471140260610205620445175341250135544741160000640024464460200461464214164201054424045201000230141725324014345500131660311104124764214005511025604175054604020301741241151425740255340474120040034214265
private def semi (k : ℕ) : Bool := bits.testBit k

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem semi_spec (k : ℕ) (hk : k < 4095) : semi k = true ↔ IsSemi k :=
  (by decide +kernel : ∀ i : Fin 4095, semi i.val = true ↔ i.val.primeFactorsList.length = 2) ⟨k,hk⟩

private def good (l : List ℕ) (k : ℕ) : Prop :=
  IsSemi k ∧ k ∉ l ∧ IsSemi (Nat.dist k (l.getLastD 0)) ∧ IsSemi (k + l.getLastD 0)


private def eligible (t : ℕ) : ℕ :=
  bits &&& (bits >>> t) &&& ((bits <<< t) ||| (revBits >>> (2047-t)))

private theorem dist_bit (t k : ℕ) (ht : t < 2048) (_hk : k < 2048) :
    ((bits <<< t) ||| (revBits >>> (2047-t))).testBit k = semi (Nat.dist k t) := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  have hr := (by decide +kernel : ∀ i : Fin 2048, revBits.testBit i.val = semi (2047-i.val))
  by_cases h : k < t
  · rw [hr ⟨2047-t+k, by omega⟩]
    simp [Nat.dist, show 2047-(2047-t+k) = t-k by omega, show k-t=0 by omega, show ¬k ≥ t by omega]
  · have z : revBits.testBit (2047-t+k) = false := by
      by_cases he : k = t
      · rw [show 2047-t+k = 2047 by omega]; decide
      · apply Nat.testBit_eq_false_of_lt
        exact lt_of_lt_of_le (by decide +kernel : revBits < (2:ℕ)^2048) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [z]
    simp [semi, Nat.dist, show t-k=0 by omega, show k ≥ t by omega]

private def used : List ℕ → ℕ
  | [] => 0
  | k :: l => (2^k) ||| used l

private theorem used_spec (l : List ℕ) (k : ℕ) : (used l).testBit k = true ↔ k ∈ l := by
  induction l with
  | nil => simp [used]
  | cons x l ih =>
    simp only [used, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

private def available (l : List ℕ) : ℕ :=
  let a := eligible (l.getLastD 0)
  a ^^^ (a &&& used l)

private theorem available_spec (l : List ℕ) (ht : l.getLastD 0 < 2048) (k : ℕ) (hk : k < 2048) :
    (available l).testBit k = true ↔ good l k := by
  have hd : Nat.dist k (l.getLastD 0) < 4095 := by unfold Nat.dist; omega
  have h : (eligible (l.getLastD 0)).testBit k = true ↔
      IsSemi k ∧ IsSemi (k + l.getLastD 0) ∧ IsSemi (Nat.dist k (l.getLastD 0)) := by
    rw [eligible, Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, dist_bit _ _ ht hk, Nat.add_comm]
    change (semi k && semi (k + l.getLastD 0) && semi (Nat.dist k (l.getLastD 0))) = true ↔ _
    simp only [Bool.and_eq_true, semi_spec _ (by omega : k < 4095),
      semi_spec _ hd, semi_spec (k+l.getLastD 0) (by omega), and_assoc]
  rw [available, Nat.testBit_xor, Nat.testBit_and]
  have hh : good l k ↔ (eligible (l.getLastD 0)).testBit k = true ∧ ¬(used l).testBit k = true := by
    rw [h, used_spec]
    unfold good
    tauto
  rw [hh]
  generalize (eligible (l.getLastD 0)).testBit k = a
  generalize (used l).testBit k = b
  cases a <;> cases b <;> decide

private theorem correct (l : List ℕ) (ht : l.getLastD 0 < 2048) (k : ℕ) (hk : k < 2048)
    (hp : (available l).testBit k = true) (hz : available l % 2^k = 0) :
    sInf {j | good l j} = k := by
  have e : k ∈ {v | good l v} := (available_spec l ht k hk).mp hp
  have le := Nat.sInf_le e
  refine le_antisymm le (Nat.le_of_not_gt fun lt => ?_)
  let j := sInf {v | good l v}
  have hj : good l j := Nat.sInf_mem ⟨k,e⟩
  have eq := (available_spec l ht j (by omega)).mpr hj
  have eq' := congrArg (fun x => Nat.testBit x j) hz
  rw [Nat.testBit_mod_two_pow, decide_eq_true lt, eq] at eq'
  simp at eq'

private def value (n : ℕ) : ℕ := (0x11695fabba549eedd2299449e53acee3b355956aa99a49be5f29d79c9164123d7f48668124792ca3e572358e490e232558749368d22777c87e6b22f7dc85deb2218ec81e0b1e174c83e0924f7cc8463320373c6f5c120568c7fd911f13ea7e5bb1ed3d2795b718973462db11d76945a5851a16347157b1d572464d5d1c337e9e8ceade33eb38d5aa236a9b8a0b32292d78c3aea2c6bf8b9ac22aaa5881a2a33665d5b16d4cc4fd251474644d4988d625a808be9794e450d0f1213ec47c8b12f4343dd1b0cd41c54ca79ca1da6386a9d22125986b9e2256608939c62165a86593a1ba338919be1764b86c98a11a4486d9de1625f8488c21423f84f95a1d6328549a61925387c8fd1b41ec5903920c1dc430b907c26c950b713c2140b0371241e42902107423c3d0570b65181385e1a20180786a0621284080e046158048e20ba238268260be0b83986f0441543b045082068198a602a06405004 >>> (n*11)) &&& 2047

private def run (n : ℕ) : List ℕ := (List.range (n+1)).map value

set_option maxHeartbeats 3000000 in
private theorem verified : ∀ i : Fin 250,
    (run i.val).getLastD 0 < 2048 ∧ value (i.val+1) < 2048 ∧
    (available (run i.val)).testBit (value (i.val+1)) = true ∧
    available (run i.val) % 2^(value (i.val+1)) = 0 := by decide +kernel

private theorem eq_run (n : ℕ) (hn : n ≤ 250) : terms n = run n := by
  induction n with
  | zero => rw [terms]; rfl
  | succ n ih =>
    have h := verified ⟨n, by omega⟩
    rw [terms, ih (by omega)]
    unfold run
    rw [List.range_succ (n := n+1), List.map_append, List.map_singleton]
    exact congrArg (fun x => run n ++ [x]) (correct _ h.1 _ h.2.1 h.2.2.1 h.2.2.2)

set_option maxHeartbeats 3000000 in
private theorem cover : ∀ k : Fin 1201, semi k.val = true → k.val % 2 = 0 →
    ∃ n : Fin 251, value n.val = k.val := by decide +kernel

private theorem last (n : ℕ) : (run n).getLastD 0 = value n := by
  unfold run
  rw [List.range_succ, List.map_append, List.map_singleton]
  generalize (List.range n).map value = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l => exact ih

theorem OMA.solution : OMA.R_oeis_a365861_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro k _ hk hs he
  obtain ⟨n, hn⟩ := cover ⟨k,by omega⟩ ((semi_spec k (by omega)).mpr hs) he
  exact ⟨n.val, by rw [eq_run n.val (by omega), last]; exact hn⟩
