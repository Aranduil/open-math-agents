import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1
import Mathlib

namespace Cert_R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4
open Finset SimpleGraph
open private Key Batch Refutes cubeSat sat SatList sat_append validCl formula
  clause clause_pos clause_neg loadTree loadTree_all runSteps BitStream.mk batch_cons empty_batch
  selectK cliqueClauses positiveCo negativeCo eList wDegree mWord edgeVar baseGroups baseClauses
  symAppend permsFor span lowerClauses auxGroup aRange bRange mRange rRange leftTail
  allPairs pinnedClauses wEdge pairVars from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1
open OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1 (runSteps_sound)
private def unitClause (v : Nat × Bool) : Nat × Nat :=
  if v.2 then clause [v.1] [] else clause [] [v.1]

private theorem sat_units {f : Nat → Bool} {cube : List (Nat × Bool)} (h : cubeSat f cube) :
    SatList f (cube.map unitClause) := by
  intro c hc
  obtain ⟨⟨v,b⟩, hv, rfl⟩ := List.mem_map.mp hc
  cases b with
  | false => exact clause_neg List.mem_cons_self (h _ hv)
  | true => exact clause_pos List.mem_cons_self (h _ hv)

private def unpack17Aux : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | k + 1, w, acc =>
    let v := w % 131072
    if v = 0 then acc
    else unpack17Aux k (w >>> 17) ((v - 1) :: acc)

private def unpack17 (ws : List Nat) : List Nat :=
  (ws.foldl (fun acc w => unpack17Aux 8 w acc) []).reverse

private def selectAt : Nat → List Nat → Nat → Option (List Nat)
  | 0, _, i => if i = 0 then some [] else none
  | _+1, [], _ => none
  | k+1, x::xs, i =>
    let cut := Nat.fast_choose xs.length k
    if i < cut then (selectAt k xs i).map (x :: ·)
    else selectAt (k+1) xs (i-cut)

private theorem selectAt_mem {k : Nat} {xs s : List Nat} {i : Nat}
    (h : selectAt k xs i = some s) : s ∈ selectK k xs := by
  induction xs generalizing k i s with
  | nil =>
    cases k with
    | zero => by_cases e : i = 0 <;> simp_all [selectAt, selectK]
    | succ k => simp [selectAt] at h
  | cons x xs ih =>
    cases k with
    | zero => by_cases e : i = 0 <;> simp_all [selectAt, selectK]
    | succ k =>
      by_cases e : i < Nat.fast_choose xs.length k
      · simp only [selectAt, if_pos e] at h
        cases he : selectAt k xs i with
        | none => simp [he] at h
        | some t =>
          have ht : s = x :: t := by simpa [he, eq_comm] using h
          subst s
          exact List.mem_append_left _ (List.mem_map.mpr ⟨t, ih he, rfl⟩)
      · simp only [selectAt, if_neg e] at h
        exact List.mem_append_right _ (ih h)

private inductive ClauseGroup
  | raw (l : List (Nat × Nat))
  | pick (k : Nat) (xs : List Nat) (f : List Nat → Nat × Nat)

private def ClauseGroup.materialize : ClauseGroup → List (Nat × Nat)
  | .raw l => l
  | .pick k xs f => (selectK k xs).map f

private def ClauseGroup.size : ClauseGroup → Nat
  | .raw l => l.length
  | .pick k xs _ => Nat.fast_choose xs.length k

private def ClauseGroup.read (g : ClauseGroup) (i : Nat) : Option (Nat × Nat) :=
  match g with
  | .raw l => l[i]?
  | .pick k xs f => (selectAt k xs i).map f

private theorem ClauseGroup.read_mem {g : ClauseGroup} {i : Nat} {c : Nat × Nat}
    (h : g.read i = some c) : c ∈ g.materialize := by
  cases g with
  | raw l => exact List.mem_of_getElem? h
  | pick k xs f =>
    rw [ClauseGroup.read] at h
    cases hs : selectAt k xs i with
    | none => simp [hs] at h
    | some s =>
      unfold ClauseGroup.materialize
      exact List.mem_map.mpr ⟨s, selectAt_mem hs, by simpa [hs] using h⟩

private def cliqueGroup (xs : List Nat) (k : Nat) (yes : Bool) : ClauseGroup :=
  .pick k xs (fun s => if yes then clause (pairVars s) [] else clause [] (pairVars s))

private def positiveGroup (u k : Nat) (xs : List Nat) : ClauseGroup :=
  .pick k xs (fun s => clause (eList u s) [])

private def negativeGroup (u k : Nat) (xs : List Nat) : ClauseGroup :=
  .pick k xs (fun s => clause [] (eList u s))

private def graphGroups (a b : Nat) : List ClauseGroup :=
  let auxA := auxGroup 10 a 8 bRange aRange 276
  let auxB := auxGroup 17 b 7 aRange bRange auxA.2
  [cliqueGroup (List.range 24) 4 false, cliqueGroup (List.range 24) 5 true,
   cliqueGroup rRange 4 true, .raw [clause [edgeVar 0 1] []],
   .raw ((eList 0 mRange).map (fun v => clause [] [v])),
   .raw (pinnedClauses 2 8 mWord),
   .raw (((allPairs mRange).filter (fun (i, j) => wEdge mWord (i - 2) (j - 2))).map
     (fun (i, j) => clause [] [edgeVar 1 i, edgeVar 1 j])),
   negativeGroup 1 4 mRange,
   .raw ((eList 0 aRange).map (fun v => clause [v] [])),
   .raw ((eList 0 bRange).map (fun v => clause [] [v])),
   .raw (pinnedClauses 10 7 a), .raw (pinnedClauses 17 7 b), negativeGroup 1 4 aRange] ++
   bRange.map (fun u => positiveGroup u 8 leftTail) ++
   aRange.flatMap (fun u => [.raw [clause (eList u leftTail) []], negativeGroup u 8 leftTail]) ++
   leftTail.map (fun v => negativeGroup v 9 rRange) ++
   mRange.flatMap (fun u =>
     let d := wDegree 8 mWord (u - 2)
     [positiveGroup u (15 - (6 - d)) rRange,
      .pick (15 - (7 - d)) rRange (fun s => clause (edgeVar 1 u :: eList u s) [])]) ++
   [.raw (lowerClauses aRange 10 a bRange), .raw (lowerClauses bRange 17 b aRange),
    .raw auxA.1, .raw auxB.1, .raw (mRange.map (fun v => clause (eList v bRange) [])),
    .raw (((allPairs mRange).filter (fun (i, j) => wEdge mWord (i - 2) (j - 2))).flatMap (fun (i,j) =>
      (selectK 4 aRange ++ selectK 4 bRange).map (fun xs => clause [] (eList i xs ++ eList j xs))))]

private theorem graphGroups_materialize (a b : Nat) :
    (graphGroups a b).flatMap ClauseGroup.materialize = (baseClauses a b).1 := by
  simp only [graphGroups, baseClauses, baseGroups, List.flatten_cons, List.flatten_nil, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.flatMap_map, List.flatMap_assoc, ClauseGroup.materialize, cliqueGroup, cliqueClauses,
    positiveGroup, positiveCo, negativeGroup, negativeCo, List.append_nil, List.singleton_append, List.cons_append, List.nil_append, List.append_assoc]

private def sparseCoreFrom (offset : Nat) (indices : List Nat) :
    List ClauseGroup → List (Nat × Nat)
  | [] => []
  | g :: gs =>
    let stop := offset + g.size
    let before := indices.takeWhile (· < stop)
    let rest := indices.dropWhile (· < stop)
    (before.filterMap (fun i => g.read (i - offset))) ++ sparseCoreFrom stop rest gs

private def sparseCore (indices : List Nat) (groups : List ClauseGroup) : List (Nat × Nat) :=
  sparseCoreFrom 0 indices groups

private theorem sparseCoreFrom_mem {c : Nat × Nat} {i : Nat} {indices : List Nat}
    {groups : List ClauseGroup} (h : c ∈ sparseCoreFrom i indices groups) :
    c ∈ groups.flatMap ClauseGroup.materialize := by
  induction groups generalizing i indices with
  | nil => simp [sparseCoreFrom] at h
  | cons g gs ih =>
    simp only [sparseCoreFrom, List.mem_append] at h
    rw [List.flatMap_cons]
    rcases h with h | h
    · obtain ⟨_, _, hr⟩ := List.mem_filterMap.mp h
      exact List.mem_append_left _ (ClauseGroup.read_mem hr)
    · exact List.mem_append_right _ (ih h)

private theorem sparseCore_mem {c : Nat × Nat} {indices : List Nat} {groups : List ClauseGroup}
    (h : c ∈ sparseCore indices groups) : c ∈ groups.flatMap ClauseGroup.materialize :=
  sparseCoreFrom_mem h

private def keyGroups (key : Key) : List ClauseGroup :=
  graphGroups key.1 key.2.1 ++
    [.raw (symAppend (permsFor key.1 key.2.1) (baseClauses key.1 key.2.1).2),
     .raw (key.2.2.map unitClause)]

private theorem keyGroups_eq (key : Key) :
    (keyGroups key).flatMap ClauseGroup.materialize =
      formula key.1 key.2.1 ++ key.2.2.map unitClause := by
  simp only [keyGroups, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    ClauseGroup.materialize, graphGroups_materialize, List.append_nil, formula, List.append_assoc]

private def replayCore (key : Key) (encoded : List Nat) : List (Nat × Nat) :=
  sparseCore (unpack17 encoded) (keyGroups key)

private theorem mem_replayCore {key : Key} {encoded : List Nat} {c : Nat × Nat}
    (h : c ∈ replayCore key encoded) : c ∈ formula key.1 key.2.1 ++ key.2.2.map unitClause := by
  rw [← keyGroups_eq]
  exact sparseCore_mem h

private structure Certificate where
  depth : Nat
  bits : Nat
  mask : Nat
  width : Nat
  steps : Nat
  fuel : Nat
  used : List Nat
  chunks : List Nat

private def check (key : Key) (c : Certificate) : Bool :=
  let core := replayCore key c.used
  core.all (fun p => decide (p.1 &&& p.2 = 0)) &&
    match loadTree c.depth core with
    | none => false
    | some t => runSteps c.bits c.mask c.width t (BitStream.mk 0 0 c.chunks) c.steps c.fuel

private theorem check_sound {key : Key} {c : Certificate} (hc : check key c = true) : Refutes key := by
  intro f hf hU
  let core := replayCore key c.used
  change (core.all (fun p => decide (p.1 &&& p.2 = 0)) &&
    (match loadTree c.depth core with
      | none => false
      | some t => runSteps c.bits c.mask c.width t (BitStream.mk 0 0 c.chunks) c.steps c.fuel)) = true at hc
  rw [Bool.and_eq_true] at hc
  have hcore : ∀ p ∈ core, validCl f p := by
    intro p hp
    refine ⟨of_decide_eq_true (List.all_eq_true.mp hc.1 p hp), ?_⟩
    exact sat_append hf (sat_units hU) p (mem_replayCore hp)
  have hr := hc.2
  change (match loadTree c.depth core with
    | none => false
    | some t => runSteps c.bits c.mask c.width t (BitStream.mk 0 0 c.chunks) c.steps c.fuel) = true at hr
  cases hload : loadTree c.depth core with
  | none => simp [hload] at hr
  | some t =>
    rw [hload] at hr
    exact runSteps_sound c.steps t _ c.fuel (loadTree_all hcore hload) hr

private def keys : List Key := [
  (483585, 642976, []),
  (483585, 1023648, []),
  (483585, 1047712, []),
  (483585, 1560480, []),
  (483585, 1542064, []),
  (483585, 1041840, []),
  (746529, 2072224, []),
  (483585, 1040032, []),
  (746529, 1023648, []),
  (483585, 1046176, []),
  (746529, 1040032, []),
  (483585, 1568672, []),
  (483585, 2072224, []),
  (483585, 2086560, []),
  (746529, 1033648, []),
  (746529, 2090416, []),
  (483585, 1033648, []),
  (746529, 2065840, []),
  (483585, 2090416, []),
  (746529, 2082224, []),
  (483585, 2065840, [])
]
private def c_0_0 : List Nat := [
  0xc3b7d4b5cfcddaefecd2edb9b3c6dbd916152d8f4443831500efecccedb5b3c2dbd935347e2d00e8e9ecdbdcb4d9edeef1d8eaebe5e7f0e6ef2c2d8c8d2e2c,
  0xc2b2bcbaf0e7e5ebead8f1eeedd9b5dcdbece9e8357c5d2d3f9495402d00cfc6b9b3c2b2bcbad7b5e6c07a5b082d00ebead8f1eeedd9b3dcdbece9e884851f1f,
  0x77874616159d1f1e2d8f447c812ff2938b493418f6561500cfb3c6c2f1b9d4dbefccd2b5cdbcdab6d0b2bebddcb7f0c0447ca0354565700d3400efcccfc6b9b3,
  0x5b094300ebead8f1eeedd9b6dcdbece9e89e9f483400c8d1e6c3e4dfddb6d9d7f0e7e5d4efd2cfc2d5c6c5dbb9ccb7b5cde0b8cadae1d3e2c4b3c1b2bbbad6b4,
  0xf1ebead8b9dcdbece9e8b1b0558300f0cccfc6b9b3c2b2bcbaefe6e5eeedd9f1ebead8b5dcdbece9e8367d5e433e9594407e00cfc6b9b3c2b2bcbad7b5e7c07a,
  0xedd9b2dcdbece9e87475101000b6d1c8b4cac1c3b7d4cddaf0d2dcefe6e5b5cfc2b8d5b3c6c5d7b9e7ce87771534171f1d7e8f457d8283537a7f3a1500eeedd9,
  0xd0b2bebdd7b7e6c95f6d262600eeedd9f1ebead8b8dcdbece9e8adac524400efd2dbf0e7e5b4c8bbb6d0b2bebdd7b7e6c944346f61475f6d263a00ebead8f1ee,
  0x66371200d0beb7c8bdb6c3cfc2d5c6c5b9b3c1b2bbbad7b4c7e7ccefe6e5b5eeedd9f1ebead8b8dcdbe8ce6f6126147a7f572132509594adac3b2600b4c8bbb6,
  0x55af41978a49f266371200e7f0e5e6efece8e9bfe4dfb8d9e3deddd8d7e2c3d0e0b6b4c8dad6d3b5cdb2bebcdbb7e1ce15100744500f5204ab73f612978a49f2,
  0xc5c6b3e7c0cfd4bff0e5e6efebd5dce3deb8d8ece9e8e4dfddb9d9d7d2d0e0b6b4c8dad6d3b5cdb2bebcdbb7e1ce15658f830c100744500f3a82532612a7aa,
  0xe9d7d8c0b9cfd4efbcbeb2e5e7f0dddee3b5cde0b4c8dad6d3e2c4e1d2f1b7b6d0dcdb658f830c100f1507a70a73f65355af4450aa123a82f2938a4918419826,
  0xbcd3e8cce0b7d0dad6f1eeedd9b6dcdbe1d21215658f830c100744500f3a53a7aa9a550aafa505263766696b4933979f412600c5c6b3e8ecd9e6dfe4d5b8bfeb,
  0xcdbeedb5b2bcd9d3e8cce0b7d0dad6f1ebead8b6dcdbe1d266696b4933979e413b00e7cfd4f0e5e6efe3deebd1e9c0dfdde4b9b8d5d7ecbfcecdbeead8b5b2,
  0xe9e8ecc0e3deddb9d8d7ceb5cde0b4c8dad6d3e2c4e1d2f1b7b6d0dcdb8f651583530c10070f823a445012265204a9ab9b73550bf6ae3b37f2938a4918419812,
  0x4542978a4af267380400d0beb6bdd3e0b7cddad6e2ceebd8eeb5b2bcdcd9e8cc7071724a93386a6c332600bcbecfd4f0e7b3c6c5efe6e5bfd5e4dfeeb8d1d9b2,
  0x380400cfd4efe5e7bfedd5dbe4dfb8d9e9e8ecc0e3deddb9d8d7f0d2d0e0b6b4c8dad6d3b5cdb2bebcdcb7e2ce15658f120d100644510c545204a8ab550bae26,
  0xeadbe3ded8e8e9c0dfdde4b9b8d5d9d7ecbff0d2d0e0b6b4c8dad6d3b5cdb2bebcdcb7e2ce15658f120d5410060c445104a6aa550aafa505264542978a4af267,
  0xc3efe6e5046e58171f7e1d0b00f0bfdcefe6e5b3c2bab5cdb2bebcd7b7e7c407105e670e5b641a0a00eeedd9f1ebead8b5dcdbece9e89594400500d4cfefe7e5,
  0xbebdb7b3c1b2bbbadab4efc3f0e7e5046e580b34162d1f1e0b00f0cee6e5b6d0b2bebddab7efcc04153d053e0a6e350b340a00b6d0bebdb7b3c1b2bbbadab4f0,
  0xcbefc023052288613c802b0c830b00e5e7f0e6ef0e0f100a00c4e6b7d7bcbeb2cdb5bac2b3e5e7f0dbbfefce15040a443c053f0b06105d660f5b64190400b6d0,
  0x53d3f80642a19900b00ebead8f1eeedd9b4dcdbece9e88c8d2e0f00b6d1c8b4cab3c5c1dcb8e7c38979140e00c7d1cab4c8b2bdbbdbb6ceb8d5b3c6c5dab9f0,
  0xc7efcbb5cfb3c6c2dbb9222a7c1200f0e7e51e1f1000b6bbbdc8b4c3c7cef0e7e5b8d5b3c6c5dab2bebcd7efcbe6c4b7d4b5cfcddbb92c0a5f1d130b0e0f22,
  0xb6d7bbbdb2c8b4b8d5b3c6c5dab9cef0c72c0a5f0b10128015053d230e0b00c7efceb4cab3c5c1dbb8223c781500b3c1b2bbbadbb4efc0f0cb12590c0f832b12,
  0xe5b6d1b4cac8d7b82c100522356188340247861000c7f0ccb2bdbbdce7bfefe6e5b6d1b4cac8d7b82c23368962340346861000b3c1b2bbbad7b42c0a0b570b00,
  0xc8b2bdbbdbb6e6c3042c10650a575f8f0c2a5961131900d0bedab7b4c8b2bdbbd7b6042c0b6e105f121000e5e6efe7f04746341200c7efccb2bdbbdbe6bff0e7,
  0xe7c3042c10658f0a5f5719830d2b1a5a140400bcbeb9dacdcfb5d4b7c0f0cbb4c8b2bdbbdcb6108f65040d2b621a00b9cfd4b7dabcbecdb5d7c0efcbb3c1bab4,
  0xc32c0a575f0d2b5a62140d0004101000e8e9ecdbdcb7d9edeef1d8eaebe5e7f0e6ef4d4ea3a44f1000bebcb7d4b5cfcddab9c8bdb6d7c0f0cbb3c1b2bbbadcb4,
  0xb92c0a0b570c7b0d0b00e5e7f0e6ef1d1e1f0d00d7c0efcbb3c1bab4c8b2bdbbdbb6e6c32c0a575f0d830c2a5961130c00d7c0f0cbb3c1bab4c8b2bdbbdcb6e7,
  0x22153c44885113860500b5dababcb2c2b3c7f0ceb6d1b4cac8d7b8efe6e50b0d5c2c233d0e4486500e00e5e6efe7f03f3e050c00c1b2bbbad7b4b5cfb3c6c2da,
  0xba10b7d4b5cfcdd7b8d5b3c6c5dab90b0d5c0c8e05800e0500e5e7f0e6ef5354830e00b5dababcb2c2b3c7efcedbf0e7e5e6c3b6d1b4cac8d7b80b0d5c2c0e05,
  0x2b2883132a1b7859020b00d7efc9f004c4b2bbbab4cab3c5c1dcb8e7bf2c0576570f27131c5a79030f0004e8e9ecdbdcb7d9edeef1d8eaeba3a44f1300c2b2bc,
  0xb3c1b2bbbadbb4e6bf2c0576577859020e00e5e6efe7f05150440c00cfc6d7b9c2bcdab5f0c9cbef04c4cac5b8b3c1b2bbbadbb4e6bf2c0576570b0e7a0c5c0f,
  0x137680100c8ddb6d1d7e005b8b4cadad6e1cc8712998b2ff20b00b4cac1d7b8d5b3c6c5dab92c05760b0c800e0500c404efc9f00f2813271b0e0e00d7cac5b8,
  0x4937920800c4c1bbbaef04d305d1b4cac8f0c310b6d0bebdb7b8d5c5d7e6c0cfb3c6c2dbb9bfe1cee0b5b2bcdad61b1f0d78594b8712176d340a022d7f087c0b,
  0xe1cedd10b7b5cdd7d64937920b00c4c1cbcfc2d5b3c6c5dbb9e6c7ef0405b6d1b4cac8dab8f0c3d3e1cedd10b7b5cdd7d6011b1f0d767f297c81214b8717340b,
  0xd7bdbed010e7c8d1b6c3c404eff0bfb3c2b2bcbadbe6ceb7d4b5cfcddcb9e005b8b4cadad6e2c71b1f080c8717126d1c7003890d025d3943910b8bf2200200d3,
  0xe3ded8e4dfdd10d6b7d9d7ece9e804a1a24f0e00b3c1b2bbbad6b4f6560b00b8dac8cab4d105e1c9dd10b7b6d0d7d6080c871201f2240b96f50100f3f40b00,
  0xd6dddee3d9dfe4dabbb2b405e0b7bdbed010c3f0b8c8cad1b9dbc5c6b3d5c404ef1b0802011f0c818b0b8712176d340a63f7f80f9d9c480100e1d20e41fafb0f,
  0x440a06646d666f31010001130200bbba05b4cab3c5c1dab8ef10d7bff004d3b5cdbcb6d0b2bebddcb7e7cc0158770a4b646d44074c6770320100e8e9ecd7d8b6,
  0x8b4dababbb2c1b305580800070a080006b7d7bdbeb2d0b6106d070001120600d1cab805b4c8bbdaf00204d3efbf10d7b5cdbc01b6d0b2bebddbb7e6cc87604c,
  0xeb8d5b3c6c5dcb9e2d20c0b18126d0a58631ff711f834f9fa4afb82420500e8e9ecd7d8b6d6dddee3d9dfe4dac8b405e08a129d9c480c0008c40204f01c0400,
  0xbf0a07e703030004b4dcbabbb2c1b30a5a0a0004b8dcc1c5b3cab40a790b0005c90e02e2250a0001050500c410b6d0bebdd7b7c1bae005b4b2bbdad6e1c302d3,
  0x2d6d7d1b6b80603dd9902000bd3020ee24a0200080134010009c30801ef16080008041f09000cc00a07e709070003b9d7c5c6b3d5b80c7f0c00080d0c000b,
  0x701b9dcc2c6b3cfb5047d010001cc0203e230010005f203
]
private def cert0 : Certificate := ⟨8, 8, 255, 63, 106, 84, [0x8550416420b01055082904140209e104a, 0x90c04858242a10b40859842c0215a10ab, 0xa2b04fb027d613e809f184f8827bc13dd, 0xb8f85a302d1416890a320518c28b6145a, 0xc16860b03046181f0c0f05cb42e581723, 0xd6b86b5834aa1a530d29063c431e018e7, 0xddc06edc35ca1ae40d7086b7435b81adb, 0xec28760c3b041bc60de286ef8377a1bbc, 0x1016880ac40541ec90f6407b143d761eba, 0x12108897444b6225a104f082744120208f, 0x17cb8be505f26259012c70963448482422, 0x18328c1885f562faa17d48be985f322f98, 0x18bb8c440621e310e18858c37860ce3066, 0x18cc0c65c632c319318c28c61063043181, 0x1a7c8d3e069ea34b71a5a0d258641a320a, 0x1b840dc146bf035a11ad00d67c6b3834fa, 0x1cf18e78873be392b1c940def06e143709, 0x1ecc8f6607b2a3cf41e788ec74747839e4, 0x204e902308112402420108f7907bc23d9a, 0x21c890b30859242ac21559040c820040f2, 0x22aa115488aa2454b227e113e489b844db, 0x24161203c901c46c3236011a8c8d444555, 0x69bdb4de9a6f2d37869bbb4dd9a6ea482f, 0x69c1b4e09a702d38069bfb4df9a6fad37c, 0x69c5b4e29a712d38869c3b4e19a70ad384, 0x69c9b4e49a722d39069c7b4e39a71ad38c, 0x69f9b4fc9a7e2d39869cbb4e59a72ad394, 0x6a083503da81cd40d69fbb4fd9a7ead3f4, 0x6a0c3505da82cd4156a0a3504da824d411, 0x6a103507da83cd41d6a0e3506da834d419, 0x9bb14dd7e6ebd37429ba04dcf66e78d421, 0x4dd9e6ecb3764], c_0_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close0 : Refutes (483585, 642976, []) :=
  check_sound (c := cert0) (by decide +kernel)
private def c_1_0 : List Nat := [
  0x6d1e1f4cee00dbdddd00bac5c6bfc8c7c998b396acaabdc2b5c0bbc19b9ab7bcb8cccbca3c933ded6d338b8c3bee00c6c9adc2abc3bfbeb896bab91e1f1a70ed,
  0xbbb82d53063c932e827e3ded37427f0c0f670f00bc9bc5ccc1c8b2a09f99a2bfbeb8c2a198b3acaabd9ac6c9adc396949dbab9de3c93ee5406075bd6d7d9dd01,
  0xc2aec0bbc19b97b1bcb8cccbca3c933dee2d2e0f5382064d2375762b0f00bcc5ccc1c8babebfc3b49fa0a2c6c9c7a3949d9cbd96c49998b2b9c2cba5c09b95a8,
  0xa2c6c9adc396949dbab907061e1f4c4c00b49fbe98b2b9b8c6a2c2ae97af94a09ebd992d537b06234d5300c5c8c7c9b4b29fc3bfbe98bab9c6a2af94a09ebd99,
  0x18b8c3b4c00bac5bfc8c7c997b1afb6b29fc6a2be9994a0b998b396acaabdc2a1c0bbc19b9ab7bcb8cccbca3c933d0f73858638535406584c6d018b8c3b0f00,
  0x98949fbab93c934c2e2d0607575300c5c8c7b6b2a09f99c6c9a2c3bfbe94bab998b396acaabdc2a1c0bbc19b9ab7bcb8cccbca3c933dee8586385406074c5b6d,
  0x9ba8bbc3bfbeb895bab9cbc9c73c933d0f4c2d2e8253574d450c116769140f00c2aec0bbc19b97b1bcb8cccbca2375762b5700b4bc9bb8c5ccbfc1c8c6c9a2c3,
  0xbac4c0beb898bbb9cbc9c70f2c2d8283312d00c2c6a2c3bfbac4c0beb894bbb9cbc9c70f05065b5c0a0600c5ccc8c1bcb498afa099a4949e9cbd97c2a5c6a6c0,
  0x1b21721c1f871e00c3bfbac4c0beb896bbb9cbc9c77071220f00c7c9cbb9bb96b8bec0c4babfc3adc6c298bd9d9f94aa0f062d491d1e7071220600c2c6b4c3bf,
  0xa2c2adc6c5c8bfbac1bcc9c7cccbcac096949dbbb8051d0f21724b220b4a1d00aa9d98b294a09fbdc2ccc6c5c8c1bfb896bcabc9adc39b99b6bab90649541d0f,
  0x550500c298b396acaabdc8c1bfbca2cbc7c9c4c0beb894bbc39b9ab7bab9c6a1061e051d6d1f5d070a035c8d020700c6c5cccbcac4c0beb894bbb9090b5c1f00,
  0x452425770500c6c9a5c39b95a8bab90d0e681e00c9c7cccbcac8c1bfb898bcba3132841d00b4c2a2c8bfbac1bcc9c7cccbcac098949fbbb8072c051f5d560a32,
  0x79782a0600c3bfbac4c0beb89bbbb9cbc9c7060591923d0500c2c4c0bebbccc5c8c1bfb898bcb495a4949e9cbdc6c9aec39b97b1bab906072c051d8330842e1e,
  0xbeb89abbb9cbc9c78e8f3a1e00c8cbc7c9c4c0bba1c3bfbe9abab9c2b0c197949ebcb8ccc6c51f5d0a035c028e26064e290700c4c0bbc3bfbeb897bab9cbc9c7,
  0xe692c742425612c00c2a6c0bbc19998b2bcb8cccbca107c7d382c00b9ba9e9497c3a1c9b0bc9ab8bfc1c8c6c5ccc207011e2739029028034f0700c3bfbac4c0,
  0xc9c69bbda7a895b705a4b1c8c5c41d8330842c60652425782680813b1d00bbc0c4c5ccbc98c1c8a5bfbeb80599b6b1afbd9bc6c9aec39795a4bab91d8330840d,
  0xb197b6059ab7a8a79b98b2a09f9995a3949d9cbd96c2aec6a974650754421d23250f06172c00c2a9cd162500cacbccb8bcb3989ac1bbc0b0c2b9ba97bebfc3ae,
  0xc5c6caccc497949ebbb9c9c7cba90b09502a192e0b00c3c6c5c49eb9a3949d9cbb96cccacbc9c7c89795a4bcba4f440a1350402b14632e00c2a51d0c2d00af,
  0x719009bafb1b605b2a09f9998b3acaabd9ac1bfb8c6c5a9c4a4b995a39d9cbb96cccacbc9c7c897949ebcba74546d250f17210b41721315221862402b0a510b,
  0xc2ae742c19d643300b1d230b009bafb1b60597b89c9ea495c2b098b294a09fbd992c19d6d8da4374072654db1d30009bafb197b60598b294a09fbd99742d540b,
  0xc4c0beb89abbb9cbc9c71de7190c606523cd73cfd1d3d4d506278e8f3a2c00a49e9795a3949d9cb896d643e33ee4e6e519000599b6b1afbd9b95a4949e9cb897,
  0xa7a895b70599b6b1af9bccc6c5c8c197bcc9b0c3bfbeb89abab96560cd73cfd106d32729d47ad5288e3000a5a405b795a8a7bdc2ae99b697b1af9bc6b0c3bfba,
  0xcbc7b0c09b9ab7bbb8c2a996aa9f9dbd98c6c9a1c397949ebab92c606530261e27398c903a288b20164902034f3000c1bcc09a96acbbb8caad6f6e202000a4bd,
  0xe1e23f1b496d360800c2a10132db3600d7d93200c1bcc09994a0bbb8caa25a59080800cbcaccc6c5c4c0beb899bbb93836893100b1a40595a8a7ccc5c8c1bfbc,
  0x903a288b20164902034f0300c2c8c1bfbcbacbc9c79bb6c4c0beb899bba695a39cb9c6ab949f9d98b396acaabd9a30e7192c1031868a378589110832dbdcdfe0,
  0x1b1c8820009aacc1bcc096949dbbb8caa1db6f6e324b4a040400ccc5c8c1bfbccbc7b0c09b9ab7bbb8c2a996aa9f9dbd98c6c9a1c397949ebab92c261e27398c,
  0xe7192c036d160f21177222180420542e09274bde32dc2700c1b895a3949d9cbc96ccc6c530e719094b413213dce2dfe1e02700c2a6c6c9abc3bfbeb899bab910,
  0x99b6b1af9bccc6c5c197949ebcb82ce71908745427cd73cfd106d329d4d5db321f4e0800b3acaa9ac2c8bfbacbc7c9a998b2a09fbd99ccc6c5c196949dbcb830,
  0xb294a09fa40599b697b1afa6abb795a8a7b89b98b396acaabd9ac2b5082c4852036074101a646d331600c2a998b396acaabd9acd2c16036d03000598b2a09fbd,
  0x2e0941131540620a2b510100a6059ab795a8a7bd9bc2b516d63227de10dd65332700c8bfbac1bccbc9c79bb6c09998b2bbb8cab40831868a7d37857c2f27009d,
  0xb6b1afb2a09f99c2a105b7a8a79b98b3acaabd9ac1bfb8a9c6c5a39d9c96c495a4bbb9c9c7cccbcac897949ebcba2c0816277454036c01656d0f2117722218,
  0x11136b0e127e03000597b1a8a4bd9bc2c6a5c3bfbac4c0beb895bbb9cbc9c71d03600c0d696a140300c2c6aec4c0bbc3bfbeb897bab9cbc9c71d232479782a03,
  0x96bcba0f2120720300a49e97a39d9601be95949cb9b81d2dd643d8193edae8cedbd0d2e9eaeb0346ec0100ccc6c5c8c1bfb895bca5c90ba6c39998b2bab92d03,
  0x9a65016d030800b9baa39596c3ab0bc6a6bb99b8bec0c4c9c7cbbcbfc1c8c2031a318a37121c89111b5f030096b89c9d94a3950b03d63e0300ccc6c5c8c1bfb8,
  0x9cb9b8c608a1010349091033d6461e020200c8c1bfbccbc7a6c9c4c0beb899bbc39a95a7bab9c60b08b5318a371235896634090005b795a8a79b98b396acaabd,
  0xc61101100301000bc7c9cbb9ba99b8bebfc3bbc0c4898837030098bd9d9faa96c5c6ccc195949cbcb80213010349d6471f010098bd9d9faa96a6c20bb5be9594,
  0xbc96b803bfc1c87209000501c5c6cc21070003010f050001022503000396bd9c9d94a395014201000208070300019bbda4a895b1970560020002010100a60bc2,
  0x90107030205040100019ab8aaac96b398036c0500019ab8a3a795ac96035e020001b00802c2260100010206010005a90201c61701000901c7c9cb22090007ba,
  0x0
]
private def cert1 : Certificate := ⟨8, 8, 255, 63, 91, 73, [0x858042bc215610a6082a8415020a0104b, 0xa2b04fa827ce13e309ef0487c24341216, 0xb9405c902e3e16930b4705a2828be145b, 0xc76863b031d018e30c1406090303e172b, 0xde086ef437701ae00d6e06b5c34ae1a53, 0x101587b143d881ec00f5d876303b0e1d83, 0x11320897c44b62099104a882404068202f, 0x17cb0be505f26259212c7090ac484c2422, 0x18308c0cc60602fab17d30be945f322f97, 0x18bd8c5e862ee311018708c37861ba3067, 0x193a0c80863fe31fe18cc0c64c63243180, 0x1ad08d55469e8349c1a4b8d25864ee3276, 0x1bd90deb86eae370a1b820d7d06bde35ee, 0x1e698ec74763839e41cef0e4407216390a, 0x20018faac7d503ea71ecd0f65079b23cd4, 0x207a10240811e408c20459022480124004, 0x226d90e0c8700437f215890ab0855640f5, 0x235411a8c8d44454a22a39151889c244dc, 0x69bcb4de1a6eed37669ba92050901e480e, 0x69c0b4e01a6fed37e69beb4df1a6f6d37a, 0x69c4b4e21a70ed38669c2b4e11a706d382, 0x69c8b4e41a71ed38e69c6b4e31a716d38a, 0x69f8b4e61a72ed39669cab4e51a726d392, 0x6a07b5039a81ad3f769fab4fd1a7e6d3f2, 0x6a0cb5061a82ed4156a0a3504da824d410, 0x9b844dc1a6e0b37046a1035079a838d41b, 0x9b944dc9e6e4d37109b874dc2e6e153709, 0x9b99cdcc66e5f372e9b96cdcb26e57372a, 0x9baacdd526ea5374f9ba6cdd2a6e713737, 0x9bb04dd7a6eb73758], c_1_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close1 : Refutes (483585, 1023648, []) :=
  check_sound (c := cert1) (by decide +kernel)
private def c_2_0 : List Nat := [
  0x5ea09fe45e005e9fa0e35e005e9e9be25e009b9ee15e0087938a405edddc4000dcdfdc008a878f938ca386405edde0035e00dcdedd00dc9e9bdddc009b9edcdc,
  0xaca9a65b0c0c005bc35b005ba2a1c25b005ba1a2c15b005b9d9cc05b009c9dbf5b00aea5a3dd0a0a0086a38c918d87883c5bdd5ee6033c00dd5e5e005ee55e00,
  0xabacb8b200b2a9a8b7b200b2a8a9b6b200b2a5a4b5b200b2a4a5b4b200b2a09fb3b2009fa0b2b200a1878b9a8a0a0c4351bfc00093878b9a8aa89442521ebf00,
  0xb5a09feeb500b59fa0edb500b59e9becb500b59d9cebb500b59c9deab5009b9ee9b500af8ab357b400b2bcb300b2aeadbbb200b2adaebab200b2acabb9b200b2,
  0xa497aea396a79e9588a5a0988b9989a19ca29d9b3c40265229c0b437278247312f4a7d7eb5b500aba8aca9a6af890a0934354fb500a3a4ad09b50900b5efb500,
  0x9ccfb700a6a8ab0bb70b00b6ccb700b6a5a4cbb600b6a4a5cab600b6a2a1c9b600b6a1a2c8b600b6a09fc7b600b69fa0c6b600b69d9cc5b6009c9dc4b6009a8a,
  0x7f1e0f600f0094a9908f938c1f106161009b9ca1a09f86af8fb9b40c5a02016eba00af8a090a57b900b7d5b800b79e9dd2b700b79d9ed1b700b79c9bd0b7009b,
  0xa9a63c403727315666bb087271147100a086a19c9b0a0c025abb00090bb8ba0f61d60f00a19ca29d9baba8aca9a6af8f6f7013146e6100af9a94a8908f938c61,
  0xb3b07800888daf95a19c9baba8a6a089ac86aa9e9da28eaea5a34766780c4d5a34024e07726a126a00af880b0c49bc00a396a5988a8e958dae86aa9da79e9cac,
  0x131e00aba6a8a29d9ba79e9c9f94221e75851a1e00879c9ba192a9af8d9189aba8a6a0ac86aa9e9da28caea5a3bc6a435a784d1935735d4e2202077263126a00,
  0xa9a29d9ba79e9ca094231f75851b1b008999a5978b8a9aada388878d91af939f86a490aca9a28ca19c9baba8a64a3c6a2a537f0c3a435a1e3e5c74010d23636f,
  0x6f10008aaf1b090a571b009989a48b8a9aaea397878d91af93a086a590aba8a28ca19c9baca9a63c4a1e29527fb30b3b2a435a1b5d74020e22636f141b00aca6,
  0xa78a9ba289a0988e958dacae86aa9e9db50b5109b33c40261b4a4d37272956107e4e2f66bb0708720800aba8aca68e958daf99a9a590a19c9b3435667cbb100e,
  0xa19c9b0a0cb8bb0f14d66f0f00a29baa9e9daea5a37072120f0096a4a1878b9a8aaea5a3a79e9c3c4026b5b3090b43510f3771820808009a8b99a1a3a596a497,
  0xa6af8a3839571b009687af8f9a8aa497a18b083c40260a0c430f106ebe1252bf29581000b2bd1200968e958da5a998a1890f0c0a3c40276631334d1000aca9a6,
  0x5b041ece0400b6cd1e00a6865b040400b7d41b00b7d31000a4aea396aa9e9d899588a5a9a098a19c9b3c40260810b3b41b3727834731332f7d0800aba8aca9,
  0x91879588a892a498a1891e0a0c4308403e4618304d1f00af91879588969a8aa498a5978b99898ea18ca892083c40b3493e4627b453302a4a101b04d66962181e,
  0x81e0f1f2f12be686e270800a191879588a8928b99891f1e0a0c43083e46bf184b2f00878e958d918ca892a498a1891e0a0c430f08401f12be655c18304d1f00,
  0x8aada4a3aca9a6aa9e9db9b4500c1e1fb812babe11d614722f008f938ca590a494af9a1eba616e600e1c7f1f0093878b9a8aa49442521c1e008daf8fa596403c,
  0x92a19c9b20090bb854d639d781d922775fb11425665d1533177d3700ada4a38b9a8aa19c9ba086aa9e9daba8a611e65e501eb3120bbeb85a02d6721330008b9a,
  0x1b5204d8d9bf2284771a1a0086a38a9a8ba4ad8c938f2f306020e8371e50dd5e033a2f00e6e73a00a3a4ad8aa2aba8aa9e9d8f93aca6968e958d918ca0a998a5,
  0x1a1e1fb3090b543981556d07177677221700968e958d918ca0a998a592a19c9bb125665d1533177d1700a3a4ad8b9a8aaba8a6a19c9baa9e9d9f94202f500910,
  0x96a79e9c28247b1a002f171f1ab312bbbe17008a9387421e1a1a00a19ca29d9baba8a66f70131f00938cada4a3a1a99b8aa28fac86a79caa9e9daba8a62f6020,
  0x5008e958d918ca492a898a189655c16324d25009187958894a492a1893e461c161f4d1f0099898b9a8aa8984c52321f00a896a188ada4a3281a482c1a00a89f,
  0x5438811a1f250505009b9ca1a6a88aa2ada4a39fab86aa9e9d0a0c5438555a05110106720500aba8a68aa28fac86b312be0538556d0705008aa18fa886546c05,
  0x97a5948891870b0c111c592a1d3f1100889187a594a497af8b0c0b063e1d29591100ada4aea5a32021060700af87b34406008b9aa18aaba8a6a29d9b170a0c50,
  0xd6d8d9da2028461a32691f00a18d67db2000a6ab9da28b9a8a899588a89f96a19c9b17388105b350b011451a2824791f009187899588a4923e46161a00a4af8b,
  0xaca8ab9d9eaa9ca7969f9ba11705b3071f802024b1767722230605008995889f98a19ca29d9baba8a6461a2e7d7e34200096899588a898a18e05b3171f101b04,
  0x998b08061e1a4a105eb9bc0327060089888e958da3864564dde6030300938c8e8daf8fa40892a50596899588b312090fbe6065686e162745060008050500a6a9,
  0x2d170006071706000820b312090b0fbe17170089a192a808a487938a8c918d958e25655c4116184d170005a3a4ada79caa9e9daba8a63682833807009605a589,
  0x4f060008079a8aa18ba80697780f17be121e52582b0600938c078fa40892a50598af8e606e16316b1700a4059f069626072417070006a6a8ab9b9da29ca1797a,
  0x88a1954509480b0c42b416314f090089958845060900078a9387a50598a40892af89090a5eb9420331164f030089af9805a59208a40787938a060b0c42b41631,
  0xaba8a61c295c010d6f701301008ba1070887918806090c0f3d17be121ebf580600070396a50598899588b427314709000309030089af9805a59208a40787938a,
  0x9d9ba79e9ca09235197e76150200af9a97948d918ca086a590a19ca29d9baca9a6b9b40c5a1e017f2a1d5d020e6f7014010094978d918c9f86a490a19ca29d9b,
  0x5470600010a050006960503a52703000107b9060006010100088c918d958e960503a589a107998b4a1e1101b34d270f665d020100aea5a321020200aca6a9a2,
  0x603010508020100018e0405a1690100050905000401d6010001071b0100070404000110070003879188053f030003889589
]
private def cert2 : Certificate := ⟨8, 8, 255, 63, 165, 50, [0x12ed097604bae25d412e90973c4b9825cb, 0x13b509da44ecc2765135809abc4d5826ab, 0x13ee89f684fb227d513c609e2c4f102787, 0x14160a03c501c280b14050a018500a27de, 0x14388a1b850da286914340a0c45060282d, 0x14608a2f4517828a814520a21851062882, 0x149a0a4c4526028fd147e0a318518a28c2, 0x67f133f599faacfd267e88a55052a62935, 0x681134031a016d0076801b3fd59fcccfe3, 0x682b34151a08ed046681f340eda074d030, 0x683bb41c1a0d0d06368313416da0b4d057, 0x686134301a17cd0b26858b42b5a10cd085, 0x6886343f9a1d0d0e76871b4349a1a2d0c3, 0x68b1b4589a298d13f689f344c1a246d122, 0x6926b4841a41ad20868f8b46c5a2d6d168, 0x6985b4c29a5a8d2d3696934a15a500d27f, 0x69fd34fe5a7f0d334699734c51a622d30c, 0x6a0135005a800d3ff69ff34ff5a7f8d3fb, 0x6a0535025a810d4076a0335015a808d403, 0x6a0935045a820d40f6a0735035a818d40b, 0x6a0d35065a830d4176a0b35055a828d413, 0x984cb5085a840d41f6a0f35075a838d41b, 0x9bc24de066efd377b9bbc4ddd66ee5374f, 0x9bcc4de566f2537909bc7cde366f153787, 0x9be1cdefe6f7937ba9bdbcde7e6f3d379b, 0x9bee4df666fa137ce9be6cdf2e6f9137c6, 0x9bf44df9e6fcd37e59bf24df8e6fc537df, 0x9c784e3ba71db38ec9c74cdfb26fd537e9, 0x9c8dce46a723139169c89ce442721d390b, 0x4e57e72bb395a9cac4e55672a5394f], c_2_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close2 : Refutes (483585, 1047712, []) :=
  check_sound (c := cert2) (by decide +kernel)
private def c_3_0 : List Nat := [
  0xc5c9cccdd7c7c84143abac450b00ced1d4c4c5c9c6cacccdd7c7c8090b76750d0900c4c6caced1d4cccdd7c7c89f343638a03400c8c7d7cdccc9c5c434369f9f,
  0xd3b641028e1200d4d1cec8cdafc9c5c4090712d8d90204930200c7c8d7cccd100f414100c9c5cac6c4d4d1ce9394124100d1bfd0b30b2c6f3600ced1d4c4c6ca,
  0xc5c6db9300bec0b4c2b2b1bab0b8bcb5d4d1ce34625a323865094e3612824375277600d3bac8c7d7cdcccac6c49523259b7500c8c7d7cdccc9c5c423259a4300,
  0xcccdd7c7c84648adae494600d2cfced6b3950d0c71a000ceaf959305e1930093e09300d4d1ce950d0d0093df950093cac9de930093c9cadd930093c6c5dc9300,
  0xb2950c0d3a18684200d0d5cbc3c5cdbdb3b8c9bcd4d1cecac6c4d7c8c7bfb1b0b6bab5ccaf46a942a7ab1d507e97279b23da284e7c032800ced1d4c4c6cac5c9,
  0x4d3c1aaa98212100b3c3b4d2d4d1b8b5ceafd0c2b7b6cfbfb2beb1bab0c1d5bbd3bca00d6d54284446950c27800542a2872b5b4d3c1a980500ced2cfc1d1bbd6,
  0xcdc10ba9464765a7a1392100b4c3b3bcb0d2ceb6bab5bfb2beb1cfc1d0c293950c0da06d5446284405792b5b213aa20500b2beb1bab0c1d5bbc3d3bcd4bd465b,
  0xced1bfb2beb16b5221452c5d202000c4c5c9cccdd7c7c8c2d020a23d3ea52000cccbd5c9c2d3bccdc1d2bdcac30b4722a1983920a82000d0d5cccbb4b2c3c9c2,
  0xc9c5c43d3ea54200c0d1b6beb7b2c2b4cecfd276950d930c65873205202100b7beb6d0c3d6b40b87203ca92146742000d1cfbfd6b12c2b603c00b4c3b3bcb0d4,
  0x8681032200c2c3bcd0b3d2cfceb4bdbad6b0d5c0d7bbb2beb1656d0b6c536f950c74224d58331b5c1b00d6b3b4c2b2cfc1d0c3746b63463aa94400c8c7d7cdcc,
  0xb4c2b2c9c3d1bb0d950c050b932044a97f46471b65a718222200c1b2c2b4cecfd2cbb1bad6b0cdbfd5bdb7beb6b8bcb5ccaf950c0d4674476539610b4f582922,
  0xb2d01b09673d3ea51b00b4c3d5cccbb3c9b2cdc16d1b0a6e66391b00d2ceb8bcb5d1d6b4c0cfbdb1bab09593220c7f3274311e4d4400cecfd2d0b8bcb5d5cccb,
  0xd3bed1bfb3bcb0d4bb3421429c5c38099d1b2c5475191b00d0bec2b2b3bcd1d6b4c0cfbdb1bab03421425c099c446251321b74311e4d1b00c4c5c9cccdd7c7c8,
  0xb0cdbb0c0a6656151300bfb4c3b3b8bcd6b1afd2cfced5ccb7beb6bab5b2c9b0cbbb1b2a376a8060060c0a897b6656130600b6beb7b1b25a87932100d0b2b1ce,
  0x4f6d061f131900b5bcb8b0b3517f931300bdd0ced1c2c3b4d3bbbeb2d4bab0b1d6b3cfbf1b5d4f6d4642a249a3191f64064c1360712b0600d2cfced5cccbb2c9,
  0x130609675742438b1a37240600d0cfbfd6bccab6d5cccbcdafc9b01202095743132b35998c2404562400bed6bad5bb9e961a1a00b1bab0b4c3b3d1bd211b0d05,
  0x191b0967428b024106212437961a26842400b2beb7b6b5d2cebcd6bacfd5bfd0b3191b0967428b0206217a122699962b2e6f2400b2d0b0b7beb6d2cfce19211b,
  0xbab0b4c3b3d1bd1b196206244f6d1f0600d0b2b7beb6d4d1ced3b5c8c7d7cdcccac6c406191b0967428b410224278423259b2400b2d0b6beb7d6bad2cfced3b5,
  0x5d424f2162671f150a7460312400bebab1c9b2c1cdbbb3bcb01b4f5d06663915501500b3d0b2d4d1ceb7beb6d3b8060b1b090d6f6745428b4102921900c2b2b1,
  0xc3b3060b19241b4f4353132162150a603c316b1500bab0d2ceb1cfc0d1bdd6b406211b4f2495930c6020311f742400b0babec2d0b2d1bdd5cccbb4d6b1cfc01b,
  0xd6b1bbb6bab5d106c1cfbf950c935d4f601813793b2ba01500d2ced6b1cfc0b4c3b31b21061924131595930c60203c316b0600bab0bcc2b2d5cccbd6b1cfc0b4,
  0x63681e3b220c00bbb4c2d6b2d1bdcf06c1186568191f3a281b00d6b2b3bcb0cfbb6852171900b4c3b3bcb0c0d1bdb6bab515936d5405321f790500ced2b2beb0,
  0xd1ce40151500c8c7d7cdcccac6c43d3ea61500bfd106c1b2beb12c3b5d0c00b6bab5d1bf9315050c13792c0500ced2b0bbb4c2d6b2cfbdd106c105950c1b5817,
  0xb5b1bab0ccaf34437c011cad301d784a030100b0c7afcdbdb6bab5c9c5c4c8c034437c559a011d77ad2f0100c0b2beb1d4d1ce06d3c24632495d4015a32000d4,
  0x6bbb2beb1d4d1ce0118275d3438750100b4c3bcd0b0d5cccbb3d6b1cfbf05130c6d5443572001030a71602b0100b4c9b0cdbd72561d0300c8c9c5c4c0cdbdb6,
  0xc0970138b0792100f940700d1bfd0b12c9f5f1300b3c3c2bed1bfd0b4b1bab0d5cccbd6b2cfc1693b655d462c734b030a68193a0c00b4c9b1cdc0725e300300,
  0xc2b205014b181f650c00b1bab3bcb0c0b4c2b2d4d1ce06d3be05014f54343807326540159d0100b4c3c1d1ceb3b7beb6d4afd3b8cdccd7c8c7cac6c40b693b45,
  0xd3c20501345f074b40158a0f1e104649a31000c2d6b4d1d5cccbc9b3c1cdbfb2beb10965743b0a6e3929591000b0d6b5d5af415885080f00b0bab106bbd1bdb4,
  0xb5d6b7cf06bb0501345f070b4b10654649aa2d088d8e0e118591170800b0bab1cf06bbb2d6b7d5af05014b410f176891080800b0bab1d0b7beb6cfbd06d4d1ce,
  0x10d0300bac3b3bcb006bbd1bdd0b4b2beb1d5cccb05014b076d5446181b1f735d0a03010006b1bab005070c4f080700b0bab1b4c2b2c3d4bfd0d3b6d1b9d2ce,
  0xbbd4d1ceb7beb60301d3b508075718278b4102840700c4c6cacccdd7c7c82325079b0700d00305b1bab0d4d1ce345f4e3807750800d4d1ce4327070001090500,
  0x15900c00d00305b2beb1d4d1d2cfce06075f5c3837151a0a0005b3b007b8bc0301d3b5530b824102840900b6ba07b8bcb5d00305b17d8234365f0800d005b006,
  0xb1cd01afcab5b7beb6ccbb0941027a0a340c0d1a37355e04838614090005b4b2d3b7d2cfce06c2d6bed5c0346490463fa49e330d000103d4d1ce06d3b7024140,
  0xca02b7b6bab5cc0dbb4b5e16048f78140e000a0c020e0d0d0008410e00080c0c0008010302020005b1bab00803014e120a0a0008090900ba07d2cfced5cbc903,
  0x9d50abfd607bc015753260b2e9901000acbd5d2cfb7ca02b6ce0906cd0801afc903b0b2beb1cc0dbb350e37888c16045659140100b0c903b1ce0906cd0801af,
  0x401b00503d05701000109cecfd226010001ba0207d6960100010c070d021a04000a340200d00305b3b0d2cfce
]
private def cert3 : Certificate := ⟨8, 8, 255, 63, 117, 47, [0x12ec897604bac25d212e8897404b9825cb, 0x13c489dfc4ed426b0135709ab44d5626a3, 0x13ef09f704fb627da13ec89f604f18278a, 0x14080a03c501a280b140309f904fc427e1, 0x14340a0c4505e282e14160a09050262812, 0x14418a1f850ec287514390a1c050de286e, 0x14548a29c514c28a4144e0a22c510e2885, 0x147e8a3ec51f428f014650a318518828c2, 0x14aa8a54c5296293514998a4c852602928, 0x67f133f599faacfd467e9b3f499fa22958, 0x680133ff19feacff067f3b3f999fcacfe3, 0x6817b40a5a044d00c6805b4029a010d007, 0x6829b4135a08cd03f681f340f5a076d03a, 0x6836341a5a0c4d05b682d34165a0b0d057, 0x6856b42b1a10ed0866842341f9a0eed06f, 0x6860342fda17cd0b26858b42c1a15ed0ae, 0x6872b4391a1c6d0de686db4349a186d0c2, 0x68963448da210d105687fb43a1a1ced0e6, 0x68f6b478da360d1ad68b1b4589a290d12f, 0x6940349fda498d249692334821a40ed1f0, 0x697eb4bf1a5a8d2d36968b4b39a596d2c4, 0x69fcb4fe1a65ed32e698634c2da60cd303, 0x6a00b5001a7fed3fe69feb4ff1a7f6d3fa, 0x6a04b5021a80ed4066a02b5011a806d402, 0x6a0935045a81ed40e6a06b5031a816d40a, 0x6a0d35065a830d4176a0b35055a828d413, 0x9845b5085a840d41f6a0f35075a838d41b, 0x9bb8cddc26edf376c9bb4cdd9a6e853095, 0x13773], c_3_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close3 : Refutes (483585, 1560480, []) :=
  check_sound (c := cert3) (by decide +kernel)
private def c_4_0 : List Nat := [
  0x80800db6ddd00b5bab6b0b14c6dedee016d00c8afedef01010051dedb73dc00dddc7300b0bcb35173f35100edf3f300b3b0b8bcb55173f4f57300c8afed01f5,
  0xc4c5e5e500c3c4c2cbc1a59d37f700d2cfd5cecbcac5c4413fa3f600c8c9d8cacdd1cfd2d5cbce494befae474900cecbd5d2cfcac5c4494badef00d8c9c8ed,
  0xcacdc0d8c9c8c5c2d5d2b1bab0d7b2d3d0cfef9ff6581f2d4d6e9c92e6e7eaeb342e22e89e25404f610b1f00cac5c4ec97e800e5e8e700e5e7e600e5c5c4e6e5,
  0xcecbd5d2cfcac5c4080a0c6c0c00b4c3b3bcb0c9bde75167541ce700b4b3bcb0c3c6c2b2beb1d8c9c8dddc5a08675449a79ff6f7581f30e700c6bebdceb6b5d1,
  0x253400c4c5cac8c9d8cfd2d5cbce34242522972500cecbd5d2cfd1cdca2425983400cfd2d5cbce32349b3200c5c4d1cdcad8c9c89b9c309b00c6b2080c606000,
  0xc4b3cbc1dce7080c6069f63407035f68379b00ced2afd1cdcae60305900300d8c9c8ced2afcac5c40c080713d9da03058f0700b7beb6b8bcb5b1bab07d76324f,
  0xd7d6b867542f2532704f49aa436a090b066c8e8d45f58d00d2cfd5cecbcac5c416148f4500cccbd3d0cfd1cdca4345ac4300bdd8c0d4ba3225212f932f00c6b2,
  0xcfd1cdca3e40a44000b2cccbd0cfd3afcac5c4d7b761090b066c86ee45014100d2cfd5cecbd1cdca413fa43f00b1b5bab6b0bcb4d4c3b3cccbd0cfd3afcac5c4,
  0x597f063300d0cfd3cccbd1cdca33319c3100c6bad4bec8bf9199264000c3bcb3b1b0b6bab5c8c1b4b2d4c254256749324f702f8d355da13f41402f00cccbd3d0,
  0x2140759512438e6a090b066c77f51200b4b2c2d4c8bfb7beb6d8b9d7b1cccbd3d0cfc6b5cac5c46d49583fa15c40267c31125933090b776cf54000b1d7b6d3af,
  0x23059690142f35267c2300d4b88c432f00b1bab0db4c2100c3b0beb1c8c9bbb4b2c2bdd4bcd8b9b8d7b3cccbd0cfd3afcac5c4c6b5675449252f583d183f5ca1,
  0xbeb6b7c8bfd4d1b8cfc17c8485268c8b392f00b8bcb5c9bb7634181800c6b8b5b0c5c4d3ccd2afd7bcd1cdcad5cecbc1c8bfb7beb61208210c5625760703556c,
  0x90145f3e3763521019a2564f0f1e177b962a0f00d8c9c8d4b52522781700b5bcb8c1c8bbcbced5cacdd1afd2c4c512080c21231807036c0590142f1735751200,
  0x80c60f63407035f6c3e0590140f8c267e31329a0300b2c4c5afd2cacdd1d5c1b4c3b3cecbbbc2c6b1bab0b9ccbdb7beb6d7bcd3bf0c9b1260f6340708036c05,
  0xd2bdb1b0b6bab5d5cecbc5c4d1cdcad8c9c8204e6f05249798220500b1b0b6bab5cfaf4f70040500b2c5c4d3ccd2afd1cdcad5cecbb8c8ddbfd4b6d7be9b12,
  0xafcac5c4d7b80354055867499b12f69f47a11a5c257093267595436a090b066c8ef5450600c3b4b0bcb3d8c8c9ddcac5c4d2c00354679b1232302c1fad2e0505,
  0x67499b12f69f47a11a1c5c257595436a090b0f6cf5107715168e1700cac5c48fea1000e5e90f00c6c9c2c3b4bbb1beb2b0d8b6bac8ddbfb5d4bcb3cccbd0cfd3,
  0x3675449250558f65c9f1c47a11a061726317159090b0f6cf5107716330300bdc8c9c2c3b4bbb1beb2b0d8d4bcb3cccbcac5c4c6b5d3d0d5d2cfd7b803540558,
  0xcdca4644ac170003c6b805890600d2cfd5cecbcac5c44644ab05009b030300cfd2d5b5c6c4c5cad0d3cbccb1d7bab6bfddc8bbd8c2d4c9bdb2b4beb0bcb3c312,
  0xb7beb6587d071900b7b6b5c9dd03bfbab0b2beb1d8bbedee01f27c71f0f1512750581a1800d8c8c9ddbf03b1bab0b8bcb5064227175074250600d2cfd5cecbd1,
  0xb7c4b8cec15aedee01f6829f0e8087380e00c8c9ddbf03bab0b2beb1d4bcd8bb4227121750583325f619951a1e00d4be31991900c1c9ddbf123627191200b2b1,
  0xc4c6c3d5cecba5a7442100c6b3b4c3c4c2cec16208f69fef67a59d382000b4c2b2beb1cec6d1cdcad5cfd2c0c5c30e5e58ef2da79c462ea61f00b2b4c6c2cbb9,
  0xafcfb9b7c7b8d1c3b4c2b2d0c105dc51221b50aa2c5e21150411838aa95b3a1500b7c5b8d2c151db73de81883b2100cfd2d5b2c2b4c4c5ca1fad20215e4b1f00,
  0xcac5cec1c4b8cbafb3bcb051db73def682dfe03b46a338e487230252e2e32400b2beb3bcb1bab057533225502300cdba92e11b00d8c8bdb1bab0d4c9ddc003d3,
  0x3c191500c9ddc0b4c2b2d803c1d4be322c5ef63c992600d4bcb1bab0c9ddc0cebfb4c2b2cac5c403dc5173dfe01f0515951b25502c285eab241500b7c6d5d2cf,
  0x50322c7a5ef61800edee01064518150600151215000312dc05231200d8c9c803421217231200c3b3b4c2b22365f6495e2300b2beb1d803c11edc1f15265833f6,
  0xa81d1d00b2beb1d803c1265833f63c19190045151500b5bcb8b0bab103bfddc9c8d818422717507425180003b8bcb5b1bab0c9ddc0b7beb6b4c2b2dc051f7425,
  0x730ddfe019aa495e1b22500438285fe16e020d00cac5c4b3c1d203bfb7beb6cfafab683b29e6790404001b1d1b00d4b1bab0ce03bfbccdc3cbbdaa9525502894,
  0x692cdf5ee00438285fe16e020400b7b5b6bab0b2beb1d8bb180d717c50581a0d00ddb9d4c3b4c2d8c9c8b1b0c1ce03bfc4b2b6bab5cbaf120615131e51dc051f,
  0x1212411640200cccbd3d0cfd1cdca484aae0d00b6b5b1bab0cbafe16e4d0202000e200600afcbb5bab6b2c4bf03cec1c2b4c0ddc9b3c606180d2751dc051f73,
  0x4aad0500beb0bab1c9bdb8b5c8ddc0bcd8c1d4c2b2d7cccbd3d0cac5c403cfb9b4c3b3043050255851dc050673221cf623742bdf95e03ca15d020d6b090b6cee,
  0xb1bec9b4c2b20304305802364217235a05f3f4f50500b7c6d7cccbd3d0cfb9c5c2b4c3b3d2c1f682609f49056b090b0f10119e643b0500cccbd3d0cfcac5c448,
  0xbcbbbeb2ddc8c9b0bab1d8b3d4d7b4cccbd3d0cac5c4cfb9c3d1c2d203c10430505802421725951a74362366aa0d6b090b0f6cee011011a9a03b0100c1ddc8d8,
  0x203c8c9d84204000103020200c6b3d5cecb080c0269440200cac5c4d2cfd5cecbc6b308ab68460a690200d8c903c8ddc0d4c304024217052baa01490100b5b8,
  0xcbced51402000302cfd2d516040001b80405d48c0300020107010006b5bab60272020002bf03ddc92702000625060005b0bcb306530600010c06000403170500,
  0x40201cacdd19001000302
]
private def cert4 : Certificate := ⟨8, 8, 255, 63, 124, 65, [0x13518976c4bac25d512e9097444b9c25cb, 0x13b309d904ec62760135809ab84d5426a8, 0x13ea89f504f18278a13c309dfc4ee02767, 0x14078a02c5012280814030a0144fc827d7, 0x14370a1a450d0283114158a0a450482815, 0x144e0a234510e2883143f0a1f450e62872, 0x14610a2fc517a28bc14548a29c514628a1, 0x147d8a3dc51ea28f014660a318518828c3, 0x14a80a52c526a293314978a4b4525028fd, 0x67eb33f4d9fa4cfd167e80a56052ac2952, 0x6806340259fe2cfef67f3b3f919fc4cfe1, 0x682134101a07ed03e681e340eda072d02f, 0x682e3416da0b4d058682bb4159a0aad053, 0x6857b42b9a15ad0ac684334211a0ded05e, 0x686db4335a186d0c26860342f5a164d0b1, 0x688e3442da210d0e86873b4399a1cad0e4, 0x689cb44e1a25ed12c6894b447da23cd11d, 0x68b9b4589a296d14a68a434515a276d13a, 0x690c3481da3e0d1ed68f3346b5a34cd19f, 0x6965b4b01a57ed2be6948349fda498d249, 0x697fb4be1a5eed2f6697234b4da5a2d2ce, 0x69fcb4fe1a67ed32e698e34c2da60cd303, 0x6a00b5001a7fed3fe69feb4ff1a7f6d3fa, 0x6a04b5021a80ed4066a02b5011a806d402, 0x6a08b5041a81ed40e6a06b5031a816d40a, 0x6a0cb5061a82ed4166a0ab5051a826d412, 0x6a10b5081a83ed41e6a0eb5071a836d41a, 0x9bbecddea6ef137769bb9cddca61173085, 0x9bcdcde6a6f3337969bc24de0a6eff377e, 0x9bddcdee66f6f37b69bd04de7a6f3b379c, 0x9bedcdf666f7f37bd], c_4_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close4 : Refutes (483585, 1542064, []) :=
  check_sound (c := cert4) (by decide +kernel)
private def c_5_0 : List Nat := [
  0xa59597a696b3afb9aca4b6aaa9b5b2b7b1aeada8a75e6542403e893c8e45438d3e00a9aab6aeb1b7afb9a7a8adda85393886da00b7b2b9b5b3b6aaa93a3b86da,
  0x3429580500a3afa297a6963129612900b5afb1b9b39cb892b4b0ad0809d26b0b05d77f0500d1d6d200d1aaa9d4d100d1a9aad3d100d1a8a7d2d100a7a8d1d100,
  0xb69361536b0029c3610029b3b2c2290029b2b3c1290029afaec0290029aeafbf290029aaa9be2900a9aabd2900b1afb9b5999d9b9f98b3a3ad940809056f72,
  0xb00b1b9b5b3ad939e97a595afa04a3e1705080952155a1d0500949d93a3a097a595b29e9aa199b39c20054d6b6134c91f7f5c17780bbd1700c8c6bd0029c57f,
  0x7b701b3400939498ad9da0af9e97a5959aa1996e4c80d01d155a7720cf5a001fcd20001fa8a7cb1f00a7a8ca1f009493a3999d98b39c617f4d6b34c96e0bc6c8,
  0x2b1b4f710404009aa1999d98b99e7b701b1b009493b592b7b1ae9aa1999d98b99e4c6e5a04387b701b5c00b3a39493b592b1af9aa1999d98b99e344c6e045a39,
  0x36c97cbd0c0c00ac9cb1afb9b5b3ada8a70a0b0f117d2b00b6aaa9c67e0b00617f0500b9b3b694a3b797a6b2a296939b9f98b5924a3e1705610b34595c333a63,
  0x6a05020b110f7d0500a9aab6b1afa8a7b4b0adb9b8a0baaca3ab92999d98616a05043ebb488f912b0c23221b763001bc6c0100949d93b9a3ba99b89c054d6b37,
  0x130c00afb9a2ad9d9b9f98b7b1ae0b392f8073242200b9b1afb69405611b0b5a5c39590c00b7b2b9b5b3b694613a3b590b00a9aab6ac92b5b3b9b1afada8a761,
  0x28852b00b5b2b7aeb694b9b1afaca2ada8a70b612d4543598d3928852b0094969f939aa1999d98b5b3b9afb7b1aeada8a7ac9e050c4d6b50227b704240248982,
  0x9680c0001050c2b0100a2b9989f9b9d99b2b5b79396942b4d6b502670732f2b009b9f9896b5b3b9afb694b7b1aeaca2ada8a761271b730b2b672f4644598d38,
  0xb7b1aead943a38583400b5b2ad94b9afb7b1aeaca2b6aaa92c45588e393828863300b5b3b9b1af42402d2f00b1afb9b5b3ad9508095f2d00b1afb9b5b3ad9708,
  0xb5b2b7b1aeada8a73730863a38853700b1a59597a6969aa1999ea49b9f98b7b2b69dafa3b9b5b3ad9401040c08092f5b627b183d3373263481313b585a00b5b2,
  0x949d93aca0b6aaa9ada8a7b7b1ae5a043e488f374e1b1c8382245c00b9b1afada8a7949d93b7b5b2aca0b6aaa9045a3e488f374e1b261c835a00b9aca3b6aaa9,
  0x40c0809065b6962023d7e720e10181d750100ad9694939aa199afa0b2a2b9b5b3b69d9b9f98b7b1ae01045a5c0c08092f524f4c7b1d3a2c3b8173243a00b9af,
  0xa70e107d040098aaa0acb9939d949ca7a8adafb1043a013e480d8f370a4e231c740100b9a595a8a797a696ac92a4b6aaa99b9fb1aeb7b5b2b39eafa0ad983a01,
  0xacb1a0b6aaa9ada8a7b7b5b23e014790060a4e1b1c1e8382260c00a3ac30da0a009cac0a040600a7a8adafb1b9b3b5a9aab6047e110f7d0400b1aeb7b5b2ada8,
  0x200b2949d93b5aca0b6aaa9ada8a7b7b1ae013e0c0d4990060a4e1b211c8382240600ada8a795a1943e8f0d570a0d00b5b3b9b1afada54240880d00ae949d93,
  0x97949d9306022b0164044d6b2201009aa1999d98b5b3b9afac9eada8a7b7b1ae06021b7b7042402f892b6b1382240400a7a8ad92acb3b5b9afb1050408090269,
  0xafb1a2ad96b9b5b306010908042a6646330500b9afb7b1aeb69404610139385901009398ad9daf9e95949aa1990106022b040b6e4c80d015547720cf010096a6,
  0xb9b1afb69d060108040934023905730c520d25810500afb3b9ad96949d93b7b1aeb5a29b9f98060109080402524f4c242c730d00b9b3b69db7b5b22781260c00,
  0xb9afb7b1aeb6aaa944438e0400b193adb9b5b3afb69d98ae9e9a9995a194060401080934054b58543b15816fc9147955c70d010029c40d00b3b59b9f98ad93,
  0x340d390c522425810d0093ad94b7aeb1afb9b5b3b69d344b5824253b810d00939f96989b7351020600a2ac28040500a9aab6b2b5b7b3b9a7a8ad048d46458e04,
  0x34b24256b09650a1e8f4a49900c00afb7ae9594019aa1b9b39297a696999d98b1b5a3ada8a7da053938567a0c0903656e0a32358f0300ad93b7aeb9b1afb69d,
  0xa0e0a00a9aab6b2b5b7b3b9a7a8ad0e8f4a49900e00b9afb7b1aeb6aaa94847900e001fcc0d00949d93aeaf97a696b1a0ada8a7b9b3b7b5b2b6aaa9da050d,
  0xadafb1b9b3b5939f96a2b8b0b40194a195a69705060c0d030a6509560b0f872e502725800300b0b496baa6b8a397a595b1afb9b5b3ad9487658c365d0809580f,
  0x9d98af0195b1aeb2b79ea8a7b4b0adb693b9b5b3027b4b6d0d20050708ce60d83f411a898b5306270500a8a7b4b0adab9ed98284120600d1d50500da0303009d,
  0x2d133f8a070099a19a03aeb9afb1ac9eb7b5b2b6aaa901027b2425166b832d13418a0600999a03b7ae9e95a194b9b1af027b052425166b54080500a19a039499,
  0xaeb7b5b2a5ac9eada8a7027b050607565d08313f4188891713820500b6956160080099a19a03afad93b2b9b3b5ac9eb7b1aeb6aaa90106027b08095226271983,
  0x201010095a59796a6655e04010100a7a8adb2b5b7aeb101a9aab6a4ac3c8a3f4189010002939d94034e030003999d980205700200039a99a194979501afa3b1,
  0x40201a9aab68301000203b2b5b72602000203b3b5b92704000201a7a8ad820200b7aeb9b1af03b6aaa901242583020002a00301ac1c0100010e0200
]
private def cert5 : Certificate := ⟨8, 8, 255, 63, 112, 46, [0x135609aa84bb425d912ea8974c4b9825cb, 0x13c609e204f0c276f13b709da04ec226b2, 0x13ee09f6c4fb427d813eb89f544fa8278e, 0x14068a03050162809140309f8c4fc227de, 0x14348a0cc5062282d14158a0505026280f, 0x143f0a1dc50ec287514390a1bc50dc286c, 0x14518a2305116288714428a21051062881, 0x147c8a3dc519628c4145e8a2ac515228a5, 0x14aa0a548526e293514988a4bc51fe28fd, 0x67f2b3f8d9faccfd467e933f4452b42958, 0x681134031a014d0096803b3ff99feacfe7, 0x6827b4119a07ed03d681e340eda074d02b, 0x683bb41ada0c4d05b682cb4161a0aed056, 0x6859342c1a15cd0ad68563425da11ed086, 0x68723438da1bed0d168673430da182d0bf, 0x68d1b45cda2d6d1626886343a1a1ccd0e5, 0x696234a41a510d27f690c34841a40ed1ac, 0x699bb4cb9a628d30b698534b91a5b8d2d3, 0x69ff34ff5a7f8d3fb69fd34fe5a7f0d33f, 0x6a0335015a808d4036a0135005a800d3ff, 0x6a0735035a818d40b6a0535025a810d407, 0x6a0b35055a828d4136a0935045a820d40f, 0x6a0fb5079a838d41b6a0d35065a830d417, 0x9bb74ddae6ed337669ba14c289a842d420, 0x9bbdcddea6ef337789bbbcddda6ee93771, 0x9bc94de426f1f378d9bc64de2e6f11377c, 0x9bdc4dede6f6d37b59bd9cdec26f5b37aa, 0x137ba], c_5_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close5 : Refutes (483585, 1041840, []) :=
  check_sound (c := cert5) (by decide +kernel)
private def c_6_0 : List Nat := [
  0x4a00a4b2a3acabc7a5e74f2d00d8d7e2dcdbd4cfcec7a5c9c82b2d852b00d3dcbcd4cfcec7a5c9c82527eb85eb00d3dcbce1d8d6dad1cfc7a5cbc925272a87eb,
  0xacabcca5d8bca6c0b3a9c6a4b7b6c8aad7bf4a73775102267276343400bbb6a9a4b2a3acabc8a5d7b06e50020200c8c9aac7cecfd4dbdce2d7d8d2d34a4c4ea0,
  0x252a872c86262b2d28593b5c5b0e57632023882e00d8d6e1dfddd5d0cec7a5cac82a2e862a00e2d3d2d8d6aab7e0a5a4b2cccbe1bc4a19341a7c71282800b2a3,
  0xdfcbcfd1da25eb2b2d282a872c86262e065720218a2500c9cfdad9dcced5bcb9d3c3d1cbd0a5accac7e1dfdda4b3adaba7c1a3afaecdb8d8baa8c5a6c0bec8aa,
  0xb4d8c3d4aaa4b7c9c881703b2d3f1095113c7b2e00d4cfc9d5d0cec7a7cac8dfdcd99394412d00c8c9c0a6aad4b8dcd8cdabada3b3a4b1d3bccaa5c7ced0d5d9,
  0xd4cfcec7a3c9c8e1d8d606086d6b0a3400c2a5bbb9cda9d3dcc3dad1cfc7a7cbc9e1d8d625812e3b3d2d953f2e00c2b9a5bbb6b2cda9d3e1d6dad1cfc7a7cbdc,
  0xd6d4aaa4b7c8dad1cfc7a7cbc9dcb43b2d3c3f7b95114c00a5b9a3aeaccda7d3c325345a3b4a3400dcc3dad1cfc7a7cbc9e1d8d63d2d953f4a00d3dcb1dad1cb,
  0xa3cac80a0e6c0e00c3d8d6dacfc9dcd9a4b2acabcda5d3b1d1cbd0a7a3aecac7e1dfdd253b2d3f95414c520665640e3b00c3d3d8b43b2d344c104c00d3c3e1d8,
  0xc9e1d8d606a0a24b2500c8c9c6a9aad4b0d8b1caa3c7ced0d5d9dcdfcbcfd1dad3a7cdacaeb9a5252e343b5a060e6d040c6c07039c0600d8d6e1dfddd5d0cec7,
  0x2708075d3400d9d5d6c2bba5b9aeaccda7dcd8b1d4cfcea3c9c8d3b0d0cad1aaa9c6cbc7e1dfdd06254da14b815a08076b019a9b492e00d4cec8dad1cfc7aacb,
  0xafaeb3a3adabcda6d3baa8c5d0aaa4b7cac7dfb506254da12e272685e3291f34635722289679172800d9dfcaaac7ced0d5bcdcd8b1d4a5a3acc9c806254da126,
  0xcbc7e1dfdd25284a064da14b0f797a1d1d00d9dfcaaac7ced0d5c3dcd8bcd4a7a5b9c9c825283d064da13c2726822600d9d5dcd8bcd4cfcea5c9c8e2d2b8a7c1,
  0x40954111550d0c670700dfd9d5d0cec7aacac3a4b2acabcda5dcd8b1d4a7a3aec9c806254da1283c3d261d520807660600d9dcc8ced5d6d8d3b4d0cad1aaa4b7,
  0xc5a6c0becdaad3b5d0cad1a8a7c1cbc7e1dfdd2d073f10954111317d89148c8d470700e1d6d8d7dad1cfc7cbb4a4b3adabc9a6e2dbdfdcd9dea7a3aeccca2d3f,
  0xbbb6b206c0a4b7b3cdaadad8d9dcbdd4cfcea6c9c8d3bfd1cbd0a9a7c2cac7e1dfdd2d073f7074953041318b339291490700d6d8dad9b4dcbdd4cfcea4c9c806,
  0xd2d3dacfc9d1a6adc7e2dcdbe1bde0a7a3aecccb2f3e0e6d5f0d32680d00d2d3dacfc9d1a4abc7e2dcdbe1b4e0a7a3aecccb3e0fe70e6d580d13680800d6a5,
  0xdad9dcd5d8b0d4cfcea9c9c8d3bfd1cbd0a6a3adcac7e1dfdd0e6d0c046c039d335f5e3a0800b0d3aacdb3b7a4c0a606a9b2b6bba5070870740de7e801e9ea07,
  0x56511e0d00e70c0c00d3b0e801e9ea0c00da06c5a6c0becdaad9dcd5d8b0d4cfcea9c9c8d3c4d1cbd0a8a3afcac7e1dfdd0e086d890c046c039d436a69470800,
  0xaacdb3b7a4c006e1d6dad1cfcbbfdfd9dcd5d0cec7a9cad4a6a3adc9c8d8b008e7090c01800d197437399f3648049e60030300b3ada6a4b2a3acabcca5d2b8e3,
  0xa9c7ced0d5b0dcd9dfcbcfd1dae1d6cce0d2d3e2aacdb3b7a4c006b9bba5c2a708e709010c80e30d19743803610a059f3648049e60350100b9bba5c2a7d2d3e2,
  0xcdbec0a6c506b4dcd9c9cfdad8d60f2d3f109541110389148d8c470300d8dcbdd4a6a4b3c9c83031750300a9cdb9bba5c2a70781010100bfd8c8c9ada3a6d4ca,
  0x3e4547188f7f4112167e8e100500abb2cdacaea3b9a5e1d6d8dad1a7cbd4cfcec7a4c9c8dcb4015a52032d3f10957d110400dddfe1c7cac1a7a8d0cbd1b5d3aa,
  0x150400bdaabec0c506a6adb3abb2cdacaea3b9a5d2d3e2d6dde1deccdad1cfcbd9dfdcb5d5d0cec7a4cad4a8a7c1c9c8d8b4015a5203e7534fe4e504e62f8944,
  0xc7ced0d5b4dcd9dfcbcfd1daccdee1ddd6e0d2d3e2aacdbec0a6c506bdabada3b3a5acb2aeb95a5203e74f53e4e5043e2fe6894405903f42138f7f1746117e8e,
  0xd7d8d2d3191b1c7d0500e7040400a8c7aeafa3c1a7ba01d3aacdbec0a6c506b8abadb3a4a5acb24f531fe489e522e662040001040100b5d8c8c9c1a7a8d4caa4,
  0xc7a5c9c8dc01ba051407154523029985240200e2d3d201a5bba4b6b2cca9290d6f020200d4cfc9d5d0cec7a8cac8dfdcd99798460700c8c9a4c7cecfd4dbdce2,
  0xd6a4b3a3adabc8a60503028963072b2a085171200b1a54020001d9dcdfc8caa5c7ced0d5c9cfd485862c0800d301b8e31f0700d304b5e1d6d8dad1a8cbd4cfce,
  0xb80103dc21090005c9cba5c704cfd1da87070004012a05000307040002aacdb3b7a4c0a6067403000406c5c0beaaa7c1afaecda8ace0a5b2cccb01b8e2d7e1d8,
  0x1d9dcdf2c010003c7cbbba5a90405d184050008bf0203d333030002aacdb6b7a4c6a90678020009c8c9a6c708cecfd48b080008b80301d82008000408080007,
  0x50102dddfe149010003c7cabba5a90401d083010007
]
private def cert6 : Certificate := ⟨8, 8, 255, 63, 72, 75, [0x857842ac214c1059082a04140209e104b, 0x9f184f78243e121d090d0485c242c120d, 0xa320518828be145b0a2b04fb027d413e7, 0xb9205c7c2e3c16930b4885a2c2d141681, 0xc78863b031d018e30c1406090303e1728, 0xd6e06b5c34b81a5a0d2b8695034a61a4a, 0xebd06f1837821bbd0dde06ee035ca1ae0, 0x1016080ac40441ec40f6007aec3b181d83, 0x12130899044be225b1129082404068202f, 0x17ca0be4c4b2a259212c7896384b0a242b, 0x18198beac5f542fa717d30be945f322f98, 0x18bd0c5dc62ec30e1186f0c37460ce3061, 0x19070c830640431ff18ff0c66063243186, 0x1a7d0d3e469ea349c1a4b8d25864ee3276, 0x1b850dc246e0a35ee1ad08d6806b383561, 0x1cef0e4407216390a1bdf0dec86f5e37ae, 0x1eca8f36479a83cd31d8e8ec70747e39e4, 0x204d90264811e408c20459000c7d563d9a, 0x226e1136c86fe42b1215610aac81ea40f4, 0x240711aa08d4646a222a51151c8a8c44e1, 0x69bd34de5a6f0d37769bb34dd49028480f, 0x69c134e05a700d37f69bf34df5a6f8d37b, 0x69c534e25a710d38769c334e15a708d383, 0x69c934e45a720d38f69c734e35a718d38b, 0x69f934fc5a730d39769cb34e55a728d393, 0x6a07b5039a81ad3f769fb34fd5a7e8d3f3, 0x6a0bb5059a82ad4146a09b5049a822d410, 0x6a0fb5079a83ad41c6a0db5069a832d418, 0x9b624db0e6d4f36a59b514da85a842d420, 0x26d9336c7], c_6_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close6 : Refutes (746529, 2072224, []) :=
  check_sound (c := cert6) (by decide +kernel)
private def c_7_0 : List Nat := [
  0x390086a08d859d828e8cab874c477171009cb09eae88a1a9b7b5bab9b8b6afada686aaa836256d2023712c2d757100b1aca7b6afada685aaa8bab4b36b6d266d,
  0x5e5f145e00b78f03397900b3b4baa8aa82a6adafb6a7acb18fb039015153083900b2b3b48fb1adac82a8a7b090aea9af8988a5aaa6bab9b87d35025105797a39,
  0x859f9dab89b7a3365868305e5f00b3b4baa7a887a6acadb1aaafb6a3b05e2e7876325e00b2b3b4a3b1adac87a8a7b094aea9af888395aaa6bab9b87d352f760f,
  0xa8bab4b35153084900b1aca7b6afada688aaa8bab4b37c7e353500b7b0b2aeaca688a99eb48fb185828ca8a77103795f256d237d2402490300b5b983969287a4,
  0xaeaca685a99ea0828e8dab87b7b49cb18886a1a8a735236d276c48244c22217248009eb08fae85828ca9a6b9b7b5236d27014948094800b1aca7b6afada682aa,
  0xa4b5033635486847040152490602077b0200a7a8a58889b18fb490a982a6acaeb2b5b7b9b087ab8c8e9d859fa40335486847390107095206027b0300b0b9b5b2,
  0x231335e0300a3b08fb7b5b2aca7aea9b4b3bab9b8af87828eaaa6022e014909524f0834500100a7a8a58889b190b78fb4a982a6acaeb2b0b987ab8c8e9d859f,
  0x9eb0ab8a8b8291838c92a32e0103413e23bb6d27176c65160100b2aeaca9bab3b4b6afada687aaa3b794b1888395a8a70203772f3210783011600300a3b9b7b5,
  0x36305e034158790100a3b4b79eb187859da8a702013530032f2425690300b1ada8b2aeaca688a9a7b9b7b57c7d36030097b4a7a884a6acadb1a985aeb2b7b5b9,
  0x20096a588ab9195839a01b2b49bb1adac89a8a7b090ae84828ba9a6b9b7b5541f5d1d661c7f0549450902000201010089ab9296839f858a8c82a3b7b5b90135,
  0xa689a8a7bab4b3817f370400b6afaab1adaca684a8a7bab4b367651e0300919a84ab959683a58801b7b09bb6afaab1adaca689a8a7bab4b35d541d021b817f37,
  0x83828aaaa602bc4909524208144323009a910188a5839695abb0b9b5b7b2aeaca689a990b49bb184828ba8a7545d02031b04380780061c460200b6afaab1adac,
  0x550600b1ada8b2aeaca687a9a7b9b7b57677330700b0b9b5b7b2aeaca689a990b49bb184828ba8a71b04381d0780061c460600b7b5b2aca7aea9b4b3bab9b8af,
  0xb499b094b1adaca687a8a71a190f7624008391828b8aa684bc3a1b00a4859f9dab89b0bab3b6afada687aab494b799b1848391a8a7020668180732107819111a,
  0xb6ada8afaab7b5bab9b8ae8786a0a9a60732786f332d6e2400b2aca787a4859f9dab899bb090ae84828ba9a6b9b7b50206031f661b24681d04054945090600b7,
  0x807329040093b0b7b5b2aca7aea9b4b3bab9b8af86828daaa602230b4909524d082d4e2500b094b7b5868dae83828aa9a6b99302240fbc49094d420e0e00b4b3,
  0x5a0600b6afaab1adaca686a8a7bab4b375732b050001a1849a98889387a4859f9dabb090b9b5b7b2ae89a9b1adaca686a8a7b4a2230206640b0e68250504382a,
  0xa685a9a7b0970664045a27176c0315230088ab989a84a18601b097066404bb150e00b0b9b7b5b2aeaca686a993b49cb1858392a8a70423020b05220d2c740c21,
  0x88ab989aa18601978bb1a8b4b3b7b592828c8aaa85b2848391a9a7bab9b8066404022326163b55081f405614140088ab989a84a18601b18392a8b9b5b7b2aeac,
  0x3d080a4a3c28135c0200a6acae9788ab989aa18601b4b3918b8a84b28392a9a7b7b5bab9b8b685828caaa80406640e031f66161702143f13083c5b09284b0900,
  0xaeaca686a9a7b9b7b54c470c2073742c04000186a19a98ab88aeaca697b4b3b28ca791828b8aa984bab8b9b7b5b6858392aaa8020406640e03171f661e160912,
  0xb49b6b06545d4115031f1d666a1c0600acbab3b4b187859da7b0b794b6afada683aaa86b12041007690f11630600a08d02859d828e8cab87b493b09cb1ada8b2,
  0x9a959188028392828c8aabb9b5b7b2aeaca685a9a7b097544127176c03150800ad9a910188a59695028392828c8aabb097b9b5b7b2aeaca684a9b189859fa8a7,
  0xaeb2b5b7b987ab8c8e829d020608094704276c0600b3bab6afada683aab09994028498828d8babb4b793b18786a0a8a71210070f1b631811440c0d7009000184,
  0x84010854410a080097b0b71703bb150a00a08d029d828e8cab87b79cbab4b3af858392aab1adaca686a8a7b0930612094c47040c222659730b0800a7a985a6ac,
  0x92828c8aab85044741090400028391828b8aab8408066d0c3e09040400b4b097b2aea9b1adaca684a8a7b9b7b5161566651f0c0085ab8a8c829283028891959a,
  0x8391a8a74741060f080744193278111a550800878e9d85ab8a8c8292830294b09341470f0b240800b1ada8b2aeac04a683a9a7b9b7b561621306009d8e870283,
  0x298828d8bab8694b00897b499b9b7b5b2aeaca684a9a7064c440f150703191f6607009d8e928c8a85b00298828d8bab86bab4b3b6afada687aa94b799b10484,
  0x969289b49bb9b7b5b2aeaca684a9a76d07545d0c1557031c1f660100b093b9b7b5b104858392a8b2aeaca686a9a7b4089c6d06070b050d2c5a74210700a08e87,
  0xb00b0100020603000384ab8a8b829183023e02000104050100049c0801b72201000386ab8b8d8298840244040008010a03009a910188a595abb0089704859f83,
  0x103930204
]
private def cert7 : Certificate := ⟨8, 8, 255, 63, 72, 54, [0x90b042bc215610a6082b8415020a0104b, 0xa2d8515827d413e709f184f78243e121a, 0xc0f85ca02e48171f0b4985a382d14145f, 0xd6b8695c34a618ec0c740638c30501824, 0xec60761c3b061bc10dde86ee035c01adc, 0x104c88254412020341017880ac3d881ec0, 0x12c909638484c242211320897c44b6209c, 0x17d48be985f322f9717cb0be505f262597, 0x18bb0c44061c230dd18338c0cc60642fab, 0x193b8c9d863fe31fe18cc0c60062f6317a, 0x1ad08d6706aac35551a7d0d270692e3496, 0x1bab8dd506ea6370a1afa0d7bc6bdc35eb, 0x1ecd0f36479a83cd31cf20e4407216390a, 0x2047902308116400920021000c7d563de7, 0x22709137089b642b1215610aac81f040f4, 0x2407920388d5046a32351115288a8e4546, 0x69bdb4de9a6f2d37869bbb4dd9a6ea4814, 0x69c1b4e09a702d38069bfb4df9a6fad37c, 0x69c5b4e29a712d38869c3b4e19a70ad384, 0x69c9b4e49a722d39069c7b4e39a71ad38c, 0x69f9b4fc9a7e2d39869cbb4e59a72ad394, 0x6a0935041a81ed40e6a06b4fdda7ead3f4, 0x6a0e3506da832d4186a0bb5055a828d413, 0x9b7f4db71a840d41e], c_7_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close7 : Refutes (483585, 1040032, []) :=
  check_sound (c := cert7) (by decide +kernel)
private def c_8_0 : List Nat := [
  0xaaa5afaba9a37fa6a4b6b4b24c4d094300adb7b0b1b3acaaa386a798b48dae817f88a5a41ac5361b067e1c07431a00aeaaa5afaba9a386a6a4b6b4b27c7d37c5,
  0x8c80928e839e819795a885ad90c0c4014f5f0bc000c1c0c2c000bfc1c100c3c1c100b1b3ac7fa7aeaaa9a386a5a4b48d434c064e7c074d00b7b1b043084c00ae,
  0xb1b0b3acaaa383a79fb490ae868093a5a42c71290c2b722a0d5a2a00b4b2b7b6b5b3acaaa383a7a52c2d722c00ad8caca7ab8685a2a6a3b7b6b5017776353500,
  0x4e0709365f0203783500ad9fab837f8aa6a3284b2c3600b7b1b0b3acaaa386a7a5b6b4b280928e839e819795a8854dc5bfc0367e37354f5f2a3500afaba9a6b7,
  0xaeaaa5afaba9a381a6a4b6b4b262631e3800808e7f8887a381bf3836001a351a00a4a5a28586ae8cb4b1a89597819e83b2b68da77fa3aaacb3ad3505434c06,
  0x1c427c1b4200ad8dac817f88a7a3b7b1b00543420842009a8b84808f7f8987a882443d4d4d00ad91b1960e184b4d00aeaaa5afaba9a384a6a4b6b4b27374324b,
  0x5008a88b3ac7fa78daaa9a3ad9f839e819795a8b1b48cae8685a2a5a440434c064e077c285f0203780600b7b0b3ac81a7b4aeaaa9a386a5a4b19836381d644d,
  0x4b6c313275050081958a8883808f7f8987a882ad90413d0b06008dad8c9e819795a88583b19faeaaa5afaba9a386a6a4b6b4b2360605c05e015f2c71297c7d37,
  0x82b0b7acb3b1b494aeaaa9a381a5a4256bb8151662070081958a889a8b808f7f8987a882ad91ab839da6b7b1b0b6b4b2b3acaaa384a7a536420541443d062c0e,
  0x94ae86829ca5a40715141b1d641c16681500ad94aeaaa5afaba9a381a6a4b6b4b21462631e1500b2b4b6a4a681a3a9abafa5aaae94adb115071462631e0700a7,
  0xafaba9a6b7b1b0b3acaaa383a790b499ae82808fa5a42c71200c2b720d21521c00aeaaa5afaba9a382a6a4b6b4b2696a261b00adb7b1b0b3acaaa381a798b4,
  0x4a3b0b6f2d700300b1b48cae827f89a5a40203470200b3aca7aeaaa9a385a5a4b7b1b07b7933210080928e839e819795a8854f5f1c200090ad991c1f0bb8361c,
  0xa00b3aaa5aca7b4b2b7b6b5ab827f89a6a36b46260a450a00b2b4afa9a49bb1b09d8b8a84808e7f8887a881ad90aba6b7b6b5ac85839ea7a32134247a233302,
  0xa9aaae9bb4b31b0725206b012324792e4b6631010081a887887f8e80848a8b9d83014a3b1c0100ad8cb83603010a0100a4a682a3a9abafb5b6b7b0b10a25276a,
  0x9f85a2809392a3863d412a06bb281555be0600bcbd1500958a83808e7f8887a8810a03413b1c03001a3505030a0015010300b0b1b7a3a79a8284aca0ada4a585,
  0x3009a8b808f7f8987a882ad96b7b0b1b3acaaa384a7a5b49105443d06174b310f7515100600b1b496ae81808ea5a418195015008287898f81957f8a88a883ad,
  0x80938f84a1829c9aa886ad9151650e0e00aeaaa5afaba9a380a6a4b6b4b25b5c120a0086a89a9c82a1840365060086a88f93809c82035105000a030506b8b9ba,
  0x82a1b7b0b3acaaa384a791b6b2839e819795a8b1b4a0ae858092a5a465510f310a0e751032150b5f2f30590b00ad90aca7ab84839da6a3b7b6b50b6d6c2d0b00,
  0xa79e819795a885b491b190ae84839da5a46551110f4b0e2e5d5f0d100c6e0c000317170086a89a9c82a184ad96650e17361700030e1500030b0b008f93869a9c,
  0xa3b6b4b2bf5d3e121100a5a780a3aaacb35d1000a3a7877f80ac3f0f00a3a7928085ac580e00b0b1b7110d00030c0c008f93869a9c82a1b7b0ada0b3acaaa380,
  0xb2b4b63406009bad2205000401010005060b4b1517bf0a0c0d0e0f101112041a0400a3a6928085ab571a008cb5040400b2b4b6121200b3acaaa7a5ab807f87a6,
  0x94ad140a000104200521060a0b0c020e0200040e0f1c0e0081a887887f8e803b0f0083a8888a7f9581410e009bb1230c00a4a685a3a9abaf7a0b009bb4240a00,
  0x2040707000e020410100094b41610000e020f0f00b2b4b61e0f000c0a0e0e00a5a781a3aaacb3640e000b020c0c00b0b1b71d0c00020a380b000204010a0a00,
  0xa88a8b7f9d834a0e0004010b0e0b000a0f2c0e0e00a3a6958183ab600e0099ad1f0b000b0e0210071114150200a4a59a8284ae67150096b419140096b1181100,
  0xa68f8082af531600b5b6b7271500a5a7897f82b349140081a787887f8e803a1100b0b1b708080082a587897f8f803c0e00a4a5897f82ae470b00020b0e020084,
  0x13111508140200a4a6897f82af481400a5a78f8082b3541300b5b6b7130e0081a687887f8e80390d00b2b4b6090900020c1004070b0e081211140d15160b00a4,
  0x30102060100010f0a040100a3a6978185ab61040002012103000201040501000203020086a8929380a285035603000f100c0402070b090d120e
]
private def cert8 : Certificate := ⟨8, 8, 255, 63, 125, 48, [0x90b042bc215610a6082a8415020a0104b, 0xa2f8516c28ac13e709f184f78243e121a, 0xc120607c2e5017240b8f85a4c2d1c168a, 0xd6e06b5c34ae1a530c76063a031c61828, 0xf5d876303b0e1d830de086ef437701ae0, 0x104c88254412020341017880ac3d881ec0, 0x17c9896484b1c242b12130908844be225b, 0x18308c0cc60642fab17d38be645f2e2f96, 0x18bd8c5e862ee317618880c38461bc3067, 0x1aaa8d3e8693834971a4b0c7f863303180, 0x1baa0dd4c6e1437041afa0d7bc6bdc35a1, 0x1d1d8e79073bc39101c858e4286f643757, 0x1f558f79c7bc83d9a1e6c8f35079a63b1c, 0x207a903d0811e408c20459002480084003, 0x22a51151c8a8c44e1226e1136c856242ac, 0x69bb34dd49028480f240711aa08d4646a2, 0x69bf34df5a6f8d37b69bd34de5a6f0d377, 0x69c334e15a708d38369c134e05a700d37f, 0x69c734e35a718d38b69c534e25a710d387, 0x69cb34e55a728d39369c934e45a720d38f, 0x69fbb4fd5a7e8d3f369f934fc5a730d397, 0x6a0ab5051a826d4126a083503da81cd40d, 0x9b6d35081a83cd41c6a0db5065a830d417, 0x9b7ecdbf26dcd36e49b70cdb826dbd36db, 0x9b814dc066e0136fe], c_8_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close8 : Refutes (746529, 1023648, []) :=
  check_sound (c := cert8) (by decide +kernel)
private def c_9_0 : List Nat := [
  0x7823b767043c1516610400afb0acb68bab817e88a6a235780104450400ada9a4aeaaa8a281a5a3b5b3b16768286700ada9a4aeaaa8a284a5a3b5b3b178793678,
  0x8baaa5ab817e88a6a2b6b5b428047a23b76727263c0144450a0400b0b393ada9a8a280a4a31516612600afb6ac9a7f8d7e8786a7b0b393ada9a8a280a4a33526,
  0xb38bad817e88a4a30203464600afb0b6a4a684a2a9abb29aac046923787a350400b2aba9a281a6a4b6b0af6769276900b3b1b2a984a49ab0af7f8d8786a780ac,
  0xb5b4145f601f520085a791927fa1848e9b815256040400b4b5b6a2a6968084aba5aa93aca786877e8d7f9ab0afb3b10436256923783524463c145f601f0400b0,
  0xa6a4b6b0af787a354600afb09ab2a9a4b3b180947e8987a7ac98aba6aa84829da5a2b6b5b469237835247a46365240206e6d2f3600ac93aaa5ab848096a6a2b6,
  0xa6a2b6b5b40e523474330b6a6b2f3200b3b09fad847f91a4a33231573100b2aba6ada9a8a283a4a3b6b0af75733352007f8d7e8786a280bb393900b2aba9a284,
  0x4623672422216f1800a3a48d7f80ad95b3b084a794969d8290a583a2a8aaaeb1b5ac0e523410740f31325c1819510e00b1b3a390a8aeafb0ac8faaa5ab83829c,
  0x230093ac26b7142300b3b19ab0af829c8a89a783ac8baaa5ab817e88a6a2b6b5b43625284623b76739270e184a0144450a1800ac9ab3b098ad84829da4a33625,
  0x18282368245c161463611d2300b3ac98b2aba6ada9a8a282a4a3b6b0af222072702d24009d809694a784b3b0ada9a8a282a4a398ac8f18235c222170200bb739,
  0x471f00b0afb6b5b4ae817f8ea5a31113541f00b0afb6b5b4aeaaa8a280a5a31d1f621d00b5b1aeaa81a5829d9694a784b3ac93b2aba6ada9a8a280a4a3b6b0af,
  0x1d631e1f29243b4813093a1300b488a38d7e8786a580b6b0afb5b3b1b2817f8ea6a4080a3e3a11125524007f8d8786a680b0afb6b5b4ae817e88a5a31f3b080a,
  0xa9a4b3b19c7e8a89a783ac98aba6aa828094a5a2b6b5b4236914390e1d631e134a205e5d2f1300a293aca9abb28188a6a4b6b4b5b3b17f8d7e8786a580236914,
  0x9d809694a784ac98b2aba9a6b5b3b1ad817f8ea4aeaaa8a282a5a3b08f236918135c201f720d2e53710c1300b5b4b6b0afaeaaa8a282a5a32f2d711f0093b2,
  0x39b8b9ba491500b1b3b5a3a580a2a8aaaea4a9ad93acb084a794969d8218236913245c151461621e1300b0ac98ada9a4aeaaa8a282a5a3b5b3b1212070712e24,
  0x591123009585999b81a0839d968480948987a782ac9fb0b38bada9a8a27ea4a30413650e391517bb5c4030784602034e18008186888e7f829c7e8a89a283bb3d,
  0xa0819b99a785b5b3b1aeaaa8a27fa590b08fad83829ca4a30413650e18230d10125a0f0c6c040085a7999b81a083b2aba6ada9a8a27fa4a3b6b0af0413650e5b,
  0xb1b3b5a6a9abb2ac0b1f720d2c2e712b0c580b008e7e88868182b38fb2aba6ada9a8a27fa4a3b6b0afbbbc393dbdbebf0f1f720d5b59110f00ac049e2ac00f00,
  0xa7b3b098ad85819ba4a32e2c0b1f712b7b0c3f2221660c00ac048caba6aa827e89a5a2b6b5b4054c4b0a0c000f0b0b00a3a4927f85ad8fb09e04a582a2a8aaae,
  0x201c1bb7610b00b2aba9a282a6a40c1f720f009e04acb32c0c2a0d0c0004afb0b6a3a485a2a8a9ada6abb27d7b370d00b1b5aeaa82a5049ea9a8a27f8e7e8886,
  0xa285a59eb3b0048cad827e89a4a30c0f2a0d387c2b0b07064d0b00b1b5a5859eaaae8e88817f8d7e8786a7ac98b3b00497ada9a8a280a4a30f2a0d387c0b3f3c,
  0xd0c051a1d63421e0a410f0094870b829c8a89ac0497b2aba9a280a67f8e7e8886a793b39583a0819b99a4850d404a1a391d0e633f1619640c00acb5b1aeaaa8,
  0xad8584a1a4a30d0c050f5c0a5009034f02067702008c04acb0afb6b5b4aeaaa8a27ea5a30d0c05080a4f0a008cac0497b2a9a4aba6b3b1b6b5b4aa807e87a5a2,
  0x82a787897e940b03401c1a1d630300b3ac048cb2aba6ada9a8a27ea4a3b6b0af0705504e080300ac0b829d809694a7b2aba9a6b5b1b3aeaaa8a27ea58bb0048c,
  0x504afb0b63709008cb302b0040597ad807e87a4a306071c1b43080003a3a585a205a8aaae7c05000204b1b3b538050002030300a4a680a2a9abb29704acb3,
  0x6000182a787897e94800b400300b302b004058cada9a8a27ea4a30b829d809694a78407064e085c0101008bac01030100afb0b6a2a6a184850903ab78763503,
  0x50204020094870b829c7e8a89a783b3b00497ada9a8a280a4a3ac95404a1c1b0e611517040006a3a480a207a8a9ad61060003970204b31c070003970504b01b,
  0x601b7010001930603ac1401000281a786887e8e7f013f010001
]
private def cert9 : Certificate := ⟨8, 8, 255, 63, 73, 44, [0x90b042bc215610a6082c8415020a0104b, 0xa2f8516c28ac13e709f184f78243e121a, 0xc120607c2e5017240b8f85a4c2d1c168a, 0xd6b8697034ae1a530c76063a031c61828, 0xec38760c378c1bc10dde86ee035c01adc, 0x1048080d0405e202b0f6207b003d761d8c, 0x12c909638484c2422112f8896c41322095, 0x18338beac5f4c2fa517cc8be5c5f2c2f93, 0x18c00c5ec62f4317718bb0c38461bc30dd, 0x1a4e0d25c692c320218ff8c7f863303192, 0x1bd90dd5c6e1435f41af78d7b86b423555, 0x1d8e8ec7074783a3b1cf20e4407216390a, 0x20021000c7d563d9a1ecb0f36479a83cd3, 0x2155903e081ea40f420479023081164009, 0x2351115288a8e44e1226e1136c856242ac, 0x69bbb4dd9a6ea48142407920388d5046a3, 0x69bfb4df9a6fad37c69bdb4de9a6f2d378, 0x69c3b4e19a70ad38469c1b4e09a702d380, 0x69c7b4e39a71ad38c69c5b4e29a712d388, 0x69cbb4e59a72ad39469c9b4e49a722d390, 0x6a06b4fdda7ead3f469f9b4fc9a7e2d398, 0x6a0bb5055a828d4136a0935041a81ed40e, 0x9b72cdb91a840d41e6a0e3506da832d418, 0x9b9a4dcca6e5f372d9b954dc1a6dd536e8], c_9_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close9 : Refutes (483585, 1046176, []) :=
  check_sound (c := cert9) (by decide +kernel)
private def c_10_0 : List Nat := [
  0x3f3f0091b9b2b0ad86948da9bdb7b697b39c879b85908eaeb48a89a3abaaba96490d10bf3f5d39070f1640700c3f00b4b0abb5b1afa986acaabcbab85b5c115b,
  0xa90d2e493481573512560d00b3a6b4b0abb5b1afa98bacaabcbab82e7f80354900a899988c8694858e8da9b39c89a4879d9bae8b96b797550dbf39165f5b0b0e,
  0xd2f2e0d00a295a8869998ae8cb3bdb6b7b9b2b0a98bada6baa1b48a88a0abaa51552e493422813023672e0097b3a6b7b6b9b0abb2adbab8bdbcbbb18b8698ac,
  0xba97b48b8698abaa0d2e327b332f307f3f510e0f582f00b3a1b1acb28a88a0ada9bdbcbb216566273f00b4b0abb5b1afa98aacaabcbab8797a332e00a6b73f49,
  0xbcad8aa9b0b2b9b6bd0d2e327b332f550e0f5b305f1718500d00b396b2adb18a89a3aca9bdbcbb0a6f6e2d3000b6bdad8ab2b9b8bca6b0afa988a29995ae8cb7,
  0xb0a98badb488858fabaabaa108094e010e3422028146230f00b4b0abb5b1afa98bacaabcbab87f80350e00aaab948687b49cbab78bae9b9da489978c9899a8b8,
  0xa1b392b188858faca90f2f220e2101450f00b588858facaab3a1b7920f234721020e2f00b4b0abb5b1afa988acaabcbab86b6c262300b8bcbbb3bdb6b792b9b2,
  0x533000b4b0abb5b1afa987acaabcbab861621d2f00b39abe13130092baaaab8f8588b4ad8ba9b0b2b9b7a1b6bdb3bbbcb80f26276d210e3422028146030f00b7,
  0x1100bab8b995ab86948e8dad87bcbbbdb7b6b588858facaa301112543b2707471100b98fab94858e8dad87bab8bcbbbdb7b6b5888695acaa08093d483b112710,
  0x8b879dada90d64132f1d151c14231108093048552421601100a0a288a78a948db1858eaca8869998ae8cb3a189a4879d9ba98b0d64233a4111bfc0c155215ec2,
  0x8ca0a288a7a38591908a89a49d9bae8bbdb7b6b9b2b0a987adab0d644a0f5f132f111c631100a0a2a78ab6b79abab8bcbbb988858faba8869998ae8cbdb3a1b2,
  0x64241e0abebf3924008caea0a2a78abdb6b7b9b2b0a989ad9fba96b4888695abaa110d64120b2b1f75200c522400b5b1acb4b0afa989abaabcbab874732c1200,
  0x24550f0e3c21132f23140e00b6b7a1b9b0abbab8b39fb1acb28b89a4ada9bdbcbb0e34228123351e71722d0e008caea0a288a78a9fb3968694858e8da987110d,
  0x6a1100b6b79fb9b0abbab8b3a5b2adb18c88a2aca9bdbcbb0d23251f6d1226286968380e000d0e0d009ab7a1b387ae8d8e8594868c9899a88ba0a288a78a6411,
  0x1c631b156a140f00b70d9e1a132f0f00a49d8b879b85908eae890e5f400f0e000e110e00aaaba2888cb49fbaa50dad89a9b0b2b9b7b6bdb31e12292b1f752a20,
  0xd93b1acb287858eada9bdbcbb0441420911000db8babcaaab8ca9afb0b4acb1b58382370f000e0f0e009ab7aaaba2888cb4ba9e0dad87a9b0b2b9b6bd132f0f,
  0x89adabbdb7b6282a12752b1300b30d9e0f11191100bdb6b9b287ad0d9ebcb8b0afa90e88a085918faeb7ba9cb48c8aa7abaa2f1c631b1d8211441718781100b3,
  0x37e020200b7b6bdbcbbb5b1afa985acaa07094d0700879b908eae89b3ba0d93b9b2adb4b0afa985abaabdb7b6110f134004064e4c071300b3ba0da5b9b2b0a9,
  0x20093a4879d9bae8bb30da5b2898590ada9bdb7b6110f0407025f28124b2b0200adb0b2b9b8bcac85a9930db3afb1b5bab48c8ba8abaab7920f04074e084d13,
  0xbdb7b62912280a595b100700020db6b7bd3603000e958f8d88879b85908eaeb30da5bdb6b7b9b2b0a989adb48c8699abaaba960f1113023e4028122b0b755a0c,
  0x993020db7050500a0910e86958f8d88879b85908eae89020d9eb39cb2038c8aa7ada9bdb7b6443e07401a2f19162e77320900020da5b396b2038c8699ada9,
  0xaca9bba684777d37767c31070089a49b02879d869894ae8b5f4f070200b70d029e1a0a0200aaab8e858705b493090dba9ead8ca903b0b2b9b32f19841b06430a,
  0xb2038cadba93b4b0af05a985abaab30992020d84064cbfc0c10107c2c3c40100aaac8ca9afb1b5bbbcbdb6b7073638830700b9b0abb2adbcbab88aa7b18c8ba8,
  0x20109b8babc08010001aaab85a905afb0b44c010001aaac85a905afb1b54d02000193090db3040100b9
]
private def cert10 : Certificate := ⟨8, 8, 255, 63, 62, 49, [0x90d04858215e10ab08530415020a0104b, 0xb450517c28b6145609f384f8c27bc121f, 0xc1406090303e17280b9205c7c2d26168e, 0xd7006b7035ae1a570d29863b031d018e3, 0xf5d876303b0e1d830de306f04377a1bb8, 0x104c88254412020341017880ac3d881ec0, 0x12cb896484b1c242612110897c44b6209a, 0x18338c0cc5f562fa717cc8be5c5f2c2f93, 0x18c00c5ec62f4317618880c38461bc30dd, 0x1aaa8d3e8693834971a4b0c7fc63303193, 0x1bab8dd506ea6370a1afa0d7bc6bdc35a1, 0x1d8e8e79073bc39101c858e4286f6437af, 0x1f538f79c7bc83de31ecd0f36479a83cd3, 0x2047902308116400920021000c7d563ea8, 0x21c190e0086fe42b1215610aac81ea40f4, 0x235191a888a94454722a31138489b844db, 0x69bc34ddda6ecd375240a1203c901c46a8, 0x69c034dfda6fcd37d69be34deda6f4d379, 0x69c434e1da70cd38569c234e0da704d381, 0x69c834e3da71cd38d69c634e2da714d389, 0x69cc34e5da72cd39569ca34e4da724d391, 0x6a0735035a7eed3f569fa34fcda7e4d3f1, 0x6a0c3505da82ad4146a09b5049a820d40f, 0x9b6acdb526d64d4206a0f35071a836d419, 0x9b6ecdb726db536d8], c_10_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close10 : Refutes (746529, 1040032, []) :=
  check_sound (c := cert10) (by decide +kernel)
private def c_11_0 : List Nat := [
  0x97989ba4a5a89d9e999a3c3e42811e00999aa81e0b0b009e9da8a5a49b98972024790b008691858d84a48e524814080097989ba4a5a89d9e999a06080b6006,
  0x95436008b8a869185a5830620086c5104240085848a8d89a5834762042000a7a4a3a69c99949b98979d8e87848c8f899e830b1e6878413d81367e114a650111,
  0x5e380097989ba4a5a89d9e999a37383b7e370097989ba4a5a89d9e999a434445823c00898a84a6a490a78d889586a3a0a5a29fa1850b4964240608231b765732,
  0x1b3b5733095408008896878b8a8691855c083c6c51383b008a918b86958883a4380603596d373800918895869fa583858c8f89a292a18752375909045468261e,
  0xa80c0d0c009a99a8a5a49b98970c10740c00999aa82f1111009e9da8a5a49b989731357c11008d8491a6a39687a490889586a5a29fa185064852080b23115c36,
  0x1823214f6a020d008fa78da6921178762918008f889687a7a4a3a69c99939b98979d9085848a8d899e83081164064c5c231b7634307c2a82184661010d009d9e,
  0x110d0b224f18096a0c6e37155857512d08009fa2838b8aa58e8895869185a493110609026e37155857512d18008a8da6a4a3a09f84a189a283081106640c0d1e,
  0x91a68e065237480b081e68240d18413332787b161b0085a18aa2830c06546f02180087848c8f89a5834b66040d0084a29fa1898b8aa58e8895869185a4930608,
  0x8f89a2835d68020200858d878f84a592474b2818009f92a283a18c1b08060c240d182a2502720d0085a1879f92545e252a00848d85868c89a4a5a2a3a09f8fa7,
  0x8a060848520b370d686e0202008896878a8d89061e18025c623c3802008d889685a29f8784a5928c8f89a18a3306485c540b3c094b2868020c6f02008896878c,
  0x8f89a5920b4d49180a166d03626628160084a786a68e0b37505b161600848f878d850d481e0b4d0d0091859687889586525c373c590d008d8486858c8f898b91,
  0xc481b18685d101000a8a583a78c8784a6a4a3a09f8fa196a2900b3c100f03734b413f777f1a100085848a8d89a4834863031b00858487a6a38b91a4838a8d8c,
  0x593c2c1b5b71052400a09fa6a4a3a195393a7d1b0086858b918a516c1b18008584878a8d8c8f89a592024d490d1610626628160084858d8a8c8f898896871163,
  0x2621772100898d8a6324252a250084a789a6830c506b052a00a6a4a3a09fa18d23217525008485898aa18d9fa58e8895a29386a78ba683630c48082275331815,
  0x83060c55700516008da784a6a38b8aa48e9185889586a593020d49162123502a0a6d37145951572e14008584878a8d89a292a3a09fa18f16024d1e490d63252a,
  0xa29fa18d140b020d24220f751800869185530f0f008584a3a09fa58e8a8d89634916321815620f0f00a6a483a78a858d84a3a09f0c0f037047320f0085a78aa6,
  0x8c8a0d140b63180f106266332875215d1a053c2e1b570a5f413f7f050086a78ba6830c5b71050500869185140b020d530f210f008da191a28e37757a132100a5,
  0x908895863c37580a074e12195607008d85918f8495868896875337490b4c581e3c5d0d00021105000205020096a19fa0a3a4a687a786958893a590a28d92898f,
  0x49530b07150d1634516c0303008c8fa6a385848a8d89a4830d076716344762030700848d9186889685a787a69253491e5d07555f290700a4a3a69d9c9b848e9e,
  0x3060800030807008d84918e8c8f8996a590889586a4a30585a787a6029249530d0b071503671e5d1c570a555f2903008e848da505a6a30286858b918aa483,
  0x87a3a4a7a69c8999909e839b9897858d849d93114906640a624c5c342d761f0d69170182462b01009d9ca6a4a39b98971f23790d008a8d8c8f89a4926266270a,
  0xa0001030207060900858d878f84a4920b11064c09474b2706009fa583848b918aa28ea186060b09044f6e13375a0900070208878f840a014c0b01008a8f8896,
  0x5c060001920203a4270400070203058a8d8962200664030001848f87074b0100010401000702a50383058a8d8906046404000a019fa2a50e0b0009898d8a0564,
  0xa17201000a0c0200a5a2a3a09f01a7070296403f80010006900203a61d020004848f87084c0300098d0205a77602000302a3a4a6340200063c07000487968808,
  0xb018c0402
]
private def cert11 : Certificate := ⟨8, 8, 255, 63, 92, 47, [0x135689aac4d4625d912ec0975c4baa25d1, 0x13c909e404f18278913bf89ad84d6826b0, 0x14050a0144fc427e113f009f784fb427d9, 0x14170a0b05048281314090a044501e280b, 0x143a8a1d050e4286f141b8a0d45062282f, 0x14520a2705114288914438a20850fa2876, 0x147d0a3c0517828af14568a2a4514e28a6, 0x149a8a4cc5264293014940a40c520228fb, 0x67eab3f4d9fa2295e14aa8a52c52762939, 0x680133ff19feccfe767f333f919fc4cfd6, 0x681f340f1a074d02f6814b4031a016d009, 0x6843b41bda0d2d05b682d3414da09ad03f, 0x6861b4309a180d0be6859342c5a15ed0ad, 0x6885b4415a1d0d0e76872b4379a1b0d0d2, 0x68f8347a9a360d1aa68b1b452da28ad12f, 0x6984b4c0da5a8d2cb694034931a48cd208, 0x69feb4ff1a7f6d3fa69fcb4fe1a65ed30c, 0x6a0335015a808d4036a00b5001a7fed3fe, 0x6a07b5035a818d40b6a0535025a810d407, 0x6a0cb5061a82ed4166a0ab5051a824d411, 0x6a10b5081a83ed41e6a0eb5071a836d41a], c_11_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close11 : Refutes (483585, 1568672, []) :=
  check_sound (c := cert11) (by decide +kernel)
private def c_12_0 : List Nat := [
  0x8a7b867f322c2f311a696617332e5c1d186430008c83868180938a885d5b202e008081868d8e94898a84852c2e30672c008081868d8e94898a84853234366a32,
  0x6e778180857d717f708e8a79867e999a9b341550541451233f0e0d619c244312115f140086808c8381938a8853551434008b8f918c8381928593888782808e7c,
  0x798e7c6e6d737672948584413f303d141f1b33121d343847130336006e6d7376728d6c394803030086808c8381938a886a6b3333008b878288837693918f6f7a,
  0x868180717f857d757270786d846c16150e48540d6111432c243c4b4a3b0101008e8a79867e12115f110085778c83868180938a880c6361284800717e6f7a7078,
  0xd5211006e766d778579827e918e8b360e3a0134480c1029335e350e0070786d7c8577918e8b827e36303d14011b3433480c35295e0e00948d918b8e87828a77,
  0x8b8780828a8893918f837a3a27225c56202b5720006e7670786d857b3a3d1727008f938b8e81838c85918082877d707f718a778678360e43272f316924622501,
  0x7d857b3d24171111006d7870918e8b8782808a7b3d0e2e22205c681811006d766e7d8581838c8f91938b8e707f71360e432f316924113a27202e0e006e766d8e,
  0x82878d8e948b7785841114011f34480c292a625928235a110070786d8782808a7b8e7d867a0e3d11682018251926581100878280938a882c68982d20006d7870,
  0x303006d766e113a0101008b8e917e907985707f71778a8082878d940134480c292a620d1843321060333501008e8a7d867826255218007a928f9193888a9080,
  0x928593888782808e7b8a7c867f0e01413f32033d2c651e353733661b2d2e5c191c6401007e717a6f798e7c6e6d737672948584013f41141f1b33121d34384713,
  0x918f03080a0597070005a10500058382a005000582839f05000581809e050080819d05008081868d8e94898a8485050709450300717e6f7a6e70786d908b918f,
  0x906e0307400500918e8b907007032c2f4404008e856c030705040208020086808c8381938a884e4f0b080096050500878280938a88070346950606008e8b93,
  0x8e8d906d070315163e05000104040073767578729070938f917b8c8381948a8987828003070602494c2c0444311a690508215c04007578737672857b4c491708,
  0x50009737a74024d0200060102020001060600090a8485941f090005990a00086d766e0339090001030300050484859413080005043405000401050500918b94,
  0x5026f03019042010002770406910f0200086d0103903e06000107010005028d8e942a050002050448
]
private def cert12 : Certificate := ⟨8, 8, 255, 63, 61, 46, [0x135809ab44d5826a312ea897504b9825cb, 0x140309f844fbc27da13ea89e204d6a26b3, 0x14370a1a45068283114168a090501e280b, 0x14528a2705114288714418a1f850ea2872, 0x147c8a324518c28c2145e8a2b8515228a6, 0x149c0a4d45264293114940a408520028fd, 0x67e90a57452b6295814aa8a5505296293a, 0x6816340319ffecfe767f333f859faccfd5, 0x6858b42b9a10ed08668363416da0a0d03f, 0x68cfb45a1a2c4d0e86861b4309a17ad0b2, 0x691fb48f1a476d20d69043481da3c6d1a0, 0x696734b11a580d2856940349fda496d249, 0x698634c2da610d306697e34b65a5a8d2d3, 0x69fe34feda7f4d3f969fc34cd1a65cd311, 0x6a02b5011a806d4016a0034ffda7fcd3fd, 0x6a06b5031a816d40a6a04b5021a80ed406, 0x6a0ab5051a826d4126a08b5041a81ed40e, 0x6a0eb5071a836d41a6a0cb5061a82ed416, 0x9880cc25e612b30906a10b5081a83ed41e, 0x9baf4dd6e6eb137559b9bcdcda6e673731, 0x1375f], c_12_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close12 : Refutes (483585, 2072224, []) :=
  check_sound (c := cert12) (by decide +kernel)
private def c_13_0 : List Nat := [
  0x8d84828a83810b07490400898d85887b7d867f848b67817c7a080a48930102044e020084828d8b898a83812c2d30602f007b7d8687888e7e7f8c8d312c2f5f2c,
  0x4d410303006d706e68693c4a030c00020103007e8e887f67867d7b040706910c03014f010081838a8c8d8e898b82840c0d0e500c008e8887048f900907008e8c,
  0x7884718b73807b7a8a83818e7f7e0d032c0c0e2e115e5c10175558181100807a867d7b8d84825d5f2d0e007b7d868c8d8e87887e7f353839650d0069746a6e6f,
  0x6b847745472929007f788a8384738b71817c7a032c0c0d110f2d5b6015125611008471807b7a030c101a552d008b858e888784718a83811a1b10581a0085887c,
  0x6a8b8885110c2c2d101a0f180e582e291c090b3e46080e00898b8d0a040b007b7d8687888e7e7f8c8d0b06094809006c796b8877807247292a532900786a6c79,
  0x2f2c01090b444043220100718d6d706e746f68696a02043f3a014d4a1401008b896a69686f746e706d8d710a3f3a024d4a14020084718e7f7e83818d8986688a,
  0x7b8e88876c796b8a722c0c110e602e125d0f5619571b014702095401007b7d868c8d8e87887e7f323334630900786a6c796b8b7745472b020074696c786a8c76,
  0x6a696f746e8c672c2f01020b3f4b404c0501007f7e8e8887867d7b022326590b0081838a8c8d8e898b82842427285a020083858b807f71817c7a8d8482867d,
  0x898b8d858804080a483f3a06403b1304007d7b8e7f7e88858d8b898669592304080a4207008e7f7e6a746970688c7104073f3a06403b13040003020500010303,
  0x8a790b5a0259040d1f21663665063d091e62020084887380701516520600056a786c01450100050304050087888e0704260400718c687069746a7e7f8e7b7d86,
  0x40707008a838106807b7a8b8885016664370700010d060002760301842004000103020402008b88858a83810b255a04007f7683818d8482867d7b6b72688b75,
  0x10001050203020069706b726884753c3d1d03000373010a8b170100077008037c5103000a7601038b210300040681838a660a0007920800077601037f1f0700,
  0x20179040683610100010901000168726b053d
]
private def cert13 : Certificate := ⟨8, 8, 255, 63, 57, 41, [0x135809ab04d4625d912ec097544ba225cc, 0x13ed09f544f26279113c409adc4d6a26b3, 0x14120a048501e280b13f189f884fc227de, 0x14418a1f850ea286e141b0a0d05062282d, 0x14580a2b8515828a914528a2705116288a, 0x14810a40051fa28f914780a324518c28c2, 0x14ad8a56052a8294b149e0a4e052502904, 0x6805b40299ff6cfe767eb33f559fa8295f, 0x68463416da0a0d03f681f340f5a050d00c, 0x68bb345a1a2c6d0e86873b4399a164d09a, 0x690db4835a410d20768f6b478da346d19f, 0x6973b4b65a5a8d2d3696734b1da526d285, 0x69fcb4fe1a684d334699734c45a60cd2ff, 0x6a01b5001a7fed3fe69feb4ff1a7f6d3fa, 0x6a05b5029a812d4086a03b5019a80ad404, 0x6a09b5049a822d4106a07b5039a81ad40c, 0x6a0db5069a832d4186a0bb5059a82ad414, 0x98484c229a842d4206a0fb5079a83ad41c, 0x4dd6e6e73309e], c_13_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close13 : Refutes (483585, 2086560, []) :=
  check_sound (c := cert13) (by decide +kernel)
private def c_14_0 : List Nat := [
  0xd39f86dd79705f19c938e2104e80b79089c2202fe0cbaf6f0cfa70e2dc7251d3f24e00d39b7edd59705f387a49c01bf570dbaf74f0c1d77e,
  0xdbaf2e0be388413a030e2b53e8589d5acd3d39f2d5d53786dd7baa4623f972b3a99b193679e0316ec180e19f7e9cdbaa0910ecf00c95f14e,
  0x3110e80e1af7edd5bad1b3510f80b5baa69cfc35efdbab2d53ce1d993629e1d015f20c3a3005fc19756ddf9b4e1c5b8ec21a3e09d01a73f0,
  0xd7b7867d38716e3b20c9b8e74069cdbf6eacb82f98351ce80c38b750b13ab59a71bf1106313363a0c06b9b96af0cfbf4e6dd68f1d087de19,
  0x3a70b1601f819706027daa17292d585cb802e78b80bf832eadbbf369c38b71e988114b3c034e7e1b75e5c17d0a3967805ec85ce97017f065,
  0x9fbb161c936d54e1a73d6b3569d0b138b860ead971e5cfa02eae7b1633ddb1d3cd3d24f27c070cfbf4e6dd3870d5278050b53d5783a0325d,
  0x9f42758a766b5fc19b7eada0cf94251488c6c8132156e0484740c069cfc36ebcb68c9b868406fd5c36ebdd8b0e49a183b2e209000dfab6eb,
  0xb34e8589dc33eeaba736fdbab2da2e549c52231b2642104887a60d430802d65a9a736fd5c36ebdd550b7746050b7a10054cb375e7d3c2d55,
  0xad861e7220c9d6893d790a029d9ad87154b55676ea1c35e9cdbf6eacb60184401c332e615b0c72792b02060d3f10028e40a70280d782fd6,
  0xe00283bf832b10c001850a002fd0a002e0bff0280bf83d85000c2050602758a14eae7d3c2a5ab35b0e2ddaf6eade183a065c7973e9d7b77,
  0x7244c0a1c3600d0134406c952d550f3b2830b43867d39b7edd5bac0c2e09c8a48bc70d3500880a0141e5d7b7867d264daf14003711000373,
  0xad643d5b14db352c30007c81844dab6aa69cd942839dbf570dbaf758185c1391444c0d503c8400e026880d92a5aaa1f867dfa736eb030b82,
  0xa758a01d30200326880d90102003008101903089b56d54040423802000e5d1b35ede19f48916f80800734406c6040800a0f2e8d8cc180,
  0x208501
]
private def cert14 : Certificate := ⟨7, 7, 127, 63, 55, 45, [0x13c309ac84d60267012e9897484b9825cb, 0x14198a0c4505a282b13d889e384f182788, 0x147b8a348517a28ab14548a29451462869, 0x14a90a4dc526a293114978a3fc51fa28f9, 0x67fab3fc99fbecfdd67ed0a56852b02954, 0x6827b4119a056d01b680634029a00ecffe, 0x68733438da186d0bb685b3425da11ed086, 0x68e83471da2e6d12b68913441da1fcd0e8, 0x696e34b4da510d27f6924348fda420d207, 0x69fdb4fe9a7f2d3f8699bb4cb9a628d30b, 0x6a023500da802d40069ffb4ff9a7fad3fc, 0x6a0735035a816d40a6a04b5021a80ed405, 0x6a0b35055a828d4136a0935045a820d40f, 0x6a1035079a838d41b6a0d35065a830d417, 0x9bcc4de5a6f2737909bc6cde326ed53748, 0x137b49bd9cdec26f373799], c_14_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close14 : Refutes (746529, 1033648, []) :=
  check_sound (c := cert14) (by decide +kernel)
private def c_15_0 : List Nat := [
  0x126804889163c3a119a31122004d9d6aedebf6ee4fa068fa0741c04881063bf9f1b16154a0406013e85f0618180b96efdebb6a74d0c1d806,
  0xc18711a0c7c3ac10480ab02026ceb576f5fb7727d0245cc3824026ceb576f5fb7727d042993bc3e01f4293020c77f42360c38830710056a9,
  0xa33258302202055e0405a9d3433010003690c00357ada03000d5abe70c00353a5983000d4a9e50c0034e9b903009b3b186010a4d07d06440,
  0x7608056af7a8598d62a51b53a6dcab48b15702418b08ddb0c0602846ab4ef59af4664b12347b50802e5bbf7aeda9d348116c0c055a77acd7,
  0x4029dea352c52ab72d400649c932819705017abdcb3580c18efed402458a83520832e06020c0bafa2c88966bdeab4ec54a21d53304c8f1c,
  0x166bdeab4c1d8a94421e38ec280061c200050244102ac180b152f53a4060c77f42ac6b53a6d1992ee59ac481b9284dc0504a448414d9a8e,
  0x9d69d01000a5030340c81000834d9d69e02000430601569deb35ec54a27d1a57a180010408055a572cd6b15289f4491e82000a0498405681,
  0x404251a961d8100041d6b370e8100041d2ab70d8200140cd
]
private def cert15 : Certificate := ⟨7, 7, 127, 63, 39, 36, [0x13d809adc4d6c26b2135609a8c4bb225cc, 0x141b8a0cc5062282d141589ee84f6c27b1, 0x14580a2bc515628a914528a28c51382838, 0x14820a40c51fe28fd147c8a3dc51e028d2, 0x67ef0a57c52bc295a14ac0a55052a4294b, 0x6847b4219a056d01b680d34031a016cfdf, 0x694434861a420d20768743439da1ccd0bb, 0x69fd34fe5a7f0d33f699bb4b91a5b8d290, 0x6a03b5011a806d40069ffb4ff9a7fad3fb, 0x6a0935045a820d40f6a0735035a816d409, 0x6a0d35065a830d4176a0b35055a828d413, 0x9b6fb5085a840d41f6a0f35075a838d41b, 0x9baacdd4a6e9f374c9ba54dd1e6e473701, 0x13757], c_15_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close15 : Refutes (746529, 2090416, []) :=
  check_sound (c := cert15) (by decide +kernel)
private def c_16_0 : List Nat := [
  0xa95add5b93a7d391485176e58ab81402dd7b966c52916a8d02e605382e02851b562cdcaf6e74fa77598d1cd1980b752e56ab6a8d01631a5d,
  0x9f4ebd9b752b50a3683ab0411507015aadcb3629cf9c0c2aa0e0274fa762cdcab5a851b41980712bc300ad52dd9af4e7ce0c2178601428da,
  0xab72cd8a73e71228d44009d3e9d8b372ad60e7903b0e02d51a15aa5bb35e9cf9cf0e9f761c0449515fc04cb8086001808100f69010e0404e,
  0xb16ecd7b51ca13645405baf72cd8b4f82054a4005ba972b55b4f81034a24007121c04ca440409013a7d3af66dd4ad428da10d88936a20056,
  0xb966c538e48a310a02b55b966c537c0c2a40602bd9b0fdf5ba972b55b51c68e128489264240537f6ea5cad56d4716304902a9c892642c05c,
  0x20c03304080409b085060e09482002c10200fa9d7b36ea56120c2820890100b4fe9c7b75aa0518a18910a02e58b766bda7e509a81802b55,
  0xe1c98c09684014824b074e7ceb752e56ab6a8d01e15c9934e8180b75ee59b14a5daa34041b383dd05000c404000818300fa3bf8711622,
  0x808081000df498209182
]
private def cert16 : Certificate := ⟨7, 7, 127, 63, 38, 21, [0x13c609e204f0c26b2135809ab04d5425cc, 0x143f0a1a45066283114168a0ac4faa278e, 0x147f8a3f451f228f714558a2a4514a28a3, 0x14ad0a56052a82952149b8a4d45262292f, 0x6815b4089a018cffe67fab3f9d9faccfd1, 0x68b5b4589a1d0d0c368593423da10cd03f, 0x696e34b4da510d27f69083481da358d1a3, 0x69fdb4fe9a7f2d3f8699bb4cb9a628d30b, 0x6a023500da802d40069ffb4ff9a7fad3fc, 0x6a07b5039a81ad40b6a04b5021a80ed405, 0x6a0cb5061a82ed4156a0a3504da824d410, 0x6a1035079a838d41b], c_16_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close16 : Refutes (483585, 1033648, []) :=
  check_sound (c := cert16) (by decide +kernel)
private def c_17_0 : List Nat := [
  0xa552cdab93a7de183598e20c86009d3ef54a36ec55af4e83018347b21a0264db35ac5dab6e54ba19d80f20c5800b746ed4a5666cc1a398e7,
  0xa15ac5d9936c834c102a50600265080024d97902000932563080024b9b88200953308401528dbb15684b940c225060180c1802853af5ac5d,
  0x12a5d0ab62dd1a9326d906d4a97680c054a576c56a12e51630d0180753e04682f1ea3520ef81020063b88f41210802f4f9c0f302040254b,
  0xa576c56a12e51a38d8580873c5b00a0013e8ef00a40614080933c9850a0254ba156c5ba35264db215c9d3ee0280a94aed8ad425ca3c81c05,
  0x13a7de0c283009936cd2a9768db952e80a581c42d1402dd5bb62b599b3048a5a280489e4858b012a5d0ab62dd1a9326d916dcc9b6c2c054,
  0x100ce9f78a010030082040013d88ee1457e8538b04000830201ec67981103000418100fe2c2811a0ce9f79dc47a08885420ca28169c303,
  0x4020e853aeb8080020aad8b624080020a8d4b61c200b96acdba212ed4a40a98107055af2a215010008303
]
private def cert17 : Certificate := ⟨7, 7, 127, 63, 40, 22, [0x13c409e184efe26b2135809aa84d4625cc, 0x14198a0c4505a282b141209ec44f1c278c, 0x147f8a3f451f228f714780a348517a289c, 0x14ad0a56052a82952149b8a4d45262292f, 0x6873b430da11ed086680db4031a00ccfdf, 0x6903b4605a2e6d16b68b1344b1a24ad0e8, 0x699734c51a616d2dc6969b4899a430d210, 0x69ffb4ff9a7fad3fb69fd34fe5a7f0d337, 0x6a0535025a80ed4056a023500da802d400, 0x6a09b5049a822d4106a07b5039a81ad40b, 0x6a0db5069a832d4186a0bb5059a82ad414, 0x9bbdcdcdda842d4206a0fb5079a83ad41c, 0x27117380f9c074e02e70113805], c_17_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close17 : Refutes (746529, 2065840, []) :=
  check_sound (c := cert17) (by decide +kernel)
private def c_18_0 : List Nat := [
  0xc21686013e656a74294e96102875a140479152bd8b356b49941048a581004f9b629d1a53a5993675b1b011e454af62cd5ad265193c7da99,
  0x2038632140283b80ea9c3971a2d699627cda92239b381da884e519952cd04807701e41752a1a75048400a8f0286561c04f9b629d1a53a584,
  0x26ccb98681c04b9d4a64fad5208932d8d1b143180d015a9d0a904d9c122863012025cea5367d8a34ebd9223c6b218025cea5327d6a14ead9,
  0x8f22a4fa729ccb8d14286582010302bc0801178400111a2dd10022c6b8200529d31dc0753e1cb8d16b50b14e8d4911cc9b12d8d5b0e34427,
  0xa74294e96210a370240479152bd8b356b4994812a66e20002071e4546210001140c0011808007020403a82f1f3f5ca008100042050d68080,
  0x805d030551481000428100043040005e447a1d501012820185524479f36c53a34a74b10245b74491c01013e656
]
private def cert18 : Certificate := ⟨7, 7, 127, 63, 30, 34, [0x135909ac04d5826aa1351897544ba225cc, 0x141b8a0cc5062282d14158a0184d6e26b6, 0x14558a2a4514a28a314390a1b850d22838, 0x14a58a4f052762937149a8a4c4525e2928, 0x67f3b3f5852be295e14ad0a56052a82952, 0x68f634589a186d0976847b41ada0b6cffe, 0x699fb4cdda638d3146944349fda430d210, 0x6a01b5005a7fcd3fd69fe34fe9a7f2d3f8, 0x6a083503da81cd40d6a0635021a80cd405, 0x6a0c3505da82cd4156a0a3504da824d411, 0x6a103507da83cd41d6a0e3506da834d419, 0x26ea737529ba7cc4066134d421], c_18_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close18 : Refutes (483585, 2090416, []) :=
  check_sound (c := cert18) (by decide +kernel)
private def c_19_0 : List Nat := [
  0x8f20b9c6460d310a021c4933a8d495362c6a556b578f207945e4092e08022c6a53e8d69d521c4920d3050c9c180a92ab4d974a3450611383,
  0x224d802015e3c86c0ecdab6080860201f476efdcb880f1e8652151a10e180487ce60387afdd84108d4050c021c4933a8d495362c6a556b57,
  0x12a870d560805099380b97ede4517d26243ad2e9468b526ca04118125e0d10814a862b160c04ca702a4d941562d300c04d975a8cfa132484,
  0x40013880e40a4020013882e80a506000b97ede9c09b2aa519d42649080c802441569834cc10095226be93121d69f528cea51a2820641788,
  0xc067d1ac6c3000c06751a86838008164cca0cc3000214280a92ab4d974a345900c0c22c60cb22a082008b1a9039f46b4ea90e249687d035,
  0x8080c58d49a8100081cb9b58f0200081ca9b50e84000410200121010720a81001c2060b60200
]
private def cert19 : Certificate := ⟨7, 7, 127, 63, 26, 34, [0x13d889ec04d6426b0135609aa84d4625cc, 0x14518a2705066283114168a0ac4f7427b6, 0x147b8a3c051ae28d214580a2ac515228a5, 0x14ad0a56052a8295214820a3fc51fa28f9, 0x685db423da10cd01b68063402d9fbecfde, 0x694834a21a4fed249692134841a40ed0e8, 0x69fd34fe5a7f0d337699734b91a5b8d2d3, 0x6a03b5011a806d40069ffb4ff9a7fad3fb, 0x6a0935045a820d40f6a0735035a816d409, 0x6a0d35065a830d4176a0b35055a828d413, 0x986d35085a840d41f6a0f35075a838d41b, 0x4dd2e6e533707], c_19_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close19 : Refutes (746529, 2082224, []) :=
  check_sound (c := cert19) (by decide +kernel)
private def c_20_0 : List Nat := [
  0x9309e5bedb072045051951008de76c81fba79072124c52009e5c2ba6379d1884880218b1b2dbdf829af0a2e1c84d5107,
  0x1659361401649751401607f41407e0cc50259f008508017e14016077d14015f7bc14015e7fb140760e850318a1aa68ee,
  0x8de74b35608011a71b04e040c2ba6a9a379dc6284214344f04102c81fc62842150c81140179140169a38140168a77140,
  0x927b8a1000c2b2dbd90c09e5c2ba41aa68c22cd6030020618b124200108201d7a3a2bba49df82c09728c582027970ae9,
  0x40428e6a980400c1a2bb8c0400c1
]
private def cert20 : Certificate := ⟨6, 6, 63, 63, 29, 21, [0x149b8a4d45262292f149409ac84d5826a3, 0x6847b4219a0b6295a14ac0a55052a4294b, 0x699fb4cdda65cd32a698e34c51a616d097, 0x6a083503da81cd40d6a0634ff5a7f8d34d, 0x6a0c3505da82cd4156a0a3504da824d411, 0x6a103507da83cd41d6a0e3506da834d419, 0x9bc9cde426f1b378a9bc44de166134d421, 0x270b7385a9c2bce15270a33795], c_20_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close20 : Refutes (483585, 2065840, []) :=
  check_sound (c := cert20) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem closes : Batch keys :=
  batch_cons close0 (batch_cons close1 (batch_cons close2 (batch_cons close3 (batch_cons close4 (batch_cons close5 (batch_cons close6 (batch_cons close7 (batch_cons close8 (batch_cons close9 (batch_cons close10 (batch_cons close11 (batch_cons close12 (batch_cons close13 (batch_cons close14 (batch_cons close15 (batch_cons close16 (batch_cons close17 (batch_cons close18 (batch_cons close19 (batch_cons close20 empty_batch))))))))))))))))))))

end Cert_R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1.H4 :=
  Cert_R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4.closes
